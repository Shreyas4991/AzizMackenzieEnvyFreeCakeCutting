/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Round.Program
import all Envyfreecakecutting.ConnectedPieces.Round.Program
import all Envyfreecakecutting.ConnectedPieces.Round.Length
import all Envyfreecakecutting.ConnectedPieces.Program
import all Envyfreecakecutting.Core.Program
import all Envyfreecakecutting.EqualPieces.CachedProgram
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Trim.Program
import all Envyfreecakecutting.Residue.Program
import all Envyfreecakecutting.IntervalCut.Program

/-!
# Computing a round with interval lengths

When an agent values the whole cake at zero, the round measures their pieces by length.
Subtracting the endpoints gives the interval value, and adding the requested length gives
the cut. These operations produce the same awards as an agent with the uniform measure
and can only decrease the number of queries.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms MeasureTheory Residue SubCore SubCore.Recursive Set

variable {α β γ : Type} {a : AllocInstance α UnitI} {totals : α → ℝ}

private noncomputable abbrev byLength (totals : α → ℝ) (i : α) := decide (totals i = 0)

private def Agrees (a : AllocInstance α UnitI) (totals : α → ℝ)
    (p q : Prog (RobertsonWebbQuery α) β) : Prop :=
  Value[a, p] = Value[effectiveProfile a totals, q] ∧
    Complexity[a, p] ≤ Complexity[effectiveProfile a totals, q]

private theorem agrees_pure (x : β) : Agrees a totals (pure x) (pure x) := ⟨rfl, le_rfl⟩

private theorem Agrees.bind {p q : Prog (RobertsonWebbQuery α) β}
    {f g : β → Prog (RobertsonWebbQuery α) γ} (h : Agrees a totals p q)
    (k : ∀ x, Agrees a totals (f x) (g x)) : Agrees a totals (p >>= f) (q >>= g) := by
  simp only [Agrees, Prog.eval_bind, Prog.time_bind, h.1]
  have tail := k Value[effectiveProfile a totals, q]
  exact ⟨tail.1, Nat.add_le_add h.2.1 tail.2.1, Nat.add_le_add h.2.2 tail.2.2⟩

private theorem length_value (x y : UnitI) :
    (lengthValuation.val (Icc x y) : ℝ) = max ((y : ℝ) - x) 0 := by
  change ((volume : Measure ↥unitInterval) (Icc x y)).toReal = _
  rw [unitInterval.volume_Icc, ENNReal.toReal_ofReal']

private theorem length_mark (agent : α) (hz : totals agent = 0) (x : UnitI) {t : ℝ}
    (ht : 0 < t) :
    (RobertsonWebbModel (effectiveProfile a totals)).evalQuery (.mark agent x t) =
      (projIcc 0 1 zero_le_one ((x : ℝ) + t) : UnitI) := by
  classical
  have hv : (effectiveProfile a totals).valFuns agent = lengthValuation := by
    simp [effectiveProfile, hz]
  simp only [RobertsonWebbModel, hv]
  split
  next h =>
    have val := h.choose_spec
    rw [length_value] at val
    have eq := ((max_eq_iff.mp val).resolve_right (fun e ↦ ht.ne e.1)).1
    have eq' : (h.choose : ℝ) = x + t := by linarith
    apply Subtype.ext
    rw [← eq']
    simp
  next h =>
    have hx : 0 ≤ (x : ℝ) + t := add_nonneg x.property.1 ht.le
    have hi : 1 < (x : ℝ) + t := by
      by_contra! hle
      exact h ⟨⟨x + t, hx, hle⟩, by simp [length_value, max_eq_left ht.le]⟩
    apply Subtype.ext
    simp [projIcc, min_eq_left hi.le]

private theorem agrees_cut (agent : α) (x y : UnitI) {t : ℝ} (ht : 0 < t) :
    Agrees a totals
      (match byLength totals agent with
       | true => pure (min (projIcc 0 1 zero_le_one ((x : ℝ) + t) : UnitI) y)
       | false => cutWithin agent x y t) (cutWithin agent x y t) := by
  by_cases hz : totals agent = 0
  · simp only [Agrees, byLength, hz, decide_true, cutWithin, ite_eq_right ht.ne',
      Prog.eval_bind, Prog.eval_lift, Prog.eval_pure, length_mark (a := a) agent hz x ht,
      Prog.time_bind, Prog.time_lift, Prog.time_pure, add_zero, true_and]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · have hv : (effectiveProfile a totals).valFuns agent = a.valFuns agent := by
      simp [effectiveProfile, hz]
    classical
    simp [Agrees, byLength, hz, cutWithin, ht.ne', RobertsonWebbModel, hv]

private theorem agrees_eval (agent : α) (x y : UnitI) (hxy : x ≤ y) :
    Agrees a totals
      (match byLength totals agent with
       | true => pure ((y : ℝ) - x)
       | false => RobertsonWebbQuery.eval agent x y) (RobertsonWebbQuery.eval agent x y) := by
  by_cases hz : totals agent = 0 <;>
    simp [Agrees, byLength, hz, RobertsonWebbModel, effectiveProfile, length_value,
      hxy]

private theorem agrees_split (agent : α) (cache : Component → ℝ) (cs : List Component) (t : ℝ) :
    Agrees a totals (splitPrefix agent cache cs t (byLength totals))
      (splitPrefix agent cache cs t) := by
  induction cs generalizing t with
  | nil => exact agrees_pure _
  | cons c cs ih =>
    rw [splitPrefix, splitPrefix]
    split
    · exact agrees_pure _
    · rename_i ht
      split
      · exact (agrees_cut agent _ _ (lt_of_not_ge ht)).bind fun _ ↦ agrees_pure _
      · split
        · exact agrees_pure _
        · exact (ih _).bind fun _ ↦ agrees_pure _

private theorem agrees_refresh (agent : α) (cache : Component → ℝ) {cs} (cut : PrefixCut cs) :
    Agrees a totals
      (cut.refreshCache agent cache (byLength totals)) (cut.refreshCache agent cache) := by
  induction cut with
  | start => exact agrees_pure _
  | skip _ _ ih => exact ih
  | split c cs z => exact (agrees_eval agent _ _ z.property.1).bind fun _ ↦ agrees_pure _

private theorem agrees_rows [DecidableEq α] {cs} (cut : PrefixCut cs) (agents : List α)
    (cache : α → Component → ℝ) :
    Agrees a totals
      (cut.refreshRows agents cache (byLength totals)) (cut.refreshRows agents cache) := by
  induction agents with
  | nil => exact agrees_pure _
  | cons agent rest ih =>
    exact (agrees_refresh agent _ cut).bind fun _ ↦ ih.bind fun _ ↦ agrees_pure _

variable [DecidableEq α]

private theorem agrees_trim (agent : α) (observers : Finset α) (cache : α → Component → ℝ)
    (gap : List Component) (lo t : ℝ) :
    Agrees a totals (trimGap agent observers cache gap lo t (byLength totals))
      (trimGap agent observers cache gap lo t) := by
  unfold trimGap
  dsimp only
  split
  · exact agrees_pure _
  · split
    · exact agrees_pure _
    · apply (agrees_split ..).bind
      intro cut
      exact (agrees_rows ..).bind fun _ ↦ agrees_pure _

private theorem agrees_place (agent : α) (observers : Finset α) (cache : α → Component → ℝ)
    (gap : List Component) (lo hi : α → SymbolicValue) (t : SymbolicValue) :
    Agrees a totals (placeTrim agent observers cache gap lo hi t (byLength totals))
      (placeTrim agent observers cache gap lo hi t) :=
  (agrees_trim ..).bind fun _ ↦ agrees_pure _

variable {ι : Type} [DecidableEq ι] (observers : Finset α)

private theorem agrees_mark (hist : History α ι) (agent : α) (e : Entry ι) (t : SymbolicValue) :
    Agrees a totals (hist.mark agent observers e t (byLength totals))
      (hist.mark agent observers e t) := by
  unfold History.mark
  dsimp only
  split
  · exact agrees_pure _
  · exact (agrees_place ..).bind fun _ ↦ agrees_pure _

private theorem agrees_stage (b : α → SymbolicValue) (tasks : List (α × Entry ι))
    (hist : History α ι) :
    Agrees a totals (markStage observers b tasks hist (byLength totals))
      (markStage observers b tasks hist) := by
  induction tasks generalizing hist with
  | nil => exact agrees_pure _
  | cons p rest ih =>
    obtain ⟨agent, e⟩ := p
    rw [markStage, markStage]
    split
    · exact ih _
    · apply (agrees_mark ..).bind
      rintro (_ | ⟨next, entry⟩)
      · exact agrees_pure _
      · apply (ih next).bind
        rintro (_ | r) <;> exact agrees_pure _

private theorem agrees_grow (players : List α) (contested : List (Entry ι))
    (marks : List (α × Entry ι)) (outside : α → Option (Entry ι))
    (f g : SmallerCalls α ι players.length)
    (child : ∀ group h m b s, Agrees a totals (f group h m b s) (g group h m b s))
    (outsiders : List α) (sub : outsiders ⊆ players) (matched : List (α × Entry ι))
    (b : α → SymbolicValue) (hist : History α ι) :
    Agrees a totals (grow players contested marks outside f outsiders sub matched b hist)
      (grow players contested marks outside g outsiders sub matched b hist) := by
  match outsiders with
  | [] => rw [grow.eq_def (child := f), grow.eq_def (child := g)]; exact agrees_pure _
  | [i] =>
    rw [grow.eq_def (child := f), grow.eq_def (child := g)]
    dsimp only
    split
    · exact agrees_pure _
    · apply (child ..).bind
      rintro (_ | r) <;> exact agrees_pure _
  | i :: j :: rest =>
    rw [grow.eq_def (child := f), grow.eq_def (child := g)]
    dsimp only
    apply (child ..).bind
    rintro (_ | r)
    · exact agrees_pure _
    · split
      · exact agrees_pure _
      · split
        · exact agrees_pure _
        · split
          · exact agrees_pure _
          · exact agrees_grow players contested marks outside f g child _ _ _ _ _
termination_by outsiders.length
decreasing_by
  have hm := (List.mem_filter.mp (mem_of_rightmost ‹_›)).2
  simp_all [List.length_erase_of_mem]

private theorem agrees_contest (players : List α) (available : List (Entry ι))
    (b : α → SymbolicValue) (prev : SubCore.Recursive.Result α ι)
    (f g : SmallerCalls α ι players.length)
    (child : ∀ group h m b s, Agrees a totals (f group h m b s) (g group h m b s)) :
    Agrees a totals (contest observers players available b prev f (byLength totals))
      (contest observers players available b prev g) := by
  unfold contest
  dsimp only
  apply (agrees_stage ..).bind
  rintro (_ | ⟨next, marks⟩)
  · exact agrees_pure _
  · exact agrees_grow _ _ _ _ f g child _ _ _ _ _

private theorem agrees_insert {n : ℕ} (available : List (Entry ι)) (b : α → SymbolicValue)
    (fav : α → Option (Entry ι)) (f g : SmallerCalls α ι n)
    (child : ∀ group h m b s, Agrees a totals (f group h m b s) (g group h m b s))
    (holders todo : List α) (hn : holders.length + todo.length ≤ n)
    (prev : SubCore.Recursive.Result α ι) :
    Agrees a totals
      (insertAgents observers available b fav f holders todo hn prev (byLength totals))
      (insertAgents observers available b fav g holders todo hn prev) := by
  induction todo generalizing holders prev with
  | nil => exact agrees_pure _
  | cons i rest ih =>
    rw [insertAgents, insertAgents]
    split
    · exact agrees_pure _
    · split
      · exact ih ..
      · apply (agrees_contest _ _ _ _ _ _ _ (fun group h m b s ↦ child group _ m b s)).bind
        rintro (_ | next)
        · exact agrees_pure _
        · exact ih ..

private theorem agrees_run (players : List α) (available : List (Entry ι)) (b : α → SymbolicValue)
    (hist : History α ι) :
    Agrees a totals (SubCore.Recursive.run observers players available b hist (byLength totals))
      (SubCore.Recursive.run observers players available b hist) := by
  rw [SubCore.Recursive.run, SubCore.Recursive.run]
  apply agrees_insert
  exact fun group h m b s ↦ agrees_run group m b s
termination_by players.length

private theorem agrees_offer {n : ℕ} {a : AllocInstance (Fin n) UnitI} {totals : Fin n → ℝ}
    (agent : Fin n) (cache : Fin n → Component → ℝ) (pieces : Fin n → List Component) :
    Agrees a totals (Core.offer agent cache pieces (byLength totals))
      (Core.offer agent cache pieces) :=
  (agrees_run ..).bind fun _ ↦ agrees_pure _

private theorem agrees_collect {n : ℕ} {a : AllocInstance (Fin n) UnitI} {totals : Fin n → ℝ}
    (agent : Fin n) (mode : Bool) (target : ℝ) (k : ℕ) (gs : List (List Component))
    (cache : Fin n → Component → ℝ) :
    Agrees a totals (collect agent mode target k gs cache (byLength totals))
      (collect agent mode target k gs cache) := by
  match k, gs with
  | 0, gs => rw [collect, collect]; exact agrees_pure _
  | k + 1, [] => rw [collect, collect]; exact agrees_pure _
  | k + 1, g :: gs =>
    rw [collect, collect]
    split
    · have cut : Agrees a totals (EqualPieces.nextCut agent mode target g (cache agent)
          (byLength totals)) (EqualPieces.nextCut agent mode target g (cache agent)) := by
        cases mode
        · exact agrees_split ..
        · exact agrees_pure _
      apply cut.bind
      intro c
      apply (agrees_rows ..).bind
      intro rows
      exact (agrees_collect agent mode target k (c.suffix :: gs) rows).bind fun _ ↦ agrees_pure _
    · exact (agrees_collect agent mode target (k + 1) gs cache).bind fun _ ↦ agrees_pure _
termination_by (k, gs.length)

/-- Direct length arithmetic gives the same round as the uniform valuation for zero-total
agents, with at most the query cost of that round. -/
private theorem Round.run_agrees {n : ℕ} (a : AllocInstance (Fin n) UnitI)
    (agent : Fin n) (totals : Fin n → ℝ) (state : State n) :
    Agrees a totals (Round.run agent totals state) (Round.step agent (effectiveTotal ∘ totals)
      state) := by
  unfold Round.run Round.step Round.prepare
  apply (agrees_collect ..).bind
  rintro (_ | ⟨s, rows⟩)
  · exact agrees_pure _
  · apply (agrees_offer ..).bind
    rintro (_ | r) <;> exact agrees_pure _

private theorem Round.run_effectiveTotal {n : ℕ} (agent : Fin n) (totals : Fin n → ℝ)
    (state : State n) :
    Round.run agent (effectiveTotal ∘ totals) state = Round.step agent (effectiveTotal ∘ totals)
      state := by
  have ne i : effectiveTotal (totals i) ≠ 0 := by
    by_cases h : totals i = 0 <;> simp [effectiveTotal, h]
  have same : effectiveTotal ∘ (effectiveTotal ∘ totals) = effectiveTotal ∘ totals := by
    funext i
    exact ite_eq_right (ne i)
  simp [Round.run, same, Function.comp_apply, ne]

/-- Replacing indifferent agents with uniform valuations produces the same round result. -/
public theorem Round.eval_run_effective {n : ℕ} (a : AllocInstance (Fin n) UnitI)
    (agent : Fin n) (totals : Fin n → ℝ) (state : State n) :
    Value[a, Round.run agent totals state] =
      Value[effectiveProfile a totals, Round.run agent (effectiveTotal ∘ totals) state] := by
  rw [run_effectiveTotal]
  exact (run_agrees a agent totals state).1

/-- Computing lengths directly costs at most as many queries as querying the uniform agents. -/
public theorem Round.time_run_le_effective {n : ℕ} (a : AllocInstance (Fin n) UnitI)
    (agent : Fin n) (totals : Fin n → ℝ) (state : State n) :
    Complexity[a, Round.run agent totals state] ≤
      Complexity[effectiveProfile a totals, Round.run agent (effectiveTotal ∘ totals) state] := by
  rw [run_effectiveTotal]
  exact (run_agrees a agent totals state).2

end EnvyFreeCake.ConnectedPieces
