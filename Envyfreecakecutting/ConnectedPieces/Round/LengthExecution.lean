/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Round.Program
import all Envyfreecakecutting.Agents.Comparison
import all Envyfreecakecutting.Agents.SubCore
import all Envyfreecakecutting.ConnectedPieces.Round.Program
import all Envyfreecakecutting.ConnectedPieces.Round.Length
import all Envyfreecakecutting.ConnectedPieces.Program
import all Envyfreecakecutting.EqualPieces.CachedProgram
import all Envyfreecakecutting.IntervalCut.Program

/-!
# Computing a round with interval lengths

When an agent values the whole cake at zero, the round measures their pieces by length.
Subtracting the endpoints gives the interval value, and adding the requested length gives
the cut. These operations produce the same awards as an agent with the uniform measure
and can only decrease the number of queries.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms MeasureTheory Residue Set

variable {α : Type} {a : AllocInstance α UnitI} {totals : α → ℝ}

private noncomputable abbrev byLength (totals : α → ℝ) (i : α) := decide (totals i = 0)

private noncomputable def lengthComparison (a : AllocInstance α UnitI) (totals : α → ℝ) :
    Comparison α α where
  source := a
  target := effectiveProfile a totals
  cost := (· ≤ ·)
  allowed ts := ts = []
  advance h _ := by simp [h]
  zero := le_rfl
  add h k := ⟨Nat.add_le_add h.1 k.1, Nat.add_le_add h.2 k.2⟩

open Comparison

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
    (lengthComparison a totals).Agrees
      (match byLength totals agent with
       | true => pure (min (projIcc 0 1 zero_le_one ((x : ℝ) + t) : UnitI) y)
       | false => cutWithin agent x y t) (cutWithin agent x y t) := by
  constructor
  rintro ts (rfl : ts = [])
  by_cases hz : totals agent = 0
  · simp only [Replay.eval_nil, Replay.time_nil, lengthComparison,
      byLength, hz, decide_true, cutWithin, ite_eq_right ht.ne',
      Prog.eval_bind, Prog.eval_lift, Prog.eval_pure, length_mark (a := a) agent hz x ht,
      Prog.time_bind, Prog.time_lift, Prog.time_pure, add_zero, true_and]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · have hv : (effectiveProfile a totals).valFuns agent = a.valFuns agent := by
      simp [effectiveProfile, hz]
    classical
    simp only [Replay.eval_nil, Replay.time_nil, lengthComparison,
      byLength, decide_eq_false hz, cutWithin,
      ite_eq_right ht.ne', Prog.eval_bind, Prog.eval_lift, Prog.eval_pure, Prog.time_bind,
      Prog.time_lift, Prog.time_pure, RobertsonWebbModel, hv]
    exact ⟨trivial, le_rfl⟩

private theorem agrees_eval (agent : α) (x y : UnitI) (hxy : x ≤ y) :
    (lengthComparison a totals).Agrees
      (match byLength totals agent with
       | true => pure ((y : ℝ) - x)
       | false => RobertsonWebbQuery.eval agent x y) (RobertsonWebbQuery.eval agent x y) := by
  constructor
  rintro ts (rfl : ts = [])
  by_cases hz : totals agent = 0 <;>
    simp only [Replay.eval_nil, Replay.time_nil, lengthComparison] <;>
    simp [byLength, hz, RobertsonWebbModel, effectiveProfile,
      length_value, hxy]

private theorem length_queries :
    Queries (lengthComparison a totals) (Function.Embedding.refl α) (byLength totals) :=
  ⟨fun i x y _ ht ↦ agrees_cut i x y ht, agrees_eval⟩

private theorem agrees_collect {n : ℕ} {a : AllocInstance (Fin n) UnitI} {totals : Fin n → ℝ}
    (agent : Fin n) (mode : Bool) (target : ℝ) (k : ℕ) (gs : List (List Component))
    (cache : Fin n → Component → ℝ) :
    (lengthComparison a totals).Agrees (collect agent mode target k gs cache (byLength totals))
      (collect agent mode target k gs cache) := by
  match k, gs with
  | 0, gs => rw [collect, collect]; exact agrees_pure _
  | k + 1, [] => rw [collect, collect]; exact agrees_pure _
  | k + 1, g :: gs =>
    rw [collect, collect]
    split
    · have cut : (lengthComparison a totals).Agrees
          (EqualPieces.nextCut agent mode target g (cache agent) (byLength totals))
          (EqualPieces.nextCut agent mode target g (cache agent)) := by
        cases mode
        · exact agrees_split length_queries ..
        · exact agrees_pure _
      apply cut.bind
      intro c
      apply (agrees_rows length_queries ..).bind
      intro rows
      exact (agrees_collect agent mode target k (c.suffix :: gs) rows).bind fun _ ↦ agrees_pure _
    · exact (agrees_collect agent mode target (k + 1) gs cache).bind fun _ ↦ agrees_pure _
termination_by (k, gs.length)

/-- Direct length arithmetic gives the same round as the uniform valuation for zero-total
agents, with at most the query cost of that round. -/
private theorem Round.run_agrees {n : ℕ} (a : AllocInstance (Fin n) UnitI)
    (agent : Fin n) (totals : Fin n → ℝ) (state : State n) :
    (lengthComparison a totals).Agrees (Round.run agent totals state)
      (Round.step agent (effectiveTotal ∘ totals) state) := by
  unfold Round.run Round.step Round.prepare
  apply (agrees_collect ..).bind
  rintro (_ | ⟨s, rows⟩)
  · exact agrees_pure _
  · apply (agrees_offer length_queries ..).bind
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
  simpa only [Replay.eval_nil, Replay.time_nil, lengthComparison] using
    ((run_agrees a agent totals state).run [] rfl).1

/-- Computing lengths directly costs at most as many queries as querying the uniform agents. -/
public theorem Round.time_run_le_effective {n : ℕ} (a : AllocInstance (Fin n) UnitI)
    (agent : Fin n) (totals : Fin n → ℝ) (state : State n) :
    Complexity[a, Round.run agent totals state] ≤
      Complexity[effectiveProfile a totals, Round.run agent (effectiveTotal ∘ totals) state] := by
  rw [run_effectiveTotal]
  simpa only [Replay.eval_nil, Replay.time_nil, lengthComparison] using
    ((run_agrees a agent totals state).run [] rfl).2

end EnvyFreeCake.ConnectedPieces
