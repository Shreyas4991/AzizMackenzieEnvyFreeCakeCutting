/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Gaps
import all Envyfreecakecutting.SubCore.Recursive.Program

/-!
# What a recursive call preserves about earlier marks

SubCore changes its history in two ways. It records a tentative assignment or inserts a new
mark. Any property preserved by both operations holds throughout a successful recursive call. In
particular, an earlier mark still denotes the same set of cake points after the call, even if
that cake is now divided into more intervals.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms

variable {tape : List UnitI}

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable (a : AllocInstance α UnitI) (observers : Finset α)

/-- The two ways in which the program can change the persistent history. -/
public structure History.Invariant (P : History α ι → Prop) : Prop where
  record : ∀ {hist}, P hist → ∀ matched, P (hist.record matched)
  mark : ∀ {tape : List UnitI} {hist}, P hist → ∀ agent margin b next e,
    Value[a, tape, hist.mark agent observers margin b] = some (next, e) → P next

variable {a observers} {P : History α ι → Prop} (inv : History.Invariant a observers P)

include inv

private theorem markStage_preserves (b : α → SymbolicValue) (tasks : List (α × Entry ι))
    (hist : History α ι) (hP : P hist) (next : History α ι) (marks : List (α × Entry ι))
    (hr : Value[a, tape, markStage observers b tasks hist] = some (next, marks)) : P next := by
  induction tasks generalizing tape hist marks with
  | nil => simpa [markStage] using (by simpa [markStage] using hr : hist = next ∧ [] = marks).1 ▸ hP
  | cons p tasks ih =>
    obtain ⟨agent, margin⟩ := p
    rw [markStage] at hr
    split at hr
    · exact ih _ hP _ hr
    · simp only [Replay.eval_bind] at hr
      split at hr
      · simp at hr
      · rename_i h
        simp only [Replay.eval_bind] at hr
        split at hr
        · simp at hr
        · rename_i htail
          simp only [Replay.eval_pure, Option.some.injEq, Prod.mk.injEq] at hr
          obtain rfl := hr.1
          exact ih _ (inv.mark hP _ _ _ _ _ h) _ htail

private theorem grow_preserves {tape : List UnitI} (players : List α) (contested : List (Entry ι))
    (marks : List (α × Entry ι)) (outside : α → Option (Entry ι))
    (child : SmallerCalls α ι players.length)
    (hc : ∀ {tape : List UnitI} group h m b hist r, P hist →
      Value[a, tape, child group h m b hist] = some r → P r.history)
    (outsiders : List α) (hs : outsiders ⊆ players) (matched : List (α × Entry ι))
    (b : α → SymbolicValue) (hist : History α ι) (hP : P hist) (r : Result α ι)
    (hr : Value[a, tape, grow players contested marks outside child outsiders hs matched b hist] =
      some r) :
    P r.history := by
  match outsiders with
  | [] => simp [grow.eq_def] at hr
  | [i] =>
    rw [grow.eq_def] at hr
    dsimp only at hr
    split at hr
    · simp at hr
    · simp only [Replay.eval_bind] at hr
      split at hr
      · simp at hr
      · rename_i output h
        simp only [Replay.eval_pure, Option.some.injEq] at hr
        subst r
        exact hc _ _ _ _ _ output (inv.record hP matched) h
  | i :: j :: rest =>
    rw [grow.eq_def] at hr
    dsimp only at hr
    simp only [Replay.eval_bind] at hr
    split at hr
    · simp at hr
    · rename_i child_ok
      split at hr
      · simp at hr
      · split at hr
        · simp at hr
        · rename_i h
          have hm := (List.mem_filter.mp (mem_of_rightmost h)).2
          exact grow_preserves players contested marks outside child hc _ _ _ _ _
            (hc _ _ _ _ _ _ (inv.record hP matched) child_ok) r hr
termination_by outsiders.length
decreasing_by simp_all [List.length_erase_of_mem]

private theorem contest_preserves (players : List α) (available : List (Entry ι))
    (b : α → SymbolicValue) (prev : Result α ι) (hP : P prev.history)
      (child : SmallerCalls α ι players.length)
    (hc : ∀ {tape : List UnitI} group h m b hist r, P hist →
      Value[a, tape, child group h m b hist] = some r → P r.history)
    (r : Result α ι) (hr : Value[a, tape, contest observers players available b prev child] =
      some r) : P r.history := by
  simp only [contest, Replay.eval_bind] at hr
  split at hr
  · simp at hr
  · rename_i h
    exact grow_preserves inv _ _ _ _ child hc _ _ _ _ _ (markStage_preserves inv _ _ _
      (inv.record hP prev.awards) _ _ h) r hr

private theorem insertAgents_preserves {n : ℕ} (available : List (Entry ι)) (b : α → SymbolicValue)
    (fav : α → Option (Entry ι)) (child : SmallerCalls α ι n)
    (hc : ∀ {tape : List UnitI} group h m b hist r, P hist →
      Value[a, tape, child group h m b hist] = some r → P r.history)
    (holders todo : List α) (hn : holders.length + todo.length ≤ n)
    (prev : Result α ι) (hP : P prev.history) (r : Result α ι)
    (hr : Value[a, tape, insertAgents observers available b fav child holders todo hn prev] =
      some r) : P r.history := by
  induction todo generalizing tape holders prev with
  | nil => exact (by simpa [insertAgents] using hr : prev = r) ▸ hP
  | cons i todo ih =>
    rw [insertAgents] at hr
    split at hr
    · simp at hr
    · split at hr
      · apply ih _ _ _ _ hr
        exact hP
      · simp only [Replay.eval_bind] at hr
        split at hr
        · simp at hr
        · rename_i h
          exact ih _ _ _ (contest_preserves inv _ _ _ prev hP _ (fun g hg m b s r ↦
            hc g _ m b s r) _ h) hr

/-- Induction principle for every history returned by the full program. -/
public theorem History.Invariant.run {tape : List UnitI} {players :
    List α} {available : List (Entry ι)}
    {b : α → SymbolicValue} {hist : History α ι} (hP : P hist) {r : Result α ι}
    (hr : Value[a, tape, Recursive.run observers players available b hist] =
      some r) : P r.history := by
  rw [Recursive.run] at hr
  exact insertAgents_preserves inv available b _ _ (fun group h m b s r hs he ↦ run hs he)
    [] players _ _ hP r hr
termination_by players.length

omit inv

/-- Successful nested calls preserve the ordered keys on every input label. -/
public theorem History.OrderedKeys.run {hist : History α ι} (h : hist.OrderedKeys)
    {players : List α} {available : List (Entry ι)} {b : α → SymbolicValue} {r : Result α ι}
    (hr : Value[a, tape, Recursive.run observers players available b hist] =
      some r) : r.history.OrderedKeys := by
  apply History.Invariant.run (P := History.OrderedKeys) _ h hr
  exact ⟨fun h matched ↦ h.record matched, fun h i _ _ _ _ hm ↦ (h.mark a i observers hm).1⟩

/-- A margin saved at launch remains available by the same key after a recursive call. -/
public theorem History.IsMargin.run {hist : History α ι} {e : Entry ι} (h : hist.IsMargin e)
    {players : List α} {available : List (Entry ι)} {b : α → SymbolicValue} {r : Result α ι}
    (hr : Value[a, tape, Recursive.run observers players available b hist] =
      some r) : r.history.IsMargin e := by
  apply History.Invariant.run (P := fun hist ↦ hist.IsMargin e) _ h hr
  exact ⟨fun h matched ↦ (History.isMargin_record _ matched e).2 h,
    fun h i _ _ _ _ hm ↦ (isMargin_mark a i observers hm).2 e h⟩

/-- Recursive calls preserve the physical cake denoted by every saved margin. -/
public theorem History.OrderedKeys.carrier_suffix_run {hist : History α ι} (h : hist.OrderedKeys)
    {e : Entry ι} (hm : hist.IsMargin e) {players : List α} {available : List (Entry ι)}
    {b : α → SymbolicValue} {r : Result α ι}
    (hr : Value[a, tape, Recursive.run observers players available b hist] = some r) :
    Residue.carrier (r.history.suffix e) = Residue.carrier (hist.suffix e) := by
  let P (s : History α ι) := s.OrderedKeys ∧ s.IsMargin e ∧
    Residue.carrier (s.suffix e) = Residue.carrier (hist.suffix e)
  have inv : History.Invariant a observers P := by
    constructor
    · rintro s ⟨ho, hm, he⟩ matched
      exact ⟨ho.record matched, (History.isMargin_record s matched e).2 hm, by simpa using he⟩
    · rintro _ s ⟨ho, hm, he⟩ agent margin b next d hs
      exact ⟨(ho.mark a agent observers hs).1, (isMargin_mark a agent observers hs).2 _ hm,
        (ho.carrier_suffix_mark a agent observers hm hs).trans he⟩
  exact (inv.run (show P hist from ⟨h, hm, rfl⟩) hr).2.2

/-- A strict preference between two retained suffixes survives all descendant calls. -/
public theorem History.OrderedKeys.lt_run {hist : History α ι} (ho : hist.OrderedKeys)
    {x y : Entry ι} (hx : hist.IsMargin x) (hy : hist.IsMargin y) (i : α)
    (hd : (ofLex (hist.value x i)).2.length = (ofLex (hist.value y i)).2.length)
    (hlt : hist.value x i < hist.value y i) {players : List α} {available : List (Entry ι)}
    {b : α → SymbolicValue} {r : Result α ι}
    (hr : Value[a, tape, Recursive.run observers players available b hist] = some r) :
    r.history.value x i < r.history.value y i := by
  let P (s : History α ι) := s.OrderedKeys ∧ s.IsMargin x ∧ s.IsMargin y ∧
    (ofLex (s.value x i)).2.length = (ofLex (s.value y i)).2.length ∧ s.value x i < s.value y i
  have step {s next : History α ι} (h : P s) (hkeys : next.OrderedKeys)
      (hm : ∀ e, s.IsMargin e → next.IsMargin e)
      (hv : ∀ e, s.IsMargin e → ∃ q, next.value e i = (s.value e i).extend q) : P next := by
    obtain ⟨_, mx, my, len, lt⟩ := h
    obtain ⟨u, hu⟩ := hv _ mx
    obtain ⟨v, hv⟩ := hv _ my
    refine ⟨hkeys, hm _ mx, hm _ my, ?_, ?_⟩
    · simp [hu, hv, len]
    · simpa only [hu, hv] using SymbolicValue.extend_lt_extend len lt u v
  have inv : History.Invariant a observers P := by
    constructor
    · intro s h matched
      exact step h (h.1.record matched) (fun e ↦ (History.isMargin_record _ matched e).2)
        (fun e _ ↦ s.value_record matched e i)
    · intro _ s h agent margin target next e hm
      exact step h (h.1.mark a agent observers hm).1 (isMargin_mark a agent observers hm).2
        (fun _ hentry ↦ h.1.value_mark a agent observers hentry hm i)
  exact (inv.run (show P hist from ⟨ho, hx, hy, hd, hlt⟩) hr).2.2.2.2

end EnvyFreeCake.SubCore.Recursive
