/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Core.Sweep.Snapshots.Program
public import Envyfreecakecutting.Core.Sweep.Verification
public import Envyfreecakecutting.Core.Verification
import all Envyfreecakecutting.Core.Sweep.Snapshots.Program
import all Envyfreecakecutting.Core.Sweep.Program

/-!
# What the sweep remembers

Forgetting the saved rounds gives the ordinary sweep with exactly the same queries. Each
saved number identifies the Core call that was made at that turn, even when the same cutter
takes several turns.
-/

namespace EnvyFreeCake.Core.Sweep

open Algolean.Algorithms Residue

variable {tape : List UnitI}

variable {n : ℕ} (keep : Finset ℕ) (cutters : List (Fin n))
    (cache : Fin n → Component → ℝ) (cs : List Component) (firstRound : ℕ)

private theorem record_nil :
    iterateWithSnapshots keep [] cache cs firstRound = pure (some ⟨start cache cs, []⟩) := rfl

private theorem record_cons (agent : Fin n) :
    iterateWithSnapshots keep (agent :: cutters) cache cs firstRound = (do
      match ← Core.run agent cache cs with
      | none => return none
      | some round =>
        return match ← iterateWithSnapshots keep cutters round.history.cache round.residue
            (firstRound + 1) with
          | none => none
          | some tail => some (save keep (agent, firstRound) round tail)) := by
  rw [iterateWithSnapshots, List.zipIdx_cons, foldRounds]
  apply bind_congr
  rintro (_ | round)
  · rfl
  · apply bind_congr
    rintro (_ | tail) <;> rfl

/-- Keeping only the final result gives exactly the ordinary sweep as a query program. -/
@[simp] public theorem map_final_iterateWithSnapshots :
    Option.map WithSnapshots.final <$> iterateWithSnapshots keep cutters cache cs firstRound =
      iterate cutters cache cs := by
  induction cutters generalizing cache cs firstRound with
  | nil => simp [record_nil, iterate_nil]
  | cons agent rest ih =>
    rw [record_cons, iterate_cons, map_bind]
    apply bind_congr
    rintro (_ | round)
    · simp
    · dsimp only
      rw [map_bind, ← ih round.history.cache round.residue (firstRound + 1), bind_map_left]
      apply bind_congr
      rintro (_ | tail) <;> simp [save]

/-- Saving rounds also leaves the from-scratch sweep unchanged after forgetting the records. -/
@[simp] public theorem map_final_runWithSnapshots :
    Option.map WithSnapshots.final <$> runWithSnapshots n keep = run n := by
  simp [runWithSnapshots, run]

variable {a : AllocInstance (Fin n) UnitI}

/-- Expose the initial cache when looking up a round of the whole-cake sweep. -/
public theorem eval_runWithSnapshots :
    Value[a, tape, runWithSnapshots n keep] =
      Value[a, tape, iterateWithSnapshots keep (List.finRange n)
      Value[a, initRows (List.finRange n) [Component.whole]] [Component.whole]] := by
  simp [runWithSnapshots]

/-- Saving selected rounds makes exactly the same number of evaluation and mark queries. -/
@[simp] public theorem time_iterateWithSnapshots :
    Complexity[a, tape, iterateWithSnapshots keep cutters cache cs firstRound] =
      Complexity[a, tape, iterate cutters cache cs] := by
  rw [← map_final_iterateWithSnapshots keep cutters cache cs firstRound, Replay.time_map]

/-- The equality of query counts includes the initial measurements of the whole cake. -/
@[simp] public theorem time_runWithSnapshots :
    Complexity[a, tape, runWithSnapshots n keep] = Complexity[a, tape, run n] := by
  rw [← map_final_runWithSnapshots keep, Replay.time_map]

variable {keep cutters cache cs firstRound} {result : WithSnapshots n}

private theorem exists_round_tail {agent : Fin n}
    (h : Value[a, tape, iterateWithSnapshots keep (agent :: cutters) cache cs firstRound] =
      some result) :
    ∃ round tail, Value[a, tape, Core.run agent cache cs] = some round ∧
      Value[a, tape.drop Complexity[a, tape, Core.run agent cache cs].marks,
        iterateWithSnapshots keep cutters round.history.cache round.residue
        (firstRound + 1)] = some tail ∧ save keep (agent, firstRound) round tail = result := by
  cases hr : Value[a, tape, Core.run agent cache cs] with
  | none => simp [record_cons, hr] at h
  | some round =>
    cases ht : Value[a, tape.drop Complexity[a, tape, Core.run agent cache cs].marks,
        iterateWithSnapshots keep cutters round.history.cache round.residue
        (firstRound + 1)] with
    | none => simp [record_cons, hr, ht] at h
    | some tail => exact ⟨round, tail, rfl, ht, by simpa [record_cons, hr, ht] using h⟩

/-- The saved numbers are exactly the requested turns that took place, in increasing order. -/
public theorem snapshot_numbers
    (h : Value[a, tape, iterateWithSnapshots keep cutters cache cs firstRound] = some result) :
    result.snapshots.map Prod.fst =
      (List.range' firstRound cutters.length).filter (· ∈ keep) := by
  induction cutters generalizing tape cache cs firstRound result with
  | nil =>
    obtain rfl : WithSnapshots.mk (start cache cs) [] = result := by simpa [record_nil] using h
    rfl
  | cons agent rest ih =>
    obtain ⟨round, tail, _, ht, rfl⟩ := exists_round_tail h
    by_cases hk : firstRound ∈ keep <;> simp [save, List.range'_succ, hk, ih ht]

public theorem snapshot_numbers_nodup
    (h : Value[a, tape, iterateWithSnapshots keep cutters cache cs firstRound] = some result) :
    (result.snapshots.map Prod.fst).Nodup := by
  rw [snapshot_numbers h]
  exact List.Nodup.filter _ List.nodup_range'

/-- Looking up a selected turn gives the Core result obtained after the preceding cutters
have finished. -/
public theorem lookup_snapshot {before after : List (Fin n)} {agent : Fin n}
    (h : Value[a, tape, iterateWithSnapshots keep (before ++ agent :: after) cache cs firstRound] =
      some result) (selected : firstRound + before.length ∈ keep) :
    result.snapshots.lookup (firstRound + before.length) =
      (Value[a, tape, iterate before cache cs]).bind fun pre ↦
        Value[a, tape.drop Complexity[a, tape, iterate before cache cs].marks,
          Core.run agent pre.cache pre.residue] := by
  induction before generalizing tape cache cs firstRound result with
  | nil =>
    obtain ⟨round, tail, hr, _, rfl⟩ := exists_round_tail (by simpa using h)
    simp only [List.length_nil, Nat.add_zero] at selected
    simpa [save, selected, iterate_nil, start] using hr.symm
  | cons cutter rest ih =>
    obtain ⟨round, tail, hr, ht, rfl⟩ := exists_round_tail h
    have idx : firstRound + (cutter :: rest).length = (firstRound + 1) + rest.length := by
      simp only [List.length_cons]
      omega
    have later : (firstRound + 1) + rest.length ≠ firstRound := by omega
    rw [idx] at selected ⊢
    have lookup := ih ht selected
    cases hm : Value[a, tape.drop Complexity[a, tape, Core.run cutter cache cs].marks,
        iterate rest round.history.cache round.residue] <;>
      by_cases hk : firstRound ∈ keep <;>
      simpa [save, hk, List.lookup_cons, beq_false_of_ne later, iterate_cons, hr, hm, combine]
        using lookup

/-- Each saved round is a valid Core allocation, and its residue contains the final residue. -/
public theorem snapshot_spec [∀ i, MeasureTheory.NullSingletonClass
    ((a.valFuns i).val : MeasureTheory.Measure UnitI)]
    (ordered : Ordered cs) (cached : ∀ i, CacheCorrect (a.valFuns i) (cache i) cs)
    (exec : Value[a, tape, iterateWithSnapshots keep cutters cache cs firstRound] = some result)
    {j : ℕ} {r : Core.Result n} (mem : (j, r) ∈ result.snapshots) :
    ∃ i ds, Core.IsAllocation a i ds r ∧ carrier result.final.residue ⊆ carrier r.residue := by
  induction cutters generalizing tape cache cs firstRound result with
  | nil =>
    obtain rfl : WithSnapshots.mk (start cache cs) [] = result := by simpa [record_nil] using exec
    contradiction
  | cons i rest ih =>
    obtain ⟨step, tail, hs, ht, rfl⟩ := exists_round_tail exec
    obtain ⟨other, hx, spec⟩ := Core.run_spec (tape := tape) a i cache cs ordered cached
    have same : other = step := Option.some.inj (hx.symm.trans hs)
    subst other
    have mem' : (j, r) = (firstRound, step) ∨ (j, r) ∈ tail.snapshots := by
      by_cases hk : firstRound ∈ keep <;> simpa [save, hk] using
        (show (j, r) = (firstRound, step) ∨
          (j, r) ∈ (save keep (i, firstRound) step tail).snapshots from Or.inr mem)
    have residue : (save keep (i, firstRound) step tail).final.residue = tail.final.residue := rfl
    rw [residue]
    rcases mem' with eq | later
    · obtain ⟨_, e⟩ := Prod.mk.inj eq
      subst r
      obtain ⟨_, h, s⟩ := iterate_spec (tape := Replay.remaining hs)
        rest step.history.cache step.residue spec.ordered spec.cached
      have hh := congrArg (fun prog ↦ Value[a, Replay.remaining hs, prog])
        (map_final_iterateWithSnapshots keep rest step.history.cache step.residue (firstRound + 1))
      simp only [Replay.eval_map, ht, Option.map_some, h, Option.some.injEq] at hh
      exact ⟨i, cs, spec, hh.symm ▸ s.residue_subset⟩
    · exact ih spec.ordered spec.cached ht later

end EnvyFreeCake.Core.Sweep
