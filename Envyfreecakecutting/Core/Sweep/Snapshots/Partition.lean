/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Core.Sweep.Snapshots.Verification
import all Envyfreecakecutting.Core.Sweep.Snapshots.Verification
import all Envyfreecakecutting.Core.Sweep.Snapshots.Program
import all Envyfreecakecutting.Core.Sweep.Program

/-!
# Disjoint awards in successive saved rounds

When every round is saved, its awards are removed before the next round starts.
The saved allocations and the last residue therefore account for the original cake
without counting any point twice.
-/

namespace EnvyFreeCake.Core.Sweep

open Algolean.Algorithms MeasureTheory Residue

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}

/-- The allocations in the list successively divide the cake, leaving the stated residue. -/
public inductive RoundPartition : List (Core.Result n) → Set UnitI → Set UnitI → Prop where
  | nil {cake} : RoundPartition [] cake cake
  | cons {r : Core.Result n} {rs cake next rest} :
    Allocation.Partitions r.allocation next cake → RoundPartition rs rest next →
    RoundPartition (r :: rs) rest cake

variable {keep : Finset ℕ} {cutters : List (Fin n)} {cache : Fin n → Component → ℝ}
    {cs : List Component} {first : ℕ} {r : WithSnapshots n}

/-- Saving every turn gives one snapshot per cutter turn. -/
public theorem length_snapshots_of_all_saved
    (exec : Value[a, tape, iterateWithSnapshots keep cutters cache cs first] = some r)
    (kept : ∀ j ∈ List.range' first cutters.length, j ∈ keep) :
    r.snapshots.length = cutters.length := by
  have ids := snapshot_numbers exec
  rw [List.filter_eq_self.mpr (fun j hj ↦ decide_eq_true (kept j hj))] at ids
  simpa using congrArg List.length ids

variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

public theorem iterateWithSnapshots_spec (keep : Finset ℕ) (cutters : List (Fin n))
    (cache : Fin n → Component → ℝ) (cs : List Component) (first : ℕ)
    (ord : Ordered cs) (cached : ∀ i, CacheCorrect (a.valFuns i) (cache i) cs) :
    ∃ r, Value[a, tape, iterateWithSnapshots keep cutters cache cs first] = some r ∧
      IsAllocation a (carrier cs) cutters r.final := by
  obtain ⟨step, exec, valid⟩ := iterate_spec (tape := tape) cutters cache cs ord cached
  have mapped := congrArg (fun p ↦ Value[a, tape, p])
    (map_final_iterateWithSnapshots keep cutters cache cs first)
  simp only [Replay.eval_map, exec] at mapped
  cases h : Value[a, tape, iterateWithSnapshots keep cutters cache cs first] with
  | none => simp [h] at mapped
  | some r =>
    obtain rfl : r.final = step := by simpa [h] using mapped
    exact ⟨r, rfl, valid⟩

public theorem roundPartition_of_all_saved (ord : Ordered cs)
    (cached : ∀ i, CacheCorrect (a.valFuns i) (cache i) cs)
    (exec : Value[a, tape, iterateWithSnapshots keep cutters cache cs first] = some r)
    (all : ∀ j ∈ List.range' first cutters.length, j ∈ keep) :
    RoundPartition (r.snapshots.map Prod.snd) (carrier r.final.residue) (carrier cs) := by
  induction cutters generalizing tape cache cs first r with
  | nil =>
    obtain rfl : WithSnapshots.mk (start cache cs) [] = r := by simpa [record_nil] using exec
    exact .nil
  | cons i tail ih =>
    obtain ⟨round, later, hr, ht, rfl⟩ := exists_round_tail exec
    obtain ⟨other, ho, spec⟩ := Core.run_spec (tape := tape) a i cache cs ord cached
    obtain rfl := Option.some.inj (ho.symm.trans hr)
    simp only [List.length_cons, List.range'_succ, List.mem_cons] at all
    simp only [save, all first (Or.inl rfl), ite_true, List.map_cons]
    exact .cons ⟨spec.disjoint, spec.disjointResidue, spec.covers⟩
      (ih spec.ordered spec.cached ht (fun j hj ↦ all j (Or.inr hj)))

end EnvyFreeCake.Core.Sweep
