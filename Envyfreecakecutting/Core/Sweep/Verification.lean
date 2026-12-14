/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Core.Sweep.Program
import Envyfreecakecutting.Core.Verification
public import Envyfreecakecutting.Residue.Cache
import all Envyfreecakecutting.Core.Sweep.Program
import all Envyfreecakecutting.Allocation

/-!
# Proportional shares after a sweep

Before an agent's turn as cutter, envy-freeness gives them at least the average value of the
cake allocated so far. On their turn they receive exactly one equal share of the remaining
cake. Their combined share is therefore worth at least a proportional share of the input,
and every subsequent round lets them keep it.
-/

namespace EnvyFreeCake.Core.Sweep

open Algolean.Algorithms MeasureTheory Residue Set

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}

/-- The shares and residue partition the input. Each listed cutter receives at least
one `n`th of the input's value in their own measure. -/
public structure IsAllocation (a : AllocInstance (Fin n) UnitI) (cake : Set UnitI)
    (cutters : List (Fin n)) (r : Result n) : Prop
    extends Allocation.Partitions r.allocation (carrier r.residue) cake where
  envyFree : EF ⟨r.allocation, a.valFuns⟩
  ordered : Ordered r.residue
  cached : ∀ i, CacheCorrect (a.valFuns i) (r.cache i) r.residue
  proportional : ∀ i ∈ cutters, ((a.valFuns i).val : Measure UnitI).real cake / n ≤
    ((a.valFuns i).val : Measure UnitI).real (r.allocation.alloc i)

private theorem combine_spec {agent : Fin n} {cs : List Component} {round : Core.Result n}
    {rest : List (Fin n)} {tail : Result n} (h : Core.IsAllocation a agent cs round)
    (ht : IsAllocation a (carrier round.residue) rest tail) :
    IsAllocation a (carrier cs) (agent :: rest) (combine round tail) := by
  have p : Allocation.Partitions round.allocation (carrier round.residue) (carrier cs) :=
    ⟨h.disjoint, h.disjointResidue, h.covers⟩
  have sep i := (h.disjointResidue i).mono_right (ht.share_subset i)
  refine ⟨p.union ht.toPartitions, Allocation.ef_union h.envyFree ht.envyFree sep,
    ht.ordered, ht.cached, ?_⟩
  intro i hi
  simp only [combine, Allocation.alloc_union]
  rcases List.mem_cons.mp hi with rfl | hi
  · rw [← h.equalValue (round.award i).label, ← h.cutterWhole]
    exact measureReal_mono subset_union_left
  · rw [← h.covers, measureReal_union (disjoint_iUnion_left.mpr h.disjointResidue)
      (measurableSet_carrier _),
      add_div, measureReal_union (sep i) (tail.allocation.allocMeasurable i)]
    exact add_le_add (by simpa using Allocation.average_le_of_ef h.envyFree i)
      (ht.proportional i hi)

/-- Iterating Core on a valid cache succeeds for any list of cutters, including repeated cutters. -/
public theorem iterate_spec [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (cutters : List (Fin n)) (cache : Fin n → Component → ℝ) (cs : List Component)
    (ordered : Ordered cs) (cached : ∀ i, CacheCorrect (a.valFuns i) (cache i) cs) :
    ∃ r, Value[a, tape, iterate cutters cache cs] = some r ∧
      IsAllocation a (carrier cs) cutters r := by
  induction cutters generalizing tape cache cs with
  | nil =>
    refine ⟨start cache cs, rfl, ⟨⟨?_, ?_, ?_⟩, ?_, ordered, cached, ?_⟩⟩ <;>
      simp [start, Pairwise, EF, EFAgents]
  | cons agent rest ih =>
    obtain ⟨round, hr, h⟩ := Core.run_spec (tape := tape) a agent cache cs ordered cached
    obtain ⟨tail, ht, spec⟩ := ih (tape := Replay.remaining hr)
      round.history.cache round.residue h.ordered h.cached
    exact ⟨combine round tail, by simp only [iterate_cons,
      Replay.eval_bind, hr, ht, Replay.eval_pure], combine_spec h spec⟩

/-- Recover the allocation guarantee when the result of the sweep is already known. -/
public theorem isAllocation_of_iterate [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {cutters : List (Fin n)} {cache : Fin n → Component → ℝ} {cs : List Component} {r : Result n}
    (ordered : Ordered cs) (cached : ∀ i, CacheCorrect (a.valFuns i) (cache i) cs)
    (exec : Value[a, tape, iterate cutters cache cs] = some r) :
    IsAllocation a (carrier cs) cutters r := by
  obtain ⟨_, eq, spec⟩ := iterate_spec (tape := tape) cutters cache cs ordered cached
  exact Option.some.inj (eq.symm.trans exec) ▸ spec

/-- Splitting a schedule preserves both counts. The second sweep starts at the
first mark reply that the first sweep did not use. -/
public theorem time_iterate_append {cache : Fin n → Component → ℝ} {cs : List Component}
    {before : List (Fin n)} {pre : Result n}
    (first : Value[a, tape, iterate before cache cs] = some pre) (after : List (Fin n)) :
    Complexity[a, tape, iterate (before ++ after) cache cs] =
      Complexity[a, tape, iterate before cache cs] +
      Complexity[a, Replay.remaining first, iterate after pre.cache pre.residue] := by
  induction before generalizing tape cache cs pre with
  | nil =>
    obtain rfl : start cache cs = pre := by simpa [iterate_nil] using first
    simp [Replay.remaining, iterate_nil, start]
  | cons cutter rest ih =>
    cases hr : Value[a, tape, Core.run cutter cache cs] with
    | none => simp [iterate_cons, hr] at first
    | some round =>
      cases hm : Value[a, Replay.remaining hr, iterate rest round.history.cache round.residue] with
      | none => simp [iterate_cons, hr, hm] at first
      | some mid =>
        obtain rfl : combine round mid = pre := by simpa [iterate_cons, hr, hm] using first
        simp [Replay.remaining, iterate_cons, hr, ih hm, combine, add_assoc]

/-- Two successive sweeps give the same shares, residue and cache as their concatenation. -/
public theorem iterate_append {cache : Fin n → Component → ℝ} {cs : List Component}
    {before after : List (Fin n)} {pre post : Result n}
    (first : Value[a, tape, iterate before cache cs] = some pre)
    (last : Value[a, Replay.remaining first, iterate after pre.cache pre.residue] = some post) :
    Value[a, tape, iterate (before ++ after) cache cs] =
      some { post with allocation := Allocation.union pre.allocation post.allocation } := by
  induction before generalizing tape cache cs pre with
  | nil =>
    obtain rfl : start cache cs = pre := by simpa [iterate_nil] using first
    simpa [Replay.remaining, iterate_nil, start, Allocation.union] using last
  | cons cutter rest ih =>
    cases hr : Value[a, tape, Core.run cutter cache cs] with
    | none => simp [iterate_cons, hr] at first
    | some round =>
      cases hm : Value[a, tape.drop Complexity[a, tape, Core.run cutter cache cs].marks,
        iterate rest round.history.cache round.residue] with
      | none => simp [iterate_cons, hr, hm] at first
      | some mid =>
        obtain rfl : combine round mid = pre := by simpa [iterate_cons, hr, hm] using first
        have next := ih hm (by simpa [Replay.remaining, iterate_cons, hr, combine] using last)
        simp only [List.cons_append, iterate_cons, Replay.eval_bind, hr, next, Replay.eval_pure,
          Option.some.injEq, combine]
        simp [Allocation.union, Set.union_assoc]

/-- A full sweep on the unit interval succeeds and gives every agent a proportional,
envy-free share while accounting for the unallocated cake. -/
public theorem run_spec (a : AllocInstance (Fin n) UnitI)
    [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)] :
    ∃ r, Value[a, tape, run n] = some r ∧ IsAllocation a univ (List.finRange n) r := by
  simpa [run] using iterate_spec (List.finRange n) _ [Component.whole] (by simp)
    (fun i ↦ cacheCorrect_initRows a i _ _ (List.mem_finRange i))

end EnvyFreeCake.Core.Sweep
