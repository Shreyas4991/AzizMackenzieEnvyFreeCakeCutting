/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Main.Program
public import Envyfreecakecutting.Main.Separation.Verification
import all Envyfreecakecutting.Main.Program
import all Envyfreecakecutting.GoLeft.Accounting

/-!
# Returning a subgroup's shares

A local participant inherits exactly one row of the parent's cache. When the call
finishes, each listed agent takes their local share and every outsider gets nothing
from this call. The shares still cover the same cake.
-/

namespace EnvyFreeCake.Main

open Algolean.Algorithms Allocation Extraction GoLeft Residue Set

variable {α : Type} {k n : ℕ} {a : AllocInstance α UnitI}
variable {embed : Fin n ↪ α} {e : Fin k ↪ Fin n} {p : Piece n}

@[simp] public theorem subpiece_components (e : Fin k ↪ Fin n) (p : Piece n) :
    (subpiece e p).components = p.components := by rfl

@[simp] public theorem subpiece_cache (e : Fin k ↪ Fin n) (p : Piece n) (i : Fin k) :
    (subpiece e p).cache i = p.cache (e i) := by rfl

public theorem subpiece_valid (e : Fin k ↪ Fin n) (valid : p.Valid (restrict a embed)) :
    (subpiece e p).Valid (restrict a (e.trans embed)) := by
  refine ⟨valid.ordered, fun i ↦ ?_⟩
  simpa using valid.cached (e i)

variable {A : Alloc (Fin k) UnitI} {cake : Set UnitI}

@[simp] public theorem extend_apply (e : Fin k ↪ Fin n) (A : Alloc (Fin k) UnitI) (i : Fin k) :
    (extend e A).alloc (e i) = A.alloc i := by
  ext x
  simp [extend, e.injective.eq_iff]

public theorem extend_outside {i : Fin n} (h : i ∉ range e) :
    (extend e A).alloc i = ∅ := by
  ext x
  simp [extend, show ∀ j, e j ≠ i from fun j he ↦ h ⟨j, he⟩]

private theorem extend_partitions (e : Fin k ↪ Fin n) (part : Partitions A ∅ cake) :
    Partitions (extend e A) ∅ cake := by
  refine ⟨?_, by simp, ?_⟩
  · intro i j ne
    by_cases hi : i ∈ range e
    · obtain ⟨u, rfl⟩ := hi
      by_cases hj : j ∈ range e
      · obtain ⟨v, rfl⟩ := hj
        simpa using part.disjoint (show u ≠ v from fun h ↦ ne (congrArg e h))
      · simp [extend_outside hj]
    · simp [extend_outside hi]
  · rw [← part.covers]
    congr 1
    ext x
    simp [extend]

private theorem extend_group {xs : List (Fin n)} (nodup : xs.Nodup)
    {A : Alloc (Fin xs.length) UnitI}
    (h : FairPartition (restrict a ((enumeration xs nodup).trans embed)).valFuns A ∅ cake) :
    GroupDivision (restrict a embed) xs.toFinset cake (extend (enumeration xs nodup) A) := by
  let f := enumeration xs nodup
  have mem (i : Fin n) : i ∈ xs.toFinset ↔ i ∈ range f := by
    rw [List.mem_toFinset, List.mem_iff_get]
    rfl
  refine ⟨extend_partitions f h.toPartitions, fun i hi ↦ extend_outside (mt (mem i).mpr hi), ?_⟩
  intro i hi j hj
  obtain ⟨u, rfl⟩ := (mem i).mp hi
  obtain ⟨v, rfl⟩ := (mem j).mp hj
  simpa [EFAgents, f] using h.fair u v

/-- A correct recursive call on each smaller population supplies the pool division
required by GoLeft and the two final branches of Main. -/
private theorem share_correct (child : Smaller α n)
    (ih : ∀ {tape : List UnitI} k (lt : k < n), 0 < k → ∀ (e : Fin k ↪ α) (p : Piece k),
      p.Valid (restrict a e) →
      FairPartition (restrict a e).valFuns Value[a, tape, child k lt
        e p] ∅ (carrier p.components)) :
    Share.Correct (share embed child) (restrict a embed) a := by
  intro ts xs nodup ne lt q valid
  have ok := ih (tape := ts) xs.length lt (List.length_pos_iff.mpr ne) _ _
    (subpiece_valid (enumeration xs nodup) valid)
  rw [subpiece_components] at ok
  simpa only [share, dite_eq_left (And.intro nodup lt), Replay.eval_bind, Replay.eval_pure] using
    extend_group (a := a) (embed := embed) nodup ok

end EnvyFreeCake.Main
