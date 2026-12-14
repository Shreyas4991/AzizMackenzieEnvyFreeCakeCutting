/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.GoLeft.Physical
public import Envyfreecakecutting.Extraction.Ready
import all Envyfreecakecutting.GoLeft.Physical
import all Envyfreecakecutting.GoLeft.Program
import all Envyfreecakecutting.Extraction.Pass

/-!
# Freezing a list of saved rounds

Each freeze preserves the partition and gives its holders fresh awards. Their values
therefore add to the awards already held. Only unused extracted strips can return
to the residue.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms MeasureTheory Allocation Extraction Residue Set

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}

private abbrev total {α : Type} (xs : List α) (f : α → ℕ) := (xs.map f).sum

private noncomputable abbrev stock (xs : List (Snapshot n)) (x : UnitI) :=
  total xs (·.multiplicity x)

private noncomputable abbrev freezeMany (h : Equiv.Perm (Fin n)) (pool : Option (Fin n))
    (xs : List (Snapshot n)) (d : Division n) :=
  xs.foldr (fun s acc ↦ freezeRound s h pool acc) d

/-- The allocated and unallocated cake, together with the active snapshots, account
for every point once. Every unassigned interval still belongs to the reference residue. -/
public structure Layout (a : AllocInstance (Fin n) UnitI) (cake reference : Set UnitI)
    (xs : List (Snapshot n)) (d : Division n) : Prop where
  valid : d.rest.Valid a
  inside : carrier d.rest.components ⊆ reference
  count : ∀ x, (xs.map (·.multiplicity x)).sum + d.multiplicity x = hit x cake

private theorem restore_subset {xs : List (Fin n × Piece n)} {rest : Piece n} {ref : Set UnitI}
    (inside : ∀ e ∈ xs, carrier e.2.components ⊆ ref) (hr : carrier rest.components ⊆ ref) :
    carrier (restore xs rest).components ⊆ ref := by
  induction xs with
  | nil => exact hr
  | cons e xs ih =>
    change carrier (e.2.join (restore xs rest)).components ⊆ ref
    rw [Piece.carrier_join]
    exact union_subset (inside e List.mem_cons_self) (ih (fun u hu ↦ inside u (by simp [hu])))

private theorem ready_strips {f : ℝ} {p rest : Piece n} {all : List (Snapshot n)}
    (ready : Ready a f p rest all) {s : Snapshot n} (mem : s ∈ all) (k : Fin n)
    (e : Fin n × Piece n) (he : e ∈ s.strips k) :
    e.2.Valid a ∧ carrier e.2.components ⊆ carrier p.components := by
  have inside : e.2 ∈ s.extractedPieces := List.mem_flatMap.mpr
    ⟨k, List.mem_finRange _, List.mem_map_of_mem he⟩
  have h := List.mem_append_left [rest] (List.mem_flatMap.mpr ⟨s, mem, inside⟩)
  exact ⟨ready.partition.valid_of_mem h, ready.partition.subset h⟩

private structure Frozen (a : AllocInstance (Fin n) UnitI) (ref : Set UnitI)
    (xs : List (Snapshot n)) (h : Equiv.Perm (Fin n)) (pool : Option (Fin n))
    (d out : Division n) : Prop where
  valid : out.rest.Valid a
  inside : carrier out.rest.components ⊆ ref
  balance : ∀ x, out.multiplicity x + total xs (fun s ↦ reserved s h pool x) =
    stock xs x + d.multiplicity x
  awards : ∀ x, Allocation.multiplicity out.allocation x = Allocation.multiplicity d.allocation x +
    total xs (fun s ↦ Allocation.multiplicity (s.freeze h) x)
  value : ∀ (μ : Measure UnitI) [IsFiniteMeasure μ] (i : Fin n),
    μ.real (out.allocation.alloc i) = μ.real (d.allocation.alloc i) +
      (xs.map fun s ↦ μ.real ((s.freeze h).alloc i)).sum

/-- If no strip is set aside, freezing transfers every point to the division. -/
private theorem Frozen.balance_none {ref : Set UnitI} {xs : List (Snapshot n)}
    {h : Equiv.Perm (Fin n)} {d out : Division n} (frozen : Frozen a ref xs h none d out)
    (x : UnitI) : out.multiplicity x = stock xs x + d.multiplicity x := by
  simpa [total, reserved] using frozen.balance x

private theorem freezeMany_spec (h : Equiv.Perm (Fin n)) (pool : Option (Fin n))
    (xs : List (Snapshot n)) (d : Division n) (hr : d.rest.Valid a) {ref : Set UnitI}
    (inside : carrier d.rest.components ⊆ ref)
    (strips : ∀ s ∈ xs, ∀ k e, e ∈ s.strips k → e.2.Valid a ∧ carrier e.2.components ⊆ ref)
    (cap : ∀ x, stock xs x + d.multiplicity x ≤ 1) :
    Frozen a ref xs h pool d (freezeMany h pool xs d) := by
  induction xs with
  | nil => exact ⟨hr, inside, by simp [total, stock], by simp [total], by simp⟩
  | cons s xs ih =>
    let tail := freezeMany h pool xs d
    change ∀ x, s.multiplicity x + stock xs x + d.multiplicity x ≤ 1 at cap
    have old : Frozen a ref xs h pool d tail := ih
      (fun t ht ↦ strips t (List.mem_cons_of_mem _ ht)) (fun x ↦ by have := cap x; omega)
    have one x : s.multiplicity x + tail.multiplicity x ≤ 1 := by
      have := cap x; have := old.balance x; omega
    have src := strips s List.mem_cons_self
    obtain ⟨v, eq⟩ := freezeRound_spec h pool old.valid (fun k e he ↦ (src k e he).1) one
    have sizes x := count_destinations s h pool x ((Nat.le_add_right ..).trans (one x))
    have combined x : Allocation.multiplicity tail.allocation x +
        Allocation.multiplicity (s.freeze h) x ≤ 1 := by
      have := sizes x; have bound := one x
      unfold Division.multiplicity at bound
      omega
    refine ⟨v, restore_subset (fun e he ↦ ?_) old.inside, fun x ↦ ?_, fun x ↦ ?_, fun μ _ i ↦ ?_⟩
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp he
      exact (src k e (List.mem_of_mem_drop hk)).2
    · change (freezeRound s h pool tail).multiplicity x +
        (reserved s h pool x + total xs (fun t ↦ reserved t h pool x)) =
          (s.multiplicity x + stock xs x) + d.multiplicity x
      have := old.balance x; have := eq x; omega
    · change Allocation.multiplicity (Allocation.union tail.allocation (s.freeze h)) x = _
      rw [multiplicity_union (combined x), old.awards]
      simp [total, Nat.add_left_comm, Nat.add_comm]
    · change μ.real ((Allocation.union tail.allocation (s.freeze h)).alloc i) = _
      rw [measureReal_alloc_union μ (disjoint_of_hits fun x ↦ (Nat.add_le_add
        (hit_share_le _ i x) (hit_share_le _ i x)).trans (combined x)), old.value]
      simp [add_left_comm, add_comm]

end EnvyFreeCake.GoLeft
