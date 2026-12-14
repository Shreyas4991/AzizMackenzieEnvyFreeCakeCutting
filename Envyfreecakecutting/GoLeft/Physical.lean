/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.GoLeft.Pool
public import Envyfreecakecutting.Allocation.Multiplicity
import all Envyfreecakecutting.Allocation.Multiplicity
import all Envyfreecakecutting.GoLeft.Program
import all Envyfreecakecutting.Extraction.Pass

/-!
# Where the cake in a frozen round goes

For each family, a prefix goes to the holder and a suffix returns to the residue.
On a pooled round one strip between them is reserved for the smaller call. Counting
each point through this split proves that none of the three destinations overlap.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms Extraction Residue Allocation

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}

private noncomputable abbrev pieceHit (x : UnitI) (p : Piece n) := hit x (carrier p.components)

private noncomputable abbrev stripCount (x : UnitI) (xs : List (Fin n × Piece n)) :=
  (xs.map fun e ↦ pieceHit x e.2).sum

private theorem stripCount_append (x : UnitI) (ys zs : List (Fin n × Piece n)) :
    stripCount x (ys ++ zs) = stripCount x ys + stripCount x zs := by simp [stripCount]

private theorem stripCount_split (x : UnitI) (xs : List (Fin n × Piece n)) (k : ℕ) :
    stripCount x (xs.take k) + stripCount x (xs.drop k) = stripCount x xs := by
  rw [← stripCount_append, List.take_append_drop]

private theorem hit_prefix (x : UnitI) (xs : List (Fin n × Piece n))
    (cap : stripCount x xs ≤ 1) :
    hit x (carrier (xs.flatMap fun e ↦ e.2.components)) = stripCount x xs := by
  induction xs with
  | nil => simp [stripCount]
  | cons e xs ih =>
    change pieceHit x e.2 + stripCount x xs ≤ 1 at cap
    rw [List.flatMap_cons, carrier_append, hit_union]
    · rw [ih (by omega)]
      rfl
    · rw [ih (by omega)]
      exact cap

private theorem restore_spec {xs : List (Fin n × Piece n)} {rest : Piece n}
    (valid : ∀ e ∈ xs, e.2.Valid a) (hr : rest.Valid a)
    (cap : ∀ x, stripCount x xs + pieceHit x rest ≤ 1) :
    (restore xs rest).Valid a ∧ ∀ x, pieceHit x (restore xs rest) =
      stripCount x xs + pieceHit x rest := by
  induction xs with
  | nil => exact ⟨hr, fun _ ↦ by simp [restore, stripCount]⟩
  | cons e xs ih =>
    have bound x := cap x
    change ∀ x, pieceHit x e.2 + stripCount x xs + pieceHit x rest ≤ 1 at bound
    obtain ⟨v, eq⟩ := ih (fun u hu ↦ valid u (List.mem_cons_of_mem _ hu)) (fun x ↦ by
      have := bound x; omega)
    have dis := disjoint_of_hits (s := carrier e.2.components)
      (t := carrier (restore xs rest).components)
      (fun x ↦ by have h := eq x; have := bound x; change pieceHit x e.2 + pieceHit x _ ≤ 1; omega)
    exact ⟨(valid e List.mem_cons_self).join v dis, fun x ↦ by
      change hit x (carrier (e.2.join (restore xs rest)).components) = _
      rw [Piece.carrier_join, hit_union_of_disjoint dis]
      change pieceHit x e.2 + pieceHit x (restore xs rest) = _
      rw [eq]; exact (Nat.add_assoc ..).symm⟩

/-- Count a point in the original awards and all labelled strips of a snapshot. -/
public noncomputable def Snapshot.multiplicity (s : Snapshot n) (x : UnitI) : ℕ :=
  Allocation.multiplicity s.round.allocation x + ∑ k, stripCount x (s.strips k)

/-- Count a point in accumulated awards and unassigned residue. -/
public noncomputable def Division.multiplicity (d : Division n) (x : UnitI) : ℕ :=
  Allocation.multiplicity d.allocation x + pieceHit x d.rest

private theorem sum_flatMap {ι α : Type} (f : α → ℕ) (g : ι → List α) (xs : List ι) :
    ((xs.flatMap g).map f).sum = (xs.map fun i ↦ ((g i).map f).sum).sum := by
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  rfl

private theorem extracted_count (s : Snapshot n) (x : UnitI) :
    (s.extractedPieces.map (pieceHit x)).sum = ∑ k, stripCount x (s.strips k) := by
  simp [Snapshot.extractedPieces, sum_flatMap, List.map_map, Function.comp_def, stripCount,
    Fin.sum_univ_def]

private noncomputable def prefixCount (s : Snapshot n) (h : Equiv.Perm (Fin n)) (k : Fin n)
    (x : UnitI) := stripCount x ((s.strips k).take (rank s.order k (h k)))

private theorem freeze_count (s : Snapshot n) (h : Equiv.Perm (Fin n)) (x : UnitI)
    (cap : s.multiplicity x ≤ 1) :
    Allocation.multiplicity (s.freeze h) x = Allocation.multiplicity s.round.allocation x +
      ∑ k, prefixCount s h k x := by
  rw [Allocation.multiplicity, ← Equiv.sum_comp h]
  simp only [Snapshot.freeze, Equiv.symm_apply_apply]
  rw [Allocation.multiplicity, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have base := hit_share_le s.round.allocation k x
  have strips := Finset.single_le_sum (f := fun k ↦ stripCount x (s.strips k))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  have cut := stripCount_split x (s.strips k) (rank s.order k (h k))
  unfold Snapshot.multiplicity at cap
  rw [hit_union, hit_prefix x _ (by omega)]
  · rfl
  · rw [hit_prefix x _ (by omega)]
    omega

private noncomputable def reserved (s : Snapshot n) (h : Equiv.Perm (Fin n))
    (pool : Option (Fin n)) (x : UnitI) : ℕ :=
  (pool.map fun k ↦ stripCount x (((s.strips k).drop (rank s.order k (h k))).take 1)).getD 0

private theorem count_destinations (s : Snapshot n) (h : Equiv.Perm (Fin n)) (pool : Option (Fin n))
    (x : UnitI) (cap : s.multiplicity x ≤ 1) :
    Allocation.multiplicity (s.freeze h) x + stripCount x (s.returned h pool) +
      reserved s h pool x = s.multiplicity x := by
  let past k := rank s.order k (h k)
  let held (k : Fin n) := if pool = some k then 1 else 0
  have family k : prefixCount s h k x + stripCount x ((s.strips k).drop (past k + held k)) +
      stripCount x (((s.strips k).drop (past k)).take (held k)) = stripCount x (s.strips k) := by
    have split := stripCount_split x (s.strips k) (past k)
    have extra := stripCount_split x ((s.strips k).drop (past k)) (held k)
    rw [List.drop_drop] at extra
    change stripCount x ((s.strips k).take (past k)) + _ + _ = _
    omega
  have reserved_eq : reserved s h pool x =
      ∑ k, stripCount x (((s.strips k).drop (past k)).take (held k)) := by
    cases pool with
    | none => simp [reserved, held, stripCount]
    | some j =>
      simp only [reserved, Option.map_some, Option.getD_some]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [held, past]
      · intro k _ hne
        simp [held, Ne.symm hne, stripCount]
  rw [freeze_count s h x cap, reserved_eq]
  have ret : stripCount x (s.returned h pool) =
      ∑ k, stripCount x ((s.strips k).drop (past k + held k)) := by
    simp [stripCount, Snapshot.returned, sum_flatMap, past, held, Fin.sum_univ_def]
  rw [ret, Nat.add_assoc, Nat.add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ (Nat.add_assoc ..).symm.trans (family k))

private theorem freezeRound_spec {s : Snapshot n} (h : Equiv.Perm (Fin n)) (pool : Option (Fin n))
    {d : Division n} (hr : d.rest.Valid a) (valid : ∀ k e, e ∈ s.strips k → e.2.Valid a)
    (cap : ∀ x, s.multiplicity x + d.multiplicity x ≤ 1) :
    (freezeRound s h pool d).rest.Valid a ∧ ∀ x,
      (freezeRound s h pool d).multiplicity x + reserved s h pool x =
        s.multiplicity x + d.multiplicity x := by
  have dest x := count_destinations s h pool x ((Nat.le_add_right ..).trans (cap x))
  have bound x := cap x
  unfold Division.multiplicity at bound
  obtain ⟨v, eq⟩ := restore_spec (xs := s.returned h pool) (rest := d.rest) (by
    intro e he
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp he
    exact valid k e (List.mem_of_mem_drop hk)) hr (fun x ↦ by
      have := bound x; have := dest x; omega)
  refine ⟨v, fun x ↦ ?_⟩
  have := bound x
  have := dest x
  change Allocation.multiplicity (Allocation.union d.allocation (s.freeze h)) x +
    pieceHit x (restore (s.returned h pool) d.rest) + _ = _ + (_ + _)
  rw [multiplicity_union (by omega), eq]
  omega

end EnvyFreeCake.GoLeft
