/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.GoLeft.FreezePartition
public import Envyfreecakecutting.GoLeft.Accumulation
import all Envyfreecakecutting.GoLeft.FreezePartition
import all Envyfreecakecutting.GoLeft.Physical
import all Envyfreecakecutting.GoLeft.Program
import all Envyfreecakecutting.GoLeft.Accumulation

/-!
# Disjoint awards during attachment

Freezing the selected rounds sets exactly one pending strip aside from each pool round.
The subgroup divides just those strips. This preserves the partition and makes the old
shares, the frozen awards and the new awards pairwise disjoint.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms MeasureTheory Allocation Extraction Residue Set

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable {α : Type} {source : AllocInstance α UnitI}

private theorem piece_partition_count {xs : List (Piece n)} {cake : Set UnitI}
    (part : Partition a xs cake) (x : UnitI) :
    (xs.map (pieceHit x)).sum = hit x cake := by
  induction part with
  | nil => simp
  | cons _ _ dis ih => simp only [List.map_cons, List.sum_cons, ih, hit_union_of_disjoint dis]

private theorem disjoint_of_count {α : Type} (f : α → Set UnitI) (xs : List α)
    (bound : ∀ x, total xs (fun t ↦ hit x (f t)) ≤ 1) :
    xs.Pairwise fun t u ↦ Disjoint (f t) (f u) := by
  induction xs with
  | nil => exact .nil
  | cons t xs ih =>
    change ∀ x, hit x (f t) + total xs (fun u ↦ hit x (f u)) ≤ 1 at bound
    refine List.pairwise_cons.mpr ⟨fun u hu ↦ disjoint_of_hits fun x ↦ ?_,
      ih (fun x ↦ by have := bound x; omega)⟩
    exact (Nat.add_le_add_left (List.le_sum_of_mem (List.mem_map_of_mem (f := fun u ↦
      hit x (f u)) hu)) _).trans (bound x)

private theorem reserved_pending {s : Snapshot n} (m : Move n)
    (rank_eq : rank s.order m.owner (m.holder m.owner) = m.offered)
    (pending : m.offered < (s.order m.owner).length) (x : UnitI) :
    reserved s m.holder (some m.owner) x = pieceHit x (s.pending m) := by
  have lt : m.offered < (s.strips m.owner).length := by simpa [Snapshot.order] using pending
  simp [reserved, rank_eq, Snapshot.pending, lt, stripCount]

private theorem pool_multiplicity {share : Share n α} (correct : share.Correct a source)
    {order : Fin n → List (Fin n)} (distinct : DistinctOrders order) {families : Families n}
    {m : Move n} (legal : LegalMove order families m) (pending : m.offered < (order m.owner).length)
    {xs rounds : List (Snapshot n)} {start rest : Piece n} {f : ℝ}
    (ready : Ready a f start rest rounds)
    (chosen : xs.Subperm rounds) (same : ∀ s ∈ xs, s.order = order)
    (x : UnitI) :
    let extra := Value[source, tape, share ((participants order m.owner).take (m.offered + 1))
      (stripPool m xs)]
    Allocation.multiplicity extra x = total xs (fun s ↦ reserved s m.holder (some m.owner) x) := by
  intro extra
  have avail s (hs : s ∈ xs) := same s hs ▸ pending
  obtain ⟨valid, parts⟩ := pool_partition m ready.partition chosen avail
  have divide := correct.divide_pool (tape := tape) distinct legal valid
  have cover := partitions_iff_multiplicity.mp divide.partitions x
  have pieces := piece_partition_count parts x
  simp only [List.map_map, Function.comp_def] at pieces
  calc
    _ = hit x (carrier (stripPool m xs).components) := by simpa using cover
    _ = _ := pieces.symm.trans (congrArg List.sum (List.map_congr_left (fun s hs ↦
      (reserved_pending m (same s hs ▸ legal.focus_rank) (avail s hs) x).symm)))

/-- One successful smaller-group division preserves the physical partition. -/
public theorem attach_partition {share : Share n α}
    (correct : share.Correct a source)
    {order : Fin n → List (Fin n)} (distinct : DistinctOrders order) {families : Families n}
    {m : Move n} (legal : LegalMove order families m) (pending : m.offered < (order m.owner).length)
    {xs rounds : List (Snapshot n)} {start rest : Piece n} {f : ℝ}
    (ready : Ready a f start rest rounds)
    (chosen : xs.Subperm rounds) (same : ∀ s ∈ xs, s.order = order)
    {cake : Set UnitI} {d : Division n} (layout : Layout a cake (carrier start.components) xs d) :
    let sel := select order m xs
    let extra := Value[source, tape, share ((participants order m.owner).take (m.offered + 1))
      (stripPool m sel.pooled)]
    let out := Value[source, tape, attach share order m xs d]
    Layout a cake (carrier start.components) out.1 out.2 ∧
      ∀ i, (sel.allocations m.holder d.allocation extra).Pairwise
        (fun A B ↦ Disjoint (A.alloc i) (B.alloc i)) := by
  intro sel extra out
  have perm : (sel.frozen ++ sel.pooled ++ sel.keep).Perm xs := select_perm ..
  have src s (hs : s ∈ xs) := ready_strips ready (chosen.subset hs)
  have frozen : sel.frozen.Subperm xs := select_frozen_subperm ..
  have pooled : sel.pooled.Subperm xs := select_pooled_subperm ..
  have sums x : stock sel.frozen x + stock sel.pooled x + stock sel.keep x +
      d.multiplicity x = hit x cake := by
    have eq := (perm.map (·.multiplicity x)).sum_eq
    simp only [List.map_append, List.sum_append] at eq
    exact (congrArg (· + d.multiplicity x) eq).trans (layout.count x)
  have max x := hit_le_one x cake
  let d₁ := freezeMany m.holder none sel.frozen d
  let d₂ := freezeMany m.holder (some m.owner) sel.pooled d₁
  have first : Frozen a _ _ _ _ d d₁ := freezeMany_spec m.holder none sel.frozen d layout.valid
    layout.inside (fun s hs ↦ src s (frozen.subset hs)) (fun x ↦ by
      have := sums x; have := max x; omega)
  have second : Frozen a _ _ _ _ d₁ d₂ := freezeMany_spec m.holder (some m.owner) sel.pooled d₁
    first.valid first.inside (fun s hs ↦ src s (pooled.subset hs))
    (fun x ↦ by have := sums x; have := first.balance_none x; have := max x; omega)
  have paid x : Allocation.multiplicity extra x = total sel.pooled
      (fun s ↦ reserved s m.holder (some m.owner) x) :=
    pool_multiplicity (tape := tape) correct distinct legal pending ready
      (pooled.trans chosen) (fun s hs ↦ same s (pooled.subset hs)) x
  have accounted x : stock sel.keep x + (Allocation.multiplicity d₂.allocation x +
      Allocation.multiplicity extra x) + pieceHit x d₂.rest = hit x cake := by
    have old := second.balance x
    change Allocation.multiplicity d₂.allocation x + pieceHit x d₂.rest + _ = _ at old
    have := sums x; have := first.balance_none x; have := paid x; omega
  have actual : out = (sel.keep, ⟨Allocation.union d₂.allocation extra, d₂.rest⟩) := by
    simp [out, attach, sel, d₁, d₂, freezeMany, extra]
  rw [actual]
  refine ⟨⟨second.valid, second.inside, fun x ↦ ?_⟩, fun i ↦ ?_⟩
  · change stock sel.keep x + (Allocation.multiplicity (Allocation.union d₂.allocation extra) x +
      pieceHit x d₂.rest) = _
    have := accounted x; have := max x
    rw [multiplicity_union (by omega)]; omega
  · apply disjoint_of_count
    intro x
    apply (List.sum_le_sum (g := fun B ↦ Allocation.multiplicity B x)
      (fun B _ ↦ hit_share_le B i x)).trans
    have h := accounted x
    rw [second.awards, first.awards] at h
    have := max x
    simp only [Selection.allocations, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, List.map_map, Function.comp_def, List.map_nil, List.sum_nil, Nat.add_zero,
      total] at h ⊢
    omega

end EnvyFreeCake.GoLeft
