/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.GoLeft.Accounting
import all Envyfreecakecutting.GoLeft.Program

/-!
# How an attachment changes the accumulated allocation

An agent keeps their previous share, the awards frozen in this move, and their share of
the pool. For disjoint awards the values add. This lets the attachment inequality apply
directly to the allocation returned by the query program.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms MeasureTheory Extraction Set

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable {α : Type} {source : AllocInstance α UnitI}

private theorem freezeRound_fold_alloc (xs : List (Snapshot n)) (holder : Equiv.Perm (Fin n))
    (pool : Option (Fin n)) (d : Division n) (k : Fin n) (x : UnitI) :
    x ∈ (xs.foldr (fun s acc ↦ freezeRound s holder pool acc) d).allocation.alloc k ↔
      x ∈ d.allocation.alloc k ∨ ∃ s ∈ xs, x ∈ (s.freeze holder).alloc k := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    rw [List.foldr_cons, freezeRound, Allocation.alloc_union, Set.mem_union, ih]
    simp only [List.mem_cons]
    grind

/-- All the allocations combined by one attachment, including the agent's previous share. -/
public def Selection.allocations (sel : Selection n) (holder : Equiv.Perm (Fin n))
    (previous extra : Alloc (Fin n) UnitI) : List (Alloc (Fin n) UnitI) :=
  previous :: (sel.frozen ++ sel.pooled).map (fun s ↦ s.freeze holder) ++ [extra]

private theorem attach_alloc {share : Share n α} (order : Fin n → List (Fin n)) (m : Move n)
    (xs : List (Snapshot n)) (d : Division n) (k : Fin n) :
    let sel := select order m xs
    let agents := (participants order m.owner).take (m.offered + 1)
    let extra := Value[source, tape, share agents (stripPool m sel.pooled)]
    (Value[source, tape, attach share order m xs d].2.allocation.alloc k) =
      ⋃ B ∈ sel.allocations m.holder d.allocation extra, B.alloc k := by
  ext x
  simp only [attach, Replay.eval_bind, Replay.eval_pure, Allocation.alloc_union, Set.mem_union,
    freezeRound_fold_alloc, Selection.allocations, Set.mem_iUnion, List.mem_cons, List.mem_append,
    List.mem_map]
  grind

private theorem measureReal_awards (μ : Measure UnitI) [IsFiniteMeasure μ]
    (awards : List (Alloc (Fin n) UnitI)) (k : Fin n)
    (dis : awards.Pairwise (fun A B ↦ Disjoint (A.alloc k) (B.alloc k))) :
    μ.real (⋃ B ∈ awards, B.alloc k) = (awards.map (fun B ↦ μ.real (B.alloc k))).sum := by
  induction awards with
  | nil => simp
  | cons B awards ih =>
    have eq : (⋃ A ∈ B :: awards, A.alloc k) = B.alloc k ∪ ⋃ A ∈ awards, A.alloc k := by
      ext x
      simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union]
      grind
    have sep := List.pairwise_cons.mp dis
    have meas : MeasurableSet (⋃ A ∈ awards, A.alloc k) :=
      awards.finite_toSet.measurableSet_biUnion (fun A _ ↦ A.allocMeasurable k)
    rw [eq, measureReal_union (Set.disjoint_iUnion_right.mpr (fun A ↦
      Set.disjoint_iUnion_right.mpr (sep.1 A))) meas, ih sep.2]
    rfl

/-- A physical attachment preserves the required advantage. Disjointness concerns the
awards given to each agent, including those received before this move. -/
private theorem attach_preserves_advantage
    [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {share : Share n α}
    (correct : share.Correct a source) {order : Fin n → List (Fin n)}
    (distinct : DistinctOrders order) {families : Families n} {m : Move n}
    (legal : LegalMove order families m) (bounds : ∀ k, families.offered k ≤ (order k).length)
    (pending : m.offered < (order m.owner).length) (xs : List (Snapshot n))
    (size : xs.length = families.workingSize) (same : ∀ s ∈ xs, s.order = order)
    {rounds : List (Snapshot n)} {start rest : Piece n} {β : ℝ}
    (ready : Ready a β start rest rounds) (chosen : xs.Subperm rounds) (i j : Fin n)
    (gap : ∀ s ∈ xs, BonusSeparated β (start.value i) (s.round.bonus i m.owner)) (d : Division n)
    (dis : let sel := select order m xs
      let extra := Value[source, tape, share ((participants order m.owner).take (m.offered + 1))
        (stripPool m sel.pooled)]
      ∀ k, (sel.allocations m.holder d.allocation extra).Pairwise
        (fun A B ↦ Disjoint (A.alloc k) (B.alloc k)))
    (secured : let μ : Measure UnitI := (a.valFuns i).val
      (xs.map (fun s ↦ s.required i j families.offered)).sum ≤
        μ.real (d.allocation.alloc i) - μ.real (d.allocation.alloc j)) :
    let out := Value[source, tape, attach share order m xs d]
    let next := Function.update families.offered m.owner (m.offered + 1)
    let μ : Measure UnitI := (a.valFuns i).val
    (out.1.map (fun s ↦ s.required i j next)).sum ≤
      μ.real (out.2.allocation.alloc i) - μ.real (out.2.allocation.alloc j) := by
  let sel := select order m xs
  let extra := Value[source, tape, share ((participants order m.owner).take (m.offered + 1))
    (stripPool m sel.pooled)]
  let μ : Measure UnitI := (a.valFuns i).val
  let score k (s : Snapshot n) := μ.real ((s.freeze m.holder).alloc k)
  let fs := sel.frozen ++ sel.pooled
  have observed k : μ.real (Value[source, tape, attach share order m xs d].2.allocation.alloc k) =
      μ.real (d.allocation.alloc k) + (fs.map (score k)).sum + μ.real (extra.alloc k) := by
    rw [attach_alloc, measureReal_awards μ _ k (dis k)]
    simp [Selection.allocations, score, fs, sel, extra, Function.comp_def, add_assoc]
  have first : Value[source, tape, attach share order m xs d].1 = sel.keep := by simp [attach, sel]
  have sumDiff : (fs.map (fun s ↦ score i s - score j s)).sum =
      (fs.map (score i)).sum - (fs.map (score j)).sum := by
    simp only [sub_eq_add_neg, List.sum_map_add, List.sum_neg, List.map_map, Function.comp_def]
  have pay := required_le_after_division (tape := tape)
    correct distinct legal bounds pending xs size same ready
    chosen i j gap
  dsimp only at pay secured ⊢
  rw [first, observed i, observed j]
  change (sel.keep.map _).sum ≤ (xs.map _).sum +
    (fs.map (fun s ↦ score i s - score j s)).sum + (μ.real (extra.alloc i) - μ.real (extra.alloc j))
    at pay
  rw [sumDiff] at pay
  change _ ≤ μ.real (d.allocation.alloc i) - μ.real (d.allocation.alloc j) at secured
  linarith

end EnvyFreeCake.GoLeft
