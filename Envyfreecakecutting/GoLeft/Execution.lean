/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.GoLeft.AttachmentPartition
import all Envyfreecakecutting.GoLeft.AttachmentPartition
import all Envyfreecakecutting.GoLeft.FreezePartition
import all Envyfreecakecutting.GoLeft.Physical
import all Envyfreecakecutting.GoLeft.Accumulation
import all Envyfreecakecutting.GoLeft.Freeze
import all Envyfreecakecutting.GoLeft.Program

/-!
# Executing the GoLeft schedule

The accumulated awards cover the advantage required by all the surviving rounds.
Each attachment preserves this inequality and the physical partition. At the final
exchange at least one surviving round pays the required lead over the selected group.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms MeasureTheory Allocation Extraction Residue Set

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable {α : Type} {source : AllocInstance α UnitI}

/-- The advantage in the accumulated awards covers every pair's remaining requirements. -/
private def Secured (a : AllocInstance (Fin n) UnitI) (xs : List (Snapshot n))
    (offered : Fin n → ℕ) (d : Division n) : Prop :=
  ∀ i j, let μ : Measure UnitI := (a.valFuns i).val
    (xs.map (fun s ↦ s.required i j offered)).sum ≤
      μ.real (d.allocation.alloc i) - μ.real (d.allocation.alloc j)

/-- Every bonus on the saved awards lies on one side of the gap for the starting residue. -/
public abbrev SeparatedBonuses (f : ℝ) (start : Piece n) (rounds : List (Snapshot n)) : Prop :=
  ∀ s ∈ rounds, ∀ i k, BonusSeparated f (start.value i) (s.round.bonus i k)

/-- All awards are envy-free. Every outsider's lead over a member covers the squared
threshold fraction of the starting residue. -/
public structure SeparatedDivision (a : AllocInstance (Fin n) UnitI) (f : ℝ) (start : Piece n)
    (cake : Set UnitI) (group : Finset (Fin n)) (d : Division n) : Prop where
  valid : d.rest.Valid a
  inside : carrier d.rest.components ⊆ carrier start.components
  allocation : FairPartition a.valFuns d.allocation (carrier d.rest.components) cake
  lead : ∀ i ∉ group, ∀ j ∈ group, let μ : Measure UnitI := (a.valFuns i).val
    f ^ 2 * start.value i ≤ μ.real (d.allocation.alloc i) - μ.real (d.allocation.alloc j)

variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

private theorem Secured.after_freeze {order : Fin n → List (Fin n)} {st : Families n} {m : Move n}
    (legal : LegalMove order st m)
    (bounds : ∀ k, st.offered k ≤ (order k).length) {xs rounds : List (Snapshot n)}
    (size : xs.length = st.workingSize) (same : ∀ s ∈ xs, s.order = order)
    {start rest : Piece n} {f : ℝ} (ready : Ready a f start rest rounds)
    (chosen : xs.Subperm rounds)
    {d out : Division n} (safe : Secured a xs st.offered d)
    (frozen : Frozen a (carrier start.components) xs m.holder none d out)
    (i j : Fin n) (v : ℝ)
    (hv : ∀ s ∈ xs, v ≤ s.gain i j m.holder + s.required i j st.offered) (nonneg : 0 ≤ v) :
    let μ : Measure UnitI := (a.valFuns i).val
    v ≤ μ.real (out.allocation.alloc i) - μ.real (out.allocation.alloc j) := by
  intro μ
  have pos : 0 < xs.length := size ▸ st.workingSize_pos
  obtain ⟨s, hs⟩ := List.length_pos_iff_exists_mem.mp pos
  have eq t (ht : t ∈ xs) := ((ready.extracted t (chosen.subset ht)).measured).gain_eq m.holder
    (same t ht ▸ legal.holder_mem bounds) i j
  let credit t := μ.real ((Snapshot.freeze t m.holder).alloc i) -
    μ.real ((t.freeze m.holder).alloc j) + t.required i j st.offered
  have le t (ht : t ∈ xs) : v ≤ credit t := by
    change v ≤ (_ - _) + _
    rw [eq t ht]
    exact hv t ht
  have cover := (le s hs).trans (List.single_le_sum (l := xs.map credit)
    (by intro z hz; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz; exact nonneg.trans (le t ht))
    (credit s) (List.mem_map_of_mem hs))
  have sum : (xs.map credit).sum =
      (xs.map fun t ↦ μ.real ((t.freeze m.holder).alloc i)).sum -
      (xs.map fun t ↦ μ.real ((t.freeze m.holder).alloc j)).sum +
      (xs.map fun t ↦ t.required i j st.offered).sum := by
    simp [credit, sub_eq_add_neg, List.sum_map_add, List.sum_neg, List.map_map,
      Function.comp_def]
  rw [sum] at cover
  rw [frozen.value, frozen.value]
  linarith [safe i j]

private theorem finish_spec {order : Fin n → List (Fin n)} {st : Families n} {m : Move n}
    (legal : LegalMove order st m) (done : (order m.owner).length = m.offered)
    (bounds : ∀ k, st.offered k ≤ (order k).length) {xs rounds : List (Snapshot n)}
    (size : xs.length = st.workingSize) (same : ∀ s ∈ xs, s.order = order)
    {start rest : Piece n} {f : ℝ} (ready : Ready a f start rest rounds)
    (chosen : xs.Subperm rounds)
    (gap : SeparatedBonuses f start rounds) {cake : Set UnitI} {d : Division n}
    (layout : Layout a cake (carrier start.components) xs d) (safe : Secured a xs st.offered d) :
    SeparatedDivision a f start cake (insert m.owner (order m.owner).toFinset)
      (freezeMany m.holder none xs d) := by
  let out := freezeMany m.holder none xs d
  have frozen : Frozen a _ _ _ _ d out := freezeMany_spec m.holder none xs d layout.valid
    layout.inside (fun s hs ↦ ready_strips ready (chosen.subset hs))
    (fun x ↦ (layout.count x).le.trans (hit_le_one ..))
  have part : Partitions out.allocation (carrier out.rest.components) cake :=
    partitions_iff_multiplicity.mpr fun x ↦ (frozen.balance_none x).trans (layout.count x)
  have pay := Secured.after_freeze legal bounds size same ready chosen safe frozen
  refine ⟨frozen.valid, frozen.inside, ⟨part, ef_iff_measureReal.mpr (fun i j ↦
    sub_nonneg.mp (pay i j 0 (fun s hs ↦ ?_) le_rfl))⟩, fun i hi j hj ↦ ?_⟩
  · exact gain_add_required_nonneg s i j (same s hs ▸ legal.holder_rank)
  · apply pay i j _ _ (mul_nonneg (sq_nonneg f) (ready.start_valid.value_nonneg i))
    intro s hs
    have eq := same s hs
    have absent : i ∉ m.owner :: s.order m.owner := by simpa [eq] using hi
    have member : j ∈ m.owner :: s.order m.owner := by simpa [eq] using hj
    apply lead_at_separation s (eq ▸ legal) (eq ▸ done) member
    exact (le_sub_iff_add_le').mpr (ready.advantage_of_not_marked (chosen.subset hs) absent
      (gap s (chosen.subset hs) i m.owner) m.offered)

private theorem execute_spec {share : Share n α}
    (correct : share.Correct a source)
    {order : Fin n → List (Fin n)} (distinct : DistinctOrders order) {st : Families n}
    {moves : List (Move n)} {last : Move n} (schedule : LegalSchedule order st moves last)
    (bounds : ∀ k, st.offered k ≤ (order k).length) {xs rounds : List (Snapshot n)}
    (size : xs.length = st.workingSize) (same : ∀ s ∈ xs, s.order = order)
    {start rest : Piece n} {f : ℝ} (ready : Ready a f start rest rounds)
    (chosen : xs.Subperm rounds)
    (gap : SeparatedBonuses f start rounds) {cake : Set UnitI} {d : Division n}
    (layout : Layout a cake (carrier start.components) xs d) (safe : Secured a xs st.offered d) :
    SeparatedDivision a f start cake (insert last.owner (order last.owner).toFinset)
      Value[source, tape, execute share order moves last xs d] := by
  induction schedule generalizing tape xs d with
  | stop legal done =>
    simpa [execute, freezeMany] using
      finish_spec legal done bounds size same ready chosen gap layout safe
  | @attach st m moves last legal pending tail ih =>
    let sel := select order m xs
    let out := Value[source, tape, attach share order m xs d]
    have keep : out.1 = sel.keep := by simp [out, attach, sel]
    have subset : sel.keep.Subperm xs := select_keep_subperm ..
    obtain ⟨layout', dis⟩ :=
      attach_partition (tape := tape) correct distinct legal pending ready chosen same layout
    have safe' : Secured a out.1 (Function.update st.offered m.owner (m.offered + 1)) out.2 :=
      fun i j ↦ attach_preserves_advantage correct distinct legal bounds pending xs size same ready
        chosen i j (fun s hs ↦ gap s (chosen.subset hs) i _) d dis (safe i j)
    have bounds' k : Function.update st.offered m.owner (m.offered + 1) k ≤ (order k).length := by
      by_cases h : k = m.owner
      · simpa [h] using pending
      · simpa [Function.update_of_ne h] using bounds k
    simp only [execute, Replay.eval_bind]
    exact ih bounds' (keep ▸ select_keep_length order distinct st m legal xs size)
      (fun s hs ↦ same s (subset.subset (keep ▸ hs))) (keep ▸ subset.trans chosen) layout' safe'

end EnvyFreeCake.GoLeft
