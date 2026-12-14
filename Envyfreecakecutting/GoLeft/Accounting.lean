/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.GoLeft.Pool
public import Envyfreecakecutting.Extraction.Ready
import all Envyfreecakecutting.GoLeft.Attachment
import all Envyfreecakecutting.GoLeft.WorkingSet
import all Envyfreecakecutting.GoLeft.Schedule

/-!
# Comparing physical shares before and after an attachment

Each surviving round requires an agent to keep some advantage over each rival. One attachment
changes this amount. The frozen awards and the smaller group's division of the strips cover
the increase, using the agents' values for the shares they actually receive.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms MeasureTheory Extraction Residue

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable {α : Type} {source : AllocInstance α UnitI}
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

/-- Dividing a valid piece among a nonempty proper group gives an envy-free, complete
allocation to that group. This is the induction hypothesis for the smaller call to Main. -/
public def Share.Correct (share : Share n α) (a : AllocInstance (Fin n) UnitI)
    (source : AllocInstance α UnitI := by exact a) : Prop :=
  ∀ {tape : List UnitI} (agents : List (Fin n)), agents.Nodup → agents ≠ [] → agents.length < n →
    ∀ p : Piece n, p.Valid a → GroupDivision a agents.toFinset (carrier p.components)
      Value[source, tape, share agents p]

omit [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)] in
/-- The agents sharing a pool form a nonempty proper group at every legal attachment. -/
public theorem Share.Correct.divide_pool {share : Share n α}
    (correct : share.Correct a source)
    {order : Fin n → List (Fin n)} (distinct : DistinctOrders order) {families : Families n}
    {m : Move n} (legal : LegalMove order families m) {p : Piece n} (valid : p.Valid a) :
    let early := (participants order m.owner).take (m.offered + 1)
    GroupDivision a early.toFinset (carrier p.components) Value[source, tape, share early p] := by
  intro early
  have live := legal.unfinished
  have len : early.length = m.offered + 1 := by simp [early, distinct]; omega
  exact correct early ((nodup_participants distinct _).sublist (List.take_sublist ..))
    (List.ne_nil_iff_length_pos.mpr (len ▸ Nat.succ_pos _)) (by omega) _ valid

/-- The new requirement on the survivors is covered by the old requirement and the
differences in the values of the physical shares distributed during this attachment. -/
public theorem required_le_after_division {share : Share n α}
    (correct : share.Correct a source)
    {order : Fin n → List (Fin n)}
    (distinct : DistinctOrders order) {families : Families n} {m : Move n}
    (legal : LegalMove order families m) (bounds : ∀ k, families.offered k ≤ (order k).length)
    (pending : m.offered < (order m.owner).length) (xs : List (Snapshot n))
    (size : xs.length = families.workingSize) (same : ∀ s ∈ xs, s.order = order)
    {rounds : List (Snapshot n)} {start rest : Piece n} {β : ℝ}
    (ready : Ready a β start rest rounds) (chosen : xs.Subperm rounds) (i j : Fin n)
    (gap : ∀ s ∈ xs, BonusSeparated β (start.value i) (s.round.bonus i m.owner)) :
    let sel := select order m xs
    let agents := (participants order m.owner).take (m.offered + 1)
    let A := Value[source, tape, share agents (stripPool m sel.pooled)]
    let next := Function.update families.offered m.owner (m.offered + 1)
    let μ : Measure UnitI := (a.valFuns i).val
    let gain (B : Alloc (Fin n) UnitI) := μ.real (B.alloc i) - μ.real (B.alloc j)
    (sel.keep.map (fun s ↦ s.required i j next)).sum ≤
      (xs.map (fun s ↦ s.required i j families.offered)).sum +
      ((sel.frozen ++ sel.pooled).map (fun s ↦ gain (s.freeze m.holder))).sum + gain A := by
  intro sel early A next μ gain
  let old (s : Snapshot n) := s.required i j families.offered
  let new (s : Snapshot n) := s.required i j next
  let num (s : Snapshot n) := s.gain i j m.holder
  have valid s (hs : s ∈ xs) := (ready.extracted s (chosen.subset hs)).measured
  have mono s (hs : s ∈ xs) := (valid s hs).monotone_prefixValue m.owner i
  have cmp s (hs : s ∈ xs) := prefix_comparison (s := s) i m.owner (mono s hs)
    (same s hs ▸ pending) ((valid s hs).mark _ i) (fun absent ↦ by
      have lead := ready.advantage_of_not_marked (chosen.subset hs) absent (gap s hs)
        (s.order m.owner).length
      exact (le_add_of_nonneg_right
        (mul_nonneg (sq_nonneg β) (ready.start_valid.value_nonneg i))).trans lead)
  have ppl k : k ∈ ((participants order m.owner).take (m.offered + 1)).toFinset ↔
      rank order m.owner k ≤ m.offered := by
    rw [List.mem_toFinset, mem_early (by simpa using pending.le), Nat.lt_succ_iff]
  have perm := select_perm order m xs
  have pooled : sel.pooled.Subperm xs := select_pooled_subperm order m xs
  have pending' s (hs : s ∈ sel.pooled) := same s (pooled.subset hs) ▸ pending
  obtain ⟨vp, parts⟩ := pool_partition m ready.partition (pooled.trans chosen) pending'
  have division := correct.divide_pool (tape := tape) distinct legal vp
  have pool := division.poolAdvantage i j
  change PoolAdvantage n (i ∈ ((participants order m.owner).take _).toFinset)
    (j ∈ ((participants order m.owner).take _).toFinset)
    (((a.valFuns i).val : Measure UnitI).real (carrier (stripPool m sel.pooled).components))
    (gain A) at pool
  simp only [ppl, value_stripPool m parts i] at pool
  have pay := attachment_budget order distinct families m legal pending xs size same i j mono
    (fun s hs ↦ same s hs ▸ cmp s hs) (gain A) pool
  change (sel.keep.map (fun s ↦ new s - old s)).sum ≤
    (sel.frozen.map (fun s ↦ num s + old s)).sum +
    (sel.pooled.map (fun s ↦ num s + old s)).sum + gain A at pay
  have survived : (sel.keep.map new).sum =
      (sel.keep.map (fun s ↦ new s - old s)).sum + (sel.keep.map old).sum := by
    rw [← List.sum_map_add]
    simp
  have total := (perm.map old).sum_eq
  have eqGain : ((sel.frozen ++ sel.pooled).map (fun s ↦ gain (s.freeze m.holder))) =
      (sel.frozen ++ sel.pooled).map num := by
    apply List.map_congr_left
    intro s hs
    have mem := perm.mem_iff.mp (List.mem_append_left sel.keep hs)
    exact (valid s mem).gain_eq m.holder (same s mem ▸ legal.holder_mem bounds) i j
  change (sel.keep.map new).sum ≤ (xs.map old).sum +
    ((sel.frozen ++ sel.pooled).map (fun s ↦ gain (s.freeze m.holder))).sum + gain A
  change ((sel.frozen ++ sel.pooled ++ sel.keep).map old).sum = _ at total
  rw [eqGain]
  simp only [List.sum_map_add, List.map_append, List.sum_append] at pay total ⊢
  linarith

end EnvyFreeCake.GoLeft
