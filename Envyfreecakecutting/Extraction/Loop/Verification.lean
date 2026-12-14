/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Extraction.AttemptVerification
public import Envyfreecakecutting.Extraction.Loop.Progress
import all Envyfreecakecutting.Extraction.Loop.Progress
import all Envyfreecakecutting.Extraction.Loop.Shrinkage
import all Envyfreecakecutting.Extraction.Loop.Program

/-!
# Termination and correctness of repeated extraction

A shrink clears the selected bonus from the gap. A retry leaves its marker's bonus either
large or above the lower threshold. Previously large bonuses stay large. This bounds all
retries and cutter batches and leaves the earlier awards available in either outcome.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms MeasureTheory Core.Sweep Residue Set GoLeft

variable {tape : List UnitI}

variable {n block : ℕ} {a : AllocInstance (Fin n) UnitI} {rounds : List (ℕ × Core.Result n)}
    {p q : Piece n}

public theorem Attempt.ValidInput.restrict (h : Attempt.ValidInput a rounds p block)
    (hq : q.Valid a) (sub : carrier q.components ⊆ carrier p.components) :
    Attempt.ValidInput a rounds q block := by
  refine ⟨?_, h.unique, hq, h.bounds⟩
  intro j r hr
  obtain ⟨i, cs, spec, le⟩ := h.saved j r hr
  exact ⟨i, cs, spec, sub.trans le⟩

namespace Loop

/-- On success, the active snapshots have separated bonuses. On a split, both
groups can proceed directly. In both cases the earlier awards remain envy-free. -/
public def Outcome.Spec (a : AllocInstance (Fin n) UnitI) (rounds : List (ℕ × Core.Result n))
    (block : ℕ) (cake : Set UnitI) (out : Outcome n) : Prop :=
  let f := residueFraction n block
  match out with
  | .ready A before rest snaps =>
    Allocation.FairPartition a.valFuns A (carrier before.components) cake ∧
    Attempt.ReadySpec a rounds before f snaps rest ∧
    ∀ s ∈ snaps, ∀ i k, BonusSeparated f (before.value i) (s.round.bonus i k)
  | .split A members strip rest => Discrepancy.Separated members strip rest ∧
    Allocation.FairPartition a.valFuns A (carrier strip.components ∪ carrier rest.components) cake ∧
    Disjoint (carrier strip.components) (carrier rest.components) ∧ strip.Valid a ∧ rest.Valid a

variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

local notation "β" => residueFraction n block

private theorem separated_of_no_gap
    (found : (comparisons rounds).find? (inGap β p) = none)
    (w : Award n) (hw : w ∈ awardsOf rounds) (i : Fin n) :
    BonusSeparated β (p.value i) (w.round.bonus i w.owner) := by
  have h := List.find?_eq_none.mp found (w, i) (mem_comparisons.mpr hw)
  change ¬ decide (_ ∧ _) = true at h
  simp only [decide_eq_true_eq] at h
  exact (le_or_gt _ _).imp_right fun above ↦ le_of_not_gt fun below ↦ h ⟨above, below⟩

private theorem potential_lt_of_retry (input : Attempt.ValidInput a rounds p block)
    (found : (comparisons rounds).find? (inGap β p) = none)
    {B : Alloc (Fin n) UnitI} (spec : Attempt.RetrySpec a rounds p β B q) :
    potential (comparisons rounds) β q < potential (comparisons rounds) β p := by
  have hf := input.bounds.fraction_mem_Icc
  obtain ⟨w, hw, i, small, next⟩ := spec.marker
  obtain ⟨cutter, cs, snap⟩ := input.saved.award hw
  have sub := spec.partition.residue_subset
  have pos : 0 < β := by
    by_contra! h
    have zero := le_antisymm h hf.1
    change _ < β * _ at small
    simp [zero, (snap.bonus_nonneg i w.owner).not_gt] at small
  have nle : (2 : ℝ) ≤ n := by exact_mod_cast input.bounds.one_lt
  have tiny : β ≤ 1 / 4 := by
    have h := input.bounds.shrink
    change (n : ℝ) ^ 2 * β ≤ 1 at h
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) ^ 2 - 4 by nlinarith) pos.le]
  exact potential_lt (spec.valid.value_mono input.valid sub)
    (c := (w, i)) (mem_comparisons.mpr hw) (weight_lt_of_retry pos tiny
      (spec.valid.value_nonneg i) (input.valid.value_nonneg i) (snap.bonus_nonneg i _)
      (separated_of_no_gap found w hw i) small next)

omit [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)] in
private theorem snapshots_separated {snaps : List (Snapshot n)}
    (found : (comparisons rounds).find? (inGap β p) = none)
    (spec : Attempt.ReadySpec a rounds p β snaps q) :
    ∀ s ∈ snaps, ∀ i k, BonusSeparated β (p.value i) (s.round.bonus i k) := by
  intro s hs i k
  have mem := List.mem_map_of_mem (f := Snapshot.round) hs
  rw [spec.rounds_eq] at mem
  obtain ⟨⟨j, r⟩, hr, rfl⟩ := List.mem_map.mp mem
  exact separated_of_no_gap found ⟨j, k, _⟩ (mem_awardsOf.mpr hr) i

private theorem visit_spec (fuel : ℕ) (input : Attempt.ValidInput a rounds p block)
    {A : Alloc (Fin n) UnitI} {cake : Set UnitI}
    (fair : Allocation.FairPartition a.valFuns A (carrier p.components) cake)
    (budget : potential (comparisons rounds) β p ≤ fuel) :
    ∃ out, Value[a, tape, visit rounds block fuel A p] = some out ∧
      out.Spec a rounds block cake := by
  induction fuel generalizing tape p A with
  | _ =>
    cases found : (comparisons rounds).find? (inGap β p) with
    | some c =>
      obtain ⟨w, i⟩ := c
      have mem := List.mem_of_find?_eq_some found
      have gap := List.find?_some found
      simp only [inGap, decide_eq_true_eq] at gap
      obtain ⟨B, q, run, valid, part, sub, big⟩ := shrink_spec (tape := tape)
        input.bounds.one_lt i _
        (Real.sqrt β) (Real.sqrt_nonneg _) (2 * block) input.valid fair
        (two_blocks_suffice input.bounds.one_lt (input.valid.value_nonneg i) gap.1)
      have lt := potential_lt (valid.value_mono input.valid sub) mem (weight_lt_of_gap gap.2 big)
      first
      | omega
      | rename_i k ih
        obtain ⟨out, exec, spec⟩ := ih (tape := Replay.remaining run)
          (input.restrict valid sub) part (by omega)
        exact ⟨out, by
          rw [visit]
          simpa only [found, Replay.eval_bind, run] using exec, spec⟩
    | none =>
      obtain ⟨out, exec, spec⟩ := attempt_spec (tape := tape) input
      cases out with
      | ready snaps rest =>
        exact ⟨.ready A p rest snaps, by
          rw [visit]
          simp only [found, Replay.eval_bind, exec, Replay.eval_pure],
          fair, spec, snapshots_separated found spec⟩
      | split B members strip rest =>
        exact ⟨.split (Allocation.union A B) members strip rest, by
          rw [visit]
          simp only [found, Replay.eval_bind, exec, Replay.eval_pure], spec.toSeparated,
          fair.union ⟨spec.partition, spec.envyFree⟩, spec.disjoint, spec.strip_valid,
          spec.rest_valid⟩
      | retry B q =>
        have sub := spec.partition.residue_subset
        have lt := potential_lt_of_retry input found spec
        first
        | omega
        | rename_i k ih
          obtain ⟨out, later, hs⟩ := ih (tape := Replay.remaining exec)
            (input.restrict spec.valid sub)
            (fair.union ⟨spec.partition, spec.envyFree⟩) (by omega)
          exact ⟨out, by
            rw [visit]
            simpa only [found, Replay.eval_bind, exec] using later, hs⟩

/-- At most two continuing steps per recorded comparison suffice. All cake given away
during preparation is accounted for when the loop returns. -/
public theorem run_spec (input : Attempt.ValidInput a rounds p block) :
    ∃ out, Value[a, tape, run rounds block p] = some out ∧
      out.Spec a rounds block (carrier p.components) :=
  visit_spec _ input (Allocation.FairPartition.empty _ _) (potential_le ..)

end Loop
end EnvyFreeCake.Extraction
