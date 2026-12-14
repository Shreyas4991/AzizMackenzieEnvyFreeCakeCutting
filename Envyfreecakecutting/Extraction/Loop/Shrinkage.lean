/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Extraction.Loop.Program
public import Envyfreecakecutting.Discrepancy.Verification
import all Envyfreecakecutting.Extraction.Loop.Program
import all Envyfreecakecutting.Discrepancy.Program

/-!
# Clearing one bonus from the gap

The selected agent cuts only while their bonus is below the upper threshold. Two
blocks suffice even for a bonus just above the lower threshold. Every award is kept.
-/

namespace EnvyFreeCake.Extraction.Loop

open Algolean.Algorithms MeasureTheory Core.Sweep Discrepancy Residue

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

public theorem shrink_spec (hn : 1 < n) (agent : Fin n) (bonus upper : ℝ) (hu : 0 ≤ upper)
    (fuel : ℕ) {A : Alloc (Fin n) UnitI} {p : Piece n} {cake : Set UnitI} (hp : p.Valid a)
    (part : Allocation.FairPartition a.valFuns A (carrier p.components) cake)
    (enough : upper * (residueFraction n fuel * p.value agent) ≤ bonus) :
    ∃ B q, Value[a, tape, shrink agent bonus upper fuel A p] = some (B, q) ∧ q.Valid a ∧
      Allocation.FairPartition a.valFuns B (carrier q.components) cake ∧
      carrier q.components ⊆ carrier p.components ∧ upper * q.value agent ≤ bonus := by
  induction fuel generalizing tape A p with
  | zero => exact ⟨A, p, rfl, hp, part, Set.Subset.rfl, by simpa [residueFraction] using enough⟩
  | succ k ih =>
    by_cases large : upper * p.value agent ≤ bonus
    · exact ⟨A, p, by simp [shrink, large], hp, part, Set.Subset.rfl, large⟩
    obtain ⟨r, hr, spec⟩ := iterate_spec (tape := tape)
      [agent] p.cache p.components hp.ordered hp.cached
    have le := remainder_value_le hp hn hr agent (k := 1) (by simp)
    have h := mul_le_mul_of_nonneg_left le (residue_fraction_mem_Icc hn k).1
    have next : upper * (residueFraction n k * (remainder r).value agent) ≤ bonus := by
      apply (mul_le_mul_of_nonneg_left h hu).trans
      simpa only [residueFraction, pow_succ, pow_one, pow_zero, one_mul, mul_assoc] using enough
    obtain ⟨B, q, run, valid, fair, sub, big⟩ := ih (tape := Replay.remaining hr)
      (valid_remainder spec)
      (part.union ⟨spec.toPartitions, spec.envyFree⟩) next
    exact ⟨B, q, by simpa [shrink, large, hr] using run, valid, fair, sub.trans spec.residue_subset,
      big⟩

private theorem two_blocks_suffice {n block : ℕ} (hn : 1 < n) {v b : ℝ} (hv : 0 ≤ v)
    (small : residueFraction n block ^ 2 * v < b) :
    Real.sqrt (residueFraction n block) * (residueFraction n (2 * block) * v) ≤ b := by
  have hf := residue_fraction_mem_Icc hn block
  have root : Real.sqrt (residueFraction n block) ≤ 1 := Real.sqrt_le_one.mpr hf.2
  rw [show residueFraction n (2 * block) = residueFraction n block ^ 2 by
    simp [residueFraction, Nat.mul_comm 2 block, pow_mul]]
  exact (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) hv) root).trans small.le

end EnvyFreeCake.Extraction.Loop
