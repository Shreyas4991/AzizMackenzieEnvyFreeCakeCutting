/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Core.Sweep.Shrinkage

/-!
# Numerical assumptions for one extraction attempt

Core must reduce the residue enough to separate the agents after a dispute. Extraction
must also leave at least half the starting value after all the awards have been marked.
Both estimates use the same fraction determined by the block length.
-/

namespace EnvyFreeCake.Extraction

open Core.Sweep

/-- The block of cutter turns is long enough for Discrepancy and for the number of
strips that can be removed while marking the awards. -/
public structure Bounds (n block awardCount : ℕ) : Prop where
  one_lt : 1 < n
  shrink : (n : ℝ) ^ 2 * residueFraction n block ≤ 1
  loss : ((awardCount * (n - 1) : ℕ) : ℝ) * residueFraction n block ≤ 1 / 2

public theorem Bounds.fraction_mem_Icc {n block count : ℕ} (h : Bounds n block count) :
    residueFraction n block ∈ Set.Icc (0 : ℝ) 1 :=
  residue_fraction_mem_Icc h.one_lt block

/-- Use one block long enough for both the Core shrinkage and the total strip loss. -/
public def blockLength (n awardCount : ℕ) : ℕ := n * (n ^ 2 + 2 * (awardCount * (n - 1)))

/-- A linear number of blocks suffices to make the remaining fraction at most the
reciprocal of a prescribed positive scale. -/
private theorem mul_fraction_le_one {n : ℕ} (hn : 2 < n) (k : ℕ) :
    (k : ℝ) * residueFraction n (n * k) ≤ 1 := by
  have pos : 0 < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hn)
  have bern := one_add_mul_le_pow (a := 2 / ((n : ℝ) - 2))
    (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) pos]) (n * k)
  have eq : 1 + 2 / ((n : ℝ) - 2) = (((n : ℝ) - 2) / n)⁻¹ := by
    rw [inv_div]
    field_simp
    ring
  rw [eq, inv_pow, Nat.cast_mul] at bern
  have linear : (k : ℝ) ≤ 1 + (n * k) * (2 / ((n : ℝ) - 2)) := by
    rw [← mul_div_assoc, add_comm, ← sub_le_iff_le_add, le_div_iff₀ pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) k, mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) k)]
  have frac : 0 < ((n : ℝ) - 2) / n := div_pos pos (by positivity)
  exact (mul_le_mul_of_nonneg_right (linear.trans bern) (pow_pos frac _).le).trans_eq
    (inv_mul_cancel₀ (pow_pos (div_pos pos (by positivity)) _).ne')

public theorem bounds_blockLength {n : ℕ} (hn : 2 < n) (count : ℕ) :
    Bounds n (blockLength n count) count := by
  have h := mul_fraction_le_one hn (n ^ 2 + 2 * (count * (n - 1)))
  change (_ : ℝ) * residueFraction n (blockLength n count) ≤ 1 at h
  push_cast at h
  have hf := (residue_fraction_mem_Icc (by omega : 1 < n) (blockLength n count)).1
  constructor
  · omega
  · nlinarith only [h, mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) count)
      (Nat.cast_nonneg (α := ℝ) (n - 1))) hf]
  · push_cast
    nlinarith only [h, mul_nonneg (sq_nonneg (n : ℝ)) hf]

end EnvyFreeCake.Extraction
