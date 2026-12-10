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

end EnvyFreeCake.Extraction
