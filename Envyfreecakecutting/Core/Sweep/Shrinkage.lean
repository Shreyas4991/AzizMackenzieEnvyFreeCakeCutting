/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Core.Sweep.Verification
import Envyfreecakecutting.Core.Verification
import all Envyfreecakecutting.Core.Sweep.Program

/-!
# How repeated Core calls reduce the residue

Each turn as cutter removes at least two of the cutter's equal shares when there are at
least two agents. Other cutters' turns only remove more cake. The number of times an agent
cuts therefore bounds the value they can assign to the final residue.
-/

namespace EnvyFreeCake.Core.Sweep

open Algolean.Algorithms MeasureTheory Residue Set

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}

@[simp] public theorem length_cutterBlocks (block : ℕ) :
    (cutterBlocks n block).length = n * block := by
  simp [cutterBlocks, List.length_flatMap]

@[simp] public theorem count_cutterBlocks (block : ℕ) (agent : Fin n) :
    (cutterBlocks n block).count agent = block := by
  have count (agents : List (Fin n)) :
      (agents.flatMap (List.replicate block)).count agent = agents.count agent * block := by
    induction agents with
    | nil => simp
    | cons i agents ih =>
      by_cases h : i = agent
      · subst i
        simp [ih, Nat.add_mul, Nat.add_comm]
      · simp [List.count_cons_of_ne h, List.count_replicate, h, ih]
  simp [cutterBlocks, count, List.count_finRange]

/-- The fraction left after a block of cutter turns is between zero and one. -/
public theorem residue_fraction_mem_Icc (hn : 1 < n) (block : ℕ) :
    residueFraction n block ∈ Icc (0 : ℝ) 1 := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have lo : 0 ≤ ((n : ℝ) - 2) / n := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) pos.le
  exact ⟨pow_nonneg lo _, pow_le_one₀ lo ((div_le_one pos).mpr (by linarith))⟩

/-- Additional cutter turns only decrease the fraction left to that cutter. -/
public theorem residueFraction_antitone (hn : 1 < n) : Antitone (residueFraction n) := by
  have h : ((n : ℝ) - 2) / n ∈ Icc (0 : ℝ) 1 := by
    simpa [residueFraction] using residue_fraction_mem_Icc hn 1
  exact fun _ _ hle ↦ pow_le_pow_of_le_one h.1 h.2 hle

variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

/-- The cutter's bound depends only on how many turns they took, even with other cutters
between those turns. -/
public theorem residue_value_iterate_le (agent : Fin n) (hn : 1 < n) (cutters : List (Fin n))
    (cache : Fin n → Component → ℝ) (cs : List Component) (ordered : Ordered cs)
    (cached : ∀ i, CacheCorrect (a.valFuns i) (cache i) cs) {r : Result n}
    (exec : Value[a, tape, iterate cutters cache cs] = some r) :
    let μ : Measure UnitI := (a.valFuns agent).val
    μ.real (carrier r.residue) ≤
      (((n : ℝ) - 2) / n) ^ cutters.count agent * μ.real (carrier cs) := by
  let μ : Measure UnitI := (a.valFuns agent).val
  let q := ((n : ℝ) - 2) / n
  have nonneg : 0 ≤ q := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (Nat.cast_nonneg _)
  induction cutters generalizing tape cache cs r with
  | nil =>
    obtain rfl : start cache cs = r := by simpa [iterate_nil] using exec
    simp [start]
  | cons cutter rest ih =>
    obtain ⟨round, hr, h⟩ := Core.run_spec (tape := tape) a cutter cache cs ordered cached
    obtain ⟨tail, ht, _⟩ := iterate_spec (tape := Replay.remaining hr)
      rest round.history.cache round.residue h.ordered h.cached
    obtain rfl : combine round tail = r := by simpa [iterate_cons, hr, ht] using exec
    have tailBound := ih _ _ h.ordered h.cached ht
    change μ.real (carrier tail.residue) ≤ q ^ (cutter :: rest).count agent * μ.real (carrier cs)
    by_cases eq : cutter = agent
    · subst cutter
      simp only [List.count_cons_self, pow_succ, mul_assoc]
      exact tailBound.trans (mul_le_mul_of_nonneg_left (h.residue_value_le_mul hn)
        (pow_nonneg nonneg _))
    · rw [List.count_cons_of_ne eq]
      have sub : carrier round.residue ⊆ carrier cs := h.covers ▸ subset_union_right
      exact tailBound.trans (mul_le_mul_of_nonneg_left (measureReal_mono sub) (pow_nonneg nonneg _))

/-- After `k` Core calls with the same cutter, at most the fraction `((n - 2) / n)^k`
of the initial residue value remains in that cutter's measure. -/
public theorem residue_value_replicate_le (agent : Fin n) (hn : 1 < n) (k : ℕ)
    (cache : Fin n → Component → ℝ) (cs : List Component) (ordered : Ordered cs)
    (cached : ∀ i, CacheCorrect (a.valFuns i) (cache i) cs) {r : Result n}
    (exec : Value[a, tape, iterate (List.replicate k agent) cache cs] = some r) :
    let μ : Measure UnitI := (a.valFuns agent).val
    μ.real (carrier r.residue) ≤ (((n : ℝ) - 2) / n) ^ k * μ.real (carrier cs) := by
  simpa using residue_value_iterate_le agent hn _ cache cs ordered cached exec

end EnvyFreeCake.Core.Sweep
