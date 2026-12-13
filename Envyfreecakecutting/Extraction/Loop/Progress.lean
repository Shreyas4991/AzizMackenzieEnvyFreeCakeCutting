/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Extraction.Loop.Program
public import Envyfreecakecutting.Extraction.Advantage
import all Envyfreecakecutting.Extraction.Loop.Program

/-!
# Counting the bonuses that can still cause work

A large bonus needs no more work. A bonus in the gap needs at most one turn through
the inner loop. A smaller bonus can first cause a retry and then enter the gap. These
three cases give a bound of two steps per comparison, even when some values are zero.
-/

namespace EnvyFreeCake.Extraction.Loop

open Core.Sweep

variable {n : ℕ}

@[simp] public theorem mem_comparisons {rounds : List (ℕ × Core.Result n)} {c : Comparison n} :
    c ∈ comparisons rounds ↔ c.1 ∈ awardsOf rounds := by
  obtain ⟨w, i⟩ := c
  simp [comparisons]

/-- Remaining steps charged to this bonus as the residue decreases. -/
private noncomputable def weight (f v bonus : ℝ) : ℕ :=
  if Real.sqrt f * v ≤ bonus then 0 else if bonus ≤ f ^ 2 * v then 2 else 1

private theorem weight_mono {f u v b : ℝ} (le : u ≤ v) : weight f u b ≤ weight f v b := by
  have high := mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg f)
  have low := mul_le_mul_of_nonneg_left le (sq_nonneg f)
  unfold weight
  split_ifs <;> first | omega | linarith

private theorem weight_lt_of_gap {f u v b : ℝ} (gap : b < Real.sqrt f * v)
    (large : Real.sqrt f * u ≤ b) : weight f u b < weight f v b := by
  simp only [weight, ite_eq_left large, ite_eq_right gap.not_ge]
  split <;> decide

private theorem weight_lt_of_retry {f u v b : ℝ} (hf : 0 < f) (tiny : f ≤ 1 / 4)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b) (sep : BonusSeparated f v b)
    (small : b < f * v) (next : f * u ≤ (1 + f) * b) : weight f u b < weight f v b := by
  have hroot : f ≤ Real.sqrt f := Real.le_sqrt_of_sq_le (by nlinarith)
  have below := small.trans_le (mul_le_mul_of_nonneg_right hroot hv)
  have low := sep.resolve_right below.not_ge
  simp only [weight, ite_eq_right below.not_ge, ite_eq_left low]
  split_ifs with high stays
  · decide
  · have pos : 0 < u := lt_of_le_of_ne hu (by rintro rfl; simp [hb] at high)
    have h := mul_le_mul_of_nonneg_left stays (by linarith : 0 ≤ 1 + f)
    have room : 0 < 1 - (1 + f) * f := by nlinarith [mul_nonneg hf.le (sub_nonneg.mpr tiny)]
    have strict := mul_pos room (mul_pos hf pos)
    nlinarith only [strict, next, h]
  · decide

/-- Adding the remaining steps over the fixed list of comparisons handles ties and
repeated numerical bonuses without having to compare the saved Core results. -/
private noncomputable def potential (cs : List (Comparison n)) (f : ℝ) (p : Piece n) : ℕ :=
  (cs.map fun c ↦ weight f (p.value c.2) (c.1.round.bonus c.2 c.1.owner)).sum

private theorem potential_le (cs : List (Comparison n)) (f : ℝ) (p : Piece n) :
    potential cs f p ≤ 2 * cs.length := by
  induction cs with
  | nil => simp [potential]
  | cons c cs ih =>
    simp only [potential, List.map_cons, List.sum_cons, List.length_cons] at *
    unfold weight at *
    split_ifs <;> omega

private theorem sum_lt_of_mem {α : Type} {xs : List α} {v w : α → ℕ}
    (le : ∀ c ∈ xs, v c ≤ w c) {c : α} (hc : c ∈ xs) (lt : v c < w c) :
    (xs.map v).sum < (xs.map w).sum := by
  induction xs with
  | nil => contradiction
  | cons d xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have tail := fun k hk ↦ le k (List.mem_cons_of_mem d hk)
    rcases List.mem_cons.mp hc with rfl | mem
    · exact Nat.add_lt_add_of_lt_of_le lt (List.sum_le_sum tail)
    · exact Nat.add_lt_add_of_le_of_lt (le d List.mem_cons_self) (ih tail mem)

private theorem potential_lt {cs : List (Comparison n)} {f : ℝ} {p q : Piece n}
    (mono : ∀ i, q.value i ≤ p.value i) {c : Comparison n} (mem : c ∈ cs)
    (lt : weight f (q.value c.2) (c.1.round.bonus c.2 c.1.owner) <
      weight f (p.value c.2) (c.1.round.bonus c.2 c.1.owner)) :
    potential cs f q < potential cs f p :=
  sum_lt_of_mem (fun c _ ↦ weight_mono (mono c.2)) mem lt

end EnvyFreeCake.Extraction.Loop
