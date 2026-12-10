/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Extraction.Snapshots
import all Envyfreecakecutting.Extraction.Program
import all Envyfreecakecutting.Extraction.Values
import all Envyfreecakecutting.GoLeft.Program

/-!
# The advantage of an agent who did not mark an award

Main separates the small and large bonuses before extraction begins. Every accepted strip
is small in every agent's eyes. Even after all the strips on one award are attached, an
agent who did not mark it retains enough of their original advantage for GoLeft.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms MeasureTheory Residue GoLeft

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
variable {start rest : Piece n} {s : Snapshot n} {f : ℝ}

/-- Main stops shrinking the residue when each bonus is either small or large relative
to the agent's value of the residue at the start of extraction. -/
public abbrev BonusSeparated (threshold residueValue bonus : ℝ) : Prop :=
  bonus ≤ threshold ^ 2 * residueValue ∨ Real.sqrt threshold * residueValue ≤ bonus

/-- The block length used by Main makes the threshold small enough even after adding
the values of all the strips on one award. -/
public theorem block_threshold_le {n block : ℕ} (hn : 2 < n) (hb : 2 * n ^ 3 ≤ block) :
    4 * (n : ℝ) ^ 2 * (((n : ℝ) - 2) / n) ^ block ≤ 1 := by
  have pos : 0 < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hn)
  have size : 2 * (n : ℝ) ^ 3 ≤ block := by exact_mod_cast hb
  have powBound := one_add_mul_le_pow (a := 2 / ((n : ℝ) - 2))
    (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) pos]) block
  have eq : 1 + 2 / ((n : ℝ) - 2) = n / ((n : ℝ) - 2) := by field_simp; ring
  rw [eq] at powBound
  have linear : 4 * (n : ℝ) ^ 2 ≤ 1 + block * (2 / ((n : ℝ) - 2)) := by
    rw [← mul_div_assoc, add_comm, ← sub_le_iff_le_add, le_div_iff₀ pos]
    nlinarith [sq_nonneg (n : ℝ)]
  have frac : 0 < ((n : ℝ) - 2) / n := div_pos pos (by positivity)
  have inv : n / ((n : ℝ) - 2) = (((n : ℝ) - 2) / n)⁻¹ := by rw [inv_div]
  rw [inv, inv_pow] at powBound
  exact (mul_le_mul_of_nonneg_right (linear.trans powBound) (pow_pos frac block).le).trans_eq
    (inv_mul_cancel₀ (pow_pos frac block).ne')

private theorem strip_lt_total {xs : List (Fin n × Piece n)} {p : Piece n}
    {passed target : Fin n → ℝ} (valid : (ofStrips xs p).Valid a passed target)
    (small : (ofStrips xs p).Small f) (hf : 0 ≤ f) {e : Fin n × Piece n} (mem : e ∈ xs)
    (agent : Fin n) : e.2.value agent < f * (ofStrips xs p).total agent := by
  induction xs generalizing passed with
  | nil => contradiction
  | cons head tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact small.1 agent
    · have h := ih valid.2.2 small.2 later
      apply h.trans_le (mul_le_mul_of_nonneg_left _ hf)
      change _ ≤ head.2.value agent + _
      exact le_add_of_nonneg_left (valid.1.value_nonneg agent)

public theorem Extracted.prefixValue_le (h : Extracted a f start rest s) (initial : start.Valid a)
    (hf : 0 ≤ f) (k agent : Fin n) (t : ℕ) :
    s.prefixValue k agent t ≤ (s.order k).length * (f * start.value agent) := by
  obtain ⟨_, _, inside, _, marks⟩ := h.family k
  have bound e (he : e ∈ s.strips k) : e.2.value agent ≤ f * start.value agent := by
    have le := (strip_lt_total marks.marks marks.small hf he agent).le
    rw [marks.total, marks.valid.value_eq, initial.value_eq] at *
    exact le.trans (mul_le_mul_of_nonneg_left (measureReal_mono inside) hf)
  apply (List.sum_le_sum (l := (s.strips k).take t)
    (fun e he ↦ bound e (List.mem_of_mem_take he))).trans
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, Snapshot.order, List.length_map]
  gcongr
  · exact mul_nonneg hf (initial.value_nonneg agent)
  · simp [List.length_take]

/-- A nonowner who did not mark the award found their bonus significant when it was
tested. The final residue lies inside the residue used for that test. -/
public theorem Extracted.le_bonus_of_absent (h : Extracted a f start rest s) (final : rest.Valid a)
    (hf : 0 ≤ f) {k agent : Fin n} (absent : agent ∉ k :: s.order k) :
    f * rest.value agent ≤ s.round.bonus agent k := by
  obtain ⟨_, _, _, inside, marks⟩ := h.family k
  have perm := marks.markers
  rw [agents_ofStrips] at perm
  have noMark := fun hm ↦ absent (List.mem_cons_of_mem k (perm.mem_iff.mpr hm))
  have ne : agent ≠ k := fun eq ↦ absent (eq ▸ List.mem_cons_self)
  have notSmall := fun small ↦ noMark (mem_markers.mpr ⟨ne, small⟩)
  apply le_trans _ (le_of_not_gt notSmall)
  rw [final.value_eq, marks.valid.value_eq]
  exact mul_le_mul_of_nonneg_left (measureReal_mono inside) hf

/-- A bonus worth at least half the threshold times the starting value lies on the
large side of the gap when the threshold is below one half. -/
public theorem BonusSeparated.large_of_half_le {f value bonus : ℝ}
    (gap : BonusSeparated f value bonus) (hf : 0 ≤ f) (small : f < 1 / 2)
    (hv : 0 ≤ value) (hb : 0 ≤ bonus) (half : f * (value / 2) ≤ bonus) :
    Real.sqrt f * value ≤ bonus := by
  obtain low | high := gap
  · have zero : f * value = 0 := by
      apply le_antisymm _ (mul_nonneg hf hv)
      by_contra! pos
      nlinarith only [low, half, mul_pos (sub_pos.mpr small) pos]
    rcases mul_eq_zero.mp zero with rfl | rfl <;> simpa using hb
  · exact high

/-- At most `n - 1` strips, each worth a fraction `f`, leave room for a further
fraction `f²` within the large-bonus threshold. -/
private theorem prefix_cost_le_sqrt {n count : ℕ} {f : ℝ} (hf : 0 ≤ f) (hf₁ : f ≤ 1)
    (scale : (n : ℝ) ^ 2 * f ≤ 1) (len : count + 1 ≤ n) :
    f ^ 2 + count * f ≤ Real.sqrt f := by
  have sq : ((n : ℝ) * f) ^ 2 ≤ f := by nlinarith only [mul_le_mul_of_nonneg_right scale hf]
  have count_le : (count : ℝ) + 1 ≤ n := by exact_mod_cast len
  nlinarith only [Real.le_sqrt_of_sq_le sq, mul_le_mul_of_nonneg_right count_le hf,
    mul_nonneg (sub_nonneg.mpr hf₁) hf]

/-- With separated bonuses and at least half the starting residue left, a nonextractor's
bonus still covers the squared threshold after any prefix is attached (Lemma 4.22). -/
public theorem Extracted.advantage_of_absent (h : Extracted a f start rest s)
    (initial : start.Valid a) (final : rest.Valid a) (hf : 0 ≤ f)
    (scale : (n : ℝ) ^ 2 * f ≤ 1) {k agent : Fin n} (absent : agent ∉ k :: s.order k)
    (half : start.value agent / 2 ≤ rest.value agent)
    (gap : BonusSeparated f (start.value agent) (s.round.bonus agent k))
    (len : (s.order k).length ≤ n - 1) (t : ℕ) :
    f ^ 2 * start.value agent ≤ s.round.bonus agent k - s.prefixValue k agent t := by
  have ne : agent ≠ k := fun eq ↦ absent (eq ▸ List.mem_cons_self)
  have two : 1 < n := by simpa using Fintype.one_lt_card_iff.mpr ⟨agent, k, ne⟩
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast two
  have tiny : f < 1 / 2 := by nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) ^ 2 - 4 by nlinarith) hf]
  have val := initial.value_nonneg agent
  obtain ⟨_, _, snap⟩ := h.snapshot
  have large := gap.large_of_half_le hf tiny val (snap.bonus_nonneg agent k)
    ((mul_le_mul_of_nonneg_left half hf).trans (h.le_bonus_of_absent final hf absent))
  have room := prefix_cost_le_sqrt hf (by linarith) scale (show (s.order k).length + 1 ≤ n by omega)
  linarith only [large, mul_le_mul_of_nonneg_right room val, h.prefixValue_le initial hf k agent t]

end EnvyFreeCake.Extraction
