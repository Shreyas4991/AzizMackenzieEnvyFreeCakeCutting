/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.GoLeft.Program

/-!
# The advantage needed for one family of pieces

Fix one observer and one rival. The observer may need to compensate for the strips the rival
can receive. Once the rival has passed the family on, part of the observer's original bonus
also needs to be saved for later. The following comparisons track these two amounts when one
more strip is offered.
-/

namespace EnvyFreeCake.GoLeft

/-- The two terms of the advantage required by Lemma 4.20 for a single family. The argument
`value t` is the observer's value of the first t strips and `rank` is the rival's rank. -/
public noncomputable def required (value : ℕ → ℝ) (bonus : ℝ) (rank offered : ℕ) : ℝ :=
  max (value (min offered rank) - bonus) 0 +
    if rank < offered then max (bonus - value offered) 0 else 0

variable {v : ℕ → ℝ} {d : ℝ} {r g : ℕ}

@[simp] public theorem required_nonneg : 0 ≤ required v d r g := by
  unfold required
  split <;> positivity

grind_pattern required_nonneg => required v d r g

/-- Freezing the rival's share costs at most the first term. If their rank is already
behind the offer, the second term is available to pay for a later strip. -/
public theorem freeze_credit (v : ℕ → ℝ) (d : ℝ) {r g : ℕ} (received : r ≤ g) :
    (if r < g then max (d - v g) 0 else 0) ≤ d - v r + required v d r g := by
  simp only [required, min_eq_right received]
  linarith [le_max_left (v r - d) 0]

/-- If the observer's mark was already reached, their original bonus is covered by the
old prefix. Offering another strip increases their requirement only for a later rival. -/
public theorem required_step_early (mono : Monotone v) (early : d ≤ v g) :
    required v d r (g + 1) = required v d r g + if g < r then v (g + 1) - v g else 0 := by
  have above := early.trans (mono (Nat.le_succ g))
  unfold required
  by_cases later : g < r
  · simp [later, min_eq_left later.le,
      max_eq_left (sub_nonneg.mpr early), max_eq_left (sub_nonneg.mpr above),
      Nat.not_lt_of_ge (Nat.succ_le_of_lt later), Nat.not_lt_of_ge later.le]
  · have le := le_of_not_gt later
    simp [later, min_eq_right le, min_eq_right (le.trans (Nat.le_succ _)),
      max_eq_right (sub_nonpos.mpr early), max_eq_right (sub_nonpos.mpr above)]

/-- An observer who still values the new prefix below their bonus needs no reserve for a
rival whose mark is later than the current offer. -/
public theorem required_step_both_late (mono : Monotone v) (late : v (g + 1) ≤ d) (rival : g < r) :
    required v d r g = 0 ∧ required v d r (g + 1) = 0 := by
  have old := (mono (Nat.le_succ _)).trans late
  simp [required, min_eq_left rival.le, min_eq_left (Nat.succ_le_of_lt rival),
    Nat.not_lt_of_ge rival.le, Nat.not_lt_of_ge (Nat.succ_le_of_lt rival),
    max_eq_right (sub_nonpos.mpr old), max_eq_right (sub_nonpos.mpr late)]

/-- For an earlier rival, the reserve held before this offer already covers the next strip.
The reserve on rounds kept for later can only decrease. -/
public theorem required_step_earlier_rival (mono : Monotone v) (late : v (g + 1) ≤ d)
    (earlier : r < g) :
    v (g + 1) - v g ≤ required v d r g ∧ required v d r (g + 1) ≤ required v d r g := by
  have old := (mono (Nat.le_succ _)).trans late
  have rival := (mono earlier.le).trans old
  simp only [required, min_eq_right earlier.le, min_eq_right (earlier.le.trans (Nat.le_succ _)),
    earlier, earlier.trans (Nat.lt_succ_self _), ite_true, max_eq_right (sub_nonpos.mpr rival),
    max_eq_left (sub_nonneg.mpr old), max_eq_left (sub_nonneg.mpr late), zero_add]
  constructor <;> linarith [mono (Nat.le_succ g)]

/-- If the rival is the current holder, freezing their assignment earns the old bonus less
the offered prefix. This covers the new reserve and the whole next strip together. -/
public theorem required_step_current_rival (mono : Monotone v) (late : v (g + 1) ≤ d) :
    required v d g g = 0 ∧
      required v d g (g + 1) + (v (g + 1) - v g) = d - v g := by
  have old := (mono (Nat.le_succ _)).trans late
  simp [required, max_eq_right (sub_nonpos.mpr old), max_eq_left (sub_nonneg.mpr late)]

end EnvyFreeCake.GoLeft
