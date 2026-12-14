/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.GoLeft.Advantage
public import Envyfreecakecutting.GoLeft.Prefix
public import Envyfreecakecutting.GoLeft.Holders
import all Envyfreecakecutting.GoLeft.Advantage
import all Envyfreecakecutting.GoLeft.Program
import all Envyfreecakecutting.GoLeft.Schedule

/-!
# Comparing holdings when a saved round is frozen

Freezing a round fixes its allocation. The first term saved for the family held by a rival
covers any loss to that rival. The second terms previously saved for all the families become
available. At separation this gives a lead over each member of the chosen group.
-/

namespace EnvyFreeCake.GoLeft

variable {n : ℕ}

private noncomputable def excess (s : Snapshot n) (i j k : Fin n) (g : ℕ) : ℝ :=
  max (s.prefixValue k i (min g (rank s.order k j)) - s.round.bonus i k) 0

private noncomputable def reserve (s : Snapshot n) (i j k : Fin n) (g : ℕ) : ℝ :=
  if rank s.order k j < g then max (s.round.bonus i k - s.prefixValue k i g) 0 else 0

/-- Total advantage required for the families of one active snapshot for an ordered pair. -/
public noncomputable def Snapshot.required (s : Snapshot n) (i j : Fin n) (offered : Fin n → ℕ) :
    ℝ := ∑ k, GoLeft.required (s.prefixValue k i) (s.round.bonus i k) (rank s.order k j) (offered k)

@[simp] public theorem Snapshot.required_nonneg (s : Snapshot n) (i j : Fin n)
    (offered : Fin n → ℕ) : 0 ≤ s.required i j offered :=
  Finset.sum_nonneg fun _ _ ↦ GoLeft.required_nonneg

grind_pattern Snapshot.required_nonneg => s.required i j offered

/-- The observer retains their original value. Subtract the rival's base award and the
strips through the rival's mark on the family that the rival holds. -/
public noncomputable def Snapshot.gain (s : Snapshot n) (i j : Fin n)
    (holder : Equiv.Perm (Fin n)) : ℝ :=
  let k := holder.symm j
  s.round.bonus i k - s.prefixValue k i (rank s.order k j)

private theorem reserve_nonneg (s : Snapshot n) (i j k : Fin n) (g : ℕ) :
    0 ≤ reserve s i j k g := by
  unfold reserve
  split <;> positivity

private theorem reserve_sum_le (s : Snapshot n) (i j : Fin n) (holder : Equiv.Perm (Fin n))
    (offered : Fin n → ℕ) (received : ∀ k, rank s.order k (holder k) ≤ offered k) :
    ∑ k, reserve s i j k (offered k) ≤ s.gain i j holder + s.required i j offered := by
  let k := holder.symm j
  have rankLe : rank s.order k j ≤ offered k := by simpa [k] using received k
  have single : excess s i j k (offered k) ≤ ∑ t, excess s i j t (offered t) :=
    Finset.single_le_sum (f := fun t ↦ excess s i j t (offered t))
      (fun t _ ↦ le_max_right _ _) (Finset.mem_univ k)
  have pay : -s.gain i j holder ≤ excess s i j k (offered k) := by
    simp only [Snapshot.gain, excess, min_eq_right rankLe, neg_sub]
    exact le_max_left _ _
  have split : s.required i j offered =
      ∑ t, excess s i j t (offered t) + ∑ t, reserve s i j t (offered t) := by
    simp only [Snapshot.required, required, excess, reserve, Finset.sum_add_distrib]
  rw [split]
  linarith

/-- The required advantage covers any loss when this snapshot is frozen. -/
public theorem gain_add_required_nonneg (s : Snapshot n) (i j : Fin n)
    {holder : Equiv.Perm (Fin n)} {offered : Fin n → ℕ}
    (received : ∀ k, rank s.order k (holder k) ≤ offered k) :
    0 ≤ s.gain i j holder + s.required i j offered :=
  (Finset.sum_nonneg fun k _ ↦ reserve_nonneg s i j k (offered k)).trans
    (reserve_sum_le s i j holder offered received)

/-- Once a snapshot is frozen, its saved requirement covers any disadvantage in that
snapshot and releases the reserve for any chosen family. -/
public theorem reserve_le_gain_add_required (s : Snapshot n) (i j k : Fin n)
    (holder : Equiv.Perm (Fin n)) (offered : Fin n → ℕ)
    (received : ∀ t, rank s.order t (holder t) ≤ offered t) :
    (if rank s.order k j < offered k then max (s.round.bonus i k - s.prefixValue k i (offered k)) 0
      else 0) ≤ s.gain i j holder + s.required i j offered :=
  (Finset.single_le_sum (fun t _ ↦ reserve_nonneg s i j t _) (Finset.mem_univ k)).trans
    (reserve_sum_le s i j holder offered received)

/-- The chosen family gives a lead over each member of its group when the final snapshot is
frozen. A nonextractor's bonus must exceed all the family's strips by at least the stated lead. -/
public theorem lead_at_separation (s : Snapshot n) {families : Families n} {m : Move n}
    (legal : LegalMove s.order families m) (done : (s.order m.owner).length = m.offered)
    {i j : Fin n} (member : j ∈ m.owner :: s.order m.owner) {lead : ℝ}
    (large : lead ≤ s.round.bonus i m.owner - s.prefixValue m.owner i m.offered) :
    lead ≤ s.gain i j m.holder + s.required i j families.offered := by
  have le : rank s.order m.owner j ≤ m.offered := by
    rw [← done]
    exact Nat.le_of_lt_succ (List.idxOf_lt_length_of_mem member)
  rcases lt_or_eq_of_le le with old | last
  · have bound := reserve_le_gain_add_required s i j m.owner _ _ legal.holder_rank
    rw [← legal.offered_eq, ite_eq_left old] at bound
    exact large.trans ((le_max_left ..).trans bound)
  · have eq := legal.holder_eq_of_rank_eq done.ge last
    have hgain : lead ≤ s.gain i j m.holder := by
      simpa [Snapshot.gain, ← eq, legal.focus_rank] using large
    exact hgain.trans (le_add_of_nonneg_right (s.required_nonneg ..))

end EnvyFreeCake.GoLeft
