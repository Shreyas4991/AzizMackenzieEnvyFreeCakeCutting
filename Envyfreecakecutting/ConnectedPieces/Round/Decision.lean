/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Keeping an old piece or accepting an offer

An unassigned agent compares an offer with their target. A holder compares it with both the
target and their current piece. The cutter accepts the designated whole piece at equality.
All other agents keep their previous position on ties.
-/

namespace EnvyFreeCake.ConnectedPieces

variable {α P : Type}

/-- An unassigned agent compares pieces with the target. A holder compares them with their own
piece. -/
public def benchmark (value : α → P → ℝ) (target : α → ℝ) (old : α → Option P) (i : α) : ℝ :=
  match old i with
  | none => target i
  | some p => value i p

/-- Holders meet their targets and weakly prefer their own pieces to all held pieces.
An agent without a piece values every held piece at most at their target. -/
public structure Fair (value : α → P → ℝ) (target : α → ℝ) (old : α → Option P) : Prop where
  meets : ∀ i p, old i = some p → target i ≤ value i p
  prefers : ∀ i j p, old j = some p → value i p ≤ benchmark value target old i

/-- A waiting agent values every held piece at most at their target. -/
public theorem Fair.le_target_of_unassigned {value : α → P → ℝ} {target : α → ℝ}
    {old : α → Option P}
    (h : Fair value target old) {i j p} (hi : old i = none) (hj : old j = some p) :
    value i p ≤ target i := by simpa [benchmark, hi] using h.prefers i j p hj

/-- A holder weakly prefers their own piece to every other held piece. -/
public theorem Fair.le_own {value : α → P → ℝ} {target : α → ℝ} {old : α → Option P}
    (h : Fair value target old) {i j p q} (hi : old i = some p) (hj : old j = some q) :
    value i q ≤ value i p := by simpa [benchmark, hi] using h.prefers i j q hj

variable [DecidableEq α]

/-- Decide whether to take the offered piece in this round. -/
public noncomputable def accepts (agent : α) (value : α → P → ℝ) (target : α → ℝ)
    (old : α → Option P) (offer : α → P) (i : α) : Bool :=
  decide (i = agent ∨ max (target i) (benchmark value target old i) < value i (offer i))

/-- The single piece each agent holds after all keep-or-return decisions. -/
public def update (take : α → Bool) (old : α → Option P) (offer : α → P) (i : α) : Option P :=
  if take i then some (offer i) else old i

@[simp] public theorem accepts_agent (agent : α) (value : α → P → ℝ) (target : α → ℝ)
    (old : α → Option P) (offer : α → P) : accepts agent value target old offer agent = true := by
  simp [accepts]

public theorem Fair.after_offers {value : α → P → ℝ} {target : α → ℝ} {old : α → Option P}
    (h : Fair value target old) (agent : α) (offer : α → P) (free : old agent = none)
    (whole : value agent (offer agent) = target agent)
    (ef : ∀ i j, value i (offer j) ≤ value i (offer i)) :
    Fair value target (update (accepts agent value target old offer) old offer) := by
  let take := accepts agent value target old offer
  have lower i : target i ≤ benchmark value target old i := by
    cases e : old i with
    | none => simp [benchmark, e]
    | some p => simpa [benchmark, e] using h.meets i p e
  have test i : take i = true ↔ i = agent ∨ benchmark value target old i < value i (offer i) := by
    simp [take, accepts, max_eq_right (lower i)]
  have score i : benchmark value target (update take old offer) i =
      max (benchmark value target old i) (value i (offer i)) := by
    cases e : take i with
    | true =>
      rcases (test i).mp e with rfl | better
      · simp [update, benchmark, e, free, whole]
      · rw [max_eq_right better.le]
        simp [benchmark, update, e]
    | false =>
      have le : value i (offer i) ≤ benchmark value target old i := by
        by_contra! better
        exact Bool.noConfusion (e.symm.trans ((test i).2 (Or.inr better)))
      rw [max_eq_left le]
      simp only [benchmark, update, e, Bool.false_eq_true, ite_false]
  constructor
  · intro i p hp
    change update take old offer i = some p at hp
    cases e : take i with
    | false => exact h.meets i p (by simpa [update, e] using hp)
    | true =>
      obtain rfl : offer i = p := by simpa [update, e] using hp
      rcases (test i).mp e with rfl | better
      · exact whole.ge
      · exact (lower i).trans better.le
  · intro i j p hp
    change _ ≤ benchmark value target (update take old offer) i
    rw [score]
    change update take old offer j = some p at hp
    cases e : take j with
    | true =>
      obtain rfl : offer j = p := by simpa [update, e] using hp
      exact le_max_of_le_right (ef i j)
    | false => exact le_max_of_le_left (h.prefers i j p (by simpa [update, e] using hp))

end EnvyFreeCake.ConnectedPieces
