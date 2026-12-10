/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.GoLeft.Program
import all Envyfreecakecutting.GoLeft.Program

/-!
# Choosing which rounds to set aside

Each agent takes a prescribed number of their highest-scoring rounds. All rounds survive
in exactly one of the two output lists. Among the rounds set aside are that agent's own
choices, each scoring at least as highly as every round that survives all the selections.
-/

namespace EnvyFreeCake.GoLeft

variable {n : ℕ}

private theorem discard_perm (agents : List (Fin n)) (k : ℕ) (score : Fin n → Snapshot n → ℝ)
    (xs : List (Snapshot n)) :
    let (removed, keep) := discard agents k score xs
    (removed ++ keep).Perm xs := by
  induction agents generalizing xs with
  | nil => exact .refl _
  | cons i agents ih =>
    let ranked := xs.mergeSort fun x y ↦ decide (score i y ≤ score i x)
    have h := ih (ranked.drop k)
    rw [discard]
    change ((ranked.take k ++ (discard agents k score (ranked.drop k)).1) ++
      (discard agents k score (ranked.drop k)).2).Perm xs
    rw [List.append_assoc]
    apply (h.append_left _).trans
    rw [List.take_append_drop]
    exact List.mergeSort_perm xs _

private theorem discard_count (agents : List (Fin n)) (k : ℕ) (score : Fin n → Snapshot n → ℝ)
    (xs : List (Snapshot n))
    (enough : agents.length * k ≤ xs.length) :
    (discard agents k score xs).2.length = xs.length - agents.length * k := by
  induction agents generalizing xs with
  | nil => simp [discard]
  | cons i agents ih =>
    simp only [discard, List.length_cons, Nat.succ_mul] at enough ⊢
    rw [ih]
    · simp [Nat.sub_sub, Nat.add_comm]
    · simp; omega

public theorem discard_choices {agents : List (Fin n)} {k : ℕ} (score : Fin n → Snapshot n → ℝ)
    (xs : List (Snapshot n))
    (enough : agents.length * k ≤ xs.length) {agent : Fin n}
    (mem : agent ∈ agents) :
    let (removed, keep) := discard agents k score xs
    ∃ ys : List (Snapshot n), ys.Sublist removed ∧ ys.length = k ∧
      ∀ x ∈ ys, ∀ y ∈ keep, score agent y ≤ score agent x := by
  induction agents generalizing xs with
  | nil => simp at mem
  | cons i agents ih =>
    let rank x y := decide (score i y ≤ score i x)
    let ranked := xs.mergeSort rank
    let tail := ranked.drop k
    have le : k ≤ xs.length := by simp only [List.length_cons, Nat.succ_mul] at enough; omega
    have htail : agents.length * k ≤ tail.length := by
      simp only [tail, ranked, List.length_drop, List.length_mergeSort]
      simp only [List.length_cons, Nat.succ_mul] at enough
      omega
    rw [discard]
    change ∃ ys : List (Snapshot n), ys.Sublist (ranked.take k ++ (discard agents k score tail).1) ∧
      ys.length = k ∧
      ∀ x ∈ ys, ∀ y ∈ (discard agents k score tail).2, score agent y ≤ score agent x
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨ranked.take k, List.sublist_append_left .., by simp [ranked, le], ?_⟩
      intro x hx y hy
      have hy' : y ∈ tail := (discard_perm agents k score tail).mem_iff.mp
        (List.mem_append_right _ hy)
      have sorted : ranked.Pairwise fun x y ↦ score agent y ≤ score agent x := by
        simpa [ranked, rank] using List.pairwise_mergeSort
          (le := rank) (fun _ _ _ a b ↦ decide_eq_true
            ((of_decide_eq_true b).trans (of_decide_eq_true a)))
          (fun x y ↦ by simpa [rank] using le_total (score agent y) (score agent x)) xs
      rw [← List.take_append_drop k ranked, List.pairwise_append] at sorted
      exact sorted.2.2 _ hx _ hy'
    · obtain ⟨ys, sub, len, vals⟩ := ih tail htail mem
      exact ⟨ys, sub.trans (List.sublist_append_right ..), len, vals⟩

private theorem sum_sublist_le {α : Type} (f : α → ℝ) {xs ys : List α} (h : xs.Sublist ys)
    (nonneg : ∀ x ∈ ys, 0 ≤ f x) : (xs.map f).sum ≤ (ys.map f).sum := by
  induction h with
  | slnil => rfl
  | cons x _ ih =>
    exact (ih (fun y hy ↦ nonneg y (List.mem_cons_of_mem _ hy))).trans
      (le_add_of_nonneg_left (nonneg x List.mem_cons_self))
  | cons_cons x _ ih =>
    exact add_le_add_right (ih (fun y hy ↦ nonneg y (List.mem_cons_of_mem _ hy))) _

private theorem sum_le_of_ranked {α : Type} {xs ys : List α} (f : α → ℝ) (multiple : ℕ)
    (enough : multiple * ys.length ≤ xs.length) (nonneg : ∀ x ∈ xs, 0 ≤ f x)
    (better : ∀ x ∈ xs, ∀ y ∈ ys, f y ≤ f x) :
    multiple * (ys.map f).sum ≤ (xs.map f).sum := by
  classical
  by_cases empty : ys = []
  · subst ys
    simpa using List.sum_nonneg (by simpa using nonneg : ∀ z ∈ xs.map f, 0 ≤ z)
  obtain ⟨y, hy, max⟩ := ys.toFinset.exists_max_image f (by simpa using empty)
  have lower x hx := better x hx y (List.mem_toFinset.mp hy)
  by_cases positive : 0 ≤ f y
  · have top := List.sum_le_length_nsmul (ys.map f) (f y) (by
      simpa using fun z hz ↦ max z (List.mem_toFinset.mpr hz))
    have bottom := List.length_nsmul_le_sum (xs.map f) (f y) (by simpa using lower)
    simp only [List.length_map, nsmul_eq_mul] at top bottom
    have counts : (multiple : ℝ) * ys.length ≤ xs.length := by exact_mod_cast enough
    exact (mul_le_mul_of_nonneg_left top (Nat.cast_nonneg _)).trans
      (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right counts positive).trans bottom)
  · have top : (ys.map f).sum ≤ 0 := by
      simpa using List.sum_le_length_nsmul (ys.map f) 0 (by
        simpa using fun z hz ↦ (max z (List.mem_toFinset.mpr hz)).trans (le_of_not_ge positive))
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) top).trans
      (List.sum_nonneg (by simpa using nonneg))

/-- If the agent removed at least m rounds per survivor, the set-aside rounds are worth
at least m times the surviving score in that agent's valuation. -/
public theorem discard_score_le (agents : List (Fin n)) (k m : ℕ)
    (score : Fin n → Snapshot n → ℝ) (xs : List (Snapshot n))
    (enough : agents.length * k ≤ xs.length)
    {agent : Fin n} (mem : agent ∈ agents) (nonneg : ∀ x ∈ xs, 0 ≤ score agent x)
    (count : m * (discard agents k score xs).2.length ≤ k) :
    m * ((discard agents k score xs).2.map (score agent)).sum ≤
      ((discard agents k score xs).1.map (score agent)).sum := by
  obtain ⟨ys, sub, len, vals⟩ := discard_choices score xs enough mem
  have pos x (hx : x ∈ (discard agents k score xs).1) := nonneg x
    ((discard_perm agents k score xs).mem_iff.mp (List.mem_append_left _ hx))
  exact (sum_le_of_ranked _ m (count.trans_eq len.symm)
    (fun x hx ↦ pos x (sub.subset hx)) vals).trans
    (sum_sublist_le _ sub pos)

end EnvyFreeCake.GoLeft
