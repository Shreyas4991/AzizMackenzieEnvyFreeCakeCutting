/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.GoLeft.Holdings
public import Envyfreecakecutting.GoLeft.Payments
import all Envyfreecakecutting.GoLeft.Freeze
import all Envyfreecakecutting.GoLeft.Program
import all Envyfreecakecutting.GoLeft.Schedule
import all Envyfreecakecutting.GoLeft.WorkingSet

/-!
# Paying for one attachment

Earlier extractors receive shares of the strip pool. Later agents can keep their largest
remaining bonuses in the rounds that are frozen. Together these two choices preserve the
advantage required for every ordered pair of agents on the surviving rounds.
-/

namespace EnvyFreeCake.GoLeft

open Extraction

variable {n : ℕ}

private theorem mem_early {order : Fin n → List (Fin n)} {k i : Fin n} {l : ℕ}
    (hl : l ≤ (k :: order k).length) :
    i ∈ (participants order k).take l ↔ rank order k i < l := by
  rw [participants, List.take_append_of_le_length hl]
  by_cases mem : i ∈ k :: order k
  · exact List.mem_take_iff_idxOf_lt mem
  · rw [rank, List.idxOf_of_notMem mem]
    exact iff_of_false (fun h ↦ mem (List.mem_of_mem_take h)) (not_lt.mpr hl)

private theorem mem_late {order : Fin n → List (Fin n)} (distinct : DistinctOrders order)
    {k i : Fin n} {l : ℕ} (h : i ∉ (participants order k).take l) :
    i ∈ (participants order k).drop l := by
  have hm := (participants_perm order distinct k).mem_iff.mpr (List.mem_finRange i)
  change i ∈ participants order k at hm
  rw [← List.take_append_drop l (participants order k), List.mem_append] at hm
  exact hm.resolve_left h

private theorem prefix_succ (s : Snapshot n) (m : Move n) (i : Fin n)
    (pending : m.offered < (s.order m.owner).length) :
    s.prefixValue m.owner i (m.offered + 1) =
      s.prefixValue m.owner i m.offered + (s.pending m).value i := by
  have hl : m.offered < (s.strips m.owner).length := by simpa [Snapshot.order] using pending
  simp only [Snapshot.prefixValue, Snapshot.pending, List.take_add_one, List.getElem?_eq_getElem hl,
    Option.toList_some, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
    Option.map_some, Option.getD_some]

private theorem required_update (s : Snapshot n) (i j k : Fin n) (offered : Fin n → ℕ) :
    let req := GoLeft.required (s.prefixValue k i) (s.round.bonus i k) (rank s.order k j)
    s.required i j (Function.update offered k (offered k + 1)) - s.required i j offered =
      req (offered k + 1) - req (offered k) := by
  unfold Snapshot.required
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
    ← Finset.sum_erase_add _ (fun t ↦ GoLeft.required (s.prefixValue t i) (s.round.bonus i t)
      (rank s.order t j) (offered t)) (Finset.mem_univ k), Function.update_self]
  have eq := Finset.sum_congr (s₁ := Finset.univ.erase k) rfl (fun t ht ↦
    congrArg (GoLeft.required (s.prefixValue t i) (s.round.bonus i t) (rank s.order t j))
      (Function.update_of_ne (Finset.ne_of_mem_erase ht) (offered k + 1) offered))
  linarith

/-- Conditions on one family's bonus at the next strip. They follow from the marked prefix
for an extractor and from the large bonus for a nonextractor. -/
public theorem prefix_comparison {s : Snapshot n} (i k : Fin n) {g : ℕ}
    (mono : Monotone (s.prefixValue k i)) (pending : g < (s.order k).length)
    (mark : i ∈ k :: s.order k → s.prefixValue k i (rank s.order k i) = s.round.bonus i k)
    (large : i ∉ k :: s.order k → s.prefixValue k i (s.order k).length ≤ s.round.bonus i k) :
    (rank s.order k i ≤ g → s.round.bonus i k ≤ s.prefixValue k i g) ∧
    (g < rank s.order k i → s.prefixValue k i (g + 1) ≤ s.round.bonus i k) := by
  by_cases mem : i ∈ k :: s.order k
  · rw [← mark mem]
    exact ⟨fun h ↦ mono h, fun h ↦ mono h⟩
  · have eq : rank s.order k i = (s.order k).length + 1 := List.idxOf_of_notMem mem
    exact ⟨by omega, fun _ ↦ (mono pending).trans (large mem)⟩

/-- The extra advantage from sharing the pooled strips, as seen by the observer. Members
of the dividing group prefer their own share and receive at least one nth of the pool.
An outsider who receives nothing can lose at most the value of the entire pool. -/
public structure PoolAdvantage (n : ℕ) (observer rival : Prop) (pool gain : ℝ) : Prop where
  both : observer → rival → 0 ≤ gain
  neither : ¬observer → ¬rival → 0 ≤ gain
  observerOnly : observer → ¬rival → pool ≤ n * gain
  rivalOnly : ¬observer → rival → -pool ≤ gain

private theorem strip_le_remaining {s : Snapshot n} {m : Move n} {i : Fin n}
    (pending : m.offered < (s.order m.owner).length)
    (big : s.prefixValue m.owner i (m.offered + 1) ≤ s.round.bonus i m.owner) :
    (s.pending m).value i ≤ s.remainingBonus m i := by
  rw [Snapshot.remainingBonus, le_sub_iff_add_le', ← prefix_succ s m i pending]
  exact big

section

variable {order : Fin n → List (Fin n)} {families : Families n} {m : Move n}
    {xs : List (Snapshot n)} {i j : Fin n} {poolGain : ℝ} {delta : Snapshot n → ℝ}
    (distinct : DistinctOrders order) (legal : LegalMove order families m)
    (pending : m.offered < (order m.owner).length)
    (size : xs.length = families.workingSize) (same : ∀ s ∈ xs, s.order = order)
    (mono : ∀ s ∈ xs, Monotone (s.prefixValue m.owner i))
    (comparison : ∀ s ∈ xs,
      (rank order m.owner i ≤ m.offered →
        s.round.bonus i m.owner ≤ s.prefixValue m.owner i m.offered) ∧
      (m.offered < rank order m.owner i →
        s.prefixValue m.owner i (m.offered + 1) ≤ s.round.bonus i m.owner))
    (pool : PoolAdvantage n (rank order m.owner i ≤ m.offered) (rank order m.owner j ≤ m.offered)
      (((select order m xs).pooled.map fun s ↦ (s.pending m).value i).sum) poolGain)
    (delta_eq : ∀ s ∈ xs,
      let req := required (s.prefixValue m.owner i) (s.round.bonus i m.owner) (rank order m.owner j)
      delta s = req (m.offered + 1) - req m.offered)

include distinct legal pending size same mono comparison pool delta_eq

/-- An early observer's share of the pool covers the entire increase on kept rounds. -/
private theorem early_budget (early : rank order m.owner i ≤ m.offered) :
    ((select order m xs).keep.map delta).sum ≤ poolGain := by
  let sel := select order m xs
  let w (s : Snapshot n) := (s.pending m).value i
  let r := rank order m.owner j
  let g := m.offered
  have kmem := (select_keep_subperm order m xs).subset
  have dw s (hs : s ∈ xs) : s.prefixValue m.owner i (g + 1) =
      s.prefixValue m.owner i g + w s := prefix_succ s m i (same s hs ▸ pending)
  have size' : g + 1 ≤ (m.owner :: order m.owner).length := Nat.succ_le_succ pending.le
  have pays := select_payments order distinct families m legal xs size i
  have step s (hs : s ∈ xs) := required_step_early (r := r) (mono s hs)
      ((comparison s hs).1 early)
  by_cases hj : r ≤ g
  · apply le_trans _ (pool.both early hj)
    have h : ∀ s ∈ sel.keep, delta s ≤ 0 := fun s hs ↦ by
      rw [delta_eq s (kmem hs), step s (kmem hs), ite_eq_right (not_lt.mpr hj)]
      simp [r]
    simpa using List.sum_le_sum h
  · have del : (sel.keep.map delta).sum ≤ (sel.keep.map w).sum := List.sum_le_sum fun s hs ↦ by
      have h := kmem hs
      rw [delta_eq s h, step s h, ite_eq_left (lt_of_not_ge hj), dw s h]
      linarith
    have wp s (hs : s ∈ xs) : 0 ≤ w s := by linarith [dw s hs, mono s hs (Nat.le_succ g)]
    have paid := pays.2 ((mem_early size').mpr (Nat.lt_succ_of_le early)) wp
    exact del.trans (le_of_mul_le_mul_left (paid.trans (pool.observerOnly early hj))
      (by exact_mod_cast Nat.zero_lt_of_lt i.isLt : (0 : ℝ) < n))

/-- Against the current holder, a late observer uses frozen bonuses to cover both
the pooled strips and the increase on kept rounds. -/
private theorem current_budget (late : ¬ rank order m.owner i ≤ m.offered)
    (current : rank order m.owner j = m.offered) :
    let sel := select order m xs
    let credit (s : Snapshot n) := s.gain i j m.holder + s.required i j families.offered
    (sel.keep.map delta).sum ≤ (sel.frozen.map credit).sum + poolGain := by
  intro sel credit
  let w (s : Snapshot n) := (s.pending m).value i
  let remain (s : Snapshot n) := s.remainingBonus m i
  let g := m.offered
  have fmem := (select_frozen_subperm order m xs).subset
  have pmem := (select_pooled_subperm order m xs).subset
  have kmem := (select_keep_subperm order m xs).subset
  have size' : g + 1 ≤ (m.owner :: order m.owner).length := Nat.succ_le_succ pending.le
  have pays := select_payments order distinct families m legal xs size i
  have big s (hs : s ∈ xs) := (comparison s hs).2 (lt_of_not_ge late)
  have remLe s (hs : s ∈ xs) : w s ≤ remain s :=
    strip_le_remaining (same s hs ▸ pending) (big s hs)
  have loss : -(sel.pooled.map w).sum ≤ poolGain := pool.rivalOnly late current.le
  have held := legal.holder_eq_of_rank_eq pending.le current
  have boost s (hs : s ∈ xs) : remain s ≤ credit s := by
    have eq : s.gain i j m.holder = remain s := by
      simp only [Snapshot.gain, remain, Snapshot.remainingBonus, ← held,
        Equiv.symm_apply_apply, same s hs, legal.focus_rank]
    exact eq ▸ le_add_of_nonneg_right (s.required_nonneg ..)
  have rp s (hs : s ∈ xs) : 0 ≤ remain s := by
    exact (sub_nonneg.mpr ((mono s hs (Nat.le_succ g)).trans (big s hs)) :
      0 ≤ s.round.bonus i m.owner - s.prefixValue m.owner i g)
  have later := mem_late distinct
    (fun h ↦ late (Nat.le_of_lt_succ ((mem_early size').mp h)))
  have paid := pays.1 later rp
  change ((sel.pooled ++ sel.keep).map remain).sum ≤ (sel.frozen.map remain).sum at paid
  simp only [List.map_append, List.sum_append] at paid
  have f := List.sum_le_sum fun s hs ↦ boost s (fmem hs)
  have p := List.sum_le_sum fun s hs ↦ remLe s (pmem hs)
  have k : (sel.keep.map delta).sum ≤ (sel.keep.map remain).sum := by
    apply List.sum_le_sum
    intro s hs
    have h := kmem hs
    obtain ⟨zero, val⟩ := required_step_current_rival (mono s h) (big s h)
    rw [delta_eq s h, current, zero, sub_zero]
    change _ ≤ s.round.bonus i m.owner - s.prefixValue m.owner i g
    linarith [mono s h (Nat.le_succ g)]
  linarith

end

/-- For the actual discard choices, the frozen gains and the smaller group's share pay for
the change in required advantage for every ordered pair. -/
public theorem attachment_budget (order : Fin n → List (Fin n)) (distinct : DistinctOrders order)
    (families : Families n) (m : Move n) (legal : LegalMove order families m)
    (pending : m.offered < (order m.owner).length) (xs : List (Snapshot n))
    (size : xs.length = families.workingSize) (same : ∀ s ∈ xs, s.order = order)
    (i j : Fin n) (mono : ∀ s ∈ xs, Monotone (s.prefixValue m.owner i))
    (comparison : ∀ s ∈ xs,
      (rank order m.owner i ≤ m.offered →
        s.round.bonus i m.owner ≤ s.prefixValue m.owner i m.offered) ∧
      (m.offered < rank order m.owner i →
        s.prefixValue m.owner i (m.offered + 1) ≤ s.round.bonus i m.owner))
    (poolGain : ℝ)
    (pool : PoolAdvantage n (rank order m.owner i ≤ m.offered) (rank order m.owner j ≤ m.offered)
      (((select order m xs).pooled.map fun s ↦ (s.pending m).value i).sum) poolGain) :
    let sel := select order m xs
    let next := Function.update families.offered m.owner (m.offered + 1)
    let change (s : Snapshot n) := s.required i j next - s.required i j families.offered
    let credit (s : Snapshot n) := s.gain i j m.holder + s.required i j families.offered
    (sel.keep.map change).sum ≤ (sel.frozen.map credit).sum + (sel.pooled.map credit).sum +
      poolGain := by
  intro sel next delta credit
  let w (s : Snapshot n) := (s.pending m).value i
  let remain (s : Snapshot n) := s.remainingBonus m i
  let r := rank order m.owner j
  let g := m.offered
  have fmem := (select_frozen_subperm order m xs).subset
  have pmem := (select_pooled_subperm order m xs).subset
  have kmem := (select_keep_subperm order m xs).subset
  have reserveLe s (hs : s ∈ xs) :
      (if r < g then max (remain s) 0 else 0) ≤ credit s := by
    have hr k := same s hs ▸ legal.holder_rank k
    simpa only [same s hs, ← legal.offered_eq, r, g, remain, Snapshot.remainingBonus, credit]
      using reserve_le_gain_add_required s i j m.owner _ _ hr
  have pos s (hs : s ∈ xs) : 0 ≤ credit s :=
    gain_add_required_nonneg s i j (same s hs ▸ legal.holder_rank)
  have fpos : 0 ≤ (sel.frozen.map credit).sum := List.sum_nonneg (by
    simpa using (fun s hs ↦ pos s (fmem hs)))
  have ppos : 0 ≤ (sel.pooled.map credit).sum := List.sum_nonneg (by
    simpa using (fun s hs ↦ pos s (pmem hs)))
  have delta_eq s (hs : s ∈ xs) :
      let req := required (s.prefixValue m.owner i) (s.round.bonus i m.owner) r
      delta s = req (g + 1) - req g := by
    change s.required i j (Function.update families.offered m.owner (m.offered + 1)) - _ = _
    rw [legal.offered_eq, required_update, same s hs]
    simp only [g, r, legal.offered_eq]
  have noRise (h : ∀ s ∈ sel.keep, delta s ≤ 0) : (sel.keep.map delta).sum ≤ 0 := by
    simpa using List.sum_le_sum h
  by_cases early : rank order m.owner i ≤ g
  · have cover := early_budget distinct legal pending size same mono comparison pool delta_eq early
    exact cover.trans (le_add_of_nonneg_left (add_nonneg fpos ppos))
  have big s (hs : s ∈ xs) := (comparison s hs).2 (lt_of_not_ge early)
  rcases lt_trichotomy r g with old | current | later
  · have loss : -(sel.pooled.map w).sum ≤ poolGain := pool.rivalOnly early old.le
    have pay : (sel.pooled.map w).sum ≤ (sel.pooled.map credit).sum :=
      List.sum_le_sum fun s hs ↦
        (strip_le_remaining (same s (pmem hs) ▸ pending) (big s (pmem hs))).trans
          ((le_max_left ..).trans (by simpa [old] using reserveLe s (pmem hs)))
    have h := noRise fun s hs ↦ by
      rw [delta_eq s (kmem hs)]
      exact sub_nonpos.mpr (required_step_earlier_rival (mono s (kmem hs))
        (big s (kmem hs)) old).2
    linarith
  · exact (current_budget distinct legal pending size same mono comparison pool delta_eq early
      current).trans (add_le_add_left (le_add_of_nonneg_right ppos) _)
  · have h := noRise fun s hs ↦ by
      obtain ⟨old, new⟩ := required_step_both_late (mono s (kmem hs)) (big s (kmem hs)) later
      rw [delta_eq s (kmem hs), new, old, sub_zero]
    linarith [pool.neither early (not_le.mpr later)]

end EnvyFreeCake.GoLeft
