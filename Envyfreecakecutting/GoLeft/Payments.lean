/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.GoLeft.WorkingSet
public import Envyfreecakecutting.GoLeft.Discards
import all Envyfreecakecutting.GoLeft.WorkingSet
import all Envyfreecakecutting.GoLeft.Discards
import all Envyfreecakecutting.GoLeft.Program

/-!
# What each discard phase pays for

An agent whose mark comes later can reserve at least as much remaining bonus as is left in
all other rounds. An earlier agent can put strips worth at least n times the surviving strips
into the shared pool. The comparisons below concern the rounds actually selected by GoLeft.
-/

namespace EnvyFreeCake.GoLeft

variable {n : ℕ}

public theorem select_perm (order : Fin n → List (Fin n)) (m : Move n)
    (rounds : List (Snapshot n)) :
    let sel := select order m rounds
    (sel.frozen ++ sel.pooled ++ sel.keep).Perm rounds := by
  dsimp only [select]
  rw [List.append_assoc]
  exact ((discard_perm ..).append_left _).trans (discard_perm ..)

public theorem select_frozen_subperm (order : Fin n → List (Fin n)) (m : Move n)
    (xs : List (Snapshot n)) : (select order m xs).frozen.Subperm xs :=
  ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).subperm.trans
    (select_perm order m xs).subperm

public theorem select_keep_subperm (order : Fin n → List (Fin n)) (m : Move n)
    (xs : List (Snapshot n)) : (select order m xs).keep.Subperm xs :=
  (List.sublist_append_right _ _).subperm.trans (select_perm order m xs).subperm

public theorem select_pooled_subperm (order : Fin n → List (Fin n)) (m : Move n)
    (xs : List (Snapshot n)) : (select order m xs).pooled.Subperm xs :=
  ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).subperm.trans
    (select_perm order m xs).subperm

private theorem discard_keeps_nonneg {xs : List (Snapshot n)} (agents : List (Fin n)) (k : ℕ)
    (score : Fin n → Snapshot n → ℝ) {v : Snapshot n → ℝ} (pos : ∀ s ∈ xs, 0 ≤ v s) :
    ∀ s ∈ (discard agents k score xs).2, 0 ≤ v s := fun s hs ↦
  pos s ((discard_perm ..).mem_iff.mp (List.mem_append_right _ hs))

/-- The selected sets pay both guarantees. Scores on the two sides are compared only for
agents who took part in the corresponding choice. -/
public theorem select_payments (order : Fin n → List (Fin n)) (distinct : DistinctOrders order)
    (families : Families n) (m : Move n) (legal : LegalMove order families m)
    (xs : List (Snapshot n)) (size : xs.length = families.workingSize) (agent : Fin n) :
    let sel := select order m xs
    let agents := participants order m.owner
    let bonus (s : Snapshot n) := s.remainingBonus m agent
    let strip (s : Snapshot n) := (s.pending m).value agent
    (agent ∈ agents.drop (m.offered + 1) → (∀ s ∈ xs, 0 ≤ bonus s) →
      ((sel.pooled ++ sel.keep).map bonus).sum ≤ (sel.frozen.map bonus).sum) ∧
    (agent ∈ agents.take (m.offered + 1) → (∀ s ∈ xs, 0 ≤ strip s) →
      n * (sel.keep.map strip).sum ≤ (sel.pooled.map strip).sum) := by
  let next : Families n := ⟨m.holder, Function.update families.offered m.owner (m.offered + 1)⟩
  let l := m.offered + 1
  let r := n - l
  let c := next.workingSize
  let agents := participants order m.owner
  have length : agents.length = n := length_participants distinct _
  have live := legal.unfinished
  have hl : l ≤ n := by dsimp [l]; omega
  have hn : n - m.offered = r + 1 := by dsimp [r, l]; omega
  have sz : xs.length = (r + 1) * ((l * n + 1) * c) := by
    simpa [next, l, c, hn, Nat.mul_assoc] using size.trans (workingSize_step families m legal)
  let score i (s : Snapshot n) := s.remainingBonus m i
  let value i (s : Snapshot n) := (s.pending m).value i
  let k := xs.length / (r + 1)
  let first := discard (agents.drop l) k score xs
  have k₁ : k = (l * n + 1) * c := by simp [k, sz]
  have budget₁ : (agents.drop l).length * k ≤ xs.length := by
    rw [sz, List.length_drop, length]
    exact k₁ ▸ Nat.mul_le_mul_right _ (Nat.le_succ r)
  have length₁ : first.2.length = k := by
    change (discard _ _ _ _).2.length = _
    rw [discard_count _ _ _ _ budget₁, List.length_drop, length, sz, k₁]
    change (r + 1) * _ - r * _ = _
    simp [Nat.add_mul]
  let q := first.2.length * n / (l * n + 1)
  let second := discard (agents.take l) q value first.2
  have k₂ : q = n * c := by simp [q, length₁, k₁, Nat.mul_comm n c, Nat.mul_assoc]
  have budget₂ : (agents.take l).length * q ≤ first.2.length := by
    rw [length₁, k₁, k₂, List.length_take, length, min_eq_left hl, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have length₂ : second.2.length = c := select_keep_length order distinct families m legal xs size
  constructor
  · intro hm pos
    have pay := discard_score_le (agents.drop l) k 1 score xs budget₁ hm pos
      (by simpa using length₁.le)
    have eq := ((discard_perm (agents.take l) q value first.2).map (score agent)).sum_eq
    change ((second.1 ++ second.2).map (score agent)).sum ≤ (first.1.map (score agent)).sum
    exact eq.trans_le (by simpa [first] using pay)
  · intro hm pos
    exact discard_score_le (agents.take l) q n value first.2 budget₂ hm
      (discard_keeps_nonneg _ _ _ pos) (by change n * second.2.length ≤ q; rw [length₂, k₂])

end EnvyFreeCake.GoLeft
