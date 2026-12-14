/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.GoLeft.Program
import all Envyfreecakecutting.GoLeft.Program

/-!
# Finding enough matching rounds

A family's strip order can be recorded in n − 1 slots, each containing an agent or an empty
entry. This bounds the number of different patterns. The pigeonhole principle then gives a
large enough collection of matching rounds without any valuation queries.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms Extraction

variable {tape : List UnitI}

variable {n : ℕ}

private def pattern (s : Snapshot n) (i : Fin n) (j : Fin (n - 1)) : Option (Fin n) :=
  (s.order i)[j.val]?

private theorem pattern_eq_iff {s t : Snapshot n}
    (hs : ∀ i, (s.order i).length ≤ n - 1) (ht : ∀ i, (t.order i).length ≤ n - 1) :
    pattern s = pattern t ↔ ∀ i, s.order i = t.order i := by
  constructor
  · intro eq i
    apply List.ext_getElem?'
    intro k hk
    have hk' : k < n - 1 := hk.trans_le (max_le (hs i) (ht i))
    exact congrFun (congrFun eq i) ⟨k, hk'⟩
  · intro eq
    funext i j
    simp [pattern, eq]

private theorem large_class {α β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (key : α → β) (xs : List α) {k : ℕ} (hk : 0 < k)
    (enough : Fintype.card β * k ≤ xs.length) :
    ∃ x ∈ xs, k ≤ (xs.filter fun y ↦ decide (key x = key y)).length := by
  have sum : ∑ _ : β, k ≤ ∑ b : β, ((xs : Multiset α).map key).count b := by
    rw [Multiset.sum_count_eq_card (fun _ _ ↦ Finset.mem_univ _)]
    simpa using enough
  obtain ⟨b, _, hb⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty sum
  rw [Multiset.count_map] at hb
  change k ≤ (xs.filter fun x ↦ decide (b = key x)).length at hb
  obtain ⟨x, hx⟩ := List.length_pos_iff_exists_mem.mp (hk.trans_le hb)
  obtain ⟨mem, eq⟩ := List.mem_filter.mp hx
  exact ⟨x, mem, (of_decide_eq_true eq) ▸ hb⟩

private theorem matching_exists (rounds : List (Snapshot n))
    (lengths : ∀ s ∈ rounds, ∀ i, (s.order i).length ≤ n - 1)
    (enough : (n + 1) ^ ((n - 1) * n) * workingSize n ≤ rounds.length) :
    ∃ s ∈ rounds, workingSize n ≤
      (rounds.filter fun t ↦ decide (∀ i, s.order i = t.order i)).length := by
  have hk : 0 < workingSize n := by
    apply Finset.prod_pos
    intro g hg
    apply pow_pos
    exact Nat.mul_pos (Nat.sub_pos_of_lt (by simp only [Finset.mem_range] at hg; omega))
      (Nat.succ_pos _)
  have card : Fintype.card (Fin n → Fin (n - 1) → Option (Fin n)) =
      (n + 1) ^ ((n - 1) * n) := by simp [pow_mul]
  obtain ⟨s, hs, h⟩ := large_class pattern rounds hk (card ▸ enough)
  refine ⟨s, hs, ?_⟩
  convert h using 2
  apply List.filter_congr
  intro t ht
  simp [pattern_eq_iff (lengths _ hs) (lengths _ ht)]

/-- On sufficiently many valid snapshots the actual program returns a nonempty proper group. -/
public theorem run_returns_group {α : Type} (a : AllocInstance α UnitI) (share : Share n α)
    (rounds : List (Snapshot n)) (rest : Piece n)
    (short : ∀ s ∈ rounds, ∃ i, (s.order i).length < n - 1)
    (lengths : ∀ s ∈ rounds, ∀ i, (s.order i).length ≤ n - 1)
    (enough : (n + 1) ^ ((n - 1) * n) * workingSize n ≤ rounds.length) :
    ∃ group d, Value[a, tape, run share rounds rest] = some (group, d) ∧ group.Nonempty ∧
      group ≠ Finset.univ := by
  obtain ⟨x, hx, hc⟩ := matching_exists rounds lengths enough
  simp only [run]
  split
  · rename_i h
    exact False.elim (List.find?_eq_none.mp h _ hx (decide_eq_true hc))
  · rename_i s h
    obtain ⟨plan, hp, _, ne, proper, _⟩ := schedule_spec s.order
      (short _ (List.mem_of_find?_eq_some h))
    simp only [hp, Replay.eval_bind, Replay.eval_pure, Option.some.injEq, Prod.mk.injEq]
    exact ⟨_, _, ⟨rfl, rfl⟩, ne, proper⟩

end EnvyFreeCake.GoLeft
