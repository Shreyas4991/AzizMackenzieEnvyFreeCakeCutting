/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.GoLeft.Holders
public import Envyfreecakecutting.GoLeft.Program
import all Envyfreecakecutting.GoLeft.Holders
import all Envyfreecakecutting.GoLeft.Discards
import all Envyfreecakecutting.GoLeft.Program

/-!
# Keeping enough matching rounds for every attachment

The starting count contains a factor for each possible attachment to each family. An
attachment uses its factor exactly once. Dividing by the two factors gives the number of
rounds left after the two selection phases, so at least one round survives until separation.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms

variable {n : ℕ}

private def familySize (n g : ℕ) : ℕ :=
  (((List.range (n - 1)).drop g).map (fun k ↦ (n - k) * ((k + 1) * n + 1))).prod

/-- Number of rounds still needed with the indicated number of offered strips on each family. -/
public def Families.workingSize (s : Families n) : ℕ := ∏ k, familySize n (s.offered k)

public theorem Families.workingSize_pos (s : Families n) : 0 < s.workingSize := by
  apply Finset.prod_pos
  intro k _
  apply List.prod_pos
  intro x hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  have h := List.mem_range.mp (List.mem_of_mem_drop hg)
  exact Nat.mul_pos (Nat.sub_pos_of_lt (by omega)) (Nat.succ_pos _)

@[simp] public theorem workingSize_initial :
    (⟨Equiv.refl _, fun _ ↦ 0⟩ : Families n).workingSize = workingSize n := by
  simp only [Families.workingSize, familySize, workingSize, List.drop_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
  congr 1

private theorem familySize_step {g : ℕ} (h : g < n - 1) : familySize n g =
    (n - g) * ((g + 1) * n + 1) * familySize n (g + 1) := by
  have lt : g < (List.range (n - 1)).length := by simpa using h
  unfold familySize
  rw [List.drop_eq_getElem_cons lt]
  simp

private theorem workingSize_step (s : Families n) (m : Move n) {order : Fin n → List (Fin n)}
    (h : LegalMove order s m) :
    let next : Families n := ⟨m.holder, Function.update s.offered m.owner (m.offered + 1)⟩
    s.workingSize = (n - m.offered) * ((m.offered + 1) * n + 1) * next.workingSize := by
  unfold Families.workingSize
  dsimp only
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ m.owner),
    ← Finset.prod_erase_mul _ (fun k ↦ familySize n (Function.update s.offered m.owner
        (m.offered + 1) k)) (Finset.mem_univ m.owner), Function.update_self, ← h.offered_eq,
    familySize_step h.unfinished]
  have hrest := Finset.prod_congr (s₁ := Finset.univ.erase m.owner) rfl
    (fun k hk ↦ congrArg (familySize n) (Function.update_of_ne (Finset.ne_of_mem_erase hk)
      (m.offered + 1) s.offered))
  rw [hrest]
  ac_rfl

public theorem participants_perm (order : Fin n → List (Fin n)) (distinct : DistinctOrders order)
    (k : Fin n) : (participants order k).Perm (List.finRange n) := by
  unfold participants
  apply (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange n)).mpr
  · intro i
    simp only [List.mem_append, List.mem_finRange, iff_true]
    by_cases h : i ∈ k :: order k
    · exact Or.inl h
    · exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using h⟩)
  · rw [List.nodup_append]
    refine ⟨distinct k, (List.nodup_finRange n).filter _, ?_⟩
    rintro i hi _ mem rfl
    simpa [hi] using (List.mem_filter.mp mem).2

@[simp] public theorem length_participants {order : Fin n → List (Fin n)}
    (distinct : DistinctOrders order) (owner : Fin n) : (participants order owner).length = n :=
  (participants_perm order distinct owner).length_eq.trans List.length_finRange

@[simp] public theorem nodup_participants {order : Fin n → List (Fin n)}
    (distinct : DistinctOrders order) (owner : Fin n) : (participants order owner).Nodup :=
  (participants_perm order distinct owner).nodup_iff.mpr (List.nodup_finRange n)

/-- Both discard phases leave exactly the reserved number of rounds for the next move. -/
public theorem select_keep_length
    (order : Fin n → List (Fin n)) (distinct : DistinctOrders order) (s : Families n) (m : Move n)
    (h : LegalMove order s m) (rounds : List (Snapshot n))
    (size : rounds.length = s.workingSize) :
    let next : Families n := ⟨m.holder, Function.update s.offered m.owner (m.offered + 1)⟩
    (select order m rounds).keep.length = next.workingSize := by
  let next : Families n := ⟨m.holder, Function.update s.offered m.owner (m.offered + 1)⟩
  let l := m.offered + 1
  let rest := n - l
  let count := next.workingSize
  have live := h.unfinished
  have hl : l ≤ n := by dsimp [l]; omega
  have hn : n - m.offered = rest + 1 := by dsimp [rest, l]; omega
  have size' : rounds.length = (rest + 1) * ((l * n + 1) * count) := by
    simpa [next, l, count, hn, Nat.mul_assoc] using size.trans (workingSize_step s m h)
  let agents := participants order m.owner
  have length : agents.length = n := length_participants distinct _
  let score i (snap : Snapshot n) := snap.remainingBonus m i
  let keep := (discard (agents.drop l) (rounds.length / (rest + 1)) score rounds).2
  have k₁ : rounds.length / (rest + 1) = (l * n + 1) * count := by simp [size']
  have len₁ : (agents.drop l).length = rest := by simp [length, rest]
  have first : keep.length = (l * n + 1) * count := by
    change (discard _ _ _ _).2.length = _
    rw [discard_count, len₁, k₁, size', Nat.add_mul]
    · simp
    · rw [len₁, k₁, size']; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have k₂ : keep.length * n / (l * n + 1) = n * count := by
    rw [first, Nat.mul_comm n count, Nat.mul_assoc]
    simp
  have len₂ : (agents.take l).length = l := by simp [length, hl]
  simp only [select, participants]
  change (discard (agents.take l) (keep.length * n / (l * n + 1)) _ keep).2.length = count
  rw [discard_count, len₂, k₂, first, Nat.add_mul, Nat.mul_assoc]
  · simp
  · rw [len₂, k₂, first, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end EnvyFreeCake.GoLeft
