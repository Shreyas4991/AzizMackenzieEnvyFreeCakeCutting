/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Main.Complexity
import all Envyfreecakecutting.Main.Complexity
import all Envyfreecakecutting.SubCore.Recursive.Complexity
import all Envyfreecakecutting.Extraction.Loop.Complexity
import all Envyfreecakecutting.Extraction.Loop.Preparation
import all Envyfreecakecutting.Extraction.Bounds
import all Envyfreecakecutting.GoLeft.Program

/-!
# A closed query bound for Main

We count marks and evaluations together. A single power of the original group size
bounds both the number of saved rounds and the cost of one Core call in every subgroup.
Each level of recursion increases the exponent by a bounded amount.
-/

namespace EnvyFreeCake.Main

open Algolean.Algorithms Extraction Extraction.Loop GoLeft

private def total (c : RWCosts) := c.evals + c.marks

@[simp] private theorem total_add (c d : RWCosts) : total (c + d) = total c + total d := by
  change c.evals + d.evals + (c.marks + d.marks) = c.evals + c.marks + (d.evals + d.marks)
  omega

@[simp] private theorem total_smul (n : ℕ) (c : RWCosts) : total (n • c) = n * total c :=
  (Nat.mul_add n c.evals c.marks).symm

variable {n d i j a b : ℕ}

private theorem workingSize_le (hn : 2 ≤ n) : workingSize n ≤ ((n ^ 3) ^ n) ^ (n - 1) := by
  unfold workingSize
  calc
    _ ≤ ∏ _g ∈ Finset.range (n - 1), (n ^ 3) ^ n := by
      apply Finset.prod_le_prod
      intro g hg
      rw [Finset.mem_range] at hg
      have h : (g + 1) * n + 1 ≤ n ^ 2 := by
        nlinarith [Nat.mul_le_mul_right n (show g + 2 ≤ n by omega)]
      rw [show n ^ 3 = n * n ^ 2 by ring]
      gcongr
      exact Nat.sub_le ..
    _ = _ := by simp

private theorem snapshotCount_le (hn : 2 ≤ n) : snapshotCount n ≤ n ^ (5 * n ^ 2) := by
  have h : n + 1 ≤ n ^ 2 := by nlinarith
  unfold snapshotCount
  calc
    _ ≤ (n ^ 2) ^ (n * n) * ((n ^ 3) ^ n) ^ n := by
      apply Nat.mul_le_mul _ ((workingSize_le hn).trans _)
      · gcongr <;> omega
      · gcongr; omega
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf

private theorem coreCost_le (hn : 2 ≤ n) : total (coreCost n) ≤ n ^ (5 * n ^ 2) := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < n)
    (show 2 * (n + 1) ≤ 5 * n ^ 2 by nlinarith))
  rw [pow_mul]
  have h := Core.queryBound_add_one_le (show 0 < n by omega)
  simp only [total, coreCost, add_mul, one_mul] at h ⊢
  omega

private theorem mul_pow_le (h : a ≤ d ^ i) (k : b ≤ d ^ j) : a * b ≤ d ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul h k

private theorem add_pow_le (hd : 2 ≤ d) (h : a ≤ d ^ i) (k : b ≤ d ^ j) :
    a + b ≤ d ^ (max i j + 1) := by
  rw [pow_succ]
  calc
    _ ≤ d ^ max i j + d ^ max i j :=
      Nat.add_le_add (h.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
        (k.trans (Nat.pow_le_pow_right (by omega) (le_max_right ..)))
    _ ≤ _ := by rw [← mul_two]; gcongr

/-- Charge one level, including all its calls on smaller groups. -/
private theorem step_le (hn : 2 ≤ n) (hd : n ^ (5 * n ^ 2) ≤ d)
    {c : RWCosts} (hc : total c ≤ d ^ i) :
    total (separationCost n c + (c + c)) ≤ d ^ (i + 20) := by
  have nd : n ≤ d := (Nat.le_self_pow (by positivity) n).trans hd
  have two := hn.trans nd
  have agents : n ≤ d ^ 1 := by simpa
  have others : n - 1 ≤ d ^ 1 := (Nat.sub_le ..).trans agents
  have pair : 2 ≤ d ^ 1 := by simpa
  have one : 1 ≤ d ^ 1 := by omega
  have core : total (coreCost n) ≤ d ^ 1 := by simpa using (coreCost_le hn).trans hd
  have rounds : snapshotCount n ≤ d ^ 1 := by simpa using (snapshotCount_le hn).trans hd
  have awards := mul_pow_le rounds agents
  have strips := mul_pow_le awards others
  have block := mul_pow_le agents
    (add_pow_le two (mul_pow_le agents agents) (mul_pow_le pair strips))
  have visit := add_pow_le two (mul_pow_le strips (add_pow_le two agents one))
    (mul_pow_le (mul_pow_le pair (mul_pow_le agents block)) core)
  have visits := add_pow_le two (mul_pow_le pair (mul_pow_le awards agents)) one
  have prep := add_pow_le two (mul_pow_le rounds core) (mul_pow_le visits visit)
  have pools := mul_pow_le (mul_pow_le agents others) hc
  have sweep := mul_pow_le (mul_pow_le agents (mul_pow_le pair block)) core
  have sep := add_pow_le two prep (add_pow_le two pools sweep)
  simp only [separationCost, visitCost, blockLength, total_add, total_smul, pow_two]
  exact (add_pow_le two sep (add_pow_le two hc hc)).trans (Nat.pow_le_pow_right (by omega)
    (by omega))

private theorem bound_le {m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    total (bound m) ≤ (n ^ (5 * n ^ 2)) ^ (20 * m) := by
  have hd {l : ℕ} (h : 2 ≤ l) (hln : l ≤ n) : l ^ (5 * l ^ 2) ≤ n ^ (5 * n ^ 2) := by
    gcongr; omega
  induction m, hm using Nat.le_induction with
  | base =>
    rw [bound_two]
    exact ((coreCost_le le_rfl).trans (hd le_rfl hmn)).trans (Nat.le_self_pow (by decide) _)
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm 2] at *
    rw [bound_add_three, Nat.mul_succ]
    exact step_le (by omega) (hd (by omega) hmn) (ih (by omega))

/-- The budget including initialization is bounded by a power with a cubic exponent. -/
public theorem queryBound_le_cubic (n : ℕ) :
    n + (bound n).evals + (bound n).marks ≤ n ^ (5 * n ^ 2 * (20 * n + 1)) := by
  by_cases hn : 2 ≤ n
  · have hd : n ≤ n ^ (5 * n ^ 2) := Nat.le_self_pow (by positivity) _
    have hx := hd.trans (Nat.le_self_pow (show 20 * n ≠ 0 by positivity) _)
    have h := add_pow_le (hn.trans hd) hx (bound_le hn le_rfl)
    rw [max_self, ← pow_mul] at h
    rw [add_assoc]
    exact h
  interval_cases n <;> simp

private theorem exponent_le (hn : 3 ≤ n) :
    5 * n ^ 2 * (20 * n + 1) ≤ n ^ (n ^ n) := by
  have h : 3 ^ 3 ≤ n ^ n := by gcongr; omega
  calc
    _ ≤ 5 * n ^ 2 * (21 * n) := by gcongr; omega
    _ = 105 * n ^ 3 := by ring
    _ ≤ n ^ 5 * n ^ 3 := by
      exact Nat.mul_le_mul_right _ (le_trans (by decide : 105 ≤ 3 ^ 5) (by gcongr))
    _ = n ^ (5 + 3) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- Even three nested powers suffice for the recursive budget. -/
public theorem queryBound_le_three (n : ℕ) :
    n + (bound n).evals + (bound n).marks ≤ n ^ (n ^ (n ^ n)) := by
  match n with
  | 0 | 1 => simp
  | 2 =>
    exact le_trans (by decide : 2 + (bound 2).evals + (bound 2).marks ≤ 2 ^ 4)
      (Nat.pow_le_pow_right (by decide) (by decide : 4 ≤ 2 ^ (2 ^ 2)))
  | k + 3 =>
    exact (queryBound_le_cubic (k + 3)).trans
      (Nat.pow_le_pow_right (by omega) (exponent_le (by omega)))

/-- The initial evaluations and the full recursive budget fit in the five powers
of the query bound. This estimate is independent of how marks are chosen. -/
public theorem queryBound_le (n : ℕ) :
    n + (bound n).evals + (bound n).marks ≤ n ^ (n ^ (n ^ (n ^ (n ^ n)))) := by
  refine (queryBound_le_three n).trans ?_
  by_cases hn : n = 0
  · simp [hn]
  gcongr
  exact Nat.le_self_pow (by positivity) _

/-- The bound with a cubic exponent implies the paper's five-power bound.
For two agents the cubic exponent already exceeds the shorter tower used above. -/
public theorem cubic_le_tower (n : ℕ) :
    n ^ (5 * n ^ 2 * (20 * n + 1)) ≤ n ^ (n ^ (n ^ (n ^ (n ^ n)))) := by
  by_cases hn : n ≤ 1
  · interval_cases n <;> simp
  apply Nat.pow_le_pow_right (by omega)
  by_cases two : n = 2
  · subst n
    exact le_trans (by decide : 5 * 2 ^ 2 * (20 * 2 + 1) ≤ 2 ^ 16)
      (Nat.pow_le_pow_right (by decide) (by decide : 16 ≤ 2 ^ (2 ^ (2 ^ 2))))
  have hn : 3 ≤ n := by omega
  refine (exponent_le hn).trans ?_
  gcongr
  exact Nat.le_self_pow (by positivity) _

/-- The estimate with a cubic exponent includes one initial evaluation per agent. -/
public theorem queries_divide_le_cubic (a : AllocInstance (Fin n) UnitI) (tape : List UnitI)
    (p : Piece n) :
    n + Complexity[a, tape, divide (Function.Embedding.refl _) p].evals +
      Complexity[a, tape, divide (Function.Embedding.refl _) p].marks ≤
        n ^ (5 * n ^ 2 * (20 * n + 1)) := by
  have h := time_divide_replay_le (tape := tape) a (Function.Embedding.refl _) p
  exact (Nat.add_le_add (Nat.add_le_add_left h.1 n) h.2).trans (queryBound_le_cubic n)

/-- Even after paying for one initial evaluation per agent, the recursive
division stays within the Aziz–Mackenzie query bound. -/
public theorem queries_divide_le (a : AllocInstance (Fin n) UnitI) (tape : List UnitI)
    (p : Piece n) :
    n + Complexity[a, tape, divide (Function.Embedding.refl _) p].evals +
      Complexity[a, tape, divide (Function.Embedding.refl _) p].marks ≤
        n ^ (n ^ (n ^ (n ^ (n ^ n)))) :=
  (queries_divide_le_cubic a tape p).trans (cubic_le_tower n)

end EnvyFreeCake.Main
