module

public import Envyfreecakecutting.Core.Program
public import Envyfreecakecutting.SubCore.Recursive.Complexity
import Envyfreecakecutting.EqualPieces.CachedVerification
import all Envyfreecakecutting.Core.Program

/-!
# Query cost of Core

The cutter makes at most one mark for each of the first `n - 1` pieces. SubCore can then
request further marks to settle contested pieces. At each split, at most one evaluation per
agent updates the cached interval values. Assigning the unused piece and collecting the
trimmings require no queries.
-/

namespace EnvyFreeCake.Core

open Algolean.Algorithms Residue SubCore.Recursive

/-- Count primitive evaluations and marks for one call with the input values already cached. -/
public theorem time_run_le {n : ℕ} (a : AllocInstance (Fin n) UnitI) (agent : Fin n)
    (cache : Fin n → Component → ℝ) (cs : List Component) :
    let k := (n - 1) + markBound n (n - 1)
    Complexity[a, run agent cache cs] ≤ ⟨n * k,k⟩ := by
  dsimp only
  let agents := List.finRange n
  let players := agents.erase agent
  let hn := Nat.zero_lt_of_lt agent.isLt
  let division := Value[a, EqualPieces.equalPiecesWithCache agent agents cache cs n hn]
  let sub := root Finset.univ players division.2 division.1 Finset.univ
  have len : players.length = n - 1 := by simp [players,agents,List.length_erase_of_mem (List.mem_finRange agent)]
  have first := EqualPieces.time_equalPiecesWithCache a agent agents cache cs n hn
  have second : Complexity[a,sub] ≤ ⟨n * markBound n (n-1),markBound n (n-1)⟩ := by
    simpa [sub,len] using time_root_le a Finset.univ players division.2 division.1 Finset.univ
  suffices cost : Complexity[a,run agent cache cs] =
      Complexity[a,EqualPieces.equalPiecesWithCache agent agents cache cs n hn] + Complexity[a,sub] by
    rw [cost,Nat.mul_add]
    exact ⟨by simpa [agents] using Nat.add_le_add first.1 second.1,Nat.add_le_add first.2 second.2⟩
  simp only [run, Prog.time_bind, Prog.time_pure, add_zero]
  rfl

/-- The closed bound for one Core call also leaves room for one initial evaluation
per cutter when several agents take turns. -/
public theorem queryBound_add_one_le {n : ℕ} (hn : 0 < n) :
    let k := n - 1 + markBound n (n - 1)
    1 + (n + 1) * k ≤ (n ^ 2) ^ (n + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases d with
  | zero => norm_num
  | succ d =>
    let n := d + 2
    have marks := markBound_add_le_pow (m := d + 1) (n := n) (by omega)
    have factor : (n + 1) * n ≤ (n ^ 2) ^ 2 := by dsimp [n]; ring_nf; omega
    let k := n - 1 + markBound n (n - 1)
    have hk : k + 1 ≤ n * (n ^ 2) ^ (d + 1) := by
      change (d + 1 + markBound n (d + 1)) + 1 ≤ _
      dsimp [n] at marks ⊢
      omega
    change 1 + (n + 1) * k ≤ (n ^ 2) ^ ((d + 1) + 2)
    calc
      _ ≤ (n + 1) * (k + 1) := by nlinarith
      _ ≤ (n + 1) * (n * (n ^ 2) ^ (d + 1)) := Nat.mul_le_mul_left _ hk
      _ ≤ _ := by
        rw [← Nat.mul_assoc, pow_add _ (d + 1) 2, Nat.mul_comm ((n ^ 2) ^ (d + 1))]
        exact Nat.mul_le_mul_right _ factor

/-- The total number of primitive evaluations and marks in one Core call satisfies
the bound of Lemma 4.1. -/
public theorem total_run_le {n : ℕ} (a : AllocInstance (Fin n) UnitI) (agent : Fin n)
    (cache : Fin n → Component → ℝ) (cs : List Component) :
    let cost := Complexity[a, run agent cache cs]
    cost.evals + cost.marks ≤ (n ^ 2) ^ (n + 1) := by
  have h := time_run_le a agent cache cs
  have bound := queryBound_add_one_le (Nat.zero_lt_of_lt agent.isLt)
  dsimp only at bound
  rw [Nat.add_mul, Nat.one_mul] at bound
  refine (Nat.add_le_add h.1 h.2).trans ?_
  exact (Nat.le_add_left _ 1).trans bound

end EnvyFreeCake.Core
