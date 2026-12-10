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

end EnvyFreeCake.Core
