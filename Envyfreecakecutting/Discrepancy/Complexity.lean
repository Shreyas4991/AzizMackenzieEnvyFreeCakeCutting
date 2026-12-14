/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Discrepancy.Program
public import Envyfreecakecutting.Core.Sweep.Complexity
import Envyfreecakecutting.Core.Sweep.Shrinkage
import all Envyfreecakecutting.Discrepancy.Program

/-!
# Query cost of Discrepancy

Each agent gets one scheduled block of Core calls. At most one extra block per agent is
needed to separate the two groups. Comparing the stored values requires no queries.
-/

namespace EnvyFreeCake.Discrepancy

open Algolean.Algorithms Extraction Core.Sweep SubCore.Recursive

variable {tape : List UnitI}
variable {n : ℕ} (a : AllocInstance (Fin n) UnitI)

private theorem time_closeGap_le (strip : Piece n) (block fuel : ℕ) (r : Result n) :
    let k := n - 1 + markBound n (n - 1)
    Complexity[a, tape, closeGap strip block fuel r] ≤
      (fuel * block) • (⟨n * k, k⟩ : RWCosts) := by
  dsimp only
  induction fuel generalizing tape r with
  | zero => simp [closeGap]
  | succ fuel ih =>
    simp only [closeGap, Nat.succ_mul, Nat.add_comm (fuel * block), add_nsmul]
    split
    · simp
    · rename_i agent _
      simp only [Replay.time_bind]
      have h := time_iterate_le (tape := tape) a (List.replicate block agent) r.cache r.residue
      simp only [List.length_replicate] at h
      split
      · simp only [Replay.time_pure, add_zero]
        exact ⟨h.1.trans (Nat.le_add_right ..), h.2.trans (Nat.le_add_right ..)⟩
      · rename_i next exec
        have tail := ih (tape := Replay.remaining exec)
          { next with allocation := Allocation.union r.allocation next.allocation }
        exact ⟨Nat.add_le_add h.1 tail.1, Nat.add_le_add h.2 tail.2⟩

/-- Count evaluations and marks for at most two blocks per agent, including the first sweep. -/
public theorem time_run_le (strip rest : Piece n) (block : ℕ) :
    let k := n - 1 + markBound n (n - 1)
    Complexity[a, tape, run strip rest block] ≤ (2 * (n * block)) • (⟨n * k, k⟩ : RWCosts) := by
  simp only [run, Replay.time_bind, two_mul, add_nsmul]
  have first := time_iterate_le (tape := tape) a (cutterBlocks n block) rest.cache rest.components
  simp only [length_cutterBlocks] at first
  split
  · simp only [Replay.time_pure, add_zero]
    exact ⟨first.1.trans (Nat.le_add_right ..), first.2.trans (Nat.le_add_right ..)⟩
  · rename_i r exec
    have tail := time_closeGap_le (tape := Replay.remaining exec) a strip block n r
    exact ⟨Nat.add_le_add first.1 tail.1, Nat.add_le_add first.2 tail.2⟩

end EnvyFreeCake.Discrepancy
