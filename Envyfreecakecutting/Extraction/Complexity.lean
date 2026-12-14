/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Extraction.Pass
public import Envyfreecakecutting.Extraction.Verification
import all Envyfreecakecutting.Extraction.Pass
import all Envyfreecakecutting.Extraction.Program

/-!
# Query cost of an extraction pass

At most the n − 1 nonowners mark any one award. Deciding which strips to keep and putting
earlier strips back after a dispute both use the interval values obtained during marking.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms

variable {tape : List UnitI}

variable {n : ℕ}

public theorem length_markers_le (round : Core.Result n) (owner : Fin n) (p : Piece n)
    (fraction : ℝ) : (markers round owner p fraction).length ≤ n - 1 := by
  let xs := markers round owner p fraction
  have hn : xs.Nodup := List.Nodup.filter _ (by simp [List.nodup_finRange])
  have hx : owner ∉ xs := fun h ↦ (mem_markers.mp h).1 rfl
  have h := (List.nodup_cons.mpr ⟨hx, hn⟩).length_le_card
  simpa [List.length_cons, xs] using (show xs.length ≤ n - 1 by
    simp only [List.length_cons, Fintype.card_fin] at h; omega)

public theorem time_extract_le (a : AllocInstance (Fin n) UnitI) (awards : List (Award n))
    (p : Piece n) (fraction : ℝ) :
    Complexity[a, tape, extract awards p fraction] ≤
      (awards.length * (n - 1)) • (⟨n, 1⟩ : RWCosts) := by
  induction awards generalizing tape p with
  | nil => simp [extract]
  | cons w awards ih =>
    simp only [extract, Replay.time_bind, List.length_cons, Nat.succ_mul, add_nsmul]
    have step := time_markAward_le (tape := tape) a w.round w.owner p fraction
    have len := length_markers_le w.round w.owner p fraction
    have h₁ := step.1.trans (Nat.mul_le_mul_right n len)
    have h₂ := step.2.trans (Nat.mul_le_mul_right 1 len)
    cases he : consider Value[a, tape, markAward w.round w.owner p fraction] fraction with
    | accepted strips rest =>
      simp only [Replay.time_bind]
      have h := ih (tape := tape.drop Complexity[a, tape, markAward
        w.round w.owner p fraction].marks)
        rest
      split <;> simp only [Replay.time_pure, add_zero] <;> constructor <;>
        first | exact (Nat.add_le_add h₁ h.1).trans_eq (Nat.add_comm ..)
              | exact (Nat.add_le_add h₂ h.2).trans_eq (Nat.add_comm ..)
    | disputed i strip rest =>
      simp only [Replay.time_pure, add_zero]
      exact ⟨h₁.trans (Nat.le_add_left ..), h₂.trans (Nat.le_add_left ..)⟩

end EnvyFreeCake.Extraction
