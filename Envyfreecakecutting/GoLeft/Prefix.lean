/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Extraction.Values
public import Envyfreecakecutting.GoLeft.Program
import all Envyfreecakecutting.GoLeft.Program
import all Envyfreecakecutting.GoLeft.Schedule
import all Envyfreecakecutting.Extraction.Verification
import all Envyfreecakecutting.Extraction.Values

/-!
# Why an agent accepts a family through their own mark

The owner needs no strips. An extractor who takes the family's original award and all the
strips through their mark receives exactly their original value. A later strip can therefore
make the family more valuable to an earlier extractor.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms MeasureTheory Extraction Residue

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}

private theorem prefix_eq_mark {xs : List (Fin n × Piece n)} {rest : Piece n}
    {passed target : Fin n → ℝ} (h : (ofStrips xs rest).Valid a passed target)
    {i : Fin n} (mem : i ∈ xs.map Prod.fst) :
    passed i + (((xs.take ((xs.map Prod.fst).idxOf i + 1)).map fun e ↦ e.2.value i)).sum =
      target i := by
  induction xs generalizing passed with
  | nil => simp at mem
  | cons s tail ih =>
    obtain ⟨_, eq, ht⟩ := h
    by_cases same : s.1 = i
    · simpa [same, List.idxOf_cons_self] using eq
    · have hmem : i ∈ tail.map Prod.fst := (List.mem_cons.mp mem).resolve_left (Ne.symm same)
      simpa [List.idxOf_cons_ne _ same, add_assoc] using ih ht hmem

/-- Receiving a family's original award with all strips through one's own mark exactly
makes up the difference from one's original award. -/
public theorem prefixValue_at_rank {s : Snapshot n} {owner agent : Fin n} {rest : Piece n}
    (h : (ofStrips (s.strips owner) rest).Valid a (fun _ ↦ 0)
      (fun i ↦ s.round.bonus i owner)) (mem : agent ∈ owner :: s.order owner) :
    s.prefixValue owner agent (rank s.order owner agent) = s.round.bonus agent owner := by
  rcases List.mem_cons.mp mem with rfl | hm
  · simp [Snapshot.prefixValue, rank]
  · by_cases eq : owner = agent
    · subst agent; simp [Snapshot.prefixValue, rank]
    · simpa [Snapshot.prefixValue, rank, List.idxOf_cons_ne _ eq, Snapshot.order] using
        prefix_eq_mark h hm

/-- Recorded strip values are nonnegative, so extending a prefix only increases its value. -/
public theorem monotone_prefixValue {s : Snapshot n} {owner agent : Fin n}
    (positive : ∀ e ∈ s.strips owner, 0 ≤ e.2.value agent) :
    Monotone (s.prefixValue owner agent) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold Snapshot.prefixValue
  by_cases hk : k < (s.strips owner).length
  · rw [List.take_add_one, List.getElem?_eq_getElem hk]
    simp only [Option.toList_some, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, le_add_iff_nonneg_right]
    exact positive _ (List.getElem_mem hk)
  · simp [List.take_of_length_le (le_of_not_gt hk), List.take_of_length_le
      ((le_of_not_gt hk).trans (Nat.le_succ k))]

end EnvyFreeCake.GoLeft
