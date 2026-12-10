/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Extraction.Snapshots
import all Envyfreecakecutting.Extraction.Pass
import all Envyfreecakecutting.GoLeft.Program

/-!
# Where every strip goes after a successful extraction

GoLeft stores strips by round and then by owner. These are exactly the strips that extraction
removed, in the same order. Together with the final residue they partition the starting cake.
-/

namespace EnvyFreeCake

open Algolean.Algorithms Extraction GoLeft Residue

variable {n : ℕ}

namespace Extraction

private def key (w : Award n) := (w.number, w.owner)

private theorem award_keys {rounds : List (ℕ × Core.Result n)}
    (unique : (rounds.map Prod.fst).Nodup) : ((awardsOf rounds).map key).Nodup := by
  convert unique.product (List.nodup_finRange n) using 1
  change _ = (rounds.map Prod.fst).flatMap (fun j ↦ (List.finRange n).map (Prod.mk j))
  simp [awardsOf, key, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def]

private def lookupStrips (entries : List (Association n)) (id : ℕ × Fin n) :=
  ((entries.find? fun e ↦ e.award.number == id.1 && e.award.owner == id.2).map
    Association.strips).getD []

private theorem lookupStrips_eq {entries : List (Association n)}
    (ids : (entries.map (fun e ↦ key e.award)).Nodup) {e : Association n} (em : e ∈ entries) :
    lookupStrips entries (key e.award) = e.strips := by
  unfold lookupStrips
  cases h : entries.find? _ with
  | none => simpa [key] using List.find?_eq_none.mp h e em
  | some t =>
    have same := List.find?_some h
    simp only [key, Bool.and_eq_true, beq_iff_eq] at same
    have eq := List.inj_on_of_nodup_map ids (List.mem_of_find?_eq_some h) em
      (Prod.ext same.1 same.2)
    simp [eq]

private theorem regroup {entries : List (Association n)} {rounds : List (ℕ × Core.Result n)}
    {snaps : List (Snapshot n)}
    (made : rounds.mapM (fun (j, r) ↦ Snapshot.ofRound j r entries) = some snaps) :
    snaps.flatMap Snapshot.extractedPieces =
      (awardsOf rounds).flatMap fun w ↦ (lookupStrips entries (key w)).map Prod.snd := by
  induction rounds generalizing snaps with
  | nil => obtain rfl := Option.some.inj made.symm; rfl
  | cons jr rounds ih =>
    cases h : Snapshot.ofRound jr.1 jr.2 entries with
    | none => simp [List.mapM_cons, h] at made
    | some s =>
      cases ht : rounds.mapM (fun (j, r) ↦ Snapshot.ofRound j r entries) with
      | none => simp [List.mapM_cons, h, ht] at made
      | some tail =>
        obtain rfl : snaps = s :: tail := by simpa [List.mapM_cons, h, ht] using made.symm
        have strips k : s.strips k = lookupStrips entries (jr.1, k) := by
          simp only [Snapshot.ofRound] at h
          split at h
          · rename_i all
            obtain rfl := Option.some.inj h
            unfold lookupStrips
            rw [← Option.some_get (all k)]
            rfl
          · contradiction
        simp [Snapshot.extractedPieces, awardsOf, List.flatMap_map, key, strips, ih ht]

/-- Every physical strip occurs once in the saved rounds, including when a tied mark
produced an empty strip. The only other part of the input is the final residue. -/
public theorem snapshot_partition {a : AllocInstance (Fin n) UnitI} {start : Set UnitI}
    {rounds : List (ℕ × Core.Result n)} (unique : (rounds.map Prod.fst).Nodup)
    {entries : List (Association n)} {rest : Piece n}
    (awards : entries.map Association.award = awardsOf rounds)
    (parts : Partition a (entries.flatMap (fun e ↦ e.strips.map Prod.snd) ++ [rest]) start)
    {snaps : List (Snapshot n)}
    (made : rounds.mapM (fun (j, r) ↦ Snapshot.ofRound j r entries) = some snaps) :
    Partition a (snaps.flatMap Snapshot.extractedPieces ++ [rest]) start := by
  have ids := award_keys unique
  rw [← awards, List.map_map] at ids
  rw [regroup made, ← awards, List.flatMap_map]
  convert parts using 2
  apply List.flatMap_congr
  intro e he
  simp [lookupStrips_eq ids he]

end Extraction

end EnvyFreeCake
