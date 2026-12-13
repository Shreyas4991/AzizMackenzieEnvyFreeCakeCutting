/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.GoLeft.Schedule
public import Envyfreecakecutting.Extraction.Pass
public import Envyfreecakecutting.Allocation

/-!
# Attaching strips and exchanging saved awards

GoLeft works with saved rounds that agree on who marked each award and in what order. After
each exchange, some rounds are set aside to protect the participants' advantages. A smaller
group divides a pool of strips from those rounds. Other unused strips go back to the residue.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms Extraction Residue

variable {n : ℕ}

/-- A Core round together with the strips accepted for each owner's award. -/
public structure Snapshot (n : ℕ) where
  round : Core.Result n
  strips : Fin n → List (Fin n × Piece n)

/-- Collect the strips associated with each award in a saved Core round. A missing
association causes the incomplete snapshot to be rejected. -/
public def Snapshot.ofRound (number : ℕ) (round : Core.Result n) (entries : List (Association n)) :
    Option (Snapshot n) :=
  let entry i := entries.find? fun e ↦ e.award.number == number && e.award.owner == i
  if h : ∀ i, (entry i).isSome then
    some ⟨round, fun i ↦ ((entry i).get (h i)).strips⟩
  else none

/-- The extractor order on each family determines the exchange schedule. -/
public def Snapshot.order (s : Snapshot n) (i : Fin n) : List (Fin n) :=
  (s.strips i).map Prod.fst

/-- The extracted pieces in one round, listed by owner and then by mark. -/
public def Snapshot.extractedPieces (s : Snapshot n) : List (Piece n) :=
  (List.finRange n).flatMap fun k ↦ (s.strips k).map Prod.snd

private def emptyPiece (n : ℕ) : Piece n := ⟨[], fun _ _ ↦ 0⟩

/-- Assign each family to its current holder with all strips through that holder's mark. -/
public def Snapshot.freeze (s : Snapshot n) (holder : Equiv.Perm (Fin n)) :
    Alloc (Fin n) UnitI where
  alloc i :=
    let k := holder.symm i
    s.round.allocation.alloc k ∪
      carrier (((s.strips k).take (rank s.order k i)).flatMap fun entry ↦ entry.2.components)
  allocMeasurable _ := (s.round.allocation.allocMeasurable _).union (measurableSet_carrier _)

/-- The accumulated shares and the cake still available. -/
public structure Division (n : ℕ) where
  allocation : Alloc (Fin n) UnitI
  rest : Piece n

/-- The suffixes returned to the residue when a round is frozen. A pooled family
leaves its next strip out of this list for the smaller call. -/
private def Snapshot.returned (s : Snapshot n) (holder : Equiv.Perm (Fin n))
    (pool : Option (Fin n)) : List (Fin n × Piece n) :=
  (List.finRange n).flatMap fun k ↦
    (s.strips k).drop (rank s.order k (holder k) + (if pool = some k then 1 else 0))

/-- Freeze one round and return strips beyond the holder's mark. On a pool round the
selected family's next strip is set aside for the smaller call. -/
private noncomputable def freezeRound (s : Snapshot n) (holder : Equiv.Perm (Fin n))
    (pool : Option (Fin n)) (d : Division n) : Division n :=
  ⟨Allocation.union d.allocation (s.freeze holder), restore (s.returned holder pool) d.rest⟩

/-- Let each listed agent remove a fixed number of their highest-valued rounds. -/
public noncomputable def discard (agents : List (Fin n)) (size : ℕ)
    (score : Fin n → Snapshot n → ℝ) (rounds : List (Snapshot n)) :
    List (Snapshot n) × List (Snapshot n) :=
  match agents with
  | [] => ([], rounds)
  | i :: tail =>
    let ranked := rounds.mergeSort fun x y ↦ decide (score i y ≤ score i x)
    let (others, keep) := discard tail size score (ranked.drop size)
    (ranked.take size ++ others, keep)

/-- The strip proposed for this attachment. -/
public def Snapshot.pending (s : Snapshot n) (m : Move n) : Piece n :=
  ((s.strips m.owner)[m.offered]?.map Prod.snd).getD (emptyPiece n)

/-- The measured value of the first t strips for an observer. -/
public noncomputable def Snapshot.prefixValue (s : Snapshot n) (k agent : Fin n) (t : ℕ) : ℝ :=
  (((s.strips k).take t).map fun entry ↦ entry.2.value agent).sum

/-- The bonus left after subtracting the value of the strips already offered. -/
public noncomputable def Snapshot.remainingBonus (s : Snapshot n) (m : Move n)
    (agent : Fin n) : ℝ :=
  s.round.bonus agent m.owner - s.prefixValue m.owner agent m.offered

/-- The recursive call divides a pool among the listed agents, in the original query
language. GoLeft supplies both the actual cake and its recorded interval values. -/
public abbrev Share (n : ℕ) (α : Type := Fin n) := List (Fin n) → Piece n →
  Prog (RobertsonWebbQuery α) (Alloc (Fin n) UnitI)

/-- The order on this family, followed by nonextractors in agent order. -/
public def participants (order : Fin n → List (Fin n)) (k : Fin n) : List (Fin n) :=
  let ranked := k :: order k
  ranked ++ (List.finRange n).filter (fun i ↦ !ranked.contains i)

/-- The two groups of discarded rounds and the surviving working set. -/
public structure Selection (n : ℕ) where
  frozen : List (Snapshot n)
  pooled : List (Snapshot n)
  keep : List (Snapshot n)

/-- Choose rounds to freeze according to remaining bonuses, then according to strip values. -/
public noncomputable def select (order : Fin n → List (Fin n)) (m : Move n)
    (rounds : List (Snapshot n)) : Selection n :=
  let agents := participants order m.owner
  let l := m.offered + 1
  let (frozen, keep) := discard (agents.drop l) (rounds.length / (n - l + 1))
    (fun i s ↦ s.remainingBonus m i) rounds
  let (pooled, keep) := discard (agents.take l) (keep.length * n / (l * n + 1))
    (fun i s ↦ (s.pending m).value i) keep
  ⟨frozen, pooled, keep⟩

/-- Join the next strip from each round chosen for the smaller group. -/
public noncomputable def stripPool (m : Move n) (rounds : List (Snapshot n)) : Piece n :=
  rounds.foldr (fun s p ↦ (s.pending m).join p) (emptyPiece n)

/-- Execute one attachment. Return the surviving rounds, all frozen allocations, and the
unused cake. Selecting rounds compares previously recorded real values. Reassembling the
cake compares the endpoints of previously cut intervals. -/
public noncomputable def attach {α : Type} (share : Share n α) (order : Fin n → List (Fin n))
    (m : Move n) (rounds : List (Snapshot n)) (d : Division n) :
    Prog (RobertsonWebbQuery α) (List (Snapshot n) × Division n) := do
  let ⟨frozen, pooled, keep⟩ := select order m rounds
  let early := (participants order m.owner).take (m.offered + 1)
  let d := frozen.foldr (fun s acc ↦ freezeRound s m.holder none acc) d
  let d := pooled.foldr (fun s acc ↦ freezeRound s m.holder (some m.owner) acc) d
  let extra ← share early (stripPool m pooled)
  return (keep, { d with allocation := Allocation.union d.allocation extra })

/-- Carry out the scheduled attachments and freeze the surviving rounds at separation. -/
private noncomputable def execute {α : Type} (share : Share n α) (order : Fin n → List (Fin n))
    (moves : List (Move n)) (last : Move n) (rounds : List (Snapshot n)) (d : Division n) :
    Prog (RobertsonWebbQuery α) (Division n) := do
  match moves with
  | [] => return rounds.foldr (fun s acc ↦ freezeRound s last.holder none acc) d
  | m :: moves =>
    let (keep, d) ← attach share order m rounds d
    execute share order moves last keep d

/-- The initial working-set size leaves enough rounds for every possible attachment. -/
public def workingSize (n : ℕ) : ℕ :=
  ∏ g ∈ Finset.range (n - 1), ((n - g) * ((g + 1) * n + 1)) ^ n

/-- Select matching rounds, execute the exchanges and return the separated group together
with the actual division. The allocation starts with awards from the preparation loop.
All rounds outside the working set keep their original awards. -/
public noncomputable def run {α : Type} (share : Share n α) (rounds : List (Snapshot n))
    (rest : Piece n) (previous : Alloc (Fin n) UnitI := Allocation.empty _ _) :
    Prog (RobertsonWebbQuery α) (Option (Finset (Fin n) × Division n)) := do
  let same (s t : Snapshot n) := decide (∀ i, s.order i = t.order i)
  match rounds.find? (fun s ↦ decide (workingSize n ≤ (rounds.filter (same s)).length)) with
  | none => return none
  | some s =>
    match schedule s.order with
    | none => return none
    | some plan =>
      let (matching, others) := rounds.partition (same s)
      let (keep, unused) := matching.splitAt (workingSize n)
      let d := (unused ++ others).foldr (fun t acc ↦ freezeRound t (Equiv.refl _) none acc)
        ⟨previous, rest⟩
      let final ← execute share s.order plan.attachments plan.separation keep d
      return some (plan.group s.order, final)

end EnvyFreeCake.GoLeft
