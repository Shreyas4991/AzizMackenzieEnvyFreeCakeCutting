/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Extraction.SnapshotPartition
public import Envyfreecakecutting.Extraction.Advantage
public import Envyfreecakecutting.Extraction.Estimate

/-!
# What GoLeft receives after extraction

A successful pass gives GoLeft the saved awards, the strips cut for each award, and the
remaining cake. An agent's bonus on an award is how much more they valued their own award
in that round. Attaching strips to the other award spends part of that bonus.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms MeasureTheory GoLeft Residue

variable {tape : List UnitI}

variable {n : ℕ}

/-- The guarantees of a successful pass, with threshold β and starting residue `start`. -/
public structure Ready (a : AllocInstance (Fin n) UnitI) (β : ℝ) (start rest : Piece n)
    (snapshots : List (Snapshot n)) : Prop where
  threshold_nonneg : 0 ≤ β
  threshold_small : (n : ℝ) ^ 2 * β ≤ 1
  start_valid : start.Valid a
  partition : Partition a (snapshots.flatMap Snapshot.extractedPieces ++ [rest])
    (carrier start.components)
  half_le_rest : ∀ agent, start.value agent / 2 ≤ rest.value agent
  extracted : ∀ snapshot ∈ snapshots, Extracted a β start rest snapshot
  distinct : ∀ snapshot ∈ snapshots, DistinctOrders snapshot.order
  missing : ∀ snapshot ∈ snapshots, ∃ owner, (snapshot.order owner).length < n - 1

/-- The snapshots handed to GoLeft come from exactly the saved rounds, in their original order. -/
public structure Attempt.ReadySpec (a : AllocInstance (Fin n) UnitI)
    (rounds : List (ℕ × Core.Result n)) (start : Piece n) (f : ℝ)
    (snapshots : List (Snapshot n)) (rest : Piece n) : Prop where
  rounds_eq : snapshots.map Snapshot.round = rounds.map Prod.snd
  ready : Ready a f start rest snapshots

variable {a : AllocInstance (Fin n) UnitI} {β : ℝ} {start rest : Piece n}
variable {snapshots : List (Snapshot n)} {snapshot : Snapshot n} {owner agent : Fin n}

public theorem Ready.rest_valid (ready : Ready a β start rest snapshots) : rest.Valid a :=
  ready.partition.valid_of_mem (by simp)

variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

/-- Suppose the agent neither owns nor marked this award, and their bonus lies outside
Main's gap. After any number of strips are attached, the agent still prefers their own
original award by at least β² times their value of the starting residue. -/
public theorem Ready.advantage_of_not_marked (ready : Ready a β start rest snapshots)
    (saved : snapshot ∈ snapshots) (absent : agent ∉ owner :: snapshot.order owner)
    (gap : BonusSeparated β (start.value agent) (snapshot.round.bonus agent owner)) (count : ℕ) :
    snapshot.prefixValue owner agent count + β ^ 2 * start.value agent ≤
      snapshot.round.bonus agent owner :=
  le_sub_iff_add_le'.mp <| (ready.extracted snapshot saved).advantage_of_absent
    ready.start_valid ready.rest_valid ready.threshold_nonneg ready.threshold_small absent
    (ready.half_le_rest agent) gap ((ready.distinct snapshot saved).length_le owner) count

/-- Accepting every strip supplies GoLeft with the saved rounds and their guarantees. -/
public theorem ready_of_accepted {rounds : List (ℕ × Core.Result n)}
    (saved : SavedOn a rounds (carrier start.components)) (unique : (rounds.map Prod.fst).Nodup)
    (initial : start.Valid a) (hn : 1 < n) (hf : β ∈ Set.Icc (0 : ℝ) 1)
    (shrink : (n : ℝ) ^ 2 * β ≤ 1) (loss : ((awardsOf rounds).length * (n - 1) : ℕ) * β ≤ 1 / 2)
    {entries : List (Association n)}
    (accepted : Value[a, tape, extract (awardsOf rounds) start β] = .accepted entries rest) :
    ∃ snaps, rounds.mapM (fun (j, r) ↦ Snapshot.ofRound j r entries) = some snaps ∧
      Attempt.ReadySpec a rounds start β snaps rest := by
  have nle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  obtain ⟨snaps, hs, rounds_eq, spec⟩ := accepted_snapshots initial hn hf.2
    ((mul_le_mul_of_nonneg_right nle hf.1).trans shrink) unique saved accepted
  have good w hw := saved.award (w := w) hw
  have part := extract_partition (tape := tape) _ initial hf.2 good
  rw [accepted] at part
  refine ⟨snaps, hs, rounds_eq, hf.1, shrink, initial, snapshot_partition unique part.1 part.2 hs,
    ?_, fun s h ↦ (spec s h).1, fun s h ↦ (spec s h).2.1, fun s h ↦ (spec s h).2.2.2⟩
  intro agent
  linarith [le_accepted_residue_value _ initial hf.1 hf.2 good accepted agent,
    mul_le_mul_of_nonneg_right loss (initial.value_nonneg agent)]

end EnvyFreeCake.Extraction
