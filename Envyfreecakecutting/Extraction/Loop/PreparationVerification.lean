/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Extraction.Loop.Verification
public import Envyfreecakecutting.Extraction.Loop.Preparation
public import Envyfreecakecutting.Core.Sweep.Snapshots.Partition
import all Envyfreecakecutting.Extraction.Loop.Preparation
import Envyfreecakecutting.Discrepancy.Verification
import all Envyfreecakecutting.Extraction.Pass

/-!
# From a valid residue to a prepared division

The round-robin sweep saves every original award exactly once. Its number of rounds
guarantees enough matching orders for GoLeft. The chosen block length pays for every
candidate strip. The bounded loop therefore succeeds with these concrete parameters.
-/

namespace EnvyFreeCake.Extraction.Loop

open Algolean.Algorithms MeasureTheory Core.Sweep Discrepancy Residue

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI} {p : Piece n}

@[simp] public theorem length_awardsOf (rounds : List (ℕ × Core.Result n)) :
    (awardsOf rounds).length = rounds.length * n := by
  induction rounds with
  | nil => simp [awardsOf]
  | cons r rs ih =>
    change ((List.finRange n).map _ ++ awardsOf rs).length = (rs.length + 1) * n
    simp [ih, Nat.add_mul, Nat.add_comm]

/-- The round count, the original partition, and the outcome of the extraction loop. -/
public structure Prepared (a : AllocInstance (Fin n) UnitI) (p : Piece n)
    (record : WithSnapshots n) (out : Outcome n) : Prop where
  count : record.snapshots.length = snapshotCount n
  original : Allocation.FairPartition a.valFuns record.final.allocation
    (carrier record.final.residue) (carrier p.components)
  rounds : RoundPartition (record.snapshots.map Prod.snd) (carrier record.final.residue)
    (carrier p.components)
  outcome : out.Spec a record.snapshots (blockLength n (snapshotCount n * n))
    (carrier record.final.residue)

public theorem prepare_spec [NeZero n] [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (hn : 2 < n) (hp : p.Valid a) :
    ∃ record out, Value[a, tape, prepare n p] = some (record, out) ∧ Prepared a p record out := by
  let turns := cutters n
  let keep := Finset.range turns.length
  obtain ⟨record, sweep, alloc⟩ := iterateWithSnapshots_spec (tape := tape)
    keep turns p.cache p.components 0
    hp.ordered hp.cached
  have kept (j : ℕ) (hj : j ∈ List.range' 0 turns.length) : j ∈ keep := by
    simpa [keep, List.range_eq_range'] using hj
  have count : record.snapshots.length = snapshotCount n := by
    simpa [turns, cutters] using length_snapshots_of_all_saved sweep kept
  have bounds := bounds_blockLength hn (record.snapshots.length * n)
  have input := Attempt.ValidInput.of_sweep hp sweep (valid_remainder alloc)
    (by simp only [remainder_components, Set.Subset.rfl])
    (by simpa using bounds)
  obtain ⟨out, exec, spec⟩ := run_spec (tape := Replay.remaining sweep) input
  refine ⟨record, out, ?_, count, ⟨alloc.toPartitions, alloc.envyFree⟩,
    roundPartition_of_all_saved hp.ordered hp.cached sweep kept, ?_⟩
  · dsimp only [Replay.remaining, turns, keep] at sweep exec
    simp only [prepare, Replay.eval_bind, sweep, exec, Replay.eval_pure]
  · simpa only [count, remainder_components] using spec

end EnvyFreeCake.Extraction.Loop
