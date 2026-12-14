/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Extraction.AttemptSpec
public import Envyfreecakecutting.Extraction.AttemptCases
public import Envyfreecakecutting.Core.Sweep.Snapshots.Verification
import Envyfreecakecutting.Discrepancy.AfterExtraction

/-!
# Correctness of one extraction attempt

A recorded sweep supplies valid input for extraction on any piece of its residue.
The outcome of the attempt determines which guarantee the next step can use.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms MeasureTheory Core.Sweep GoLeft Residue Discrepancy

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
variable {rounds : List (ℕ × Core.Result n)} {p : Piece n} {block : ℕ}

/-- A recorded sweep supplies the saved rounds for extraction on any valid piece
inside its final residue. -/
public theorem Attempt.ValidInput.of_sweep {record : WithSnapshots n} {keep : Finset ℕ}
    {cutters : List (Fin n)} {source : Piece n} {first : ℕ} (initial : source.Valid a)
    (sweep : Value[a, tape, iterateWithSnapshots keep cutters source.cache
      source.components first] =
      some record) (hp : p.Valid a) (sub : carrier p.components ⊆ carrier record.final.residue)
    (bounds : Bounds n block (awardsOf record.snapshots).length) :
    Attempt.ValidInput a record.snapshots p block := by
  refine ⟨?_, snapshot_numbers_nodup sweep, hp, bounds⟩
  intro j r mem
  obtain ⟨i, cs, spec, incl⟩ := snapshot_spec initial.ordered initial.cached sweep mem
  exact ⟨i, cs, spec, sub.trans incl⟩

/-- A dispute ends either in a retry with a larger relative bonus or in a split
with separate cake for the two groups. -/
private theorem attempt_spec_of_disputed (input : Attempt.ValidInput a rounds p block)
    {w : Award n} {agent : Fin n} {strip rest : Piece n}
    (cut : Value[a, tape, extract (awardsOf rounds) p (residueFraction n block)] =
      .disputed w agent strip rest) :
    ∃ out, Value[a, tape, attempt rounds p block] = some out ∧ out.Spec a rounds p block := by
  obtain ⟨r, _, sweep, spec, hw, pieces, decision⟩ := resolve_dispute_spec _ input.valid
    (fun _ hw ↦ input.saved.award hw) input.bounds cut
  obtain ⟨hs, _, dis, cover⟩ := pieces.pair_spec
  have full := cover ▸ spec.toPartitions.union_residue_left dis
  cases h : splitGroup strip (remainder r) (residueFraction n block) with
  | none =>
    obtain ⟨valid, progress⟩ := decision.retry h
    exact ⟨_, attempt_of_retry cut sweep h, by simpa using full, spec.envyFree, valid,
      w, hw, agent, bonus_lt_of_disputed _ input.valid input.bounds.fraction_mem_Icc
        (fun _ hv ↦ input.saved.award hv) cut, progress⟩
  | some members =>
    exact ⟨_, attempt_of_split cut sweep h, decision.split h, by simpa using full, spec.envyFree,
      by simpa using dis.mono_right spec.residue_subset, hs, valid_remainder spec⟩

/-- Extraction succeeds on valid input and supplies the guarantees of the returned outcome. -/
public theorem attempt_spec (input : Attempt.ValidInput a rounds p block) :
    ∃ out, Value[a, tape, attempt rounds p block] = some out ∧ out.Spec a rounds p block := by
  cases cut : Value[a, tape, extract (awardsOf rounds) p (residueFraction n block)] with
  | disputed w agent strip rest => exact attempt_spec_of_disputed input cut
  | accepted xs rest =>
    obtain ⟨snaps, hs, ready⟩ := ready_of_accepted input.saved input.unique input.valid
      input.bounds.one_lt input.bounds.fraction_mem_Icc input.bounds.shrink input.bounds.loss cut
    exact ⟨_, attempt_of_accepted cut hs, ready⟩

/-- Read the guarantee for a known outcome. On a retry or split its fields can be used
directly, and on success it gives the saved rounds and their GoLeft guarantees. -/
public theorem spec_of_attempt (input : Attempt.ValidInput a rounds p block) {out : Attempt n}
    (h : Value[a, tape, attempt rounds p block] = some out) :
    out.Spec a rounds p block := by
  obtain ⟨_, exec, spec⟩ := attempt_spec (tape := tape) input
  exact Option.some.inj (exec.symm.trans h) ▸ spec

end EnvyFreeCake.Extraction
