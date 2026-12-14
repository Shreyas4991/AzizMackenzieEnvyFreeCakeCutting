/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Main.Separation.Program
public import Envyfreecakecutting.Agents.Extraction
public import Envyfreecakecutting.Extraction.Loop.PreparationVerification
public import Envyfreecakecutting.GoLeft.Verification
public import Envyfreecakecutting.GoLeft.Amplification
import Envyfreecakecutting.Discrepancy.Verification
import all Envyfreecakecutting.Agents.Restriction
import all Envyfreecakecutting.Main.Separation.Program
import all Envyfreecakecutting.Extraction.Loop.Preparation
import all Envyfreecakecutting.Extraction.Loop.Verification

/-!
# Why Main can recurse on fewer agents

In either outcome the awards already made are envy-free and account for all cake
outside the pieces still to be divided. At a GoLeft exit, the outsiders dominate all
members of the selected group. At a Discrepancy exit, both groups prefer their own cake.
-/

namespace EnvyFreeCake.Main.Separation

open Algolean.Algorithms MeasureTheory Core.Sweep Allocation Discrepancy Extraction GoLeft Residue

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}

/-- Each outsider prefers their award even if a member of the group receives all the residue. -/
public structure DominatedDivision (a : AllocInstance (Fin n) UnitI) (p : Piece n)
    (group : Finset (Fin n)) (d : Division n) : Prop where
  nonempty : group.Nonempty
  proper : group ≠ Finset.univ
  valid : d.rest.Valid a
  allocation : FairPartition a.valFuns d.allocation
    (carrier d.rest.components) (carrier p.components)
  dominates : ∀ i ∉ group, ∀ j ∈ group,
    Dominates ⟨d.allocation, a.valFuns⟩ i j (carrier d.rest.components)

/-- The two contracts needed by recursive Main. Every returned piece has valid cached values. -/
public def Outcome.Spec (a : AllocInstance (Fin n) UnitI) (p : Piece n) (out : Outcome n) : Prop :=
  match out with
  | .dominated group d => DominatedDivision a p group d
  | .split A group strip rest => Attempt.SplitSpec a p A group strip rest

variable [NeZero n]

/-- Separation within a subgroup only queries the original names of its participants. -/
public theorem run_embed_spec {α : Type} {source : AllocInstance α UnitI}
    [∀ i, NullSingletonClass ((source.valFuns i).val : Measure UnitI)]
    (embed : Fin n ↪ α) (hn : 2 < n) {share : Share n α}
    (correct : share.Correct (restrict source embed) source)
    {p : Piece n} (valid : p.Valid (restrict source embed)) :
    ∃ out, Value[source, tape, run share p embed] = some out ∧
      out.Spec (restrict source embed) p := by
  let a := restrict source embed
  obtain ⟨record, prep, exec, prepared⟩ := Loop.prepare_spec (tape := tape) hn valid
  rw [run, Replay.eval_bind, (Loop.prepare_embed source embed p).1,
    (Loop.prepare_embed source embed p).2, exec]
  cases prep with
  | split A group strip rest =>
    obtain ⟨groups, part, dis, vs, vr⟩ := prepared.outcome
    have allAwards := prepared.original.union part
    exact ⟨_, rfl, groups, allAwards.toPartitions, allAwards.fair, dis, vs, vr⟩
  | ready previous before rest snaps =>
    obtain ⟨prior, accepted, gap⟩ := prepared.outcome
    let block := blockLength n (Loop.snapshotCount n * n)
    have input : Input a (residueFraction n block) before rest snaps previous
        (carrier p.components) :=
      ⟨accepted.ready, gap, by
        have len := congrArg List.length accepted.rounds_eq
        simpa [Loop.snapshotCount, prepared.count] using len.ge,
        carrier record.final.residue, accepted.rounds_eq ▸ prepared.rounds, prior⟩
    obtain ⟨group, d, hx, ne, proper, sep⟩ := GoLeft.run_spec
      (tape := Replay.remaining exec) correct input
    obtain ⟨r, hr, part, fair, dom⟩ := dominates_after_blocks (tape := Replay.remaining hx)
      (by omega) block sep.valid group
      sep.allocation.toPartitions sep.allocation.fair sep.inside (by
        intro i hi j hj
        simpa only [← accepted.ready.start_valid.value_eq (restrict source embed) i] using
          sep.lead i hi j hj)
    have vr := valid_remainder (isAllocation_of_iterate sep.valid.ordered sep.valid.cached hr)
    refine ⟨.dominated group ⟨Allocation.union d.allocation r.allocation, remainder r⟩, ?_,
      ne, proper, vr, ⟨by simpa using part, fair⟩, ?_⟩
    · dsimp only [block] at hr
      simp only [Replay.eval_bind, hx, (iterate_embed source embed _ _ _).1, hr, Replay.eval_pure]
    · simpa only [remainder_components] using dom

/-- Separation for the full population, assuming correct divisions for smaller groups. -/
public theorem run_spec [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (hn : 2 < n) {share : Share n} (correct : share.Correct a)
    {p : Piece n} (valid : p.Valid a) :
    ∃ out, Value[a, tape, run share p] = some out ∧ out.Spec a p := by
  exact run_embed_spec (source := a) (Function.Embedding.refl _) hn correct valid

end EnvyFreeCake.Main.Separation
