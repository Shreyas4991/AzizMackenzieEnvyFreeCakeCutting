/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Discrepancy.Verification
public import Envyfreecakecutting.Extraction.Bounds
public import Envyfreecakecutting.Extraction.Estimate
import all Envyfreecakecutting.Discrepancy.Program

/-!
# Resolving an actual disagreement over a strip

A disputed strip has a witness who valued it above the threshold during extraction. Putting
the earlier strips back and running Core leaves this witness in the high-value group. If
everyone now regards the strip as significant, putting it back still leaves the marker with
a quantitative lead. Otherwise both groups are nonempty and can divide their respective cake.
-/

namespace EnvyFreeCake.Discrepancy

open Algolean.Algorithms MeasureTheory Extraction Core.Sweep Residue Set

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}

/-- A restart gives the marker a sufficiently large bonus on the restored cake.
A split gives both groups the value inequalities needed to divide their pieces. -/
public abbrev Resolution (a : AllocInstance (Fin n) UnitI) (f : ℝ) (w : Award n)
    (agent : Fin n) (strip rest : Piece n) : Prop :=
  match splitGroup strip rest f with
  | none => (strip.join rest).Valid a ∧
      f * (strip.join rest).value agent ≤ (1 + f) * w.round.bonus agent w.owner
  | some members => Separated members strip rest

section
variable {f : ℝ} {w : Award n} {agent : Fin n} {strip rest : Piece n}
    (decision : Resolution a f w agent strip rest)

include decision in
public theorem Resolution.retry (h : splitGroup strip rest f = none) :
    (strip.join rest).Valid a ∧
      f * (strip.join rest).value agent ≤ (1 + f) * w.round.bonus agent w.owner := by
  simpa only [Resolution, h] using decision

include decision in
public theorem Resolution.split {members : Finset (Fin n)}
    (h : splitGroup strip rest f = some members) : Separated members strip rest := by
  simpa only [Resolution, h] using decision

end

variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

variable (awards : List (Award n)) {p : Piece n} (hp : p.Valid a)
    (saved : ∀ w ∈ awards, ∃ i cs, Core.IsAllocation a i cs w.round) {block : ℕ}
    (bounds : Bounds n block awards.length)
    {w : Award n} {agent : Fin n} {strip rest : Piece n}
    (cut : Value[a, tape, extract awards p (residueFraction n block)] =
      .disputed w agent strip rest)

include hp saved bounds cut in
/-- Resolve a dispute, retaining the Core allocation and the partition made by extraction. -/
public theorem resolve_dispute_spec :
    ∃ r cutters, Value[a, Replay.remaining cut, run strip rest block] = some r ∧
      IsAllocation a (carrier rest.components) cutters r ∧ w ∈ awards ∧
      Partition a [strip, rest] (carrier p.components) ∧
      Resolution a (residueFraction n block) w agent strip (remainder r) := by
  have hf := bounds.fraction_mem_Icc
  have part := extract_partition (tape := tape) awards hp hf.2 saved
  rw [cut] at part
  obtain ⟨hs, hr, sep, cover⟩ := part.2.pair_spec
  obtain ⟨r, more, ex, _, spec, bound, gap⟩ :=
    run_spec (tape := Replay.remaining cut) (strip := strip) hr block bounds.one_lt bounds.shrink
  have vr := valid_remainder spec
  obtain ⟨i, hi⟩ := disputed_witness awards hp hf.1 hf.2 saved cut
  have restLe := hr.value_mono hp (cover ▸ subset_union_right) i
  have le : (remainder r).value i ≤ n * strip.value i := by
    have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast bounds.one_lt
    nlinarith only [bound i, hi, mul_nonneg hf.1 (sub_nonneg.mpr restLe),
      mul_nonneg (mul_nonneg hf.1 (hp.value_nonneg i)) (sub_nonneg.mpr bounds.loss),
      mul_nonneg (sub_nonneg.mpr hn') (hs.value_nonneg i)]
  have decision := splitGroup_spec vr (hf.2.trans (by exact_mod_cast bounds.one_lt.le)) ⟨i, le⟩ gap
  refine ⟨r, _, ex, spec, part.1, part.2, ?_⟩
  unfold Resolution
  cases h : splitGroup strip (remainder r) (residueFraction n block) with
  | some members => simpa [h] using decision
  | none =>
    rw [h] at decision
    have sep' : Disjoint (carrier strip.components) (carrier (remainder r).components) :=
      sep.mono_right spec.residue_subset
    refine ⟨hs.join vr sep', ?_⟩
    rw [hs.value_join vr sep']
    have bonus := extract_disputed_le awards hp hf.2 saved cut
    nlinarith [decision agent, mul_nonneg hf.1 (sub_nonneg.mpr bonus)]

include hp saved bounds cut in
/-- The fair allocation and decision returned by Discrepancy on a disputed strip. -/
public theorem resolve_dispute : ∃ r, Value[a, Replay.remaining cut,
    run strip rest block] = some r ∧
    Allocation.Partitions r.allocation (carrier r.residue) (carrier rest.components) ∧
    EF ⟨r.allocation, a.valFuns⟩ ∧
      Resolution a (residueFraction n block) w agent strip (remainder r) := by
  obtain ⟨r, _, hr, spec, _, _, decision⟩ :=
    resolve_dispute_spec awards hp saved bounds cut
  exact ⟨r, hr, spec.toPartitions, spec.envyFree, decision⟩

end EnvyFreeCake.Discrepancy
