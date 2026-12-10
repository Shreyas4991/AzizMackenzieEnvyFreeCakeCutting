/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Discrepancy.Separation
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

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

/-- Start with a dispute produced by the extraction program. Both the split and restart
conclusions refer to the actual Core awards and the physical pieces that are returned. -/
public theorem resolve_dispute (awards : List (Award n)) {p : Piece n} (hp : p.Valid a)
    (saved : ∀ w ∈ awards, ∃ i cs, Core.IsAllocation a i cs w.round) {block : ℕ} (hn : 1 < n)
    (f : ℝ) (fraction : f = (((n : ℝ) - 2) / n) ^ block)
    (shrink : (n : ℝ) ^ 2 * f ≤ 1) (loss : (awards.length * (n - 1) : ℕ) * f ≤ 1 / 2)
    {w : Award n} {agent : Fin n} {strip rest : Piece n}
    (cut : Value[a, extract awards p f] = .disputed w agent strip rest) :
    ∃ r, Value[a, run strip rest block] = some r ∧
      Allocation.Partitions r.allocation (carrier r.residue) (carrier rest.components) ∧
      EF ⟨r.allocation, a.valFuns⟩ ∧
      match splitGroup strip (remainder r) f with
      | none => (strip.join (remainder r)).Valid a ∧
          f * (strip.join (remainder r)).value agent ≤ (1 + f) * w.round.bonus agent w.owner
      | some members => members.Nonempty ∧ membersᶜ.Nonempty ∧
          (∀ i ∈ members, n * (remainder r).value i ≤ strip.value i) ∧
          ∀ i ∉ members, n * strip.value i < (remainder r).value i := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : 0 ≤ f := fraction ▸ pow_nonneg (div_nonneg (sub_nonneg.mpr hn') (Nat.cast_nonneg _)) _
  have small : f ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) ^ 2 - 1 by nlinarith) hf]
  have part := extract_partition awards hp small saved
  rw [cut] at part
  obtain ⟨hs, hr, sep, cover⟩ := part.2.pair_spec
  obtain ⟨r, _, ex, _, spec, bound, gap⟩ :=
    run_spec (strip := strip) hr block hn (fraction ▸ shrink)
  have vr : (remainder r).Valid a := ⟨spec.ordered, spec.cached⟩
  have vw := disputed_witness awards hp hf small saved cut
  obtain ⟨i, hi⟩ := vw
  have restLe : rest.value i ≤ p.value i := by
    rw [hr.value_eq, hp.value_eq]
    exact measureReal_mono (cover ▸ subset_union_right)
  have le : (remainder r).value i ≤ n * strip.value i := by
    have v := bound i
    rw [← fraction] at v
    have pos : 0 ≤ p.value i := hp.value_eq a i ▸ measureReal_nonneg
    have other : 0 ≤ strip.value i := hs.value_eq a i ▸ measureReal_nonneg
    nlinarith only [v, hi, mul_nonneg hf (sub_nonneg.mpr restLe),
      mul_nonneg (mul_nonneg hf pos) (sub_nonneg.mpr loss),
      mul_nonneg (sub_nonneg.mpr hn') other]
  have decision := splitGroup_spec vr (small.trans (by linarith)) ⟨i, le⟩ gap
  refine ⟨r, ex, spec.toPartitions, spec.envyFree, ?_⟩
  cases h : splitGroup strip (remainder r) f with
  | some members => simpa [h] using decision
  | none =>
    rw [h] at decision
    have sep' : Disjoint (carrier strip.components) (carrier (remainder r).components) :=
      sep.mono_right spec.residue_subset
    have joined := hs.join vr sep'
    refine ⟨joined, ?_⟩
    have sum : (strip.join (remainder r)).value agent =
        strip.value agent + (remainder r).value agent := by
      rw [joined.value_eq, Piece.carrier_join, measureReal_union sep' (measurableSet_carrier _),
        hs.value_eq, vr.value_eq]
    have bonus := extract_disputed_le awards hp small saved cut
    rw [sum]
    nlinarith [decision agent, mul_nonneg hf (sub_nonneg.mpr bonus)]

end EnvyFreeCake.Discrepancy
