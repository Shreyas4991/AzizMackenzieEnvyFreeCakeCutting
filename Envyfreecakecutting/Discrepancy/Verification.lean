/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Discrepancy.Program
public import Envyfreecakecutting.Extraction.Verification
public import Envyfreecakecutting.Core.Sweep.Shrinkage
import all Envyfreecakecutting.Discrepancy.Program

/-!
# Why Discrepancy finishes

After a block of turns, the selected agent values the residue so little that they join the
group receiving the strip. This group only grows as other agents cut. Consequently at most
one extra block per agent suffices. The resulting shares are the shares of an envy-free Core
sweep, and every agent outside the group strictly prefers one nth of the residue to the strip.
-/

namespace EnvyFreeCake.Discrepancy

open Algolean.Algorithms MeasureTheory Extraction Core.Sweep Residue

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

@[simp] public theorem mem_group {strip rest : Piece n} {agent : Fin n} :
    agent ∈ group strip rest ↔ n * rest.value agent ≤ strip.value agent := by simp [group]

omit [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)] in
private theorem valid_remainder {cs : List Component} {cutters : List (Fin n)} {r : Result n}
    (h : IsAllocation a (carrier cs) cutters r) : (remainder r).Valid a := ⟨h.ordered, h.cached⟩

private theorem closeGap_spec {strip rest : Piece n} (hr : rest.Valid a)
    {block fuel : ℕ} (hn : 1 < n) (shrink : (n : ℝ) ^ 2 * (((n : ℝ) - 2) / n) ^ block ≤ 1)
    {cutters : List (Fin n)} {r : Result n} (exec : Value[a, iterate cutters rest.cache
      rest.components] = some r) (budget : n ≤ (group strip (remainder r)).card + fuel) :
    ∃ final more, Value[a, closeGap strip block fuel r] = some final ∧
      Value[a, iterate (cutters ++ more) rest.cache rest.components] = some final ∧
      more.length ≤ fuel * block ∧
      ∀ i ∉ group strip (remainder final), n * strip.value i < (remainder final).value i := by
  have spec : IsAllocation a (carrier rest.components) cutters r := by
    obtain ⟨_, he, spec⟩ := iterate_spec cutters rest.cache rest.components hr.ordered hr.cached
    exact Option.some.inj (he.symm.trans exec) ▸ spec
  induction fuel generalizing cutters r with
  | zero =>
    refine ⟨r, [], rfl, by simpa using exec, by simp, ?_⟩
    have hu : group strip (remainder r) = Finset.univ := by
      apply Finset.eq_univ_of_card
      apply le_antisymm (Finset.card_le_univ _)
      simpa using budget
    simp [hu]
  | succ fuel ih =>
    cases hfind : (List.finRange n).find? (middle strip (remainder r)) with
    | none =>
      refine ⟨r, [], by simp [closeGap, hfind], by simpa using exec, by simp, ?_⟩
      intro i hi
      have h := List.find?_eq_none.mp hfind i (List.mem_finRange i)
      simpa [middle, lt_of_not_ge (mt mem_group.mpr hi)] using h
    | some agent =>
      have hm := List.find?_some hfind
      simp only [middle, decide_eq_true_eq] at hm
      obtain ⟨next, hx, hs⟩ := iterate_spec (List.replicate block agent) r.cache r.residue
        spec.ordered spec.cached
      let combined := { next with allocation := Allocation.union r.allocation next.allocation }
      have he := iterate_append exec hx
      have sub : group strip (remainder r) ⊆ group strip (remainder combined) := by
        intro i hi
        apply mem_group.mpr
        apply le_trans _ (mem_group.mp hi)
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        change (remainder next).value i ≤ (remainder r).value i
        rw [(valid_remainder hs).value_eq, (valid_remainder spec).value_eq]
        exact measureReal_mono hs.residue_subset
      have ha : agent ∈ group strip (remainder combined) := by
        apply mem_group.mpr
        change n * (remainder next).value agent ≤ strip.value agent
        have h := residue_value_replicate_le agent hn block _ _ spec.ordered spec.cached hx
        have old := (valid_remainder spec).value_eq a agent
        have new := (valid_remainder hs).value_eq a agent
        change (remainder next).value agent =
          ((a.valFuns agent).val : Measure UnitI).real (carrier next.residue) at new
        change (remainder r).value agent =
          ((a.valFuns agent).val : Measure UnitI).real (carrier r.residue) at old
        change _ ≤ _ * ((a.valFuns agent).val : Measure UnitI).real (carrier r.residue) at h
        rw [← old, ← new] at h
        have hn' : 0 < (n : ℝ) := by positivity
        have hz : 0 ≤ (remainder r).value agent := old.trans_ge measureReal_nonneg
        apply le_of_mul_le_mul_left _ hn'
        apply le_trans _ hm.1
        nlinarith only [mul_nonneg (sub_nonneg.mpr shrink) hz,
          mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr h)]
      have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨sub, fun eq ↦ (not_le.mpr hm.2) (mem_group.mp (eq ▸ ha))⟩)
      obtain ⟨final, more, hf, he', len, gap⟩ := ih (r := combined) he (by omega)
        (by obtain ⟨s, hh, spec⟩ := iterate_spec _ _ _ hr.ordered hr.cached
            rwa [← show s = combined from Option.some.inj (hh.symm.trans he)])
      refine ⟨final, List.replicate block agent ++ more, ?_, ?_, ?_, gap⟩
      · simpa only [closeGap, hfind, Prog.eval_bind, hx] using hf
      · simpa [List.append_assoc] using he'
      · simp only [List.length_append, List.length_replicate, Nat.succ_mul]
        omega

/-- Core accounts for every point outside the disputed strip. At exit each agent either
belongs to the high-value group or values the strip below one nth of the residue. -/
public theorem run_spec {strip rest : Piece n} (hr : rest.Valid a) (block : ℕ) (hn : 1 < n)
    (shrink : (n : ℝ) ^ 2 * (((n : ℝ) - 2) / n) ^ block ≤ 1) :
    ∃ final more, Value[a, run strip rest block] = some final ∧ more.length ≤ n * block ∧
      IsAllocation a (carrier rest.components) (cutterBlocks n block ++ more) final ∧
      (∀ i, (remainder final).value i ≤ (((n : ℝ) - 2) / n) ^ block * rest.value i) ∧
      ∀ i ∉ group strip (remainder final), n * strip.value i < (remainder final).value i := by
  obtain ⟨r, hr', _⟩ := iterate_spec (cutterBlocks n block) _ _ hr.ordered hr.cached
  obtain ⟨final, more, hf, he, len, gap⟩ := closeGap_spec (strip := strip) hr hn shrink hr'
    (fuel := n) (Nat.le_add_left ..)
  obtain ⟨s, hs, spec⟩ := iterate_spec (cutterBlocks n block ++ more) _ _ hr.ordered hr.cached
  obtain rfl : s = final := Option.some.inj (hs.symm.trans he)
  refine ⟨s, more, by simpa [run, hr'] using hf, len, spec, ?_, gap⟩
  intro i
  have bound := residue_value_iterate_le i hn _ _ _ hr.ordered hr.cached he
  rw [(valid_remainder spec).value_eq, hr.value_eq]
  refine bound.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  apply pow_le_pow_of_le_one
  · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (Nat.cast_nonneg _)
  · apply (div_le_one (by exact_mod_cast Nat.zero_lt_of_lt hn)).mpr
    linarith
  · simp

/-- A disputed strip with a witness who values it highly enough yields either a restart or
two nonempty smaller groups. Every member has the value guarantee needed for their group. -/
public theorem splitGroup_spec {strip rest : Piece n} (hr : rest.Valid a) {fraction : ℝ}
    (hf : fraction ≤ n)
    (witness : ∃ i, rest.value i ≤ n * strip.value i)
    (gap : ∀ i ∉ group strip rest, n * strip.value i < rest.value i) :
    match splitGroup strip rest fraction with
    | none => ∀ i, fraction * rest.value i ≤ strip.value i
    | some members => members.Nonempty ∧ membersᶜ.Nonempty ∧
        (∀ i ∈ members, n * rest.value i ≤ strip.value i) ∧
        ∀ i ∉ members, n * strip.value i < rest.value i := by
  by_cases h : ∀ i, fraction * rest.value i ≤ strip.value i
  · simp [splitGroup, h]
  · simp only [splitGroup, ite_eq_right h]
    obtain ⟨i, hi⟩ := witness
    push Not at h
    obtain ⟨j, hj⟩ := h
    refine ⟨⟨i, by by_contra h; exact (gap i h).not_ge hi⟩, ⟨j, ?_⟩,
      fun _ h ↦ mem_group.mp h, gap⟩
    apply Finset.mem_compl.mpr
    exact fun h ↦ hj.not_ge ((mul_le_mul_of_nonneg_right hf (by
      rw [hr.value_eq]; positivity)).trans (mem_group.mp h))

end EnvyFreeCake.Discrepancy
