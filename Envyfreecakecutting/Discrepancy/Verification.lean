/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Discrepancy.Group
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

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

@[simp] public theorem remainder_components (r : Result n) :
    (remainder r).components = r.residue := by simp [remainder]

omit [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)] in
public theorem valid_remainder {cake : Set UnitI} {cutters : List (Fin n)} {r : Result n}
    (h : IsAllocation a cake cutters r) : (remainder r).Valid a := ⟨h.ordered, h.cached⟩

/-- After a sweep, each cutter values the remaining piece at most the fraction
corresponding to a lower bound on their number of turns. -/
public theorem remainder_value_le {p : Piece n} (hp : p.Valid a) (hn : 1 < n)
    {cutters : List (Fin n)} {r : Result n} (exec :
      Value[a, tape, iterate cutters p.cache p.components] =
      some r) (agent : Fin n) {k : ℕ} (count : k ≤ cutters.count agent) :
    (remainder r).value agent ≤ residueFraction n k * p.value agent := by
  have valid := valid_remainder (isAllocation_of_iterate hp.ordered hp.cached exec)
  rw [valid.value_eq, hp.value_eq, remainder_components]
  exact (residue_value_iterate_le agent hn _ _ _ hp.ordered hp.cached exec).trans
    (mul_le_mul_of_nonneg_right (residueFraction_antitone hn count) measureReal_nonneg)

private theorem closeGap_spec {strip rest : Piece n} (hr : rest.Valid a)
    {block fuel : ℕ} (hn : 1 < n) (shrink : (n : ℝ) ^ 2 * residueFraction n block ≤ 1)
    {cutters : List (Fin n)} {r : Result n} (exec : Value[a, tape, iterate cutters rest.cache
      rest.components] = some r) (budget : n ≤ (group strip (remainder r)).card + fuel) :
    ∃ final more, Value[a, Replay.remaining exec, closeGap strip block fuel r] = some final ∧
      Value[a, tape, iterate (cutters ++ more) rest.cache rest.components] = some final ∧
      more.length ≤ fuel * block ∧
      ∀ i ∉ group strip (remainder final), n * strip.value i < (remainder final).value i := by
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
      have spec := isAllocation_of_iterate hr.ordered hr.cached exec
      have hm := List.find?_some hfind
      simp only [middle, decide_eq_true_eq] at hm
      obtain ⟨next, hx, hs⟩ := iterate_spec (tape := Replay.remaining exec)
        (List.replicate block agent) r.cache r.residue
        spec.ordered spec.cached
      let combined := { next with allocation := Allocation.union r.allocation next.allocation }
      have he := iterate_append exec hx
      have bound := remainder_value_le (valid_remainder spec) hn hx agent
        (k := block) (by simp)
      have strict : (group strip (remainder r)).card < (group strip (remainder combined)).card :=
        Finset.card_lt_card (group_ssubset_of_shrink
          ((valid_remainder hs).value_mono (valid_remainder spec) hs.residue_subset)
          (mt mem_group.mp hm.2.not_ge) hm.1 ((valid_remainder spec).value_nonneg agent)
          bound shrink)
      obtain ⟨final, more, hf, he', len, gap⟩ := ih (r := combined) he (by omega)
      refine ⟨final, List.replicate block agent ++ more, ?_, ?_, ?_, gap⟩
      · simpa only [closeGap, hfind, Replay.eval_bind, hx, Replay.remaining,
          time_iterate_append exec, RWCosts.add_marks, List.drop_drop] using hf
      · simpa [List.append_assoc] using he'
      · simp only [List.length_append, List.length_replicate, Nat.succ_mul]
        omega

/-- Core accounts for every point outside the disputed strip. At exit each agent either
belongs to the high-value group or values the strip below one nth of the residue. -/
public theorem run_spec {strip rest : Piece n} (hr : rest.Valid a) (block : ℕ) (hn : 1 < n)
    (shrink : (n : ℝ) ^ 2 * residueFraction n block ≤ 1) :
    ∃ final more, Value[a, tape, run strip rest block] = some final ∧ more.length ≤ n * block ∧
      IsAllocation a (carrier rest.components) (cutterBlocks n block ++ more) final ∧
      (∀ i, (remainder final).value i ≤ residueFraction n block * rest.value i) ∧
      ∀ i ∉ group strip (remainder final), n * strip.value i < (remainder final).value i := by
  obtain ⟨r, hr', _⟩ := iterate_spec (tape := tape) (cutterBlocks n block) _ _ hr.ordered hr.cached
  obtain ⟨final, more, hf, he, len, gap⟩ := closeGap_spec (strip := strip) hr hn shrink hr'
    (fuel := n) (Nat.le_add_left ..)
  have spec := isAllocation_of_iterate hr.ordered hr.cached he
  refine ⟨final, more, by simpa [run, hr'] using hf, len, spec, ?_, gap⟩
  exact fun i ↦ remainder_value_le hr hn he i (by simp)

end EnvyFreeCake.Discrepancy
