/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Discrepancy.Program
public import Envyfreecakecutting.Extraction.Verification
import all Envyfreecakecutting.Discrepancy.Program

/-!
# Which agents receive the disputed strip

The group consists of agents who value the strip at least n times as much as the residue.
Shrinking the residue can only enlarge the group. When no agent lies between the two
thresholds, a dispute either ends in a restart or separates the agents into two groups.
-/

namespace EnvyFreeCake.Discrepancy

open Algolean.Algorithms MeasureTheory Extraction

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}

@[simp, grind =] public theorem mem_group {strip rest : Piece n} {agent : Fin n} :
    agent ∈ group strip rest ↔ n * rest.value agent ≤ strip.value agent := by simp [group]

/-- Members prefer the strip by a factor of at least n. All other agents strictly
prefer the residue by the same factor. Both groups have an agent. -/
public structure Separated (members : Finset (Fin n)) (strip rest : Piece n) : Prop where
  members_nonempty : members.Nonempty
  compl_nonempty : membersᶜ.Nonempty
  high : ∀ i ∈ members, n * rest.value i ≤ strip.value i
  low : ∀ i ∉ members, n * strip.value i < rest.value i

/-- An agent who qualified for the strip still qualifies after the residue shrinks. -/
public theorem group_mono {strip old new : Piece n} (le : ∀ i, new.value i ≤ old.value i) :
    group strip old ⊆ group strip new := fun i hi ↦
  mem_group.mpr ((mul_le_mul_of_nonneg_left (le i) (Nat.cast_nonneg n)).trans (mem_group.mp hi))

/-- Shrinking the residue by a factor of at most `1 / n²` brings a new agent into the
group if they valued the old residue at most n times as much as the strip. -/
public theorem group_ssubset_of_shrink {strip old new : Piece n} {agent : Fin n} {f : ℝ}
    (mono : ∀ i, new.value i ≤ old.value i) (outside : agent ∉ group strip old)
    (close : old.value agent ≤ n * strip.value agent) (nonneg : 0 ≤ old.value agent)
    (shrink : new.value agent ≤ f * old.value agent) (scale : (n : ℝ) ^ 2 * f ≤ 1) :
    group strip old ⊂ group strip new := by
  apply (group_mono mono).ssubset_of_not_subset
  intro sub
  apply outside (sub ?_)
  apply mem_group.mpr
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt agent.isLt
  apply le_of_mul_le_mul_left _ hn
  apply le_trans _ close
  nlinarith only [mul_nonneg (sub_nonneg.mpr scale) nonneg,
    mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr shrink)]

variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

/-- A disputed strip with a witness who values it highly enough yields either a restart or
two nonempty smaller groups. Every member has the value guarantee needed for their group. -/
public theorem splitGroup_spec {strip rest : Piece n} (hr : rest.Valid a) {fraction : ℝ}
    (hf : fraction ≤ n)
    (witness : ∃ i, rest.value i ≤ n * strip.value i)
    (gap : ∀ i ∉ group strip rest, n * strip.value i < rest.value i) :
    match splitGroup strip rest fraction with
    | none => ∀ i, fraction * rest.value i ≤ strip.value i
    | some members => Separated members strip rest := by
  by_cases h : ∀ i, fraction * rest.value i ≤ strip.value i
  · simp [splitGroup, h]
  · simp only [splitGroup, ite_eq_right h]
    obtain ⟨i, hi⟩ := witness
    push Not at h
    obtain ⟨j, hj⟩ := h
    refine ⟨⟨i, by by_contra h; exact (gap i h).not_ge hi⟩, ⟨j, ?_⟩,
      fun _ h ↦ mem_group.mp h, gap⟩
    apply Finset.mem_compl.mpr
    exact fun h ↦ hj.not_ge <|
      (mul_le_mul_of_nonneg_right hf (hr.value_nonneg j)).trans (mem_group.mp h)

end EnvyFreeCake.Discrepancy
