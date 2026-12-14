/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Core.Offers
import Envyfreecakecutting.EqualPieces.CachedVerification
import all Envyfreecakecutting.Core.Program

/-!
# Correctness of Core

Starting with an ordered residue and its cached values, Core gives each agent a share they
value at least as much as anyone else's. The cutter receives one whole piece and, when there
is another participant, so does at least one other agent. The shares and the new residue
partition the input. The returned cache supplies the values needed for another call.
-/

namespace EnvyFreeCake.Core

open Algolean.Algorithms MeasureTheory Residue SubCore.Recursive

variable {tape : List UnitI}

variable {n : ℕ} (a : AllocInstance (Fin n) UnitI) (agent : Fin n)

/-- Guarantees about the allocation, the cutter's original division, and the remaining cake. -/
public structure IsAllocation (cs : List Component) (r : Result n) : Prop where
  envyFree : EF ⟨r.allocation, a.valFuns⟩
  awardValue_eq : ∀ i j, r.awardValue i j =
    ((a.valFuns i).val : Measure UnitI).real (r.allocation.alloc j)
  partition : EqualPieces.IsPartition cs r.pieces
  equalValue : ∀ l, ((a.valFuns agent).val : Measure UnitI).real (carrier (r.pieces l)) =
    ((a.valFuns agent).val : Measure UnitI).real (carrier cs) / n
  labels : Function.Bijective fun i ↦ (r.award i).label
  subset : ∀ i, r.allocation.alloc i ⊆ carrier (r.pieces (r.award i).label)
  cutterWhole : r.allocation.alloc agent = carrier (r.pieces (r.award agent).label)
  otherWhole : 1 < n → ∃ i ≠ agent, r.allocation.alloc i = carrier (r.pieces (r.award i).label)
  disjoint : Pairwise fun i j ↦ Disjoint (r.allocation.alloc i) (r.allocation.alloc j)
  disjointResidue : ∀ i, Disjoint (r.allocation.alloc i) (carrier r.residue)
  covers : (⋃ i, r.allocation.alloc i) ∪ carrier r.residue = carrier cs
  ordered : Ordered r.residue
  cached : ∀ i, CacheCorrect (a.valFuns i) (r.history.cache i) r.residue

@[simp] public theorem Result.bonus_self (r : Result n) (agent : Fin n) :
    r.bonus agent agent = 0 := by
  simp [Result.bonus]

/-- The recorded bonus is the difference between the values of the two physical shares. -/
public theorem IsAllocation.bonus_eq {a : AllocInstance (Fin n) UnitI} {cutter : Fin n}
    {cs : List Component} {r : Result n} (h : IsAllocation a cutter cs r) (agent other : Fin n) :
    let μ : Measure UnitI := (a.valFuns agent).val
    r.bonus agent other =
      μ.real (r.allocation.alloc agent) - μ.real (r.allocation.alloc other) := by
  simp only [Result.bonus, h.awardValue_eq]

/-- Every agent's bonus over every other agent is nonnegative in a Core allocation. -/
public theorem IsAllocation.bonus_nonneg {a : AllocInstance (Fin n) UnitI} {cutter : Fin n}
    {cs : List Component} {r : Result n} (h : IsAllocation a cutter cs r) (agent other : Fin n) :
    0 ≤ r.bonus agent other := by
  rw [h.bonus_eq]
  exact sub_nonneg.mpr (Allocation.ef_iff_measureReal.mp h.envyFree agent other)

/-- With at least two agents, the two whole awards remove at least twice the cutter's
equal share from the residue, as measured by the cutter. -/
public theorem IsAllocation.residue_value_le {a : AllocInstance (Fin n) UnitI} {agent : Fin n}
    {cs : List Component} {r : Result n} (h : IsAllocation a agent cs r) (hn : 1 < n) :
    let μ : Measure UnitI := (a.valFuns agent).val
    μ.real (carrier r.residue) ≤ μ.real (carrier cs) - 2 * (μ.real (carrier cs) / n) := by
  obtain ⟨i, hi, whole⟩ := h.otherWhole hn
  have inside : (r.allocation.alloc agent ∪ r.allocation.alloc i) ∪ carrier r.residue
      ⊆ carrier cs := by
    rw [← h.covers]
    exact Set.union_subset_union_left _ (Set.union_subset (Set.subset_iUnion _ agent)
      (Set.subset_iUnion _ i))
  have mass := measureReal_mono (μ := ((a.valFuns agent).val : Measure UnitI)) inside
  rw [measureReal_union (disjoint_sup_left.mpr ⟨h.disjointResidue agent, h.disjointResidue i⟩)
    (measurableSet_carrier _), measureReal_union (h.disjoint hi.symm)
      (r.allocation.allocMeasurable i),
    h.cutterWhole, whole, h.equalValue, h.equalValue] at mass
  linarith

/-- The two whole awards leave at most the fraction `(n - 2) / n` in the cutter's measure. -/
public theorem IsAllocation.residue_value_le_mul {a : AllocInstance (Fin n) UnitI} {agent : Fin n}
    {cs : List Component} {r : Result n}
    (h : IsAllocation a agent cs r) (hn : 1 < n) :
    let μ : Measure UnitI := (a.valFuns agent).val
    μ.real (carrier r.residue) ≤ (((n : ℝ) - 2) / n) * μ.real (carrier cs) := by
  apply (h.residue_value_le hn).trans_eq
  have pos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  field_simp

/-- On an ordered input with correct cached values, the Core query program always returns
an envy-free allocation and a residue satisfying the same input conditions. -/
public theorem run_spec [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (cache : Fin n → Component → ℝ) (cs : List Component) (ordered : Ordered cs)
    (cached : ∀ i, CacheCorrect (a.valFuns i) (cache i) cs) :
    ∃ r, Value[a, tape, run agent cache cs] = some r ∧ IsAllocation a agent cs r := by
  let agents := List.finRange n
  let hn := Nat.zero_lt_of_lt agent.isLt
  generalize hd : Value[a, tape, EqualPieces.equalPiecesWithCache agent agents cache cs n hn] =
    division
  have eq := EqualPieces.pieces_equalPiecesWithCache (tape := tape) a agent agents
      (List.mem_finRange agent) cache cs n hn
  rw [hd] at eq
  have partition : EqualPieces.IsPartition cs division.1 := by
    exact eq ▸ EqualPieces.partition_equalPieces a agent _ cs n hn ordered
  have value (l) : ((a.valFuns agent).val : Measure UnitI).real (carrier (division.1 l)) =
      ((a.valFuns agent).val : Measure UnitI).real (carrier cs) / n := by
    rw [eq]
    exact EqualPieces.measureReal_equalPieces a agent (cache agent) cs n hn ordered (cached agent) l
  have rows l i (_ : i ∈ (Finset.univ : Finset (Fin n))) :=
      EqualPieces.cacheCorrect_equalPiecesWithCache (tape := tape)
    a agent agents cache cs n hn i (List.mem_finRange i) (cached i) l
  simp only [hd] at rows
  obtain ⟨r, hr, h⟩ := offer_spec (tape := tape.drop Complexity[a, tape,
    EqualPieces.equalPiecesWithCache agent agents cache cs n hn].marks)
      a agent division.2 division.1 partition.ordered (fun l i ↦
    rows l i (by simp))
    (fun l j ↦ (value l).trans (value j).symm)
  refine ⟨r, ?_, ?_⟩
  · simp only [run, Replay.eval_bind]
    dsimp [agents] at hd
    rw [hd]
    exact hr
  have part := h.input.symm ▸ partition
  have valid := h.input.symm ▸ h.valid
  exact ⟨h.envyFree, h.awardValue_eq, part, h.input.symm ▸ value, h.labels, fun i ↦
    valid.physical.suffix_subset (r.award i),
    h.input.symm ▸ h.cutterWhole, h.input.symm ▸ h.otherWhole,
      r.disjoint_shares valid part h.labels.1,
    r.disjoint_residue valid part h.labels.1, r.covers part
      (h.input.symm ▸ h.coversLabel) h.labels.2,
    r.ordered_residue valid part h.labels.1, r.cacheCorrect_residue valid.physical⟩

end EnvyFreeCake.Core
