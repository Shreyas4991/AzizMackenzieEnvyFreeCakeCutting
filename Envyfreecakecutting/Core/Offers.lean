/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Core.Fairness
public import Envyfreecakecutting.Core.Residue
import Envyfreecakecutting.EqualPieces.CachedVerification
import Envyfreecakecutting.SubCore.Recursive.Correctness
import Envyfreecakecutting.SubCore.Recursive.Cells
import Envyfreecakecutting.SubCore.Recursive.Root
import all Envyfreecakecutting.Core.Program
import all Envyfreecakecutting.SubCore.Recursive.Advance
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Recursive.Gaps

/-!
# Allocating an existing family of equally valued pieces

The cutter may supply pieces from several free gaps. SubCore offers a suffix of a distinct
label to each other agent. The cutter gets the remaining label whole. Equal cutter values
and the agents' comparisons with the unused label make this family of offers envy-free.
-/

namespace EnvyFreeCake.Core

open Algolean.Algorithms MeasureTheory Residue SubCore.Recursive

variable {tape : List UnitI}

variable {n : ℕ} (a : AllocInstance (Fin n) UnitI) (agent : Fin n)

/-- Facts about the actual offers, including the subdivisions made on each input label. -/
public structure IsOffer (cache : Fin n → Component → ℝ) (pieces : Fin n → List Component)
    (r : Result n) : Prop where
  input : r.pieces = pieces
  valid : r.history.Valid a Finset.univ pieces
  awardValue_eq : ∀ i j, r.awardValue i j =
    ((a.valFuns i).val : Measure UnitI).real (r.allocation.alloc j)
  envyFree : EF ⟨r.allocation, a.valFuns⟩
  labels : Function.Bijective fun i ↦ (r.award i).label
  cutterWhole : r.allocation.alloc agent = carrier (pieces (r.award agent).label)
  otherWhole : 1 < n → ∃ i ≠ agent, r.allocation.alloc i = carrier (pieces (r.award i).label)
  coversLabel : ∀ l, carrier ((r.history.gaps l).flatMap Gap.components) = carrier (pieces l)

  cellsOrdered : ∀ l, Ordered ((r.history.gaps l).flatMap Gap.components)
  preserves : ∀ i ds, CacheCorrect (a.valFuns i) (cache i) ds →
    CacheCorrect (a.valFuns i) (r.history.cache i) ds

private theorem freeLabel_spec {r : SubCore.Recursive.Result (Fin n) (Fin n)}
    (h : ∃ l, ∀ p ∈ r.awards, p.2.label ≠ l) :
    ∃ l, freeLabel r = some l ∧ ∀ p ∈ r.awards, p.2.label ≠ l := by
  cases eq : freeLabel r with
  | none =>
    obtain ⟨l,hl⟩ := h
    obtain ⟨i, e, hp, he⟩ : ∃ i e, (i, e) ∈ r.awards ∧ e.label = l := by
      simpa [List.any_eq_false] using List.find?_eq_none.mp eq l (List.mem_finRange l)
    exact False.elim (hl (i, e) hp he)
  | some l =>
    refine ⟨l,rfl,?_⟩
    simpa [List.any_eq_false] using List.find?_some eq

private theorem labels_bijective {r : SubCore.Recursive.Result (Fin n) (Fin n)}
    {result : Result n} {label : Fin n} {players ms}
    (aw : ValidAwards players ms r.awards) (free : ∀ p ∈ r.awards, p.2.label ≠ label)
    (cutter : result.award agent = ⟨label, 0⟩)
    (other : ∀ i, i ≠ agent → (i, result.award i) ∈ r.awards) :
    Function.Bijective fun i ↦ (result.award i).label := by
  apply Finite.injective_iff_bijective.mp
  intro i j hij
  by_cases hi : i = agent
  · subst i
    by_contra hj
    exact free _ (other j (Ne.symm hj)) (by simpa [cutter] using hij.symm)
  · by_cases hj : j = agent
    · subst j
      exact False.elim (free _ (other i hi) (by simpa [cutter] using hij))
    · exact congrArg Prod.fst (List.inj_on_of_nodup_map aw.distinct
        (other i hi) (other j hj) hij)

private theorem other_whole {cache : Fin n → Component → ℝ} {pieces : Fin n → List Component}
    {r : SubCore.Recursive.Result (Fin n) (Fin n)} (label : Fin n)
    (rootEq : Value[a, tape, root Finset.univ ((List.finRange n).erase agent)
      cache pieces Finset.univ] = some r) (hn' : 1 < n) :
    let result := finish agent label pieces r
    ∃ i ≠ agent, result.allocation.alloc i = carrier (pieces (result.award i).label) := by
  let result := finish agent label pieces r
  let players := (List.finRange n).erase agent
  have nd := (List.nodup_finRange n).erase agent
  have len : players.length = n - 1 := by
    simp [players, List.length_erase_of_mem (List.mem_finRange agent)]
  have aw := root_validAwards a _ _ _ _ _ nd rootEq
  have ne : players ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨⟨i,e⟩,hp,_,hw⟩ := root_hasWhole a _ _ _ _ _ nd ne rootEq
  have hi := ((List.nodup_finRange n).mem_erase_iff.mp
    (aw.participants.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) hp))).1
  have lookup := lookup_of_mem (aw.participants.nodup_iff.mpr nd) hp
  have award : result.award i = e := by simp [result,finish,hi,lookup]
  refine ⟨i, hi, ?_⟩
  change carrier (r.history.suffix (result.award i)) = carrier (pieces (result.award i).label)
  simpa only [award] using hw

private theorem finish_envyFree [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {pieces : Fin n → List Component} {r : SubCore.Recursive.Result (Fin n) (Fin n)}
    {players b cache} {label : Fin n}
    (input : CallInput a Finset.univ pieces players
      ((Finset.univ : Finset (Fin n)).sort.map fun k ↦ ⟨k, 0⟩) b (.root cache pieces))
    (contract : CallResult a Finset.univ pieces players
      ((Finset.univ : Finset (Fin n)).sort.map fun k ↦ ⟨k, 0⟩) b (.root cache pieces) r)
    (free : ∀ p ∈ r.awards, p.2.label ≠ label)
    (equal : ∀ l j, ((a.valFuns agent).val : Measure UnitI).real (carrier (pieces l)) =
      ((a.valFuns agent).val : Measure UnitI).real (carrier (pieces j))) :
    let result := finish agent label pieces r
    result.award agent = ⟨label, 0⟩ →
    (∀ i, i ≠ agent → (i, result.award i) ∈ r.awards) →
    result.allocation.alloc agent = carrier (pieces (result.award agent).label) →
    EF ⟨result.allocation, a.valFuns⟩ := by
  intro result cutter other cutterWhole
  have inside i := contract.valid.physical.suffix_subset (result.award i)
  apply ef_of_whole a agent result.allocation (fun l ↦ carrier (pieces l))
      (fun i ↦ (result.award i).label) cutterWhole (fun l ↦ equal l _) inside
  · exact fun i hi j hj ↦ contract.physical_envyFree (p := (i,result.award i)) (q :=
        (j,result.award j))
        input.observed (other i hi) (other j hj)
  · intro i hi
    rw [cutter]
    have hm : (⟨label,0⟩ : Entry _) ∈ (Finset.univ : Finset (Fin n)).sort.map (fun k ↦ ⟨k,0⟩) :=
      List.mem_map.mpr ⟨label,by simp,rfl⟩
    change ((a.valFuns i).val : Measure UnitI).real (carrier (pieces label)) ≤
      ((a.valFuns i).val : Measure UnitI).real (carrier (r.history.suffix (result.award i)))
    simpa only [suffix_root_whole] using
      contract.physical_unallocated (p := (i,result.award i)) input (other i hi) hm free

/-- SubCore and the unused whole label yield envy-free offers whenever the cutter values
all the supplied pieces equally. -/
public theorem offer_spec [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (cache : Fin n → Component → ℝ) (pieces : Fin n → List Component)
    (ordered : ∀ l, Ordered (pieces l)) (cached : ∀ l i, CacheCorrect (a.valFuns i)
      (cache i) (pieces l))
    (equal : ∀ l j, ((a.valFuns agent).val : Measure UnitI).real (carrier (pieces l)) =
      ((a.valFuns agent).val : Measure UnitI).real (carrier (pieces j))) :
    ∃ r, Value[a, tape, offer agent cache pieces] = some r ∧ IsOffer a agent cache pieces r := by
  let players := (List.finRange n).erase agent
  have nd := (List.nodup_finRange n).erase agent
  have len : players.length = n - 1 := by
    simp [players, List.length_erase_of_mem (List.mem_finRange agent)]
  have room : players.length < (Finset.univ : Finset (Fin n)).card := by
    simpa [len] using Nat.sub_lt (Nat.zero_lt_of_lt agent.isLt) Nat.one_pos
  have input := CallInput.root players nd (fun i _ ↦ Finset.mem_univ i) ordered (fun l i _ ↦
      cached l i) Finset.univ room.le
  obtain ⟨r,he,contract⟩ := SubCore.Recursive.run_spec (tape := tape) input
  have rootEq : Value[a, tape, root Finset.univ players cache pieces Finset.univ] = some r := he
  obtain ⟨l,_,hl⟩ := root_exists_unallocated a _ _ _ _ _ nd room rootEq
  obtain ⟨label,hlabel,free⟩ := freeLabel_spec ⟨l,hl⟩
  let result := finish agent label pieces r
  refine ⟨result,?_,?_⟩
  · dsimp [players] at rootEq
    simp [offer, rootEq, assign, hlabel, result]
  have cutter : result.award agent = ⟨label,0⟩ := by simp [result,finish]
  have other (i) (hi : i ≠ agent) : (i,result.award i) ∈ r.awards := by
    obtain ⟨e,he⟩ := awards_on contract.awards nd
      ((List.nodup_finRange n).mem_erase_iff.mpr ⟨hi, List.mem_finRange i⟩)
    simpa [result,finish,hi,he] using lookup_mem he
  have whole (l) : carrier (r.history.suffix ⟨l,0⟩) = carrier (pieces l) := by
    simpa using (History.orderedKeys_root cache pieces).carrier_suffix_run
      (History.isMargin_root cache pieces l) he
  have cutterWhole : result.allocation.alloc agent =
      carrier (pieces (result.award agent).label) := by
    change carrier (r.history.suffix (result.award agent)) = _
    rw [cutter]
    exact whole _
  have all (l) : carrier ((r.history.gaps l).flatMap Gap.components) = carrier (pieces l) := by
    have h := List.filter_eq_self.mpr fun g hg ↦ decide_eq_true ((contract.valid.keys l).left_le hg)
    simpa [History.suffix,h] using whole l
  have cells := cells_root ordered (fun l i _ ↦ cached l i) rootEq
  refine ⟨rfl, contract.valid, ?_, ?_,
    labels_bijective agent (result := result) contract.awards free cutter other,
    cutterWhole, other_whole a agent label rootEq, all, cells.1, fun i ↦
    cells.2 i (by simp)⟩
  · intro i j
    apply contract.valid.valued.physical_suffix contract.valid.keys contract.valid.disjoint
      (agent := i) (ha := Finset.mem_univ i)
    by_cases hj : j = agent
    · subst j
      rw [cutter]
      exact (History.isMargin_root cache pieces label).run he
    · exact contract.preferences.saved _ (other j hj)
  · exact finish_envyFree a agent input contract free equal cutter other cutterWhole

end EnvyFreeCake.Core
