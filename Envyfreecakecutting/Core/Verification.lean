module

public import Envyfreecakecutting.Core.Fairness
public import Envyfreecakecutting.Core.Residue
import Envyfreecakecutting.EqualPieces.CachedVerification
import Envyfreecakecutting.SubCore.Recursive.Correctness
import Envyfreecakecutting.SubCore.Recursive.Root
import all Envyfreecakecutting.Core.Program
import all Envyfreecakecutting.SubCore.Recursive.Advance
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Recursive.Gaps

/-!
# Correctness of Core

Starting with an ordered residue and its cached values, Core gives each agent a share they
value at least as much as anyone else's. The cutter receives one whole piece and, when there
is another participant, so does at least one other agent. The shares and the new residue
partition the input. The returned cache supplies the values needed for another call.
-/

namespace EnvyFreeCake.Core

open Algolean.Algorithms MeasureTheory Residue SubCore.Recursive

variable {n : ℕ} (a : AllocInstance (Fin n) UnitI) (agent : Fin n)

/-- Guarantees about the allocation, the cutter's original division, and the remaining cake. -/
public structure IsAllocation (cs : List Component) (r : Result n) : Prop where
  envyFree : EF ⟨r.allocation, a.valFuns⟩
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

/-- With at least two agents, the two whole awards remove at least twice the cutter's
equal share from the residue, as measured by the cutter. -/
public theorem IsAllocation.residue_value_le {a : AllocInstance (Fin n) UnitI} {agent : Fin n}
    {cs : List Component} {r : Result n} (h : IsAllocation a agent cs r) (hn : 1 < n) :
    let μ : Measure UnitI := (a.valFuns agent).val
    μ.real (carrier r.residue) ≤ μ.real (carrier cs) - 2 * (μ.real (carrier cs) / n) := by
  obtain ⟨i, hi, whole⟩ := h.otherWhole hn
  have inside : (r.allocation.alloc agent ∪ r.allocation.alloc i) ∪ carrier r.residue ⊆ carrier cs := by
    rw [← h.covers]
    exact Set.union_subset_union_left _ (Set.union_subset (Set.subset_iUnion _ agent) (Set.subset_iUnion _ i))
  have mass := measureReal_mono (μ := ((a.valFuns agent).val : Measure UnitI)) inside
  rw [measureReal_union (disjoint_sup_left.mpr ⟨h.disjointResidue agent, h.disjointResidue i⟩)
    (measurableSet_carrier _), measureReal_union (h.disjoint hi.symm) (r.allocation.allocMeasurable i),
    h.cutterWhole, whole, h.equalValue, h.equalValue] at mass
  linarith

private theorem freeLabel_spec {r : SubCore.Recursive.Result (Fin n) (Fin n)}
    (h : ∃ l, ∀ p ∈ r.awards, p.2.label ≠ l) :
    ∃ l, freeLabel r = some l ∧ ∀ p ∈ r.awards, p.2.label ≠ l := by
  cases eq : freeLabel r with
  | none =>
    obtain ⟨l,hl⟩ := h
    have := List.find?_eq_none.mp eq l (List.mem_finRange l)
    simp [List.any_eq_false] at this
    obtain ⟨i,e,hp,eq⟩ := this
    exact False.elim (hl (i,e) hp eq)
  | some l =>
    refine ⟨l,rfl,?_⟩
    simpa [List.any_eq_false] using List.find?_some eq

/-- On an ordered input with correct cached values, the Core query program always returns
an envy-free allocation and a residue satisfying the same input conditions. -/
public theorem run_spec [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (cache : Fin n → Component → ℝ) (cs : List Component) (ordered : Ordered cs)
    (cached : ∀ i, CacheCorrect (a.valFuns i) (cache i) cs) :
    ∃ r, Value[a, run agent cache cs] = some r ∧ IsAllocation a agent cs r := by
  let agents := List.finRange n
  let players := agents.erase agent
  let hn := Nat.zero_lt_of_lt agent.isLt
  generalize hd : Value[a, EqualPieces.equalPiecesWithCache agent agents cache cs n hn] = division
  have eq := EqualPieces.pieces_equalPiecesWithCache a agent agents (List.mem_finRange agent) cache cs n hn
  rw [hd] at eq
  have partition : EqualPieces.IsPartition cs division.1 := by
    exact eq ▸ EqualPieces.partition_equalPieces a agent _ cs n hn ordered
  have value (l) : ((a.valFuns agent).val : Measure UnitI).real (carrier (division.1 l)) =
      ((a.valFuns agent).val : Measure UnitI).real (carrier cs) / n := by
    rw [eq]
    exact EqualPieces.measureReal_equalPieces a agent (cache agent) cs n hn ordered (cached agent) l
  have rows l i (_ : i ∈ (Finset.univ : Finset (Fin n))) := EqualPieces.cacheCorrect_equalPiecesWithCache
    a agent agents cache cs n hn i (List.mem_finRange i) (cached i) l
  simp only [hd] at rows
  have nd := (List.nodup_finRange n).erase agent
  have mem {i} : i ∈ players ↔ i ≠ agent := by
    simp [players,agents,(List.nodup_finRange n).erase_eq_filter]
  have len : players.length = n - 1 := by simp [players,agents,List.length_erase_of_mem (List.mem_finRange agent)]
  have room : players.length < (Finset.univ : Finset (Fin n)).card := by simpa [len] using Nat.sub_lt hn Nat.one_pos
  have input := CallInput.root players nd (fun i _ ↦ Finset.mem_univ i) partition.ordered rows Finset.univ room.le
  obtain ⟨r,he,contract⟩ := SubCore.Recursive.run_spec input
  have rootEq : Value[a, root Finset.univ players division.2 division.1 Finset.univ] = some r := he
  obtain ⟨l,_,hl⟩ := root_exists_unallocated a _ _ _ _ _ nd room rootEq
  obtain ⟨label,hlabel,free⟩ := freeLabel_spec ⟨l,hl⟩
  let result := finish agent label division.1 r
  refine ⟨result,?_,?_⟩
  · simp only [run, Prog.eval_bind, Prog.eval_pure]
    change assign agent _ Value[a,root Finset.univ players
      (Value[a, EqualPieces.equalPiecesWithCache agent agents cache cs n hn]).2
      (Value[a, EqualPieces.equalPiecesWithCache agent agents cache cs n hn]).1 Finset.univ] = some result
    rw [hd,rootEq]
    simp [assign,hlabel,result]
  have cutter : result.award agent = ⟨label,0⟩ := by simp [result,finish]
  have other (i) (hi : i ≠ agent) : (i,result.award i) ∈ r.awards := by
    obtain ⟨e,he⟩ := awards_on contract.awards nd (mem.mpr hi)
    simpa [result,finish,hi,he] using lookup_mem he
  have inj : Function.Injective fun i ↦ (result.award i).label := by
    intro i j hij
    by_cases hi : i = agent
    · subst i
      by_contra hj
      exact free _ (other j (Ne.symm hj)) (by simpa [cutter] using hij.symm)
    · by_cases hj : j = agent
      · subst j
        exact False.elim (free _ (other i hi) (by simpa [cutter] using hij))
      · exact congrArg Prod.fst (List.inj_on_of_nodup_map contract.awards.distinct (other i hi) (other j hj) hij)
  have whole (l) : carrier (r.history.suffix ⟨l,0⟩) = carrier (division.1 l) := by
    simpa using (History.orderedKeys_root division.2 division.1).carrier_suffix_run
      (History.isMargin_root division.2 division.1 l) he
  have cutterWhole : result.allocation.alloc agent = carrier (division.1 (result.award agent).label) := by
    change carrier (r.history.suffix (result.award agent)) = _
    rw [cutter]
    exact whole _
  have inside i := contract.valid.physical.suffix_subset (result.award i)
  have all (l) : carrier ((r.history.gaps l).flatMap Gap.components) = carrier (division.1 l) := by
    have h := List.filter_eq_self.mpr fun g hg ↦ decide_eq_true ((contract.valid.keys l).left_le hg)
    simpa [History.suffix,h] using whole l
  have onto := Finite.surjective_of_injective inj
  refine ⟨?_,partition,value,⟨inj,onto⟩,inside,cutterWhole,?_,result.disjoint_shares contract.valid partition inj,
    result.disjoint_residue contract.valid partition inj,result.covers partition all onto,
    result.ordered_residue contract.valid partition inj,result.cacheCorrect_residue contract.valid.physical⟩
  · apply ef_of_whole a agent result.allocation (fun l ↦ carrier (division.1 l))
      (fun i ↦ (result.award i).label) cutterWhole (fun l ↦ (value l).trans (value _).symm) inside
    · exact fun i hi j hj ↦ contract.physical_envyFree (p := (i,result.award i)) (q := (j,result.award j)) 
        input.observed (other i hi) (other j hj)
    · intro i hi
      rw [cutter]
      have hm : (⟨label,0⟩ : Entry _) ∈ (Finset.univ : Finset (Fin n)).sort.map (fun k ↦ ⟨k,0⟩) :=
        List.mem_map.mpr ⟨label,by simp,rfl⟩
      change ((a.valFuns i).val : Measure UnitI).real (carrier (division.1 label)) ≤
        ((a.valFuns i).val : Measure UnitI).real (carrier (r.history.suffix (result.award i)))
      simpa only [suffix_root_whole] using
        contract.physical_unallocated (p := (i,result.award i)) input (other i hi) hm free
  · intro hn'
    have ne : players ≠ [] := by intro h; rw [h] at len; simp at len; omega
    obtain ⟨⟨i,e⟩,hp,_,hw⟩ := root_hasWhole a _ _ _ _ _ nd ne rootEq
    have hi := mem.mp (contract.awards.participants.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) hp))
    have lookup := lookup_of_mem (contract.awards.participants.nodup_iff.mpr nd) hp
    have award : result.award i = e := by simp [result,finish,hi,lookup]
    refine ⟨i, hi, ?_⟩
    change carrier (r.history.suffix (result.award i)) = carrier (division.1 (result.award i).label)
    simpa only [award] using hw

end EnvyFreeCake.Core
