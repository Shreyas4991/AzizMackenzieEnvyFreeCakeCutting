/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Invariant
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Recursive.Program

/-!
# Keeping track of the cake through recursive calls

SubCore may cut a piece several times before assigning it. The intervals between consecutive
marks stay ordered and inside their original piece, and the stored value of each interval
remains correct for every observing agent. These facts also apply to agents who sit out a
recursive call.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms Residue MeasureTheory

variable {tape : List UnitI}

variable {α ι : Type} (a : AllocInstance α UnitI) (observers : Finset α)

/-- Every elementary gap remains ordered, belongs to its original piece, and carries
a correct row for each agent of the surrounding instance. -/
public structure History.Physical (pieces : ι → List Component) (hist : History α ι) : Prop where
  subset : ∀ l g, g ∈ hist.gaps l → carrier g.components ⊆ carrier (pieces l)
  ordered : ∀ l g, g ∈ hist.gaps l → Ordered g.components
  cacheCorrect : ∀ l g, g ∈ hist.gaps l → ∀ i ∈ observers,
    CacheCorrect (a.valFuns i) (hist.cache i) g.components

public theorem History.physical_root {pieces : ι → List Component} {cache : α → Component → ℝ}
    (ho : ∀ l, Ordered (pieces l)) (hc : ∀ l i, i ∈ observers →
      CacheCorrect (a.valFuns i) (cache i) (pieces l)) :
    (History.root cache pieces).Physical a observers pieces := by
  constructor <;> intro l g hg <;> obtain rfl : g = _ := List.mem_singleton.mp hg
  · exact Set.Subset.rfl
  · exact ho l
  · exact hc l

private theorem carrier_flatMap_subset {gaps : List Gap} {s : Set UnitI}
    (h : ∀ g ∈ gaps, carrier g.components ⊆ s) : carrier (gaps.flatMap Gap.components) ⊆ s := by
  induction gaps with
  | nil => simp
  | cons g gaps ih =>
    rw [List.flatMap_cons, carrier_append]
    exact Set.union_subset (h g (by simp)) (ih fun d hd ↦ h d (by simp [hd]))

variable {a observers}

public theorem History.Physical.suffix_subset {history : History α ι} {pieces : ι → List Component}
    (h : history.Physical a observers pieces) (e : Entry ι) :
    carrier (history.suffix e) ⊆ carrier (pieces e.label) :=
  carrier_flatMap_subset fun g hg ↦ h.subset e.label g (List.mem_of_mem_filter hg)

variable [DecidableEq α] [DecidableEq ι]

private theorem physical_mark [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {pieces : ι → List Component} {hist : History α ι} (h : hist.Physical a observers pieces)
    (agent : α) (margin : Entry ι) (b : SymbolicValue) (next : History α ι) (e : Entry ι)
    (he : Value[a, tape, hist.mark agent observers margin b] = some (next, e)) :
    next.Physical a observers pieces := by
  simp only [History.mark] at he
  split at he
  · simp at he
  · rename_i gap hg
    have hgmem := List.mem_of_find?_eq_some hg
    let lo := hist.value ⟨margin.label, gap.right⟩
    let hi := hist.value ⟨margin.label, gap.left⟩
    let m := Value[a, tape, placeTrim agent observers hist.cache gap.components lo hi b]
    have sub := h.subset _ _ hgmem
    have ord := h.ordered _ _ hgmem
    have cache i (hmem : i ∈ observers) := h.cacheCorrect _ _ hgmem i hmem
    have newCache i (hmem : i ∈ observers) := cacheCorrect_append.mp
      (placeTrim_cacheCorrect (tape := tape)
        a agent observers hist.cache gap.components lo hi b i hmem
        (cache i hmem))
    have old l g (hg : g ∈ hist.gaps l) i (hm : i ∈ observers) :
        CacheCorrect (a.valFuns i) (m.cache i) g.components :=
      placeTrim_cacheCorrect_of_cacheCorrect a agent observers hist.cache gap.components lo hi b
        i hm (cache i hm) (h.cacheCorrect _ _ hg i hm)
    simp only [Replay.eval_bind, Replay.eval_pure, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    suffices hall : ∀ l d, d ∈ (Function.update hist.gaps margin.label
        ((hist.gaps margin.label).flatMap fun g ↦ if g.left = gap.left then
          [⟨gap.left, (gap.left + gap.right) / 2, m.cut.prefix⟩,
           ⟨(gap.left + gap.right) / 2, gap.right, m.cut.suffix⟩] else [g])) l →
        carrier d.components ⊆ carrier (pieces l) ∧ Ordered d.components ∧
        ∀ i ∈ observers, CacheCorrect (a.valFuns i) (m.cache i) d.components from
      ⟨fun l d hd ↦ (hall l d hd).1, fun l d hd ↦ (hall l d hd).2.1, fun l d hd ↦ (hall l d hd).2.2⟩
    intro l d hd
    by_cases hel : l = margin.label
    · subst l
      rw [Function.update_self, List.mem_flatMap] at hd
      obtain ⟨g, hgm, hd⟩ := hd
      split at hd
      · obtain rfl | rfl := List.mem_cons.mp hd |>.imp_right List.mem_singleton.mp
        · exact ⟨m.cut.carrier_prefix_subset.trans sub, m.cut.ordered_prefix ord, fun i hi ↦
            (newCache i hi).1⟩
        · exact ⟨m.cut.carrier_suffix_subset.trans sub, m.cut.ordered_suffix ord, fun i hi ↦
            (newCache i hi).2⟩
      · obtain rfl := List.mem_singleton.mp hd
        exact ⟨h.subset _ _ hgm, h.ordered _ _ hgm, old _ _ hgm⟩
    · rw [Function.update_of_ne hel] at hd
      exact ⟨h.subset _ _ hd, h.ordered _ _ hd, old _ _ hd⟩

/-- The returned cache is valid on every stored physical component, including the
rows of observers outside a child call. Each gap stays inside its original label. -/
public theorem History.Physical.run [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {pieces : ι → List Component} {history : History α ι} (h : history.Physical a observers pieces)
    {players : List α} {available : List (Entry ι)} {b : α → SymbolicValue} {r : Result α ι}
    (hr : Value[a, tape, Recursive.run observers players available b history] = some r) :
    r.history.Physical a observers pieces := by
  apply History.Invariant.run (P := History.Physical a observers pieces) _ h hr
  exact ⟨fun h _ ↦ ⟨h.subset, h.ordered, h.cacheCorrect⟩, physical_mark⟩

end EnvyFreeCake.SubCore.Recursive
