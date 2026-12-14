/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Values
import all Envyfreecakecutting.SubCore.Recursive.Gaps
import all Envyfreecakecutting.SubCore.Recursive.History

/-!
# Recovering the physical value of a marked share

A share consists of all the cake from its mark to the end of its piece. The intervals between
consecutive marks are disjoint, so their values add up to the value of the share. This proves
that the physical value stored alongside the tie-breaking numbers is the agent's measure of the
actual cake.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {tape : List UnitI}

variable {α ι : Type}

/-- Within each input label, each physical point belongs to at most one gap. -/
public def History.DisjointGaps (s : History α ι) : Prop :=
  ∀ l, (s.gaps l).Pairwise fun g d ↦ Disjoint (carrier g.components) (carrier d.components)

public theorem History.disjointGaps_root (cache : α → Component → ℝ) (pieces : ι → List Component) :
    (History.root cache pieces).DisjointGaps := by intro l; simp [History.root]

private theorem disjoint_flatMap {g : Gap} {gs : List Gap}
    (h : ∀ d ∈ gs, Disjoint (carrier g.components) (carrier d.components)) :
    Disjoint (carrier g.components) (carrier (gs.flatMap Gap.components)) := by
  induction gs with
  | nil => simp
  | cons d gs ih =>
    rw [List.flatMap_cons, carrier_append, Set.disjoint_union_right]
    exact ⟨h _ (by simp), ih fun e he ↦ h e (List.mem_cons_of_mem _ he)⟩

private theorem Gap.Chain.mass_suffix {lo hi : ℚ} {gs : List Gap} (chain : Gap.Chain lo gs hi)
    (v : ValFunction UnitI) (f : ℚ → ℝ)
    (mass : ∀ g ∈ gs, f g.left = (v.val : Measure UnitI).real (carrier g.components) + f g.right)
    (sep : gs.Pairwise fun g d ↦ Disjoint (carrier g.components) (carrier d.components))
    (endValue : f hi = 0) {p : ℚ} (hp : p ∈ gs.map Gap.left ∨ p = hi) :
    f p = (v.val : Measure UnitI).real (carrier ((gs.filter fun g ↦ p ≤
      g.left).flatMap Gap.components)) := by
  induction chain generalizing p with
  | nil => simp_all
  | @cons g gs hi hg tail ih =>
    obtain ⟨hsep, htail⟩ := List.pairwise_cons.mp sep
    have recurse := @ih (fun d hd ↦ mass d (List.mem_cons_of_mem _ hd)) htail endValue
    by_cases he : p = g.left
    · subst p
      have all (q : ℚ) (hq : q ≤ g.right) :
          gs.filter (fun d ↦ decide (q ≤ d.left)) = gs :=
        List.filter_eq_self.mpr fun _ hd ↦ decide_eq_true (hq.trans (tail.left_le hd))
      have right := recurse tail.start_or_end
      rw [all _ le_rfl] at right
      simp only [List.filter_cons, le_refl, decide_true, ↓reduceIte,
        all _ hg.le, List.flatMap_cons, carrier_append]
      rw [measureReal_union (disjoint_flatMap hsep) (measurableSet_carrier _),
        ← right, ← mass g (by simp)]
    · have hrest : p ∈ gs.map Gap.left ∨ p = hi := by simpa [he] using hp
      have hlt : g.left < p := by
        rcases hrest with hh | rfl
        · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hh
          exact hg.trans_le (tail.left_le hd)
        · exact hg.trans_le ((Gap.Chain.cons hg tail).right_le_end g (by simp))
      simpa [hlt.not_ge] using recurse hrest

/-- The primary coordinate in the symbolic table is the measure of the physical suffix. -/
public theorem History.Valued.physical_suffix {a : AllocInstance α UnitI} {observers : Finset α}
    {s : History α ι} (h : s.Valued a observers) (keys : s.OrderedKeys) (sep : s.DisjointGaps)
    {e : Entry ι} (he : s.IsMargin e) {agent : α} (ha : agent ∈ observers) :
    (ofLex (s.value e agent)).1 =
      ((a.valFuns agent).val : Measure UnitI).real (carrier (s.suffix e)) :=
  (keys e.label).mass_suffix (a.valFuns agent) (fun p ↦ (ofLex (s.value ⟨e.label,p⟩ agent)).1)
    (fun g hg ↦ (h.gap _ _ hg _ ha).mass) (sep _) (by simp [h.terminal _ _ ha]) (.inl he)

variable [DecidableEq α] [DecidableEq ι]

public theorem History.DisjointGaps.mark {a : AllocInstance α UnitI} {observers : Finset α}
    {s t : History α ι} {pieces : ι → List Component} (h : s.DisjointGaps) (keys : s.OrderedKeys)
    (physical : s.Physical a observers pieces) {agent : α} {m e : Entry ι} {b : SymbolicValue}
    (exec : Value[a, tape, s.mark agent observers m b] = some (t, e)) : t.DisjointGaps := by
  simp only [History.mark] at exec
  split at exec
  · simp at exec
  · rename_i gap hg
    have hgmem := List.mem_of_find?_eq_some hg
    let pos := (gap.left + gap.right) / 2
    let cut := (Value[a, tape, placeTrim agent observers s.cache gap.components
      (s.value ⟨m.label, gap.right⟩) (s.value ⟨m.label, gap.left⟩) b]).cut
    let children (g : Gap) : List Gap := if g.left = gap.left then
      [⟨gap.left,pos,cut.prefix⟩, ⟨pos,gap.right,cut.suffix⟩] else [g]
    have subset (g) (hg : g ∈ s.gaps m.label) (d) (hd : d ∈ children g) :
        carrier d.components ⊆ carrier g.components := by
      dsimp only [children] at hd
      split at hd
      · obtain rfl := (keys _).eq_of_left hg hgmem ‹_›
        rcases List.mem_cons.mp hd with rfl | hd
        · exact cut.carrier_prefix_subset
        · obtain rfl := List.mem_singleton.mp hd
          exact cut.carrier_suffix_subset
      · obtain rfl := List.mem_singleton.mp hd
        exact Set.Subset.rfl
    simp only [Replay.eval_bind, Replay.eval_pure, Option.some.injEq, Prod.mk.injEq] at exec
    obtain ⟨rfl,rfl⟩ := exec
    intro l
    change ((Function.update s.gaps m.label ((s.gaps m.label).flatMap children)) l).Pairwise _
    by_cases hl : l = m.label
    · subst l
      rw [Function.update_self, List.pairwise_flatMap]
      constructor
      · intro g hm
        dsimp only [children]
        split
        · simpa using cut.disjoint_prefix_suffix (physical.ordered _ _ hgmem)
        · simp
      · exact (h _).imp_of_mem fun hg hd hsep x hx y hy ↦
          hsep.mono (subset _ hg x hx) (subset _ hd y hy)
    · rw [Function.update_of_ne hl]
      exact h l

end EnvyFreeCake.SubCore.Recursive
