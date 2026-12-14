/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Verification
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Trim.Program
import all Envyfreecakecutting.SubCore.Trim.Symbolic

/-!
# Finding where to place the next mark

SubCore stores the marks on each piece in order. To place a new one, it searches the part still
available for two consecutive boundaries whose right-hand portions bracket the agent's target
value. Such a pair exists for every eligible target, and inserting a mark between them preserves
the cake denoted by every earlier boundary.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms

variable {tape : List UnitI}

/-- The gap keys form a contiguous strictly increasing partition of the order interval
from `lo` to `hi`. The physical endpoints can coincide. -/
public inductive Gap.Chain : ℚ → List Gap → ℚ → Prop where
  | nil (p) : Chain p [] p
  | cons {g rest hi} : g.left < g.right → Chain g.right rest hi → Chain g.left (g :: rest) hi

private theorem Gap.Chain.start_or_end {lo hi : ℚ} {gaps : List Gap} (h : Gap.Chain lo gaps hi) :
    lo ∈ gaps.map Gap.left ∨ lo = hi := by
  cases h <;> simp

/-- A feasible symbolic target crosses two consecutive entries at or beyond the
incoming margin. This discrete intermediate-value property needs no physical strictness. -/
public theorem Gap.Chain.exists_crossing {lo hi : ℚ} {gaps : List Gap}
    (chain : Gap.Chain lo gaps hi) (score : ℚ → SymbolicValue) {margin : ℚ} {b : SymbolicValue}
    (hm : margin ∈ gaps.map Gap.left) (hb : b ≤ score margin) (he : score hi < b) :
    ∃ g ∈ gaps, margin ≤ g.left ∧ score g.right < b ∧ b ≤ score g.left := by
  induction chain generalizing margin with
  | nil => simp at hm
  | @cons g rest hi hg tail ih =>
    rw [List.map_cons, List.mem_cons] at hm
    obtain rfl | hm := hm
    · by_cases h : score g.right < b
      · exact ⟨g, by simp, le_rfl, h, hb⟩
      · have member := tail.start_or_end.resolve_right (fun hend ↦ h (hend ▸ he))
        obtain ⟨d, hd, hpos, hs⟩ := ih member (le_of_not_gt h) he
        exact ⟨d, List.mem_cons_of_mem _ hd, hg.le.trans hpos, hs⟩
    · obtain ⟨d, hd, hpos⟩ := ih hm hb he
      exact ⟨d, List.mem_cons_of_mem _ hd, hpos⟩

private theorem Gap.Chain.left_le {lo hi : ℚ} {gaps : List Gap} (chain : Gap.Chain lo gaps hi)
    {g : Gap} (hg : g ∈ gaps) : lo ≤ g.left := by
  induction chain with
  | nil => simp at hg
  | cons h _ ih =>
    obtain rfl | hm := List.mem_cons.mp hg
    · rfl
    · exact h.le.trans (ih hm)

private theorem Gap.Chain.eq_of_left {lo hi : ℚ} {gaps : List Gap} (chain : Gap.Chain lo gaps hi)
    {g d : Gap} (hg : g ∈ gaps) (hd : d ∈ gaps) (he : g.left = d.left) : g = d := by
  induction chain with
  | nil => simp at hg
  | cons h tail ih =>
    rcases List.mem_cons.mp hg with hgc | hgt
    · rcases List.mem_cons.mp hd with hdc | hdt
      · exact hgc.trans hdc.symm
      · exact ((hgc ▸ he).not_lt (h.trans_le (tail.left_le hdt))).elim
    · rcases List.mem_cons.mp hd with hdc | hdt
      · exact ((hdc ▸ he.symm).not_lt (h.trans_le (tail.left_le hgt))).elim
      · exact ih hgt hdt

private theorem Gap.Chain.outside_gap {lo hi : ℚ} {gaps : List Gap} (chain : Gap.Chain lo gaps hi)
    {g d : Gap} (hg : g ∈ gaps) (hd : d ∈ gaps) : d.left ≤ g.left ∨ g.right ≤ d.left := by
  induction chain with
  | nil => simp at hg
  | cons h tail ih =>
    obtain he | hgm := List.mem_cons.mp hg
    · subst g
      rcases List.mem_cons.mp hd with rfl | hdm
      · exact Or.inl le_rfl
      · exact Or.inr (tail.left_le hdm)
    · rcases List.mem_cons.mp hd with rfl | hdm
      · exact Or.inl (h.le.trans (tail.left_le hgm))
      · exact ih hgm hdm

private theorem Gap.Chain.valid_gap {lo hi : ℚ} {gaps : List Gap} (chain : Gap.Chain lo gaps hi)
    {g : Gap} (hg : g ∈ gaps) : g.left < g.right := by
  induction chain with
  | nil => simp at hg
  | cons h _ ih => exact (List.mem_cons.mp hg).elim (fun he ↦ he ▸ h) ih

private theorem Gap.Chain.right_le_end {lo hi : ℚ} {gs : List Gap} (chain : Gap.Chain lo gs hi) :
    ∀ g ∈ gs, g.right ≤ hi := by
  induction chain with
  | nil => simp
  | @cons g gs hi hg tail ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · rcases tail.start_or_end with hh | hh
      · obtain ⟨t, ht, he⟩ := List.mem_map.mp hh
        exact he ▸ ((tail.valid_gap ht).le.trans (ih _ ht))
      · exact hh.le
    · exact ih _ hd

private theorem Gap.Chain.refine {lo hi : ℚ} {gaps : List Gap} (chain : Gap.Chain lo gaps hi)
    (d : Gap) (left right : List Residue.Component) {pos : ℚ} (hl : d.left < pos)
      (hr : pos < d.right)
    (unique : ∀ g ∈ gaps, g.left = d.left → g = d) :
    Gap.Chain lo (gaps.flatMap fun old ↦ if old.left = d.left then
      [⟨d.left, pos, left⟩, ⟨pos, d.right, right⟩] else [old]) hi := by
  induction chain with
  | nil => exact .nil _
  | @cons g gaps hi hg tail ih =>
    have rest := ih (fun k hk ↦ unique k (List.mem_cons_of_mem _ hk))
    by_cases he : g.left = d.left
    · obtain rfl := unique g (by simp) he
      simpa using
        (Gap.Chain.cons (g := ⟨g.left, pos, left⟩) hl (.cons (g := ⟨pos, g.right, right⟩) hr rest))
    · simpa [he] using Gap.Chain.cons hg rest

variable {α ι : Type}

/-- Every label retains both endpoints and all consecutive gaps in order. -/
public def History.OrderedKeys (history : History α ι) : Prop :=
  ∀ label, Gap.Chain 0 (history.gaps label) 1

public theorem History.orderedKeys_root (cache : α → Residue.Component → ℝ)
    (pieces : ι → List Residue.Component) : (History.root cache pieces).OrderedKeys := by
  intro l
  exact Gap.Chain.cons (g := ⟨0, 1, pieces l⟩) (by decide : (0 : ℚ) < 1) (.nil 1)

variable [DecidableEq α] [DecidableEq ι]

public theorem History.OrderedKeys.record {history : History α ι} (h : history.OrderedKeys)
    (matched : List (α × Entry ι)) : (history.record matched).OrderedKeys := h

/-- Placing a mark preserves the order of every gap and introduces a strictly interior
key on its label. This also applies to a zero-length physical gap. -/
public theorem History.OrderedKeys.mark {history next : History α ι} (chain : history.OrderedKeys)
    (a : AllocInstance α UnitI) (agent : α) (observers : Finset α) {margin e : Entry ι}
    {b : SymbolicValue} (h : Value[a, tape, history.mark agent observers margin b] =
      some (next, e)) :
    next.OrderedKeys ∧ margin.position < e.position := by
  simp only [History.mark] at h
  split at h
  · simp at h
  · rename_i gap hg
    have hm := List.mem_of_find?_eq_some hg
    have pred := List.find?_some hg
    simp only [decide_eq_true_eq] at pred
    have hle := pred.1
    have hgap := (chain margin.label).valid_gap hm
    simp only [Replay.eval_bind, Replay.eval_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun l ↦ ?_, by dsimp; linarith⟩
    by_cases he : l = margin.label
    · subst l
      simp only [Function.update_self]
      exact (chain _).refine gap _ _ (by linarith) (by linarith)
        (fun g hg he ↦ (chain _).eq_of_left hg hm he)
    · simpa [Function.update_of_ne he] using chain l

/-- The nonterminal entries are exactly the possible left margins. -/
public def History.IsMargin (hist : History α ι) (e : Entry ι) : Prop :=
  e.position ∈ (hist.gaps e.label).map Gap.left

omit [DecidableEq α] [DecidableEq ι] in
@[simp] public theorem History.isMargin_root (cache : α → Residue.Component → ℝ)
    (pieces : ι → List Residue.Component) (label : ι) :
    (History.root cache pieces).IsMargin ⟨label, 0⟩ := by
  simp [History.IsMargin, History.root]

@[simp] public theorem History.isMargin_record (hist : History α ι)
    (matched : List (α × Entry ι)) (e) :
    (hist.record matched).IsMargin e ↔ hist.IsMargin e := by rfl

/-- Descendants can refer both to the new mark and to every earlier margin by its original key. -/
public theorem isMargin_mark {hist next : History α ι} (a : AllocInstance α UnitI) (agent : α)
    (observers : Finset α) {margin e : Entry ι} {b : SymbolicValue}
    (h : Value[a, tape, hist.mark agent observers margin b] = some (next, e)) :
    next.IsMargin e ∧ ∀ old, hist.IsMargin old → next.IsMargin old := by
  simp only [History.mark] at h
  split at h
  · simp at h
  · rename_i gap hg
    have hm := List.mem_of_find?_eq_some hg
    simp only [Replay.eval_bind, Replay.eval_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    let m := Value[a, tape, placeTrim agent observers hist.cache gap.components
      (hist.value ⟨margin.label, gap.right⟩) (hist.value ⟨margin.label, gap.left⟩) b]
    let pos := (gap.left + gap.right) / 2
    constructor
    · simp only [History.IsMargin, Function.update_self, List.mem_map, List.mem_flatMap]
      exact ⟨⟨pos, gap.right, m.cut.suffix⟩, ⟨gap, hm, by simp [m, pos]⟩, rfl⟩
    · intro old h
      by_cases he : old.label = margin.label
      · obtain ⟨g, hgm, hpos⟩ := List.mem_map.mp h
        simp only [History.IsMargin, he, Function.update_self, List.mem_map, List.mem_flatMap]
        by_cases hl : g.left = gap.left
        · exact ⟨⟨gap.left, pos, m.cut.prefix⟩, ⟨g, he ▸ hgm, by simp [hl, m, pos]⟩,
            hl.symm.trans hpos⟩
        · exact ⟨g, ⟨g, he ▸ hgm, by simp [hl]⟩, hpos⟩
      · simpa [History.IsMargin, he] using h

/-- Old suffixes acquire exactly one trailing coordinate when a different mark is created. -/
public theorem History.OrderedKeys.value_mark {hist next : History α ι} (chain : hist.OrderedKeys)
    (a : AllocInstance α UnitI) (agent : α) (observers : Finset α) {margin e old : Entry ι}
    {b : SymbolicValue} (ho : hist.IsMargin old)
    (h : Value[a, tape, hist.mark agent observers margin b] = some (next, e)) (i : α) :
    ∃ q, next.value old i = (hist.value old i).extend q := by
  simp only [History.mark] at h
  split at h
  · simp at h
  · rename_i gap hg
    have hm := List.mem_of_find?_eq_some hg
    have hgap := (chain _).valid_gap hm
    simp only [Replay.eval_bind, Replay.eval_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hne : old ≠ ⟨margin.label, (gap.left + gap.right) / 2⟩ := by
      rintro rfl
      obtain ⟨d, hd, he⟩ := List.mem_map.mp ho
      rcases (chain _).outside_gap hm hd with h | h <;> dsimp at he <;> linarith
    simp only [ite_eq_right hne]
    split
    · by_cases hi : i = agent <;> simp [retained, SymbolicValue.refine, hi]
    · exact ⟨0, rfl⟩

private def suffixFrom (s : ℚ) (gaps : List Gap) : List Residue.Component :=
  (gaps.filter fun g ↦ decide (s ≤ g.left)).flatMap Gap.components

private theorem carrier_refine_suffix {s pos : ℚ} (gap : Gap)
    (cut : Residue.PrefixCut gap.components)
    (gaps : List Gap) (hl : gap.left < pos) (hr : pos < gap.right)
    (hs : s ≤ gap.left ∨ gap.right ≤ s) (hu : ∀ g ∈ gaps, g.left = gap.left → g = gap) :
    Residue.carrier (suffixFrom s (gaps.flatMap fun g ↦ if g.left = gap.left then
        [⟨gap.left, pos, cut.prefix⟩, ⟨pos, gap.right, cut.suffix⟩] else [g])) =
      Residue.carrier (suffixFrom s gaps) := by
  induction gaps with
  | nil => rfl
  | cons g gaps ih =>
    have rest := ih (fun d hd ↦ hu d (List.mem_cons_of_mem _ hd))
    unfold suffixFrom at rest ⊢
    by_cases he : g.left = gap.left
    · obtain rfl := hu g (by simp) he
      rcases hs with h | h
      · simp [h, h.trans hl.le, Residue.carrier_append, rest, ← Set.union_assoc]
      · simp [not_le.mpr (hl.trans (hr.trans_le h)), not_le.mpr (hr.trans_le h), rest]
    · by_cases hm : s ≤ g.left <;> simp [he, hm, Residue.carrier_append, rest]

/-- Refining the elementary intervals can change the component list of a saved
suffix, while preserving exactly its set of physical cake points. -/
public theorem History.OrderedKeys.carrier_suffix_mark {hist next : History α ι}
    (chain : hist.OrderedKeys) (a : AllocInstance α UnitI) (agent : α) (observers : Finset α)
    {margin e old : Entry ι} {b : SymbolicValue} (ho : hist.IsMargin old)
    (h : Value[a, tape, hist.mark agent observers margin b] = some (next, e)) :
    Residue.carrier (next.suffix old) = Residue.carrier (hist.suffix old) := by
  simp only [History.mark] at h
  split at h
  · simp at h
  · rename_i gap hg
    have hm := List.mem_of_find?_eq_some hg
    have hv := (chain _).valid_gap hm
    simp only [Replay.eval_bind, Replay.eval_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    by_cases he : old.label = margin.label
    · obtain ⟨d, hd, hp⟩ := List.mem_map.mp ho
      simp only [History.suffix, he, Function.update_self]
      apply carrier_refine_suffix gap _ _ (by linarith) (by linarith)
      · exact hp ▸ (chain _).outside_gap hm (he ▸ hd)
      · exact fun g h he ↦ (chain _).eq_of_left h hm he
    · simp [History.suffix, he]

/-- A mark from a genuine margin always succeeds if the target is above the empty
entry and at most the available whole value. -/
public theorem History.OrderedKeys.mark_exists {history : History α ι} (chain : history.OrderedKeys)
    (a : AllocInstance α UnitI) (agent : α) (observers : Finset α) (margin : Entry ι)
      (b : SymbolicValue)
    (hm : history.IsMargin margin)
    (hb : b ≤ history.value margin agent) (he : history.value ⟨margin.label, 1⟩ agent < b) :
    ∃ next e, Value[a, tape, history.mark agent observers margin b] = some (next, e) := by
  obtain ⟨g, hg, hcross⟩ := (chain margin.label).exists_crossing
    (fun p ↦ history.value ⟨margin.label, p⟩ agent) hm hb he
  simp only [History.mark]
  split
  · rename_i hn
    exact ((List.find?_eq_none.mp hn g hg) (decide_eq_true hcross)).elim
  · simp

end EnvyFreeCake.SubCore.Recursive
