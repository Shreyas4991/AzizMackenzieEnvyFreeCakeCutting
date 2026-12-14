/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Marking
public import Envyfreecakecutting.SubCore.Recursive.Physical
import all Envyfreecakecutting.SubCore.Recursive.Physical
import all Envyfreecakecutting.SubCore.Recursive.Gaps
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Trim.Program
import all Envyfreecakecutting.SubCore.Trim.Symbolic

/-!
# Comparing the cake to the right of two marks

On a single piece, the difference in physical value between two consecutive right-hand portions
is the value of the cake between their boundaries. With SubCore's tie-breaking numbers, every
agent strictly prefers the portion starting farther left, even if the intervening cake has value
zero. Recording an assignment or placing a valid mark preserves these facts.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {tape : List UnitI}

variable {α ι : Type}

/-- Adjacent suffix values have the common history depth, strictly decrease from
left to right, and differ physically by the agent's value of the intervening cake. -/
public structure Gap.Valued (gap : Gap) (v : ValFunction UnitI) (depth : ℕ)
    (left right : SymbolicValue) : Prop where
  leftDepth : (ofLex left).2.length = depth
  rightDepth : (ofLex right).2.length = depth
  strict : right < left
  mass : (ofLex left).1 = (v.val : Measure UnitI).real (carrier gap.components) + (ofLex right).1

private theorem Gap.Valued.extend {gap : Gap} {v : ValFunction UnitI} {d : ℕ} {l r : SymbolicValue}
    (h : gap.Valued v d l r) (s t : ℚ) : gap.Valued v (d + 1) (l.extend s) (r.extend t) :=
  ⟨by simp [h.leftDepth], by simp [h.rightDepth],
    SymbolicValue.extend_lt_extend (h.rightDepth.trans h.leftDepth.symm) h.strict _ _,
      by simpa using h.mass⟩

/-- All recorded values have a common depth and represent the physical differences;
the final endpoint on every label has value zero at that depth. -/
public structure History.Valued (a : AllocInstance α UnitI) (observers : Finset α)
    (hist : History α ι) : Prop where
  gap : ∀ l g, g ∈ hist.gaps l → ∀ i ∈ observers,
    g.Valued (a.valFuns i) hist.depth (hist.value ⟨l, g.left⟩ i) (hist.value ⟨l, g.right⟩ i)
  terminal : ∀ l i, i ∈ observers → hist.value ⟨l, 1⟩ i = toLex (0, List.replicate hist.depth 0)

variable {a : AllocInstance α UnitI} {observers : Finset α} {hist : History α ι}

public theorem History.valued_root [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {cache : α → Component → ℝ} {pieces : ι → List Component} (ho : ∀ l, Ordered (pieces l))
    (hc : ∀ l i, i ∈ observers → CacheCorrect (a.valFuns i) (cache i) (pieces l)) :
    (History.root cache pieces).Valued a observers := by
  constructor
  · intro l g hg i hi
    obtain rfl : g = _ := List.mem_singleton.mp hg
    have hm := sum_cache_eq_measureReal _ (ho l) (hc l i hi)
    constructor
    · simp [History.root]
    · simp [History.root]
    · simp only [History.root, ite_true, one_ne_zero, ite_false, hm]
      exact Prod.Lex.lt_iff.mpr (measureReal_nonneg.lt_or_eq.imp_right fun h ↦
        ⟨h, (by decide : ([0] : List ℚ) < [1])⟩)
    · simpa [History.root] using hm
  · simp [History.root]

public theorem History.Valued.depth_margin (h : hist.Valued a observers) {e : Entry ι}
    (he : hist.IsMargin e) {agent : α} (ha : agent ∈ observers) :
    (ofLex (hist.value e agent)).2.length = hist.depth := by
  obtain ⟨g, hg, hp⟩ := List.mem_map.mp he
  simpa only [hp] using (h.gap e.label g hg agent ha).leftDepth

private theorem Gap.Chain.right_key {lo hi : ℚ} {gs : List Gap} (chain : Gap.Chain lo gs hi)
    {g : Gap} (hg : g ∈ gs) : g.right ∈ gs.map Gap.left ∨ g.right = hi := by
  induction chain with
  | nil => simp at hg
  | cons h tail ih =>
    rcases List.mem_cons.mp hg with rfl | hm
    · exact tail.start_or_end.imp_left (List.mem_cons_of_mem _)
    · exact (ih hm).imp_left (List.mem_cons_of_mem _)

private theorem Gap.Chain.antitone_keys {lo hi : ℚ} {gs : List Gap} (chain : Gap.Chain lo gs hi)
    (f : ℚ → SymbolicValue) (ord : ∀ g ∈ gs, f g.right < f g.left) :
    ∀ p ∈ gs.map Gap.left ++ [hi], ∀ q ∈ gs.map Gap.left ++ [hi], p < q → f q < f p := by
  induction chain with
  | nil => simp
  | @cons g gs hi hg tail ih =>
    intro p hp q hq hpq
    have rest := ih fun d hd ↦ ord d (List.mem_cons_of_mem _ hd)
    simp only [List.map_cons, List.cons_append, List.mem_cons] at hp hq
    rcases hp with rfl | hp
    · rcases hq with rfl | hq
      · exact (lt_irrefl _ hpq).elim
      · have hb := tail.start_or_end
        have hmem : g.right ∈ gs.map Gap.left ++ [hi] := by simpa using hb
        have hle : g.right ≤ q := by
          rcases List.mem_append.mp hq with hm | hm
          · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
            exact tail.left_le hd
          · obtain rfl := List.mem_singleton.mp hm
            exact (Gap.Chain.cons hg tail).right_le_end g (by simp)
        exact (hle.lt_or_eq.elim (fun h ↦ (rest _ hmem _ hq h).le) (fun h ↦ h ▸ le_rfl)).trans_lt
          (ord g (by simp))
    · rcases hq with rfl | hq
      · exfalso
        rcases List.mem_append.mp hp with hm | hm
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
          exact hpq.not_ge (hg.le.trans (tail.left_le hd))
        · obtain rfl := List.mem_singleton.mp hm
          exact hpq.not_ge (hg.le.trans ((Gap.Chain.cons hg tail).right_le_end g (by simp)))
      · exact rest _ hp _ hq hpq

/-- Every agent strictly prefers the longer of two distinct recorded suffixes of one label. -/
public theorem History.Valued.lt_iff_position {e f : Entry ι} (h : hist.Valued a observers)
    (keys : hist.OrderedKeys) (he : hist.IsMargin e) (hf : hist.IsMargin f) (hl : e.label = f.label)
    {agent : α} (ha : agent ∈ observers) :
    hist.value e agent < hist.value f agent ↔ f.position < e.position := by
  obtain ⟨l, p⟩ := e
  obtain ⟨l', q⟩ := f
  obtain rfl : l = l' := hl
  have cmp := (keys l).antitone_keys (fun t ↦ hist.value ⟨l, t⟩ agent)
    (fun g hg ↦ (h.gap l g hg agent ha).strict)
  have hp := List.mem_append_left [1] he
  have hq := List.mem_append_left [1] hf
  exact ⟨fun hlt ↦ lt_of_not_ge fun hn ↦ hn.lt_or_eq.elim (fun hpq ↦ (cmp _ hp _ hq hpq).not_gt hlt)
    (fun heq ↦ by change p = q at heq; subst p; exact hlt.false), cmp _ hq _ hp⟩

public theorem History.Valued.terminal_lt_margin (h : hist.Valued a observers)
    (keys : hist.OrderedKeys)
    {e : Entry ι} (he : hist.IsMargin e) {i : α} (hi : i ∈ observers) :
    hist.value ⟨e.label, 1⟩ i < hist.value e i := by
  obtain ⟨g, hg, hp⟩ := List.mem_map.mp he
  apply (keys e.label).antitone_keys (fun t ↦ hist.value ⟨e.label, t⟩ i)
    (fun d hd ↦ (h.gap _ _ hd i hi).strict) e.position (List.mem_append_left _ he) 1 (by simp)
  exact hp ▸ ((keys _).valid_gap hg).trans_le ((keys _).right_le_end _ hg)

variable [DecidableEq α] [DecidableEq ι]

public theorem History.Valued.record (h : hist.Valued a observers) (keys : hist.OrderedKeys)
    {matched : List (α × Entry ι)} (hm : ∀ p ∈ matched, hist.IsMargin p.2) :
    (hist.record matched).Valued a observers := by
  constructor
  · intro l g hg i hi
    obtain ⟨u, hu⟩ := hist.value_record matched ⟨l, g.left⟩ i
    obtain ⟨v, hv⟩ := hist.value_record matched ⟨l, g.right⟩ i
    rw [hu, hv]
    exact (h.gap _ _ hg _ hi).extend u v
  · intro l i hi
    have hne (p) (hp : p ∈ matched) : p.2 ≠ ⟨l, 1⟩ := by
      obtain ⟨g, hg, he⟩ := List.mem_map.mp (hm p hp)
      have hv := ((keys _).valid_gap hg).trans_le ((keys _).right_le_end _ hg)
      intro heq
      exact hv.ne (he.trans (congrArg Entry.position heq))
    have hany : matched.any (fun p ↦ decide (p.2 = ⟨l, 1⟩)) = false := by simpa using hne
    simp only [History.record, h.terminal l i hi]
    split
    · simp [SymbolicValue.extend, List.replicate_succ']
    · rename_i e he
      obtain ⟨xs, ys, hxs, _⟩ := List.lookup_eq_some_iff.mp he
      have hh := hne (i, e) (by simp [hxs])
      simp [Ne.symm hh, hany, SymbolicValue.extend, List.replicate_succ']

/-- The gap table remains valued after an eligible agent places a trim. The two
new differences add to the old gap's measure, including for a symbolic-only trim. -/
public theorem History.Valued.mark [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (h : hist.Valued a observers) (keys : hist.OrderedKeys) {pieces : ι → List Component}
    (phys : hist.Physical a observers pieces) {agent : α} (ha : agent ∈ observers)
    {margin e : Entry ι} {b : SymbolicValue} (db : (ofLex b).2.length = hist.depth)
    (positive : hist.value ⟨margin.label, 1⟩ agent < b) {next : History α ι}
    (hh : Value[a, tape, hist.mark agent observers margin b] =
      some (next, e)) : next.Valued a observers := by
  simp only [History.mark] at hh
  split at hh
  · simp at hh
  · rename_i g hg
    have mem := List.mem_of_find?_eq_some hg
    have pred := List.find?_some hg
    simp only [decide_eq_true_eq] at pred
    let l := margin.label
    let pos := (g.left + g.right) / 2
    let lo := hist.value ⟨l, g.right⟩
    let hi := hist.value ⟨l, g.left⟩
    let m := Value[a, tape, placeTrim agent observers hist.cache g.components lo hi b]
    let value (x : Entry ι) (i : α) := if x = ⟨l, pos⟩ then m.value i
      else if x.label = l ∧ margin.position ≤ x.position then retained agent i (hist.value x i) b
      else (hist.value x i).extend 0
    have ord := phys.ordered l g mem
    have val i (hi : i ∈ observers) := h.gap l g mem i hi
    have hgap := (keys l).valid_gap mem
    have hleft : g.left < pos := by dsimp [pos]; linarith
    have hright : pos < g.right := by dsimp [pos]; linarith
    have hend : pos < 1 := hright.trans_le ((keys l).right_le_end _ mem)
    have old {k : ι} {p : ℚ} (hp : p ∈ (hist.gaps k).map Gap.left ∨ p = 1) (i : α) :
        ∃ q, value ⟨k,p⟩ i = (hist.value ⟨k,p⟩ i).extend q := by
      have ne : (⟨k, p⟩ : Entry ι) ≠ ⟨l, pos⟩ := by
        rintro ⟨⟩
        rcases hp with hm | he
        · obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
          rcases (keys l).outside_gap mem hd with hs | hs <;> linarith
        · exact hend.ne he
      simp only [value, ite_eq_right ne]
      split
      · by_cases he : i = agent <;> simp [retained, SymbolicValue.refine, he]
      · exact ⟨0, rfl⟩
    have unchanged {k : ι} {d : Gap} (hm : d ∈ hist.gaps k) (i : α) (hi : i ∈ observers) :
        d.Valued (a.valFuns i) (hist.depth + 1) (value ⟨k,d.left⟩ i) (value ⟨k,d.right⟩ i) := by
      obtain ⟨u, hu⟩ := old (Or.inl (List.mem_map_of_mem hm)) i
      obtain ⟨v, hv⟩ := old ((keys k).right_key hm) i
      rw [hu, hv]
      exact (h.gap k d hm i hi).extend u v
    have upper i : value ⟨l,g.left⟩ i = retained agent i (hi i) b := by
      simp [value, hleft.ne, pred.1, hi]
    have lower i : value ⟨l,g.right⟩ i = retained agent i (lo i) b := by
      simp [value, hright.ne', pred.1.trans hgap.le, lo]
    have middle i : value ⟨l,pos⟩ i = m.value i := by simp [value]
    have between i (hx : i ∈ observers) :=
        placeTrim_between (tape := tape) a agent observers hist.cache g.components lo hi b i hx
      ord (phys.cacheCorrect _ _ mem i hx) (val i hx).mass ((val i hx).rightDepth.trans
        (val i hx).leftDepth.symm)
      (db.trans (val agent ha).leftDepth.symm) (val i hx).strict pred.2.1 pred.2.2
    have mass i (hx : i ∈ observers) :=
        placeTrim_physical (tape := tape) a agent observers hist.cache g.components lo hi b i hx
      ord (phys.cacheCorrect _ _ mem i hx) (val i hx).mass pred.2.1 pred.2.2
    have size i (hx : i ∈ observers) : (ofLex (m.value i)).2.length = hist.depth + 1 := by
      rw [← db]
      exact length_placeTrim a agent observers hist.cache g.components lo hi b i
        ((val i hx).rightDepth.trans db.symm) ((val i hx).leftDepth.trans db.symm)
    simp only [Replay.eval_bind, Replay.eval_pure, Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    constructor
    · intro k d hd i hx
      change d.Valued _ (hist.depth + 1) (value ⟨k,d.left⟩ i) (value ⟨k,d.right⟩ i)
      change d ∈ (Function.update hist.gaps l ((hist.gaps l).flatMap fun old ↦
        if old.left = g.left then
        [⟨g.left, pos, m.cut.prefix⟩, ⟨pos, g.right, m.cut.suffix⟩] else [old])) k at hd
      by_cases he : k = l
      · subst k
        rw [Function.update_self, List.mem_flatMap] at hd
        obtain ⟨orig, hm, hd⟩ := hd
        split at hd
        · rcases List.mem_cons.mp hd with rfl | hd
          · change Gap.Valued (⟨g.left, pos, m.cut.prefix⟩) _ _ (value ⟨l,g.left⟩ i)
              (value ⟨l,pos⟩ i)
            rw [upper, middle]
            refine ⟨by simpa using (val i hx).leftDepth, size i hx, (between i hx).2, ?_⟩
            rw [physical_retained]
            have hadd := m.cut.measureReal_prefix_add_suffix ord ((a.valFuns i).val : Measure UnitI)
            change (ofLex (hi i)).1 = _ + (ofLex (m.value i)).1
            rw [mass i hx, ← add_assoc, hadd]
            exact (val i hx).mass
          · obtain rfl := List.mem_singleton.mp hd
            change Gap.Valued (⟨pos, g.right, m.cut.suffix⟩) _ _ (value ⟨l,pos⟩ i)
              (value ⟨l,g.right⟩ i)
            rw [middle, lower]
            exact ⟨size i hx, by simpa using (val i hx).rightDepth,
              (between i hx).1, by simpa using mass i hx⟩
        · obtain rfl := List.mem_singleton.mp hd
          exact unchanged hm i hx
      · rw [Function.update_of_ne he] at hd
        exact unchanged hd i hx
    · intro k i hx
      change value ⟨k,1⟩ i = toLex (0, List.replicate (hist.depth + 1) 0)
      have ne : (⟨k,1⟩ : Entry ι) ≠ ⟨l,pos⟩ := fun he ↦ hend.ne' (congrArg Entry.position he)
      simp only [value, ite_eq_right ne]
      split
      · rename_i cond
        obtain rfl := cond.1
        by_cases he : i = agent
        · subst i
          have hn : toLex (0, List.replicate hist.depth 0) ≠ b := by simpa [h.terminal _ _ ha] using
              positive.ne
          simp [retained, hn, h.terminal _ _ ha,
            SymbolicValue.extend, List.replicate_succ']
        · simp [retained, he, h.terminal _ _ hx, SymbolicValue.extend, List.replicate_succ']
      · simp [h.terminal _ _ hx, SymbolicValue.extend, List.replicate_succ']

end EnvyFreeCake.SubCore.Recursive
