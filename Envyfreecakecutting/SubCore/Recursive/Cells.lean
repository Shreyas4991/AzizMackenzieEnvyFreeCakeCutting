/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Physical
import all Envyfreecakecutting.SubCore.Recursive.Gaps
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Recursive.Physical
import all Envyfreecakecutting.SubCore.Recursive.Program

/-!
# Physical order across SubCore marks

Inserting a mark replaces one gap by its left and right parts. Reading all the cells on the
label still gives the original cake in order. SubCore also preserves correct cache entries
outside the pieces on which it is working.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {tape : List UnitI}

variable {α ι : Type} [DecidableEq α] [DecidableEq ι] {a : AllocInstance α UnitI}
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
variable {obs : Finset α} {pieces : ι → List Component} {cache : α → Component → ℝ}

private theorem refine_cells {xs : List Gap} (f : Gap → List Gap)
    (ord : Ordered (xs.flatMap Gap.components))
    (ok : ∀ g ∈ xs, Ordered (g.components) →
      Ordered ((f g).flatMap Gap.components) ∧ carrier ((f g).flatMap Gap.components) =
        carrier g.components) :
    Ordered ((xs.flatMap f).flatMap Gap.components) ∧
      carrier ((xs.flatMap f).flatMap Gap.components) = carrier (xs.flatMap Gap.components) := by
  induction xs with
  | nil => simp
  | cons g xs ih =>
    obtain ⟨og, ox, before⟩ := ordered_append_iff.mp ord
    obtain ⟨ofg, eg⟩ := ok g List.mem_cons_self og
    obtain ⟨ot, et⟩ := ih ox (List.forall_mem_cons.mp ok).2
    change Before (carrier g.components) (carrier (xs.flatMap Gap.components)) at before
    simp only [List.flatMap_cons, List.flatMap_append, ordered_append_iff, carrier_append,
      ofg, ot, eg, et, before, and_self]

private structure Cells (a : AllocInstance α UnitI) (obs : Finset α) (pieces : ι → List Component)
    (cache : α → Component → ℝ) (s : History α ι) : Prop where
  keys : s.OrderedKeys
  physical : s.Physical a obs pieces
  ordered : ∀ l, Ordered ((s.gaps l).flatMap Gap.components)
  keeps : ∀ i ∈ obs, ∀ ds, CacheCorrect (a.valFuns i) (cache i) ds →
    CacheCorrect (a.valFuns i) (s.cache i) ds

private theorem cells_mark {s t : History α ι} (h : Cells a obs pieces cache s)
    (agent : α) (m : Entry ι) (b : SymbolicValue) (e : Entry ι)
    (exec : Value[a, tape, s.mark agent obs m b] = some (t, e)) : Cells a obs pieces cache t := by
  have keys := (h.keys.mark a agent obs exec).1
  have phys := physical_mark h.physical agent m b t e exec
  simp only [History.mark] at exec
  split at exec
  · simp at exec
  · rename_i gap hg
    have mem := List.mem_of_find?_eq_some hg
    simp only [Replay.eval_bind, Replay.eval_pure, Option.some.injEq, Prod.mk.injEq] at exec
    obtain ⟨rfl, rfl⟩ := exec
    refine ⟨keys, phys, ?_, ?_⟩
    · intro l
      by_cases eq : l = m.label
      · subst l
        simp only [Function.update_self]
        apply (refine_cells _ (h.ordered _) ?_).1
        intro g hgm ord
        split
        · rename_i he
          obtain rfl := (h.keys _).eq_of_left hgm mem he
          simpa [List.flatMap_cons, carrier_append] using
            (show Ordered (_ ++ _) from PrefixCut.ordered_append _ ord)
        · simpa using ord
      · simpa [Function.update_of_ne eq] using h.ordered l
    · intro i hi ds hd
      exact placeTrim_cacheCorrect_of_cacheCorrect a agent obs s.cache _ _ _ _ i hi
        (h.physical.cacheCorrect _ gap mem i hi) (h.keeps i hi ds hd)

/-- A root call preserves physical order on each label and previously correct rows,
including rows for intervals outside its candidates. -/
public theorem cells_root {players : List α} [LinearOrder ι] {available : Finset ι}
    (ho : ∀ l, Ordered (pieces l))
    (hc : ∀ l i, i ∈ obs → CacheCorrect (a.valFuns i) (cache i) (pieces l))
    {r : Result α ι} (hr : Value[a, tape, root obs players cache pieces available] = some r) :
    (∀ l, Ordered ((r.history.gaps l).flatMap Gap.components)) ∧
    ∀ i ∈ obs, ∀ ds, CacheCorrect (a.valFuns i) (cache i) ds →
      CacheCorrect (a.valFuns i) (r.history.cache i) ds := by
  let inv : History.Invariant a obs (Cells a obs pieces cache) :=
    ⟨fun h _ ↦ ⟨h.keys.record _, ⟨h.physical.subset, h.physical.ordered, h.physical.cacheCorrect⟩,
      h.ordered, h.keeps⟩, fun h i m b t e ↦ cells_mark h i m b e⟩
  have init : Cells a obs pieces cache (.root cache pieces) :=
    ⟨History.orderedKeys_root cache pieces, History.physical_root a obs ho hc, fun l ↦
      by simpa [History.root] using ho l,
      fun _ _ _ h ↦ h⟩
  have h := inv.run init (by unfold root at hr; exact hr)
  exact ⟨h.ordered, h.keeps⟩

/-- The gap keys before a boundary form an initial segment of the physical list. -/
public theorem Gap.Chain.before_append_after {lo hi : ℚ} {gs : List Gap}
    (h : Gap.Chain lo gs hi) (p : ℚ) :
    gs.filter (fun g ↦ g.left < p) ++ gs.filter (fun g ↦ p ≤ g.left) = gs := by
  induction h with
  | nil => rfl
  | @cons g gs hi lt chain ih =>
    by_cases hp : g.left < p
    · simpa [List.filter_cons, hp, not_le.mpr hp] using congrArg (g :: ·) ih
    · have ge := le_of_not_gt hp
      have all d (hd : d ∈ gs) := ge.trans (lt.le.trans (chain.left_le hd))
      have empty : gs.filter (fun d ↦ decide (d.left < p)) = [] :=
        List.filter_eq_nil_iff.mpr (fun d hd ↦ by simpa using not_lt.mpr (all d hd))
      have full : gs.filter (fun d ↦ decide (p ≤ d.left)) = gs :=
        List.filter_eq_self.mpr fun d hd ↦ decide_eq_true (all d hd)
      simp [hp, ge, empty, full]


end EnvyFreeCake.SubCore.Recursive
