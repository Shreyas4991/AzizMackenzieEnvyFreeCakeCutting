/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Values
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Trim.Symbolic

/-!
# Which preferences survive later cuts

When a recursive SubCore call adds marks, it can break ties between portions that were already
recorded. Every earlier strict preference survives, including a strict comparison with an
agent's minimum required value. For an agent or piece outside the contest, earlier values simply
gain zeros at the end of their tie-breaking lists.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms

variable {tape : List UnitI}

variable {α ι : Type}

private def appendCoords (x : SymbolicValue) (qs : List ℚ) : SymbolicValue :=
  toLex ((ofLex x).1, (ofLex x).2 ++ qs)

private theorem append_lt {x y : SymbolicValue} (hd : (ofLex x).2.length = (ofLex y).2.length)
    (hlt : x < y) (xs ys : List ℚ) : appendCoords x xs < appendCoords y ys := by
  rcases Prod.Lex.lt_iff.mp hlt with h | ⟨he, h⟩
  · exact Prod.Lex.lt_iff.mpr (.inl h)
  · exact Prod.Lex.lt_iff.mpr (.inr ⟨he, (List.append_lt_append_iff_of_length_eq hd).2 (.inl h)⟩)

public theorem atDepth_le_atDepth {x y : SymbolicValue} (hd : (ofLex x).2.length =
    (ofLex y).2.length)
    (h : x ≤ y) (d : ℕ) : atDepth d x ≤ atDepth d y := by
  rcases h.lt_or_eq with h | rfl
  · exact (append_lt hd h _ _).le
  · rfl

/-- Recorded margins survive. Their old values are prefixes of their new values,
with zero padding off the specified set of agent–label pairs. -/
public structure History.Refines (s t : History α ι) (active : α → ι → Prop) : Prop where
  depth : s.depth ≤ t.depth
  margin : ∀ {e}, s.IsMargin e → t.IsMargin e
  extendsValue : ∀ {e}, s.IsMargin e → ∀ i, ∃ qs : List ℚ,
    t.value e i = toLex ((ofLex (s.value e i)).1, (ofLex (s.value e i)).2 ++ qs)
  fixed : ∀ {e}, s.IsMargin e → ∀ i, ¬ active i e.label → (ofLex (s.value e i)).2.length = s.depth →
    t.value e i = atDepth t.depth (s.value e i)

namespace History.Refines

variable {s t u : History α ι} {active other : α → ι → Prop}

public theorem refl (s : History α ι) (active : α → ι → Prop) : s.Refines s active where
  depth := le_rfl
  margin := id
  extendsValue _ _ := ⟨[], by simp⟩
  fixed _ i _ hd := by rw [← hd, atDepth_length]

public theorem mono (h : s.Refines t active)
    (hm : ∀ i l, active i l → other i l) : s.Refines t other :=
  { h with fixed := fun he i hno ↦ h.fixed he i (fun hh ↦ hno (hm _ _ hh)) }

public theorem trans (h : s.Refines t active) (j : t.Refines u active) : s.Refines u active where
  depth := h.depth.trans j.depth
  margin he := j.margin (h.margin he)
  extendsValue he i := by
    obtain ⟨xs, hx⟩ := h.extendsValue he i
    obtain ⟨ys, hy⟩ := j.extendsValue (h.margin he) i
    exact ⟨xs ++ ys, by simp [hy, hx]⟩
  fixed he i ha hd := by
    have hh := h.fixed he i ha hd
    have hl := hd.le.trans h.depth
    rw [j.fixed (h.margin he) i ha (by rw [hh, length_atDepth hl]), hh, atDepth_atDepth hl j.depth]

public theorem lt (h : s.Refines t active) {e f : Entry ι} (he : s.IsMargin e) (hf : s.IsMargin f)
    {i : α} (hd : (ofLex (s.value e i)).2.length = (ofLex (s.value f i)).2.length)
    (hlt : s.value e i < s.value f i) : t.value e i < t.value f i := by
  obtain ⟨x, hx⟩ := h.extendsValue he i
  obtain ⟨y, hy⟩ := h.extendsValue hf i
  rw [hx, hy]
  exact append_lt hd hlt x y

public theorem lt_benchmark (h : s.Refines t active) {e : Entry ι} (he : s.IsMargin e) {i : α}
    (hd : (ofLex (s.value e i)).2.length = s.depth) {b : SymbolicValue}
      (hb : (ofLex b).2.length ≤ s.depth)
    (hlt : s.value e i < atDepth s.depth b) : t.value e i < atDepth t.depth b := by
  obtain ⟨xs, hx⟩ := h.extendsValue he i
  rw [hx, ← atDepth_atDepth hb h.depth]
  exact append_lt (hd.trans (length_atDepth hb).symm) hlt xs _

public theorem benchmark_lt (h : s.Refines t active) {e : Entry ι} (he : s.IsMargin e) {i : α}
    (hd : (ofLex (s.value e i)).2.length = s.depth) {b : SymbolicValue}
      (hb : (ofLex b).2.length ≤ s.depth)
    (hlt : atDepth s.depth b < s.value e i) : atDepth t.depth b < t.value e i := by
  obtain ⟨xs, hx⟩ := h.extendsValue he i
  rw [hx, ← atDepth_atDepth hb h.depth]
  exact append_lt ((length_atDepth hb).trans hd.symm) hlt _ xs

public theorem le_fixed_benchmark (h : s.Refines t active) {e : Entry ι} (he : s.IsMargin e)
    {i : α} (fixed : ¬ active i e.label) (depth : (ofLex (s.value e i)).2.length = s.depth)
    {b : SymbolicValue} (fits : (ofLex b).2.length ≤ s.depth) (le : s.value e i ≤
      atDepth s.depth b) :
    t.value e i ≤ atDepth t.depth b := by
  rw [h.fixed he i fixed depth, ← atDepth_atDepth fits h.depth]
  exact atDepth_le_atDepth (depth.trans (length_atDepth fits).symm) le _

variable [DecidableEq α] [DecidableEq ι]

public theorem record (s : History α ι) (matched : List (α × Entry ι)) (active : α → ι → Prop)
    (inside : ∀ i e, matched.lookup i ≠ none → (∃ p ∈ matched, p.2 = e) → active i e.label) :
    s.Refines (s.record matched) active where
  depth := Nat.le_succ _
  margin he := (History.isMargin_record ..).mpr he
  extendsValue he i := by
    obtain ⟨q, hq⟩ := s.value_record matched _ i
    exact ⟨[q], hq⟩
  fixed := by
    intro e he i hno hd
    rw [show (s.record matched).depth = s.depth + 1 from rfl, atDepth_succ hd.le,
      ← hd, atDepth_length]
    cases hm : matched.lookup i with
    | none => exact record_spectator e hm
    | some m =>
      have hn : ¬∃ p ∈ matched, p.2 = e := fun hh ↦ hno (inside _ _ (by simp [hm]) hh)
      obtain ⟨xs, ys, hxs, _⟩ := List.lookup_eq_some_iff.mp hm
      have hne : e ≠ m := fun hh ↦ hn ⟨(i,m), by simp [hxs], hh.symm⟩
      have hf : matched.any (fun p ↦ decide (p.2 = e)) = false := by
        apply List.any_eq_false.mpr
        intro p hp
        simpa using (fun he ↦ hn ⟨p, hp, he⟩ : p.2 ≠ e)
      simp [History.record, hm, hne, hf]

public theorem mark {a : AllocInstance α UnitI} {observers : Finset α} (keys : s.OrderedKeys)
    {agent : α} {m e : Entry ι} {b : SymbolicValue}
    (hh : Value[a, tape, s.mark agent observers m b] = some (t, e)) :
    s.Refines t (fun i l ↦ i = agent ∧ l = m.label) where
  depth := (mark_spec a observers hh).2.1 ▸ Nat.le_succ _
  margin := (isMargin_mark a agent observers hh).2 _
  extendsValue he i := by
    obtain ⟨q, hq⟩ := keys.value_mark a agent observers he hh i
    exact ⟨[q], hq⟩
  fixed he i hn hd := by
    rw [(mark_spec a observers hh).2.1, atDepth_succ hd.le, ← hd, atDepth_length]
    exact keys.mark_other he (not_and_or.mp hn) hh

end History.Refines
end EnvyFreeCake.SubCore.Recursive
