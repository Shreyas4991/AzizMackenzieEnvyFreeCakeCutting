/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Gaps
import all Envyfreecakecutting.SubCore.Recursive.Gaps
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Trim.Program
import all Envyfreecakecutting.SubCore.Trim.Symbolic

/-!
# Keeping an agent's target fixed while others mark

In a SubCore contest, each agent's target is the larger of their required minimum and the value
of their favorite unclaimed piece. If a contested piece is worth enough, the agent marks where
to start the portion on the right that has this value. Each mark adds a number for breaking
ties. `atDepth` appends zeros to earlier targets so they can be compared with the updated
values.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms

variable {tape : List UnitI}

public theorem length_atDepth {d : ℕ} {x : SymbolicValue} (h : (ofLex x).2.length ≤ d) :
    (ofLex (atDepth d x)).2.length = d := by simp [atDepth, Nat.add_sub_of_le h]

@[simp] public theorem atDepth_length (x : SymbolicValue) : atDepth (ofLex x).2.length x = x := by
  apply ofLex.injective
  simp [atDepth]

public theorem atDepth_succ {d : ℕ} {x : SymbolicValue} (h : (ofLex x).2.length ≤ d) :
    atDepth (d + 1) x = (atDepth d x).extend 0 := by
  simp [atDepth, SymbolicValue.extend, Nat.succ_sub h, List.replicate_succ', List.append_assoc]

public theorem atDepth_atDepth {d n : ℕ} {x : SymbolicValue}
    (hx : (ofLex x).2.length ≤ d) (hd : d ≤ n) : atDepth n (atDepth d x) = atDepth n x := by
  induction n, hd using Nat.le_induction with
  | base => simpa only [length_atDepth hx] using atDepth_length (atDepth d x)
  | succ n hn ih => rw [atDepth_succ (by simpa [length_atDepth hx] using hn), ih,
    ← atDepth_succ (hx.trans hn)]

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {a : AllocInstance α UnitI} {observers : Finset α}

/-- The order key of a newly inserted mark differs from every saved margin at launch. -/
public theorem History.OrderedKeys.mark_fresh {hist next : History α ι} (keys : hist.OrderedKeys)
    {agent : α} {margin e : Entry ι} {b : SymbolicValue}
    (h : Value[a, tape, hist.mark agent observers margin b] = some (next,
      e)) : ¬ hist.IsMargin e := by
  simp only [History.mark] at h
  split at h
  · simp at h
  · rename_i gap hg
    have hm := List.mem_of_find?_eq_some hg
    have hgap := (keys _).valid_gap hm
    simp only [Replay.eval_bind, Replay.eval_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro he
    obtain ⟨d, hd, he⟩ := List.mem_map.mp he
    rcases (keys _).outside_gap hm hd with h | h <;> dsimp at he <;> linarith

/-- A mark made by another agent or on another label simply pads the value of a saved margin. -/
public theorem History.OrderedKeys.mark_other {hist next : History α ι} (keys : hist.OrderedKeys)
    {agent i : α} {margin e old : Entry ι} {b : SymbolicValue} (ho : hist.IsMargin old)
    (other : i ≠ agent ∨ old.label ≠ margin.label)
    (h : Value[a, tape, hist.mark agent observers margin b] = some (next, e)) :
    next.value old i = (hist.value old i).extend 0 := by
  simp only [History.mark] at h
  split at h
  · simp at h
  · rename_i gap hg
    have hm := List.mem_of_find?_eq_some hg
    have hgap := (keys _).valid_gap hm
    simp only [Replay.eval_bind, Replay.eval_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hne : old ≠ ⟨margin.label, (gap.left + gap.right) / 2⟩ := by
      rintro rfl
      obtain ⟨d, hd, he⟩ := List.mem_map.mp ho
      rcases (keys _).outside_gap hm hd with h | h <;> dsimp at he <;> linarith
    rcases other with hi | hl <;> simp [*, retained]

/-- Every old terminal value acquires a trailing coordinate. The new key is strictly
inside a gap, even if its physical endpoint coincides with the end of the piece. -/
private theorem terminal_mark {hist next : History α ι} (keys : hist.OrderedKeys)
    {agent : α} {margin e : Entry ι} {b : SymbolicValue}
    (h : Value[a, tape, hist.mark agent observers margin b] = some (next, e)) (l : ι) (i : α) :
    ∃ q, next.value ⟨l, 1⟩ i = (hist.value ⟨l, 1⟩ i).extend q := by
  simp only [History.mark] at h
  split at h
  · simp at h
  · rename_i gap hg
    have hm := List.mem_of_find?_eq_some hg
    have hv := (keys _).valid_gap hm
    have hmax := (keys _).right_le_end gap hm
    simp only [Replay.eval_bind, Replay.eval_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hne : (⟨l, 1⟩ : Entry ι) ≠ ⟨margin.label, (gap.left + gap.right) / 2⟩ := by
      intro he
      have hh := congrArg Entry.position he
      dsimp at hh
      linarith
    simp only [ite_eq_right hne]
    split
    · by_cases hi : i = agent <;> simp [retained, SymbolicValue.refine, hi]
    · exact ⟨0, rfl⟩

/-- Each prospective marker has a genuine input margin and its padded target strictly
exceeds the terminal entry on that label. Both compared vectors have the current depth. -/
private structure Eligible (h : History α ι) (b : α → SymbolicValue) (p : α × Entry ι) : Prop where
  margin : h.IsMargin p.2
  fits : (ofLex (b p.1)).2.length ≤ h.depth
  terminalDepth : (ofLex (h.value ⟨p.2.label, 1⟩ p.1)).2.length = h.depth
  positive : h.value ⟨p.2.label, 1⟩ p.1 < atDepth h.depth (b p.1)

private theorem Eligible.mark {hist next : History α ι} (keys : hist.OrderedKeys)
    {b : α → SymbolicValue}
    {p : α × Entry ι} (old : Eligible hist b p) {agent : α} {margin e} {v}
    (h : Value[a, tape, hist.mark agent observers margin v] = some (next,
      e)) : Eligible next b p := by
  have hd := (mark_spec a observers h).2.1
  obtain ⟨q, hq⟩ := terminal_mark keys h p.2.label p.1
  refine ⟨(isMargin_mark a _ _ h).2 _ old.margin, hd ▸ old.fits.step, ?_, ?_⟩
  · simp [hq, old.terminalDepth, hd]
  · rw [hq, hd, atDepth_succ old.fits]
    exact SymbolicValue.extend_lt_extend (old.terminalDepth.trans (length_atDepth old.fits).symm)
      old.positive _ _

end EnvyFreeCake.SubCore.Recursive
