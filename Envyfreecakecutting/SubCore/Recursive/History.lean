/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Trim.Program
public import Mathlib.Data.List.MinMax

/-!
# Remembering which part of a piece a mark denotes

SubCore may return to a piece after a recursive call has cut it again. The history identifies
each right-hand portion by the piece's label and an ordered position on that piece. A new mark
gets a fresh position even if it falls at the same physical point as an earlier mark, so both
calls can still refer to their marks.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms Residue

variable {α ι : Type}

/-- Consecutive entries in the suffix history and the elementary intervals between them. -/
public structure Gap where
  left : ℚ
  right : ℚ
  components : List Component

/-- A reference to a suffix in the history of one input piece. -/
public structure Entry (ι : Type) where
  label : ι
  position : ℚ
deriving DecidableEq

/-- The suffix lists, the agents' symbolic valuations on recorded entries, and all cached
physical values. The depth counts rational coordinates, including the root coordinate. -/
public structure History (α ι : Type) where
  gaps : ι → List Gap
  value : Entry ι → α → SymbolicValue
  cache : α → Component → ℝ
  depth : ℕ

/-- The whole and empty suffix have different root coordinates, even on an empty label. -/
public noncomputable def History.root (cache : α → Component → ℝ) (pieces : ι → List Component) :
    History α ι where
  gaps l := [⟨0, 1, pieces l⟩]
  value e agent := if e.position = 0 then toLex (((pieces e.label).map (cache agent)).sum, [1])
    else toLex (0, [0])
  cache := cache
  depth := 1

/-- Read the elementary intervals of a recorded suffix using the latest partition. -/
public def History.suffix (history : History α ι) (e : Entry ι) : List Component :=
  ((history.gaps e.label).filter fun gap ↦ e.position ≤ gap.left).flatMap Gap.components

/-- Numerical benchmarks acquire only trailing zeros during later refinements. -/
public def atDepth (depth : ℕ) (x : SymbolicValue) : SymbolicValue :=
  toLex ((ofLex x).1, (ofLex x).2 ++ List.replicate (depth - (ofLex x).2.length) 0)

/-- Stable maximum in the supplied label order. -/
public noncomputable def History.favorite (history : History α ι) (agent : α)
    (available : List (Entry ι)) : Option (Entry ι) :=
  available.argmax fun e ↦ history.value e agent

variable [DecidableEq α] [DecidableEq ι]

/-- Record the matched entries before forgetting a tentative allocation (§3.1.1).
Only holders receive a nonzero coordinate, and only on a matched entry. -/
public noncomputable def History.record (history : History α ι) (matched : List (α × Entry ι)) :
    History α ι :=
  { history with
    depth := history.depth + 1
    value := fun e agent ↦
      let q := match matched.lookup agent with
        | none => 0
        | some own => if e = own then 1 else if matched.any (fun p ↦ p.2 = e) then -1 else 0
      (history.value e agent).extend q }

/-- Insert a mark into the gap straddling a target. Equality with the upper entry
places the new entry immediately to its right. A missing gap reports an infeasible target. -/
public noncomputable def History.mark (history : History α ι) (agent : α) (observers : Finset α)
    (margin : Entry ι) (target : SymbolicValue) (useLength : α → Bool := fun _ ↦ false)
    {β : Type} (embed : α ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (History α ι × Entry ι)) := do
  let value p := history.value ⟨margin.label, p⟩
  let gaps := history.gaps margin.label
  match gaps.find? (fun g ↦ margin.position ≤ g.left ∧
      value g.right agent < target ∧ target ≤ value g.left agent) with
  | none => return none
  | some g =>
    let mark ← placeTrim agent observers history.cache g.components (value g.right)
        (value g.left) target useLength embed
    let pos := (g.left + g.right) / 2
    let e : Entry ι := ⟨margin.label, pos⟩
    let refined := gaps.flatMap fun old ↦
      if old.left = g.left then [⟨g.left, pos, mark.cut.prefix⟩, ⟨pos, g.right, mark.cut.suffix⟩]
      else [old]
    return some (⟨Function.update history.gaps margin.label refined,
      fun old i ↦ if old = e then mark.value i
        else if old.label = margin.label ∧ margin.position ≤ old.position then
          retained agent i (history.value old i) target
        else (history.value old i).extend 0,
      mark.cache, history.depth + 1⟩, e)

end EnvyFreeCake.SubCore.Recursive
