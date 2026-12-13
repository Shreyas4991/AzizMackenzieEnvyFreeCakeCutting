/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Residue.Basic
public import Envyfreecakecutting.IntervalCut.Program
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Cutting leftover cake using stored values

When the remaining cake has several intervals, `initCache` asks one agent for the value of each
interval. `splitPrefix` uses those values to count off the requested amount from the left. If
the cut splits an interval, `refreshCache` asks for the value on one side and obtains the other
by subtraction.
-/

namespace EnvyFreeCake.Residue

open Algolean.Algorithms Set

variable {α : Type}

open Classical in
/-- Populate an agent's row with one evaluation per input component. -/
public noncomputable def initCache (agent : α) (cs : List Component) :
    Prog (RobertsonWebbQuery α) (Component → ℝ) :=
  match cs with
  | [] => pure (fun _ ↦ 0)
  | c :: cs => do
    let value : ℝ ← RobertsonWebbQuery.eval agent c.left c.right
    let row ← initCache agent cs
    return Function.update row c value

/-- Measure the supplied components once for each listed agent. -/
public noncomputable def initRows [DecidableEq α] (agents : List α) (cs : List Component) :
    Prog (RobertsonWebbQuery α) (α → Component → ℝ) :=
  match agents with
  | [] => pure (fun _ _ ↦ 0)
  | agent :: rest => do
    let row ← initCache agent cs
    let rows ← initRows rest cs
    return Function.update rows agent row

/-- Cut a left-to-right prefix of the residue with the requested value for `agent`. -/
public noncomputable def splitPrefix (agent : α) (cache : Component → ℝ) (cs : List Component)
    (target : ℝ) (useLength : α → Bool := fun _ ↦ false)
    {β : Type} (embed : α ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (PrefixCut cs) :=
  match cs with
  | [] => pure .start
  | c :: cs => do
    if target ≤ 0 then return .start
    if target < cache c then
      let request : Prog (RobertsonWebbQuery β) UnitI := match useLength agent with
        | true => pure (min (projIcc 0 1 zero_le_one ((c.left : ℝ) + target) : UnitI) c.right)
        | false => cutWithin (embed agent) c.left c.right target
      let z ← request
      return .split c cs (projIcc c.left c.right c.le z)
    if target = cache c then return .skip c .start
    let tail ← splitPrefix agent cache cs (target - cache c) useLength embed
    return .skip c tail

namespace PrefixCut

open Classical in
/-- Refresh an agent's row after subdivision. Entries outside the two children are retained. -/
public noncomputable def refreshCache (agent : α) (cache : Component → ℝ) {cs}
    (cut : PrefixCut cs) (useLength : α → Bool := fun _ ↦ false)
    {β : Type} (embed : α ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Component → ℝ) :=
  match cut with
  | .start => pure cache
  | .skip _ k => k.refreshCache agent cache useLength embed
  | .split c _ z => do
    let request : Prog (RobertsonWebbQuery β) ℝ := match useLength agent with
      | true => pure ((z.val : ℝ) - c.left)
      | false => RobertsonWebbQuery.eval (embed agent) c.left z
    let left ← request
    return Function.update (Function.update cache (c.drop z) (cache c - left)) (c.take z) left

/-- Refresh the cache rows of the surrounding instance on both children of a cut. -/
public noncomputable def refreshRows [DecidableEq α] {cs : List Component} (cut : PrefixCut cs)
    (agents : List α) (cache : α → Component → ℝ)
    (useLength : α → Bool := fun _ ↦ false)
    {β : Type} (embed : α ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (α → Component → ℝ) :=
  match agents with
  | [] => pure cache
  | agent :: rest => do
    let row ← cut.refreshCache agent (cache agent) useLength embed
    let rows ← refreshRows cut rest cache useLength embed
    return Function.update rows agent row

end PrefixCut
end EnvyFreeCake.Residue
