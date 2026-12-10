module

public import Envyfreecakecutting.Residue.Program
public import Envyfreecakecutting.SubCore.Trim.Symbolic

/-!
# Marking how much of a contested piece to keep

An agent wants the cake to the right of a new mark to have a specified value. SubCore finds two
earlier boundaries where the portions on the right are worth at least and at most that value,
respectively. Within that stretch of cake, `placeTrim` places the mark, reusing an endpoint when
possible, and records the new portion's value for each agent.
-/

namespace EnvyFreeCake.Residue.PrefixCut

/-- Cut after every component, including trailing components of zero value. -/
public def finish (cs : List Component) : PrefixCut cs :=
  match cs with
  | [] => .start
  | c :: tail => .skip c (finish tail)

end EnvyFreeCake.Residue.PrefixCut

namespace EnvyFreeCake.SubCore

open Algolean.Algorithms Residue

variable {α : Type} [DecidableEq α]

/-- Refresh the cache rows of the surrounding instance on both children of a cut. -/
private noncomputable def refreshRows {cs : List Component} (cut : PrefixCut cs)
    (agents : List α) (cache : α → Component → ℝ) :
    Prog (RobertsonWebbQuery α) (α → Component → ℝ) :=
  match agents with
  | [] => pure cache
  | agent :: rest => do
    let row ← cut.refreshCache agent (cache agent)
    let rows ← refreshRows cut rest cache
    return Function.update rows agent row

/-- A new boundary in the gap and the retained component values. -/
public structure TrimResult (α : Type) (gap : List Component) where
  cut : PrefixCut gap
  cache : α → Component → ℝ

/-- Place a physical boundary in the gap so that the retained suffix has value `target`,
including the value `lower` beyond the gap. Prefer the upper endpoint when both qualify. -/
public noncomputable def trimGap (agent : α) (agents : Finset α) (cache : α → Component → ℝ)
    (gap : List Component) (lower target : ℝ) : Prog (RobertsonWebbQuery α) (TrimResult α gap) := do
  let upper := (gap.map (cache agent)).sum + lower
  if upper = target then return ⟨.start, cache⟩
  if lower = target then return ⟨.finish gap, cache⟩
  let cut ← splitPrefix agent (cache agent) gap (upper - target)
  let rows ← refreshRows cut agents.toList cache
  return ⟨cut, rows⟩

/-- Values of an old entry after recording a new mark. -/
public noncomputable def retained (agent i : α) (entry target : SymbolicValue) : SymbolicValue :=
  if i = agent then entry.refine target else entry.extend 0

/-- A trim records its position in the physical gap and its symbolic value to each agent. -/
public structure Mark (α : Type) (gap : List Component) extends TrimResult α gap where
  value : α → SymbolicValue

/-- Insert a mark between consecutive entries. The caller finds the gap by comparing the
marker's target with the recorded values. The empty and whole entries participate in this scan. -/
public noncomputable def placeTrim (agent : α) (agents : Finset α) (cache : α → Component → ℝ)
    (gap : List Component) (lower upper : α → SymbolicValue) (target : SymbolicValue) :
    Prog (RobertsonWebbQuery α) (Mark α gap) := do
  let result ← trimGap agent agents cache gap (ofLex (lower agent)).1 (ofLex target).1
  let value i :=
    if i = agent then target.extend 0
    else
      let physical := (result.cut.suffix.map (result.cache i)).sum + (ofLex (lower i)).1
      SymbolicValue.between (lower i) (upper i) physical
  return ⟨result, value⟩

end EnvyFreeCake.SubCore
