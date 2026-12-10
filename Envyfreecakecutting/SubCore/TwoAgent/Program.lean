/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Program
public import Envyfreecakecutting.SubCore.Trim.Program
public import Envyfreecakecutting.Residue.WithinPrefix

/-!
# Resolving a shared favorite for two agents

If both agents want the same piece, each marks where the portion on the right is worth as much
as their best other piece. The agent with the rightmost mark receives the portion starting at
the other agent's mark. The other agent takes their favorite remaining piece whole.
-/

namespace EnvyFreeCake.SubCore.TwoAgent

open Algolean.Algorithms Residue

variable {α ι : Type} [DecidableEq α]

/-- At the root the empty suffix has value zero, with the ownership coordinate appended. -/
public def emptyValue : SymbolicValue := toLex (0, [0, 0])

/-- An uncontested whole piece has root coordinate one and ownership coordinate zero. -/
public def outsideValue (physical : ℝ) : SymbolicValue := toLex (physical, [1, 0])

/-- The previous holder receives the ownership refinement on the contested whole piece. -/
public noncomputable def heldValue (holder i : α) (physical : ℝ) : SymbolicValue :=
  toLex (physical, [1, if i = holder then 1 else 0])

/-- Which side of the first mark contains the second mark. Both cuts and the final cache
are retained even when the marks have the same physical position. -/
public inductive Marks (α : Type) (cs : List Component) where
  | left (first : Mark α cs) (second : Mark α first.cut.prefix)
  | right (first : Mark α cs) (second : Mark α first.cut.suffix)

/-- Place both marks in insertion order. An entry equal to the second target gets bumped,
so the new mark goes to its right. -/
public noncomputable def markBoth (holder agent : α) (agents : Finset α)
    (cache : α → Component → ℝ) (cs : List Component) (target : α → SymbolicValue) :
    Prog (RobertsonWebbQuery α) (Marks α cs) := do
  let upper i := heldValue holder i (cs.map (cache i)).sum
  let first ← placeTrim holder agents cache cs (fun _ ↦ emptyValue) upper (target holder)
  let b := (target agent).extend 0
  match decide (first.value agent < b) with
  | true =>
    let second ← placeTrim agent agents first.cache first.cut.prefix first.value
      (fun i ↦ retained holder i (upper i) (target holder)) b
    return .left first second
  | false =>
    let second ← placeTrim agent agents first.cache first.cut.suffix
      (fun i ↦ retained holder i emptyValue (target holder)) first.value b
    return .right first second

/-- Elementary components of the contested piece after recording both boundaries. -/
public def Marks.components {cs} (marks : Marks α cs) : List Component :=
  match marks with
  | .left first second => second.cut.prefix ++ second.cut.suffix ++ first.cut.suffix
  | .right first second => first.cut.prefix ++ (second.cut.prefix ++ second.cut.suffix)

/-- The retained cache after the second trim. -/
public def Marks.cache {cs} (marks : Marks α cs) : α → Component → ℝ :=
  match marks with
  | .left _ second => second.cache
  | .right _ second => second.cache

/-- The winning agent takes the suffix starting at the losing mark. -/
public def Marks.margin {cs} (marks : Marks α cs) : PrefixCut cs :=
  match marks with
  | .left first second => first.cut.withinPrefix second.cut
  | .right first _ => first.cut

public def Marks.winner {cs} (marks : Marks α cs) (holder agent : α) : α :=
  match marks with
  | .left .. => holder
  | .right .. => agent

public def Marks.loser {cs} (marks : Marks α cs) (holder agent : α) : α :=
  match marks with
  | .left .. => agent
  | .right .. => holder

/-- Symbolic values at the losing mark after both refinements. -/
public noncomputable def Marks.marginValue {cs} (marks : Marks α cs) (agent : α)
    (target : SymbolicValue) (i : α) : SymbolicValue :=
  match marks with
  | .left _ second => second.value i
  | .right first _ => retained agent i (first.value i) (target.extend 0)

/-- The rightmost mark's value after both refinements. -/
public noncomputable def Marks.winningValue {cs} (marks : Marks α cs) (agent : α)
    (target : SymbolicValue) (i : α) : SymbolicValue :=
  match marks with
  | .left first _ => retained agent i (first.value i) (target.extend 0)
  | .right _ second => second.value i

/-- Whole entries outside the contest receive zero in all three appended coordinates. -/
public def outsideSecondary : List ℚ := [1, 0, 0, 0]

/-- The recorded contest together with each participant's best outside option. -/
public structure Contest (α ι : Type) (pieces : ι → List Component) (label : ι) where
  marks : Marks α (pieces label)
  outside : α → ι

variable [LinearOrder ι]

/-- Resolve a contest on a single label in a two-agent root call with a nonempty
set of other labels. The cache includes the surrounding instance's agents. -/
public noncomputable def contested (holder agent : α) (agents : Finset α)
    (cache : α → Component → ℝ)
    (pieces : ι → List Component) (label : ι) (available : Finset ι)
    (h : (available.erase label).Nonempty) : Prog (RobertsonWebbQuery α)
      (Contest α ι pieces label) := do
  let first ← oneAgent holder cache pieces (available.erase label) h
  let next ← oneAgent agent cache pieces (available.erase label) h
  let outside i := if i = holder then first else next
  let target i := outsideValue (((pieces (outside i)).map (cache i)).sum)
  let marks ← markBoth holder agent agents cache (pieces label) target
  return ⟨marks, outside⟩

/-- The current whole entry at each label after ownership refinement and both trims. -/
public noncomputable def Contest.secondary {pieces : ι → List Component} {label : ι}
    (result : Contest α ι pieces label) (holder agent : α) (cache : α → Component → ℝ)
    (i : α) (l : ι) : List ℚ :=
  if l = label then
    let target j := outsideValue (((pieces (result.outside j)).map (cache j)).sum)
    let top := heldValue holder i (((pieces label).map (cache i)).sum)
    (ofLex (retained agent i (retained holder i top (target holder)) ((target agent).extend 0))).2
  else outsideSecondary

/-- The tentative assignment to the two participants, using final symbolic coordinates. -/
public noncomputable def Contest.assign {pieces : ι → List Component} {label : ι}
    (result : Contest α ι pieces label) (holder agent : α) (cache : α → Component → ℝ)
    (i : α) : Share α pieces :=
  let target := outsideValue (((pieces (result.outside agent)).map (cache agent)).sum)
  if i = result.marks.winner holder agent then
    ⟨label, result.marks.margin, fun j ↦ (ofLex (result.marks.marginValue agent target j)).2⟩
  else Share.whole pieces (result.secondary holder agent cache) (result.outside i)

/-- The free branch already holds the assignment. A contested result retains both marks. -/
public inductive Result (α ι : Type) (pieces : ι → List Component) where
  | free (assign : α → Share α pieces)
  | resolved (label : ι) (contest : Contest α ι pieces label)

public noncomputable def Result.assign {pieces : ι → List Component} (result : Result α ι pieces)
    (holder agent : α) (cache : α → Component → ℝ) : α → Share α pieces :=
  match result with
  | .free assign => assign
  | .resolved _ contest => contest.assign holder agent cache

public noncomputable def Result.secondary {pieces : ι → List Component} (result : Result α ι pieces)
    (holder agent : α) (cache : α → Component → ℝ) : α → ι → List ℚ :=
  match result with
  | .free _ => fun _ _ ↦ [1]
  | .resolved _ contest => contest.secondary holder agent cache

/-- Extend the zero root benchmark by the coordinates introduced during the call. -/
public def Result.zeroBenchmark {pieces : ι → List Component} (result : Result α ι pieces) :
    SymbolicValue :=
  match result with
  | .free _ => toLex (0, [0])
  | .resolved .. => toLex (0, [0, 0, 0, 0])

/-- Two-agent SubCore on a fresh root history. Choose the holder's favorite, then run
the usual insertion for the incoming agent and resolve a contest if one occurs. -/
public noncomputable def run (holder agent : α) (agents : Finset α) (cache : α → Component → ℝ)
    (pieces : ι → List Component) (available : Finset ι) (h : 1 < available.card) :
    Prog (RobertsonWebbQuery α) (Result α ι pieces) := do
  let nonempty := Finset.card_pos.mp (by omega : 0 < available.card)
  let first ← oneAgent holder cache pieces available nonempty
  let assignment := fun _ : α ↦ Share.whole pieces (fun _ _ ↦ [1]) first
  match ← insertIfFree agent cache pieces available nonempty (fun _ _ ↦
    [1]) {holder} assignment with
  | .assigned assign => return .free assign
  | .contested label =>
    have other := (Finset.one_lt_card_iff_nontrivial.mp h).erase_nonempty (a := label)
    let result ← contested holder agent agents cache pieces label available other
    return .resolved label result

end EnvyFreeCake.SubCore.TwoAgent
