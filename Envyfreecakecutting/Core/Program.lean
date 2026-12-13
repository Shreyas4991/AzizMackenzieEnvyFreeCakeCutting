/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.EqualPieces.CachedProgram
public import Envyfreecakecutting.SubCore.Recursive.Program
import Mathlib.Data.List.FinRange

/-!
# One call of Core

The cutter makes one equally valued piece per participant. SubCore assigns portions of
different pieces to the other agents, and the cutter keeps the unused piece whole. The
left-hand trimmings form the next residue. Its intervals use the values already stored in the
returned history, so a later call can start from that cache.
-/

namespace EnvyFreeCake.Core

open Algolean.Algorithms Residue SubCore.Recursive

/-- Each participant's award refers to a boundary in the final history of the cutter's pieces. -/
public structure Result (n : ℕ) where
  pieces : Fin n → List Component
  history : History (Fin n) (Fin n)
  award : Fin n → Entry (Fin n)

variable {n : ℕ}

/-- The physical cake assigned to a participant. -/
public def Result.allocation (r : Result n) : Alloc (Fin n) UnitI where
  alloc i := carrier (r.history.suffix (r.award i))
  allocMeasurable _ := measurableSet_carrier _

/-- The value recorded by `agent` for the award to `owner`, omitting tie-breaking coordinates. -/
public def Result.awardValue (r : Result n) (agent owner : Fin n) : ℝ :=
  (ofLex (r.history.value (r.award owner) agent)).1

/-- How much more `agent` values their own award than the award to `other` in this round. -/
public noncomputable def Result.bonus (r : Result n) (agent other : Fin n) : ℝ :=
  r.awardValue agent agent - r.awardValue agent other

private def trimmings (r : Result n) (i : Fin n) : List Component :=
  ((r.history.gaps (r.award i).label).filter fun gap ↦
    gap.left < (r.award i).position).flatMap Gap.components

/-- Collect the unawarded prefixes in physical order, including their endpoint ownership. -/
public noncomputable def Result.residue (r : Result n) : List Component :=
  ((List.finRange n).flatMap (trimmings r)).mergeSort fun c d ↦ decide (c.right ≤ d.right)

private def finish (agent label : Fin n) (pieces : Fin n → List Component)
    (r : SubCore.Recursive.Result (Fin n) (Fin n)) : Result n where
  pieces := pieces
  history := r.history
  award i := if i = agent then ⟨label, 0⟩ else (r.awards.lookup i).getD ⟨label, 0⟩

private def freeLabel (r : SubCore.Recursive.Result (Fin n) (Fin n)) : Option (Fin n) :=
  (List.finRange n).find? fun l ↦ !(r.awards.any fun p ↦ p.2.label = l)

private def assign (agent : Fin n) (pieces : Fin n → List Component)
    (answer : Option (SubCore.Recursive.Result (Fin n) (Fin n))) : Option (Result n) :=
  match answer with
  | none => none
  | some r =>
    match freeLabel r with
    | none => none
    | some label => some (finish agent label pieces r)

/-- Offer the supplied pieces to the other agents through SubCore and give the unused label
to the cutter. The caller supplies the cached values for these particular pieces. -/
public noncomputable def offer (agent : Fin n) (cache : Fin n → Component → ℝ)
    (pieces : Fin n → List Component) (useLength : Fin n → Bool := fun _ ↦ false)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (Result n)) := do
  let answer ← SubCore.Recursive.root Finset.univ ((List.finRange n).erase agent)
      cache pieces Finset.univ useLength embed
  return assign agent pieces answer

/-- Run Core with a designated cutter, an ordered residue, and its stored interval values. -/
public noncomputable def run (agent : Fin n) (cache : Fin n → Component → ℝ) (cs : List Component)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (Result n)) := do
  let (pieces, updated) ← EqualPieces.equalPiecesWithCache agent (List.finRange n) cache cs n
    (Nat.zero_lt_of_lt agent.isLt) embed
  offer agent updated pieces (embed := embed)

end EnvyFreeCake.Core
