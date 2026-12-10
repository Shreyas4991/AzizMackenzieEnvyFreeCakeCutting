/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Allocation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Choosing a favorite piece in SubCore

An agent compares the stored values of the available pieces. If values tie, the agent uses the
tie-breaking information from earlier calls and then the order of the piece labels. `oneAgent`
returns the favorite label. `insertIfFree` assigns that whole piece if it is free and reports a
contest if someone already holds it.
-/

namespace EnvyFreeCake.SubCore

open Algolean.Algorithms Residue

variable {α ι : Type} [LinearOrder ι]

private noncomputable def cachedScore (row : Component → ℝ) (piece : List Component)
    (secondary : List ℚ) : SymbolicValue :=
  toLex ((piece.map row).sum, secondary)

private noncomputable def favorite (score : ι → SymbolicValue)
    (available : Finset ι) (h : available.Nonempty) : ι :=
  let top := available.sup' h score
  let favorites := available.filter fun label ↦ score label = top
  favorites.min' (by
    obtain ⟨label, hl, he⟩ := available.exists_mem_eq_sup' h score
    exact ⟨label, Finset.mem_filter.mpr ⟨hl, he.symm⟩⟩)

/-- Assign a favorite available label to `agent` using its cache row. At the root, whole
pieces have secondary coordinate one. Recursive callers supply the coordinates of their
available suffixes. The benchmark enters the correctness theorem. -/
public noncomputable def oneAgent (agent : α) (cache : α → Component → ℝ)
    (pieces : ι → List Component) (available : Finset ι) (h : available.Nonempty)
    (secondary : ι → List ℚ := fun _ ↦ [1]) : Prog (RobertsonWebbQuery α) ι := do
  let score label := cachedScore (cache agent) (pieces label) (secondary label)
  return favorite score available h

/-- Outcome of trying to assign the incoming agent's favorite whole piece. -/
public inductive Insertion (α : Type) {ι : Type} (pieces : ι → List Component) where
  | contested (label : ι)
  | assigned (assign : α → Share α pieces)

/-- Choose among all input labels. A free favorite extends the assignment, and an occupied
favorite identifies the label that triggered a contested insertion. The caller supplies the
current holders in `agents` and an incoming `agent` outside that set. -/
public noncomputable def insertIfFree [DecidableEq α] (agent : α) (cache : α → Component → ℝ)
    (pieces : ι → List Component) (available : Finset ι) (h : available.Nonempty)
    (secondary : α → ι → List ℚ) (agents : Finset α) (assign : α → Share α pieces) :
    Prog (RobertsonWebbQuery α) (Insertion α pieces) := do
  let chosen ← oneAgent agent cache pieces available h (secondary agent)
  match decide (chosen ∈ occupied agents assign) with
  | true => return .contested chosen
  | false => return .assigned (Function.update assign agent (Share.whole pieces secondary chosen))

end EnvyFreeCake.SubCore
