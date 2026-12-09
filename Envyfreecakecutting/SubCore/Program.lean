module

public import Envyfreecakecutting.Residue.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold

/-!
# One-agent SubCore

A label names its currently available suffix, which may be physically empty. Compare the
agent's cached physical values first, then the inherited rational coordinates. The fixed
label order resolves ties between equal symbolic values.
-/

namespace EnvyFreeCake.SubCore

open Algolean.Algorithms Residue

variable {α ι : Type} [LinearOrder ι]

/-- Symbolic values are ordered lexicographically, starting with the physical value. -/
public abbrev SymbolicValue := ℝ ×ₗ List ℚ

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

end EnvyFreeCake.SubCore
