/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.EqualPieces.Program
import all Envyfreecakecutting.EqualPieces.Program

/-!
# Equal division while keeping every agent's interval values

Core needs the other agents' values on the pieces the cutter creates. At each subdivision
the program refreshes their rows before making the next cut. It also does this when the
cutter values the residue at zero and divides it by length.
-/

namespace EnvyFreeCake.EqualPieces

open Algolean.Algorithms Residue

variable {α : Type} [DecidableEq α]

/-- Cut the next equal share using the chosen division by length or by cached value. -/
private noncomputable def nextCut (agent : α) (byLength : Bool) (share : ℝ)
    (cs : List Component) (row : Component → ℝ) (useLength : α → Bool := fun _ ↦ false)
    {β : Type} (embed : α ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (PrefixCut cs) :=
  match byLength with
  | true => pure (lengthCut cs share)
  | false => splitPrefix agent row cs share useLength embed

/-- Make the remaining cuts and refresh every observer’s cache at each split. -/
private noncomputable def divideWithCache (agent : α) (observers : List α) (byLength : Bool)
    (share : ℝ) (k : ℕ) (cs : List Component) (cache : α → Component → ℝ)
    {β : Type} (embed : α ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) ((Fin (k + 1) → List Component) × (α → Component → ℝ)) :=
  match k with
  | 0 => pure (fun _ ↦ cs, cache)
  | k + 1 => do
    let cut ← nextCut agent byLength share cs (cache agent) (embed := embed)
    let updated ← cut.refreshRows observers cache (embed := embed)
    let (tail, final) ← divideWithCache agent observers byLength share k cut.suffix updated embed
    return (Fin.cons cut.prefix tail, final)

/-- Return equal pieces together with the updated rows for the observing agents. -/
public noncomputable def equalPiecesWithCache (agent : α) (observers : List α)
    (cache : α → Component → ℝ)
    (cs : List Component) (n : ℕ) (hn : 0 < n)
    {β : Type} (embed : α ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) ((Fin n → List Component) × (α → Component → ℝ)) :=
  match n, hn with
  | k + 1, _ => do
    let total := (cs.map (cache agent)).sum
    if total = 0 then
      divideWithCache agent observers true (physicalLength cs / ((k : ℝ) + 1)) k cs cache embed
    else
      divideWithCache agent observers false (total / ((k : ℝ) + 1)) k cs cache embed

end EnvyFreeCake.EqualPieces
