/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Residue.Program
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Dividing leftover cake equally for one agent

To make a positive number of equal shares, `equalPieces` repeatedly takes the same value from
the left and gives the last share all the remaining cake. If the agent values the entire cake at
zero, it divides by length. The program can start with the agent's stored interval values or
query them first.
-/

namespace EnvyFreeCake

open Algolean.Algorithms Residue Set

namespace Residue

/-- Total physical length of the components, omitting the gaps between them. -/
public noncomputable def physicalLength (cs : List Component) : ℝ :=
  (cs.map fun c ↦ (c.right : ℝ) - c.left).sum

end Residue

namespace EqualPieces

private def pointAt (c : Component) (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ (c.right : ℝ) - c.left) :
    Icc c.left c.right :=
  let p := (c.left : ℝ) + t
  have hl : (c.left : ℝ) ≤ p := le_add_of_nonneg_right ht
  have hr : p ≤ (c.right : ℝ) := (le_sub_iff_add_le'.mp hle)
  ⟨⟨p, c.left.property.1.trans hl, hr.trans c.right.property.2⟩, hl, hr⟩

/-- Locate a physical length in the ordered components without consulting an agent. -/
private noncomputable def lengthCut (cs : List Component) (t : ℝ) : PrefixCut cs :=
  match cs with
  | [] => .start
  | c :: cs =>
    if hzero : t ≤ 0 then .start
    else if hlt : t < (c.right : ℝ) - c.left then
      .split c cs (pointAt c t (le_of_not_ge hzero) hlt.le)
    else if t = (c.right : ℝ) - c.left then .skip c .start
    else .skip c (lengthCut cs (t - ((c.right : ℝ) - c.left)))

variable {α : Type}

/-- A division step cuts one share and returns the cache for the remaining cake. -/
private abbrev Step (α : Type) := (cs : List Component) → (Component → ℝ) →
  Prog (RobertsonWebbQuery α) (PrefixCut cs × (Component → ℝ))

/-- Cut one share of the requested value and update the cutter’s cache. -/
private noncomputable def valueStep (agent : α) (share : ℝ) : Step α := fun cs cache ↦ do
  let cut ← splitPrefix agent cache cs share
  let updated ← cut.refreshCache agent cache
  return (cut, updated)

/-- Cut one share by length when the cutter values the entire residue at zero. -/
private noncomputable def lengthStep (share : ℝ) : Step α := fun cs cache ↦
  pure (lengthCut cs share, cache)

/-- With `k` cuts remaining, produce `k + 1` labelled pieces. -/
private noncomputable def divide (step : Step α) (k : ℕ) (cs : List Component)
    (cache : Component → ℝ) : Prog (RobertsonWebbQuery α) (Fin (k + 1) → List Component) :=
  match k with
  | 0 => pure (fun _ ↦ cs)
  | k + 1 => do
    match ← step cs cache with
    | (cut, updated) =>
      let tail ← divide step k cut.suffix updated
      return Fin.cons cut.prefix tail

end EqualPieces

open EqualPieces in
/-- Divide an ordered residue into `n` pieces of equal value using the designated agent's cache. -/
public noncomputable def equalPieces {α : Type} (agent : α) (cache : Component → ℝ)
    (cs : List Component) (n : ℕ) (hn : 0 < n) :
    Prog (RobertsonWebbQuery α) (Fin n → List Component) :=
  match n, hn with
  | k + 1, _ => do
    let total := (cs.map cache).sum
    let n : ℝ := k + 1
    if total = 0 then
      divide (lengthStep (physicalLength cs / n)) k cs cache
    else
      divide (valueStep agent (total / n)) k cs cache

/-- Standalone equal division. One label needs no queries. Otherwise initialize the cutter's row. -/
public noncomputable def equalPiecesFromScratch {α : Type} (agent : α)
    (cs : List Component) (n : ℕ) (hn : 0 < n) :
    Prog (RobertsonWebbQuery α) (Fin n → List Component) :=
  match n, hn with
  | 1, _ => pure (fun _ ↦ cs)
  | k + 2, _ => do
    let cache ← initCache agent cs
    equalPieces agent cache cs (k + 2) (by omega)

end EnvyFreeCake
