/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Main.Separation.Program
import Mathlib.Data.Finset.Sort

/-!
# Dividing the cake recursively

Each call numbers its participants locally and keeps their original names for queries.
A smaller group inherits just its own rows of the cache. Its shares are then assigned
back to the corresponding participants in the parent call.
-/

namespace EnvyFreeCake.Main

open Algolean.Algorithms Extraction GoLeft Residue

variable {α : Type} {n k : ℕ}

/-- Retain the component list and the cache rows of the selected participants. -/
public def subpiece (e : Fin k ↪ Fin n) (p : Piece n) : Piece k :=
  ⟨p.components, p.cache ∘ e⟩

/-- Assign local shares to the listed agents. Everyone else receives the empty set. -/
public def extend (e : Fin k ↪ Fin n) (A : Alloc (Fin k) UnitI) : Alloc (Fin n) UnitI where
  alloc i := ⋃ j, ⋃ _ : e j = i, A.alloc j
  allocMeasurable _ := MeasurableSet.iUnion fun j ↦
    MeasurableSet.iUnion fun _ ↦ A.allocMeasurable j

private def enumeration (xs : List (Fin n)) (h : xs.Nodup) : Fin xs.length ↪ Fin n :=
  ⟨xs.get, fun _ _ he ↦ h.get_inj_iff.mp he⟩

/-- Recursive calls take a strictly smaller number of participants. -/
private abbrev Smaller (α : Type) (n : ℕ) :=
  ∀ k, k < n → (Fin k ↪ α) → Piece k → Prog (RobertsonWebbQuery α) (Alloc (Fin k) UnitI)

/-- Divide one pool with the requested participants, in the order supplied by GoLeft or Main. -/
private def share (embed : Fin n ↪ α) (child : Smaller α n) (xs : List (Fin n)) (p : Piece n) :
    Prog (RobertsonWebbQuery α) (Alloc (Fin n) UnitI) := do
  if h : xs.Nodup ∧ xs.length < n then
    let e := enumeration xs h.1
    let A ← child xs.length h.2 (e.trans embed) (subpiece e p)
    return extend e A
  else
    return Allocation.empty _ _

/-- Finish the division by giving the residue to one group or dividing two separate pieces. -/
private noncomputable def finish [NeZero n] (embed : Fin n ↪ α) (divideGroup : Share n α)
    (p : Piece n) : Prog (RobertsonWebbQuery α) (Alloc (Fin n) UnitI) := do
  match ← Separation.run divideGroup p embed with
  | none => return Allocation.empty _ _
  | some (.dominated group d) =>
    let extra ← divideGroup group.sort d.rest
    return Allocation.union d.allocation extra
  | some (.split awards group strip rest) =>
    let left ← divideGroup group.sort strip
    let right ← divideGroup groupᶜ.sort rest
    return Allocation.union awards (Allocation.union left right)

/-- Give the only participant all the input cake. -/
private def alone (cs : List Component) : Alloc (Fin 1) UnitI :=
  ⟨fun _ ↦ carrier cs, fun _ ↦ measurableSet_carrier _⟩

/-- Divide a cached piece among the participants. With two agents both Core awards are
whole pieces. Larger calls first separate the agents into smaller groups. -/
public noncomputable def divide {n : ℕ} (embed : Fin n ↪ α) (p : Piece n) :
    Prog (RobertsonWebbQuery α) (Alloc (Fin n) UnitI) :=
  match n, embed, p with
  | 0, _, _ => pure (Allocation.empty _ _)
  | 1, _, p => pure (alone p.components)
  | 2, embed, p => do
    match ← Core.run 0 p.cache p.components embed with
    | none => return Allocation.empty _ _
    | some r => return r.allocation
  | k + 3, embed, p =>
    finish embed (share embed (fun _ _ e q ↦ divide e q)) p
termination_by n

/-- Divide the whole unit interval. The first measurements are unnecessary for one agent. -/
public noncomputable def run (n : ℕ) [NeZero n] :
    Prog (RobertsonWebbQuery (Fin n)) (Alloc (Fin n) UnitI) := do
  if n = 1 then return ⟨fun _ ↦ carrier [Component.whole], fun _ ↦ measurableSet_carrier _⟩
  let rows ← initRows (List.finRange n) [Component.whole]
  divide (Function.Embedding.refl _) ⟨[Component.whole], rows⟩

end EnvyFreeCake.Main
