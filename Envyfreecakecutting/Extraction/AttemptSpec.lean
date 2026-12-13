/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Extraction.Ready
public import Envyfreecakecutting.Extraction.Bounds
public import Envyfreecakecutting.Discrepancy.Group

/-!
# Inputs and outcomes of extraction

An attempt starts with recorded Core rounds and a piece of their common residue.
Success supplies the snapshots for GoLeft. A restart certifies a larger relative bonus.
A split gives two nonempty groups the pieces they will divide.
-/

namespace EnvyFreeCake.Extraction.Attempt

open Algolean.Algorithms Core.Sweep GoLeft Residue

variable {n : ℕ}

/-- The recorded rounds, starting cake and block length are suitable for extraction. -/
public structure ValidInput (a : AllocInstance (Fin n) UnitI) (rounds : List (ℕ × Core.Result n))
    (start : Piece n) (block : ℕ) : Prop where
  saved : SavedOn a rounds (carrier start.components)
  unique : (rounds.map Prod.fst).Nodup
  valid : start.Valid a
  bounds : Bounds n block (awardsOf rounds).length

/-- On a retry, the new awards are envy-free and some saved bonus has grown
relative to the value of the remaining cake. -/
public structure RetrySpec (a : AllocInstance (Fin n) UnitI) (rounds : List (ℕ × Core.Result n))
    (start : Piece n) (f : ℝ) (A : Alloc (Fin n) UnitI) (rest : Piece n) : Prop where
  partition : Allocation.Partitions A (carrier rest.components) (carrier start.components)
  envyFree : EF ⟨A, a.valFuns⟩
  valid : rest.Valid a
  marker : ∃ w ∈ awardsOf rounds, ∃ i, w.round.bonus i w.owner < f * start.value i ∧
    f * rest.value i ≤ (1 + f) * w.round.bonus i w.owner

public theorem RetrySpec.progress {a : AllocInstance (Fin n) UnitI} {rounds} {start f A rest}
    (h : RetrySpec a rounds start f A rest) :
    ∃ w ∈ awardsOf rounds, ∃ i, f * rest.value i ≤ (1 + f) * w.round.bonus i w.owner := by
  obtain ⟨w, hw, i, _, le⟩ := h.marker
  exact ⟨w, hw, i, le⟩

/-- On a split, the new awards and the groups' two disjoint pieces account for the
starting cake. Each group prefers its own piece by the factor needed for division. -/
public structure SplitSpec (a : AllocInstance (Fin n) UnitI) (start : Piece n)
    (A : Alloc (Fin n) UnitI) (members : Finset (Fin n)) (strip rest : Piece n) : Prop
    extends Discrepancy.Separated members strip rest where
  partition : Allocation.Partitions A (carrier strip.components ∪ carrier rest.components)
    (carrier start.components)
  envyFree : EF ⟨A, a.valFuns⟩
  disjoint : Disjoint (carrier strip.components) (carrier rest.components)
  strip_valid : strip.Valid a
  rest_valid : rest.Valid a

/-- The guarantees supplied by each of the three outcomes of one extraction attempt. -/
public abbrev Spec (a : AllocInstance (Fin n) UnitI) (rounds : List (ℕ × Core.Result n))
    (start : Piece n) (block : ℕ) (outcome : Attempt n) : Prop :=
  match outcome with
  | .ready snaps rest => ReadySpec a rounds start (residueFraction n block) snaps rest
  | .retry A rest => RetrySpec a rounds start (residueFraction n block) A rest
  | .split A members strip rest => SplitSpec a start A members strip rest

end EnvyFreeCake.Extraction.Attempt
