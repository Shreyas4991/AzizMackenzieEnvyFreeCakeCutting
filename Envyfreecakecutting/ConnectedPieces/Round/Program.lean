/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Round.Rebuild
public import Envyfreecakecutting.ConnectedPieces.Round.Decision
public import Envyfreecakecutting.ConnectedPieces.Round.Length
public import Envyfreecakecutting.Core.Program
import all Envyfreecakecutting.ConnectedPieces.Program
import all Envyfreecakecutting.Core.Program

/-!
# One round of ConnectedPieces

An unassigned cutter prepares one candidate per agent. SubCore makes offers from these
candidates, and each agent decides whether to take the offer. The returned state records the
holders and free gaps in physical order and carries the updated cache into the next round.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms Residue

/-- All the data passed from one round to the next. Cache rows use the effective valuations. -/
public structure State (n : ℕ) where
  layout : Layout (Fin n)
  held : Fin n → Option (List Component)
  cache : Fin n → Component → ℝ

variable {n : ℕ}

/-- An indifferent agent uses the unit interval's length as their whole-cake value. -/
public noncomputable def effectiveTotal (total : ℝ) : ℝ := if total = 0 then 1 else total

/-- An empty table of holdings and the initial cache for the whole interval. -/
public noncomputable def State.start (totals : Fin n → ℝ) : State n :=
  ⟨.free [Component.whole], fun _ ↦ none, effectiveCache totals (fun i _ ↦ totals i)⟩

namespace Round

/-- Cut one candidate per agent from the free gaps in the current layout. -/
private noncomputable def prepare (agent : Fin n) (b : State n) (total : ℝ)
    (useLength : Fin n → Bool := fun _ ↦ false) :=
  collect agent (decide (total = 0)) (targetShare n b.layout.cells total) n b.layout.gaps b.cache
    useLength

private def share (r : Core.Result n) (i : Fin n) := r.history.suffix (r.award i)

private def owner (agent : Fin n) (r : Core.Result n) (label : Fin n) :=
  ((List.finRange n).find? fun i ↦ (r.award i).label = label).getD agent

private def block (r : Core.Result n) (take : Fin n → Bool) (i : Fin n) : List (Slot (Fin n)) :=
  [(none, Core.trimmings r i), (if take i then some i else none, share r i)]

private def blocks (agent : Fin n) (r : Core.Result n) (take : Fin n → Bool) :=
  (List.finRange n).map fun l ↦ block r take (owner agent r l)

private noncomputable def finish (agent : Fin n) (totals : Fin n → ℝ) (b : State n)
    (s : Selection b.layout.gaps n) (r : Core.Result n) : State n :=
  let take := accepts agent (fun i p ↦ (p.map (r.history.cache i)).sum)
    (fun i ↦ totals i / (3 * n)) b.held (share r)
  ⟨Layout.pack (s.render (blocks agent r take) (b.layout.boundaries take)),
    update take b.held (share r), r.history.cache⟩

/-- Offer the candidates through Core and update the holdings and residue after the choices. -/
private noncomputable def allocate (agent : Fin n) (totals : Fin n → ℝ) (b : State n)
    (prepared : Option (Selection b.layout.gaps n × (Fin n → Component → ℝ)))
    (useLength : Fin n → Bool := fun _ ↦ false) :
    Prog (RobertsonWebbQuery (Fin n)) (Option (State n)) := do
  match prepared with
  | none => return none
  | some (s, rows) =>
    match ← Core.offer agent rows s.piece useLength with
    | none => return none
    | some r => return some (finish agent totals b s r)

/-- Prepare the candidates and allocate them using the same valuation rule for each agent. -/
private noncomputable def step (agent : Fin n) (totals : Fin n → ℝ) (b : State n)
    (useLength : Fin n → Bool := fun _ ↦ false) :
    Prog (RobertsonWebbQuery (Fin n)) (Option (State n)) := do
  allocate agent totals b (← prepare agent b (totals agent) useLength) useLength

/-- Run a round using recorded whole-cake values. Length comparisons for zero-total agents
are answered internally throughout the candidate and SubCore calls. -/
public noncomputable def run (agent : Fin n) (totals : Fin n → ℝ) (b : State n) :
    Prog (RobertsonWebbQuery (Fin n)) (Option (State n)) :=
  step agent (effectiveTotal ∘ totals) b (fun i ↦ decide (totals i = 0))

end Round
end EnvyFreeCake.ConnectedPieces
