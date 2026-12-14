/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Agents.SubCore
public import Envyfreecakecutting.Core.Sweep.Snapshots.Program
import all Envyfreecakecutting.Agents.Comparison
import all Envyfreecakecutting.Agents.SubCore
import all Envyfreecakecutting.EqualPieces.CachedProgram
import all Envyfreecakecutting.Core.Program
import all Envyfreecakecutting.Core.Sweep.Program
import all Envyfreecakecutting.Core.Sweep.Snapshots.Program

/-!
# Core with local participants

Core uses the local agent count for equal division. Each cutter and each observer
is queried under their original name. Saving the rounds preserves this correspondence.
-/

namespace EnvyFreeCake

open Algolean.Algorithms Comparison Residue EqualPieces Core.Sweep

variable {tape : List UnitI}

variable {α β : Type} {a : AllocInstance β UnitI} {e : α ↪ β}

private theorem agrees_divide [DecidableEq α] (agent : α) (observers : List α)
    (mode : Bool) (share : ℝ) (k : ℕ) (cs : List Component) (cache : α → Component → ℝ) :
    (subgroup a e).Agrees (divideWithCache agent observers mode share k cs cache e)
      (divideWithCache agent observers mode share k cs cache) := by
  induction k generalizing cs cache with
  | zero => exact agrees_pure _
  | succ k ih =>
    rw [divideWithCache, divideWithCache]
    apply Agrees.bind
    · cases mode
      · exact agrees_split subgroup_queries ..
      · exact agrees_pure _
    intro cut
    apply (agrees_rows subgroup_queries ..).bind
    intro rows
    exact (ih cut.suffix rows).bind fun _ ↦ agrees_pure _

private theorem agrees_equal [DecidableEq α] (agent : α) (observers : List α)
    (cache : α → Component → ℝ) (cs : List Component) (k : ℕ) (hk : 0 < k) :
    (subgroup a e).Agrees (equalPiecesWithCache agent observers cache cs k hk e)
      (equalPiecesWithCache agent observers cache cs k hk) := by
  cases k with
  | zero => omega
  | succ k =>
    unfold equalPiecesWithCache
    dsimp only
    split <;> exact agrees_divide ..

/-- An embedded equal division retains exactly the same pieces, rows and costs. -/
public theorem EqualPieces.equalPiecesWithCache_embed [DecidableEq α]
    (a : AllocInstance β UnitI) (e : α ↪ β) (agent : α) (observers : List α)
    (cache : α → Component → ℝ) (cs : List Component) (k : ℕ) (hk : 0 < k) :
    let p := equalPiecesWithCache agent observers cache cs k hk e
    let q := equalPiecesWithCache agent observers cache cs k hk
    Value[a, tape, p] = Value[restrict a e, tape, q] ∧ Complexity[a, tape, p] =
      Complexity[restrict a e, tape, q] :=
  (agrees_equal (a := a) (e := e) agent observers cache cs k hk).run tape trivial

variable {n : ℕ} {embed : Fin n ↪ β}

private theorem agrees_core (agent : Fin n) (cache : Fin n → Component → ℝ) (cs : List Component) :
    (subgroup a embed).Agrees (Core.run agent cache cs embed) (Core.run agent cache cs) := by
  unfold Core.run
  apply (agrees_equal ..).bind
  rintro ⟨pieces, rows⟩
  exact agrees_offer subgroup_queries ..

/-- A subgroup Core call agrees with running Core on just that group's valuations. -/
public theorem Core.run_embed_replay (a : AllocInstance β UnitI) (embed : Fin n ↪ β) (agent : Fin n)
    (cache : Fin n → Component → ℝ) (cs : List Component) :
    Value[a, tape, Core.run agent cache cs embed] =
      Value[restrict a embed, tape, Core.run agent cache cs] ∧
    Complexity[a, tape, Core.run agent cache cs embed] =
      Complexity[restrict a embed, tape, Core.run agent cache cs] :=
  (agrees_core (a := a) (embed := embed) agent cache cs).run tape trivial

/-- Renaming participants preserves the result and cost under Algolean's interpreter. -/
public theorem Core.run_embed (a : AllocInstance β UnitI) (embed : Fin n ↪ β) (agent : Fin n)
    (cache : Fin n → Component → ℝ) (cs : List Component) :
    Value[a, Core.run agent cache cs embed] = Value[restrict a embed, Core.run agent cache cs] ∧
    Complexity[a, Core.run agent cache cs embed] =
      Complexity[restrict a embed, Core.run agent cache cs] := by
  simpa only [Replay.eval_nil, Replay.time_nil] using
    Core.run_embed_replay (tape := []) a embed agent cache cs

private theorem agrees_fold {ι σ : Type} (cutter : ι → Fin n)
    (done : (Fin n → Component → ℝ) → List Component → σ) (add : ι → Core.Result n → σ → σ)
    (turns : List ι) (cache : Fin n → Component → ℝ) (cs : List Component) :
    (subgroup a embed).Agrees (foldRounds cutter done add turns cache cs embed)
      (foldRounds cutter done add turns cache cs) := by
  induction turns generalizing cache cs with
  | nil => exact agrees_pure _
  | cons turn rest ih =>
    rw [foldRounds, foldRounds]
    apply (agrees_core ..).bind
    rintro (_ | round)
    · exact agrees_pure _
    · exact (ih ..).bind fun _ ↦ agrees_pure _

/-- Each original cutter answers exactly the queries of the corresponding local turn. -/
public theorem Core.Sweep.iterate_embed (a : AllocInstance β UnitI) (embed : Fin n ↪ β)
    (turns : List (Fin n)) (cache : Fin n → Component → ℝ) (cs : List Component) :
    Value[a, tape, iterate turns cache cs embed] =
      Value[restrict a embed, tape, iterate turns cache cs] ∧
    Complexity[a, tape, iterate turns cache cs embed] =
      Complexity[restrict a embed, tape, iterate turns cache cs] :=
  (agrees_fold (a := a) (embed := embed) id start (fun _ ↦ combine) turns cache cs).run tape trivial

/-- The selected rounds keep their local labels and all their cached values. -/
public theorem Core.Sweep.iterateWithSnapshots_embed (a : AllocInstance β UnitI)
    (embed : Fin n ↪ β) (keep : Finset ℕ) (turns : List (Fin n))
    (cache : Fin n → Component → ℝ) (cs : List Component) (first : ℕ) :
    let p := iterateWithSnapshots keep turns cache cs first embed
    let q := iterateWithSnapshots keep turns cache cs first
    Value[a, tape, p] = Value[restrict a embed, tape, q] ∧
      Complexity[a, tape, p] = Complexity[restrict a embed, tape, q] :=
  (agrees_fold (a := a) (embed := embed) (σ := WithSnapshots n) Prod.fst
    (fun rows ds ↦ ⟨start rows ds, []⟩)
    (save keep) (turns.zipIdx first) cache cs).run tape trivial

end EnvyFreeCake
