/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Core.Program
public import Envyfreecakecutting.Agents.Comparison
import all Envyfreecakecutting.Agents.Comparison
import all Envyfreecakecutting.Core.Program
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Trim.Program

/-!
# Comparing runs of SubCore

A cut and a cache update are the only steps that consult agents. Once these steps
agree, induction over the contested rounds gives the same awards and histories.
This works both for subgroups and for the length calculations in ConnectedPieces.
-/

namespace EnvyFreeCake.Comparison

open Algolean.Algorithms Residue SubCore SubCore.Recursive

variable {tape : List UnitI}

variable {α β : Type} {c : Comparison α β} {embed : α ↪ β} {mode : α → Bool}

variable (queries : Queries c embed mode)

include queries

variable [DecidableEq α]

private theorem agrees_trim (agent : α) (observers : Finset α) (cache : α → Component → ℝ)
    (gap : List Component) (lo t : ℝ) :
    c.Agrees (trimGap agent observers cache gap lo t mode embed)
      (trimGap agent observers cache gap lo t) := by
  unfold trimGap
  dsimp only
  split
  · exact agrees_pure _
  · split
    · exact agrees_pure _
    · apply (agrees_split queries ..).bind
      intro cut
      exact (agrees_rows queries ..).bind fun _ ↦ agrees_pure _

private theorem agrees_place (agent : α) (observers : Finset α) (cache : α → Component → ℝ)
    (gap : List Component) (lo hi : α → SymbolicValue) (t : SymbolicValue) :
    c.Agrees (placeTrim agent observers cache gap lo hi t mode embed)
      (placeTrim agent observers cache gap lo hi t) :=
  (agrees_trim queries ..).bind fun _ ↦ agrees_pure _

variable {ι : Type} [DecidableEq ι] (observers : Finset α)

private theorem agrees_mark (hist : History α ι) (agent : α) (e : Entry ι) (t : SymbolicValue) :
    c.Agrees (hist.mark agent observers e t mode embed)
      (hist.mark agent observers e t) := by
  unfold History.mark
  dsimp only
  split
  · exact agrees_pure _
  · exact (agrees_place queries ..).bind fun _ ↦ agrees_pure _

private theorem agrees_stage (b : α → SymbolicValue) (tasks : List (α × Entry ι))
    (hist : History α ι) :
    c.Agrees (markStage observers b tasks hist mode embed)
      (markStage observers b tasks hist) := by
  induction tasks generalizing hist with
  | nil => exact agrees_pure _
  | cons p rest ih =>
    obtain ⟨agent, e⟩ := p
    rw [markStage, markStage]
    split
    · exact ih _
    · apply (agrees_mark queries ..).bind
      rintro (_ | ⟨next, entry⟩)
      · exact agrees_pure _
      · apply (ih next).bind
        rintro (_ | r) <;> exact agrees_pure _

omit queries in
private theorem agrees_grow (players : List α) (contested : List (Entry ι))
    (marks : List (α × Entry ι)) (outside : α → Option (Entry ι))
    (f : SmallerCalls α ι players.length β) (g : SmallerCalls α ι players.length)
    (child : ∀ group h m b s, c.Agrees (f group h m b s) (g group h m b s))
    (outsiders : List α) (sub : outsiders ⊆ players) (matched : List (α × Entry ι))
    (b : α → SymbolicValue) (hist : History α ι) :
    c.Agrees (grow players contested marks outside f outsiders sub matched b hist)
      (grow players contested marks outside g outsiders sub matched b hist) := by
  match outsiders with
  | [] => rw [grow.eq_def (child := f), grow.eq_def (child := g)]; exact agrees_pure _
  | [i] =>
    rw [grow.eq_def (child := f), grow.eq_def (child := g)]
    dsimp only
    split
    · exact agrees_pure _
    · apply (child ..).bind
      rintro (_ | r) <;> exact agrees_pure _
  | i :: j :: rest =>
    rw [grow.eq_def (child := f), grow.eq_def (child := g)]
    dsimp only
    apply (child ..).bind
    rintro (_ | r)
    · exact agrees_pure _
    · split
      · exact agrees_pure _
      · split
        · exact agrees_pure _
        · split
          · exact agrees_pure _
          · exact agrees_grow players contested marks outside f g child _ _ _ _ _
termination_by outsiders.length
decreasing_by
  have hm := (List.mem_filter.mp (mem_of_rightmost ‹_›)).2
  simp_all [List.length_erase_of_mem]

private theorem agrees_contest (players : List α) (available : List (Entry ι))
    (b : α → SymbolicValue) (prev : SubCore.Recursive.Result α ι)
    (f : SmallerCalls α ι players.length β) (g : SmallerCalls α ι players.length)
    (child : ∀ group h m b s, c.Agrees (f group h m b s) (g group h m b s)) :
    c.Agrees (contest observers players available b prev f mode embed)
      (contest observers players available b prev g) := by
  unfold contest
  dsimp only
  apply (agrees_stage queries ..).bind
  rintro (_ | ⟨next, marks⟩)
  · exact agrees_pure _
  · exact agrees_grow _ _ _ _ f g child _ _ _ _ _

private theorem agrees_insert {n : ℕ} (available : List (Entry ι)) (b : α → SymbolicValue)
    (fav : α → Option (Entry ι)) (f : SmallerCalls α ι n β) (g : SmallerCalls α ι n)
    (child : ∀ group h m b s, c.Agrees (f group h m b s) (g group h m b s))
    (holders todo : List α) (hn : holders.length + todo.length ≤ n)
    (prev : SubCore.Recursive.Result α ι) :
    c.Agrees
      (insertAgents observers available b fav f holders todo hn prev mode embed)
      (insertAgents observers available b fav g holders todo hn prev) := by
  induction todo generalizing holders prev with
  | nil => exact agrees_pure _
  | cons i rest ih =>
    rw [insertAgents, insertAgents]
    split
    · exact agrees_pure _
    · split
      · exact ih ..
      · apply (agrees_contest queries _ _ _ _ _ _ _ (fun group h m b s ↦ child group _ m b s)).bind
        rintro (_ | next)
        · exact agrees_pure _
        · exact ih ..

private theorem agrees_run (players : List α) (available : List (Entry ι)) (b : α → SymbolicValue)
    (hist : History α ι) :
    c.Agrees (SubCore.Recursive.run observers players available b hist mode embed)
      (SubCore.Recursive.run observers players available b hist) := by
  rw [SubCore.Recursive.run, SubCore.Recursive.run]
  apply agrees_insert queries
  exact fun group h m b s ↦ agrees_run group m b s
termination_by players.length

end EnvyFreeCake.Comparison

namespace EnvyFreeCake.Comparison

open Algolean.Algorithms Residue SubCore SubCore.Recursive

variable {n : ℕ} {β : Type} {c : Comparison (Fin n) β} {embed : Fin n ↪ β}
    {mode : Fin n → Bool}

private theorem agrees_offer (queries : Queries c embed mode)
    (agent : Fin n) (cache : Fin n → Component → ℝ) (pieces : Fin n → List Component) :
    c.Agrees (Core.offer agent cache pieces mode embed)
      (Core.offer agent cache pieces) :=
  (agrees_run queries ..).bind fun _ ↦ agrees_pure _

end EnvyFreeCake.Comparison

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms Comparison

/-- SubCore preserves the entire history and both query counts under a change of agent names. -/
public theorem run_embed {α β ι : Type} [DecidableEq α] [DecidableEq ι]
    (a : AllocInstance β UnitI) (embed : α ↪ β) (observers : Finset α) (players : List α)
    (available : List (Entry ι)) (b : α → SymbolicValue) (hist : History α ι) :
    let p := run observers players available b hist (embed := embed)
    let q := run observers players available b hist
    Value[a, tape, p] = Value[restrict a embed, tape, q] ∧
      Complexity[a, tape, p] = Complexity[restrict a embed, tape, q] :=
  (agrees_run (subgroup_queries (a := a) (embed :=
    embed)) observers players available b hist).run tape trivial

end EnvyFreeCake.SubCore.Recursive
