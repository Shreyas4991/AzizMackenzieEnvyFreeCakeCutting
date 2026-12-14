/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Agents.Restriction
public import Envyfreecakecutting.Residue.Program
import all Envyfreecakecutting.Agents.Restriction
import all Envyfreecakecutting.Residue.Program
import all Envyfreecakecutting.IntervalCut.Program

/-!
# Comparing executions

The same local decision can be implemented with different agent names or with
length arithmetic for indifferent agents. Both comparisons preserve the result.
Renaming preserves query costs exactly, while length arithmetic can save queries.
-/

namespace EnvyFreeCake

open Algolean.Algorithms

variable {tape : List UnitI}

variable {α β X Y : Type}

private structure Comparison (α β : Type) where
  source : AllocInstance β UnitI
  target : AllocInstance α UnitI
  cost : RWCosts → RWCosts → Prop
  allowed : List UnitI → Prop
  advance : ∀ {xs x y}, allowed xs → cost x y →
    xs.drop x.marks = xs.drop y.marks ∧ allowed (xs.drop y.marks)
  zero : cost 0 0
  add : ∀ {x y u v}, cost x y → cost u v → cost (x + u) (y + v)

namespace Comparison

private structure Agrees (c : Comparison α β) (p : Prog (RobertsonWebbQuery β) X)
    (q : Prog (RobertsonWebbQuery α) X) : Prop where
  run : ∀ tape, c.allowed tape →
    Value[c.source, tape, p] = Value[c.target, tape, q] ∧
      c.cost Complexity[c.source, tape, p] Complexity[c.target, tape, q]

variable {c : Comparison α β}

private theorem agrees_pure (x : X) : c.Agrees (pure x) (pure x) :=
  ⟨fun _ _ ↦ ⟨rfl, c.zero⟩⟩

private theorem Agrees.bind {p : Prog (RobertsonWebbQuery β) X} {q : Prog (RobertsonWebbQuery α) X}
    {f : X → Prog (RobertsonWebbQuery β) Y} {g : X → Prog (RobertsonWebbQuery α) Y}
    (h : c.Agrees p q) (k : ∀ x, c.Agrees (f x) (g x)) : c.Agrees (p >>= f) (q >>= g) := by
  constructor
  intro ts ok
  obtain ⟨same, cost⟩ := h.run ts ok
  obtain ⟨eq, next⟩ := c.advance ok cost
  simp only [Replay.eval_bind, Replay.time_bind, same, eq]
  have tail := (k Value[c.target, ts, q]).run _ next
  exact ⟨tail.1, c.add cost tail.2⟩

private def subgroup (a : AllocInstance β UnitI) (embed : α ↪ β) : Comparison α β where
  source := a
  target := restrict a embed
  cost := Eq
  allowed _ := True
  advance _ eq := ⟨by rw [eq], trivial⟩
  zero := rfl
  add h k := congrArg₂ (· + ·) h k

open Residue Set

variable {embed : α ↪ β} {mode : α → Bool}

private structure Queries (c : Comparison α β) (embed : α ↪ β) (mode : α → Bool) : Prop where
  cut : ∀ (agent : α) (x y : UnitI) {t : ℝ}, 0 < t →
    c.Agrees (match mode agent with
      | true => pure (min (projIcc 0 1 zero_le_one ((x : ℝ) + t) : UnitI) y)
      | false => cutWithin (embed agent) x y t) (cutWithin agent x y t)
  eval : ∀ (agent : α) (x y : UnitI), x ≤ y →
    c.Agrees (match mode agent with
      | true => pure ((y : ℝ) - x)
      | false => RobertsonWebbQuery.eval (embed agent) x y) (RobertsonWebbQuery.eval agent x y)

section

variable (queries : Queries c embed mode)

include queries

private theorem agrees_split (agent : α) (cache : Component → ℝ) (cs : List Component) (t : ℝ) :
    c.Agrees (splitPrefix agent cache cs t mode embed)
      (splitPrefix agent cache cs t) := by
  induction cs generalizing t with
  | nil => exact agrees_pure _
  | cons c cs ih =>
    rw [splitPrefix, splitPrefix]
    split
    · exact agrees_pure _
    · rename_i ht
      split
      · exact (queries.cut agent _ _ (lt_of_not_ge ht)).bind fun _ ↦ agrees_pure _
      · split
        · exact agrees_pure _
        · exact (ih _).bind fun _ ↦ agrees_pure _

private theorem agrees_refresh (agent : α) (cache : Component → ℝ) {cs} (cut : PrefixCut cs) :
    c.Agrees
      (cut.refreshCache agent cache mode embed) (cut.refreshCache agent cache) := by
  induction cut with
  | start => exact agrees_pure _
  | skip _ _ ih => exact ih
  | split c cs z => exact (queries.eval agent _ _ z.property.1).bind fun _ ↦ agrees_pure _

private theorem agrees_rows [DecidableEq α] {cs} (cut : PrefixCut cs) (agents : List α)
    (cache : α → Component → ℝ) :
    c.Agrees
      (cut.refreshRows agents cache mode embed) (cut.refreshRows agents cache) := by
  induction agents with
  | nil => exact agrees_pure _
  | cons agent rest ih =>
    exact (agrees_refresh queries agent _ cut).bind fun _ ↦ ih.bind fun _ ↦ agrees_pure _

end

private theorem subgroup_queries {a : AllocInstance β UnitI} :
    Queries (subgroup a embed) embed (fun _ ↦ false) where
  cut agent x y t ht := by
    constructor
    intro ts _
    simp only [subgroup, cutWithin, ite_eq_right ht.ne', Replay.eval_bind,
      Replay.eval_lift, Replay.eval_pure, Replay.time_bind, Replay.time_lift, Replay.time_pure]
    exact ⟨rfl, rfl⟩
  eval agent x y hxy := ⟨fun _ _ ↦ ⟨rfl, rfl⟩⟩

end Comparison

open Comparison Residue

variable (a : AllocInstance β UnitI) (embed : α ↪ β)

/-- Cutting under the original name has the same result and cost as a local cut. -/
public theorem Residue.splitPrefix_embed (agent : α) (cache : Component → ℝ)
    (cs : List Component) (t : ℝ) :
    let p := splitPrefix agent cache cs t (embed := embed)
    let q := splitPrefix agent cache cs t
    Value[a, tape, p] = Value[restrict a embed, tape, q] ∧
      Complexity[a, tape, p] = Complexity[restrict a embed, tape, q] :=
  (agrees_split (subgroup_queries (a := a) (embed := embed)) agent cache cs t).run tape trivial

/-- Only the listed local rows are refreshed, using the corresponding original agents. -/
public theorem Residue.PrefixCut.refreshRows_embed [DecidableEq α] {cs} (cut : PrefixCut cs)
    (agents : List α) (cache : α → Component → ℝ) :
    let p := cut.refreshRows agents cache (embed := embed)
    let q := cut.refreshRows agents cache
    Value[a, tape, p] = Value[restrict a embed, tape, q] ∧
      Complexity[a, tape, p] = Complexity[restrict a embed, tape, q] :=
  (agrees_rows (subgroup_queries (a := a) (embed := embed)) cut agents cache).run tape trivial

end EnvyFreeCake
