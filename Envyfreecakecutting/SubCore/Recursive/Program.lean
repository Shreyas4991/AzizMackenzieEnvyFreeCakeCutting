/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Recursive.History
import Mathlib.Data.Finset.Sort

/-!
# Recursive SubCore

Algorithm 2 of Aziz and Mackenzie considers the agents in order. An agent takes their favorite
piece if it is free. If someone already holds it, the agents mark the contested pieces and
SubCore calls itself on a smaller group to decide who keeps which portion. `root` starts with
whole pieces, and `run` can start at marks made in an earlier call.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms Residue

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- Tentative awards and the elementary partition after the last query. -/
public structure Result (α ι : Type) where
  history : History α ι
  awards : List (α × Entry ι)

/-- Look up a participant's physical share, including a labelled empty suffix. -/
public def Result.share (r : Result α ι) (agent : α) : Option (ι × List Component) := do
  let e ← r.awards.lookup agent
  return (e.label, r.history.suffix e)

/-- Test whether a previous award uses the given label. -/
public def reserved (awards : List (α × Entry ι)) (e : Entry ι) : Bool :=
  awards.any fun p ↦ p.2.label = e.label

/-- All eligible agent–piece pairs in a contested round. Targets are stored before
the first trim and extended to the current depth at each subsequent trim. -/
private noncomputable def markStage (observers : Finset α) (target : α → SymbolicValue)
    (tasks : List (α × Entry ι)) (history : History α ι)
    (useLength : α → Bool := fun _ ↦ false)
    {β : Type} (embed : α ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (History α ι × List (α × Entry ι))) :=
  match tasks with
  | [] => pure (some ⟨history, []⟩)
  | (agent, margin) :: rest => do
    let b := atDepth history.depth (target agent)
    match decide (b ≤ history.value margin agent) with
    | false => markStage observers target rest history useLength embed
    | true =>
      match ← history.mark agent observers margin b useLength embed with
      | none => return none
      | some (next, e) =>
        match ← markStage observers target rest next useLength embed with
        | none => return none
        | some (final, marks) => return some (final, (agent, e) :: marks)

private noncomputable def rightmost (marks : List (α × Entry ι)) (margin : Entry ι) :
    Option (α × Entry ι) :=
  (marks.filter fun p ↦ p.2.label = margin.label).argmax fun p ↦ p.2.position

omit [DecidableEq α] in
private theorem mem_of_rightmost {marks : List (α × Entry ι)} {margin : Entry ι} {p : α × Entry ι}
    (h : rightmost marks margin = some p) : p ∈ marks :=
  List.mem_of_mem_filter (List.argmax_mem (by exact h))

/-- A recursive call allocates the supplied pieces among a strictly smaller group. -/
private abbrev SmallerCalls (α ι : Type) (n : ℕ) (β : Type := α) :=
  (group : List α) → group.length < n → List (Entry ι) → (α → SymbolicValue) → History α ι →
    Prog (RobertsonWebbQuery β) (Option (Result α ι))

private def copyBenchmarks (history : History α ι) (awards : List (α × Entry ι))
    (benchmark : α → SymbolicValue) (agent : α) : SymbolicValue :=
  match awards.lookup agent with
  | none => benchmark agent
  | some e => history.value e agent

/-- In lines 8–12, run the child with the outsiders' margins. An unused contested
piece admits the outsider who set that margin. With a single outsider the child is
the final call, and the outsider receives its favorite uncontested piece. -/
private noncomputable def grow (players : List α) (contested : List (Entry ι))
    (marks : List (α × Entry ι)) (outside : α → Option (Entry ι))
    {β : Type} (child : SmallerCalls α ι players.length β)
    (outsiders : List α) (hsub : outsiders ⊆ players) (matched : List (α × Entry ι))
    (benchmark : α → SymbolicValue)
    (history : History α ι) :
    Prog (RobertsonWebbQuery β) (Option (Result α ι)) := do
  let winners := players.filter fun i ↦ i ∉ outsiders
  let remaining := marks.filter fun p ↦ p.1 ∈ outsiders
  let margins := contested.map fun e ↦ ((rightmost remaining e).map Prod.snd).getD e
  have smaller {i} (hi : i ∈ outsiders) : winners.length < players.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨i, hsub hi, by simpa using hi⟩
  match hs : outsiders with
  | [] => return none
  | [agent] =>
    match outside agent with
    | none => return none
    | some e =>
      match ← child winners (smaller (i := agent) (by simp [hs])) margins benchmark
        (history.record matched) with
      | none => return none
      | some r => return some { r with awards := r.awards ++ [(agent, e)] }
  | i :: j :: tail =>
    match ← child winners (smaller (i := i) (by simp [hs])) margins benchmark
      (history.record matched) with
    | none => return none
    | some r =>
      match contested.find? (fun e ↦ !reserved r.awards e) with
      | none => return none
      | some e =>
        match hr : rightmost remaining e with
        | none => return none
        | some (agent, entry) =>
          have hm : agent ∈ i :: j :: tail := by
            simpa [remaining, hs] using (List.mem_filter.mp (mem_of_rightmost hr)).2
          let awards := r.awards ++ [(agent, entry)]
          grow players contested marks outside child ((i :: j :: tail).erase agent)
            (fun _ hx ↦ hsub (hs ▸ List.mem_of_mem_erase hx)) awards
            (copyBenchmarks r.history awards benchmark) r.history
termination_by outsiders.length
decreasing_by simp [hs, List.length_erase_of_mem hm]

/-- Mark the contested pieces and run smaller calls to settle the competing claims. -/
private noncomputable def contest (observers : Finset α) (players : List α)
    (available : List (Entry ι))
    (benchmark : α → SymbolicValue) (prev : Result α ι)
    {β : Type} (child : SmallerCalls α ι players.length β) (useLength : α → Bool := fun _ ↦ false)
    (embed : α ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (Result α ι)) := do
  let history := prev.history.record prev.awards
  let contested := available.filter (reserved prev.awards)
  let free := available.filter fun e ↦ !reserved prev.awards e
  let outside agent := history.favorite agent free
  let target agent :=
    let b := atDepth history.depth (benchmark agent)
    match outside agent with
    | none => b
    | some e => max b (history.value e agent)
  match ← markStage observers target (players.flatMap fun i ↦ contested.map (i, ·)) history
      useLength embed with
  | none => return none
  | some (next, marks) =>
    let leaders := contested.filterMap (rightmost marks)
    let matched := players.filterMap fun i ↦ (leaders.lookup i).map (i, ·)
    let outsiders := players.filter fun i ↦ (leaders.lookup i).isNone
    grow players contested marks outside child outsiders (fun _ hx ↦
      List.mem_of_mem_filter hx) matched target next

/-- Insert agents in launch order using their saved favorites. The recursive callback
is invoked only by a contested round. -/
private noncomputable def insertAgents (observers : Finset α) (available : List (Entry ι))
    (benchmark : α → SymbolicValue) (favorite : α → Option (Entry ι))
    {n : ℕ} {β : Type} (child : SmallerCalls α ι n β)
    (holders todo : List α) (hn : holders.length + todo.length ≤ n) (prev : Result α ι)
    (useLength : α → Bool := fun _ ↦ false)
    (embed : α ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (Result α ι)) :=
  match todo with
  | [] => pure (some prev)
  | agent :: rest => do
    match favorite agent with
    | none => return none
    | some e =>
      let players := holders ++ [agent]
      have bound : players.length + rest.length ≤
          n := by simpa [players, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hn
      match reserved prev.awards e with
      | false =>
        insertAgents observers available benchmark favorite child players rest bound
          { prev with awards := prev.awards ++ [(agent, e)] } useLength embed
      | true =>
        match ← contest observers players available benchmark prev (fun group h ↦
          child group (by omega)) useLength embed with
        | none => return none
        | some next =>
          insertAgents observers available benchmark favorite child players rest bound next
            useLength embed

/-- A SubCore call at inherited margins and numerical benchmarks. An inconsistent
history or an unavailable required witness is reported by `none`. -/
public noncomputable def run (observers : Finset α) (players : List α) (available : List (Entry ι))
    (benchmark : α → SymbolicValue) (history : History α ι)
    (useLength : α → Bool := fun _ ↦ false)
    {β : Type} (embed : α ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (Result α ι)) := do
  insertAgents (n := players.length) observers available benchmark (fun i ↦
    history.favorite i available)
    (fun group _ margins targets next ↦ run observers group margins targets next useLength embed)
    [] players (by simp) ⟨history, []⟩ useLength embed
termination_by players.length

/-- Start SubCore on a fresh history. The supplied list fixes agent order, and the
linear order on labels resolves favorite ties. The cache includes the surrounding agents. -/
public noncomputable def root [LinearOrder ι] (observers : Finset α) (players : List α)
    (cache : α → Component → ℝ) (pieces : ι → List Component) (available : Finset ι)
    (useLength : α → Bool := fun _ ↦ false)
    {β : Type} (embed : α ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (Result α ι)) := do
  run observers players (available.sort.map fun l ↦ ⟨l, 0⟩) (fun _ ↦ toLex (0, [0]))
    (.root cache pieces) useLength embed

end EnvyFreeCake.SubCore.Recursive
