/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Verification
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History
import Mathlib.Data.Finset.Sort

/-!
# How many queries recursive SubCore needs

SubCore starts with the agents' interval values already stored. Each trim costs at most one mark
query and one value query per agent whose values are being tracked. For `n` participants and `k`
available pieces, `markBound k n` bounds the total number of marks across the call and all its
recursive calls.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms

variable {tape : List UnitI}

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable (a : AllocInstance α UnitI) (observers : Finset α)

/-- Query allowance for at most `k` physical cuts and their cache updates. -/
private def allowance (rows k : ℕ) : RWCosts := ⟨rows * k, k⟩

private theorem allowance_mono {i j : ℕ} (h : i ≤ j) (rows : ℕ) :
    allowance rows i ≤ allowance rows j := ⟨Nat.mul_le_mul_left _ h, h⟩

private theorem allowance_add {c d : RWCosts} {rows i j : ℕ}
    (hc : c ≤ allowance rows i) (hd : d ≤ allowance rows j) :
    c + d ≤ allowance rows (i + j) :=
  ⟨by change c.evals + d.evals ≤ rows * (i + j); rw [Nat.mul_add]; exact Nat.add_le_add hc.1 hd.1,
    Nat.add_le_add hc.2 hd.2⟩

public theorem time_mark_le (history : History α ι) (agent : α) (margin : Entry ι)
    (b : SymbolicValue) :
    Complexity[a, tape, history.mark agent observers margin b] ≤ ⟨observers.card, 1⟩ := by
  simp only [History.mark]
  split
  · simp only [Replay.time_pure]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · simp only [Replay.time_bind, Replay.time_pure, add_zero]
    exact time_placeTrim_le ..

private theorem time_markStage (b : α → SymbolicValue) (tasks : List (α × Entry ι))
    (history : History α ι) :
    Complexity[a, tape, markStage observers b tasks history] ≤
      allowance observers.card tasks.length := by
  induction tasks generalizing tape history with
  | nil => simp [markStage]
  | cons p tasks ih =>
    obtain ⟨agent, margin⟩ := p
    have step {c : RWCosts} (hc : c ≤ allowance observers.card tasks.length) :
        c ≤ allowance observers.card ((agent, margin) :: tasks).length :=
      hc.trans (allowance_mono (by simp) _)
    simp only [markStage]
    split
    · exact step (ih _)
    · rw [Replay.time_bind]
      rw [List.length_cons, Nat.add_comm]
      apply allowance_add (i := 1)
      · simpa [allowance] using time_mark_le a observers history agent margin _
      · split
        · simp
        · rw [Replay.time_bind]
          split <;> simpa using ih _

/-- At most one smaller call per outsider, including the final settlement call. -/
private theorem time_grow {tape : List UnitI} (players : List α) (contested : List (Entry ι))
    (marks : List (α × Entry ι)) (outside : α → Option (Entry ι))
    (child : SmallerCalls α ι players.length) (k : ℕ)
    (hc : ∀ {tape : List UnitI} group h margins b hist, margins.length ≤ contested.length →
      Complexity[a, tape, child group h margins b hist] ≤ allowance observers.card k)
    (outsiders : List α) (hsub : outsiders ⊆ players) (matched : List (α × Entry ι))
    (b : α → SymbolicValue) (history : History α ι) :
    Complexity[a, tape, grow players contested marks outside child
      outsiders hsub matched b history] ≤
      allowance observers.card (outsiders.length * k) := by
  match outsiders with
  | [] => simp [grow.eq_def]
  | [i] =>
    rw [grow.eq_def]
    dsimp only
    split
    · simp
    · rw [Replay.time_bind]
      split <;> simpa using hc _ _ _ _ _ (by simp)
  | i :: j :: rest =>
    rw [grow.eq_def]
    dsimp only
    rw [Replay.time_bind, List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply allowance_add (hc _ _ _ _ _ (by simp))
    split
    · simp
    · split
      · simp
      · split
        · simp
        · rename_i h
          have hm := (List.mem_filter.mp (mem_of_rightmost h)).2
          apply (time_grow players contested marks outside child k hc _ _ _ _ _).trans
          apply allowance_mono
          apply Nat.mul_le_mul_right
          simp_all [List.length_erase_of_mem]
termination_by outsiders.length
decreasing_by simp_all [List.length_erase_of_mem]

private theorem time_contest (players : List α) (available : List (Entry ι))
    (b : α → SymbolicValue) (prev : Result α ι) (child : SmallerCalls α ι players.length)
    (k : ℕ) (hc : ∀ {tape : List UnitI} group h margins b hist, margins.length ≤ available.length →
      Complexity[a, tape, child group h margins b hist] ≤ allowance observers.card k) :
    Complexity[a, tape, contest observers players available b prev child] ≤
      allowance observers.card (players.length * available.length + players.length * k) := by
  simp only [contest, Replay.time_bind]
  apply allowance_add
  · apply (time_markStage a observers ..).trans
    apply allowance_mono
    simpa [List.length_flatMap, List.sum_replicate_nat] using
      Nat.mul_le_mul_left players.length (List.length_filter_le (reserved prev.awards) available)
  · split
    · simp
    · apply (time_grow a observers _ _ _ _ child k (fun g h m b s hm ↦
        hc g h m b s (hm.trans (List.length_filter_le ..))) _ _ _ _ _).trans
      exact allowance_mono (Nat.mul_le_mul_right k (List.length_filter_le ..)) _

private theorem time_insertAgents {n labels : ℕ} (available : List (Entry ι))
    (ha : available.length ≤ labels)
    (b : α → SymbolicValue) (fav : α → Option (Entry ι)) (child : SmallerCalls α ι n)
    (k : ℕ) (hc : ∀ {tape : List UnitI} group h margins b hist, margins.length ≤ labels →
      Complexity[a, tape, child group h margins b hist] ≤ allowance observers.card k)
    (holders todo : List α) (hn : holders.length + todo.length ≤ n) (prev : Result α ι) :
    Complexity[a, tape, insertAgents observers available b fav child holders todo hn prev] ≤
      allowance observers.card (todo.length * (n * labels + n * k)) := by
  induction todo generalizing tape holders prev with
  | nil => simp [insertAgents]
  | cons i todo ih =>
    rw [insertAgents]
    split
    · simp
    · split
      · exact (ih ..).trans (allowance_mono (Nat.mul_le_mul_right _ (by simp)) _)
      · rw [Replay.time_bind, List.length_cons, Nat.succ_mul, Nat.add_comm]
        apply allowance_add
        · apply (time_contest a observers _ _ _ _ _ k (fun g h m b s hm ↦
            hc g _ m b s (hm.trans ha))).trans
          have hp : (holders ++ [i]).length ≤ n := by simp at hn ⊢; omega
          exact allowance_mono (Nat.add_le_add (Nat.mul_le_mul hp ha) (Nat.mul_le_mul_right _ hp)) _
        · split
          · simp
          · exact ih ..

/-- A bound on the number of mark opportunities in an entire call with `n` agents
and at most `labels` input labels, including all its descendants. -/
public def markBound (labels n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | m + 1 => (m + 1) * ((m + 1) * labels + (m + 1) * markBound labels m)

@[simp] public theorem markBound_zero (n : ℕ) : markBound n 0 = 0 := by rfl

/-- With fewer participants than labels, each recursive level costs at most a factor
of the square of the label count, including the marks made at that level. -/
public theorem markBound_add_le_pow {n m : ℕ} (hm : m < n) :
    markBound n m + n ≤ n * (n ^ 2) ^ m := by
  induction m with
  | zero => simp [markBound]
  | succ m ih =>
    have prev := ih (by omega)
    have room : (m + 1) ^ 2 + 1 ≤ n ^ 2 := by nlinarith
    calc
      markBound n (m + 1) + n ≤ ((m + 1) ^ 2 + 1) * (markBound n m + n) := by
        simp only [markBound]; nlinarith
      _ ≤ n ^ 2 * (n * (n ^ 2) ^ m) := Nat.mul_le_mul room prev
      _ = _ := by ring

private theorem monotone_markBound (labels : ℕ) : Monotone (markBound labels) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [markBound]
  calc
    markBound labels n ≤ (n + 1) * markBound labels n := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ _ := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega))

private theorem time_run {tape : List UnitI} (labels : ℕ) (players :
    List α) (available : List (Entry ι))
    (ha : available.length ≤ labels) (b : α → SymbolicValue) (history : History α ι) :
    Complexity[a, tape, run observers players available b history] ≤
      allowance observers.card (markBound labels players.length) := by
  match players with
  | [] => simp
  | i :: rest =>
    rw [run]
    apply (time_insertAgents a observers available ha b _ _ (markBound labels rest.length) ?_
      [] (i :: rest) _ _).trans
    · exact le_rfl
    · intro _ group h margins b next hm
      exact (time_run labels group margins hm b next).trans
        (allowance_mono (monotone_markBound labels (by simpa using h)) _)
termination_by players.length
decreasing_by simpa using h

/-- Componentwise Robertson–Webb bound for the actual recursive program, including
every winner promotion and final child call. It holds for every cache and history. -/
public theorem time_run_le (players : List α) (available : List (Entry ι))
    (b : α → SymbolicValue) (history : History α ι) :
    let k := markBound available.length players.length
    Complexity[a, tape, run observers players available b history] ≤ ⟨observers.card * k, k⟩ :=
  time_run a observers available.length players available le_rfl b history

/-- The query bound at the public fresh-history entry point depends only on the agent
and label counts and on the number of maintained cache rows. -/
public theorem time_root_le [LinearOrder ι] (players : List α) (cache : α → Residue.Component → ℝ)
    (pieces : ι → List Residue.Component) (available : Finset ι) :
    let k := markBound available.card players.length
    Complexity[a, tape, root observers players cache pieces available] ≤
      ⟨observers.card * k, k⟩ := by
  unfold root
  apply time_run a observers available.card
  rw [List.length_map]
  exact (Finset.length_sort (s := available) (· ≤ ·)).le

@[simp] public theorem time_run_singleton (agent : α) (available : List (Entry ι))
    (b : α → SymbolicValue) (history : History α ι) :
    Complexity[a, tape, run observers [agent] available b history] = 0 := by
  rw [run_singleton, Replay.time_pure]

/-- Distinct launch favorites incur no queries at any arity. -/
public theorem time_run_of_distinct_favorites (players : List α) (available : List (Entry ι))
    (b : α → SymbolicValue) (history : History α ι) (choice : α → Entry ι)
    (hf : ∀ i ∈ players, history.favorite i available = some (choice i))
    (hd : (players.map fun i ↦ (choice i).label).Nodup) :
    Complexity[a, tape, run observers players available b history] = 0 := by
  rw [run_of_distinct_favorites observers players available b history choice hf hd,
    Replay.time_pure]

end EnvyFreeCake.SubCore.Recursive
