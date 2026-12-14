/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.AzizMackenzie
public import Envyfreecakecutting.Main.Bounds
public import Envyfreecakecutting.Main.Verification
import Envyfreecakecutting.Residue.Cache
import all Envyfreecakecutting.AzizMackenzie
import all Envyfreecakecutting.Extraction.Loop.Complexity

/-!
# Consequences for Main

The whole-cake protocol is also available as `Main.run`. Specializing its guarantees
to Algolean's interpreter gives separate results for coverage, disjointness,
envy-freeness and query costs.
-/

namespace EnvyFreeCake

open Algolean.Algorithms MeasureTheory Allocation Residue

/-- Algolean's interpreter produces a legal execution for every valuation profile. -/
public theorem azizMackenzie_eval (n : ℕ) [NeZero n] (a : AllocInstance (Fin n) UnitI) :
    Runs a (azizMackenzie n) Value[a, azizMackenzie n] Complexity[a, azizMackenzie n] :=
  runs_default a _

namespace Main

attribute [local instance] Extraction.Loop.orderedCosts

/-- The whole-cake protocol in the namespace of the recursive procedure. -/
public noncomputable abbrev run (n : ℕ) [NeZero n] := azizMackenzie n

variable {tape : List UnitI}
variable (n : ℕ) [NeZero n] (a : AllocInstance (Fin n) UnitI)

@[simp] public theorem time_replay_one (a : AllocInstance (Fin 1) UnitI) :
    Complexity[a, tape, azizMackenzie 1] = 0 := by simp [azizMackenzie]

/-- With at least two participants the initial cache costs exactly one evaluation
per agent. Its construction leaves all mark replies available for the division. -/
public theorem time_replay_eq_add (hn : 1 < n) :
    Complexity[a, tape, azizMackenzie n] = (⟨n, 0⟩ : RWCosts) +
      Complexity[a, tape, divide (Function.Embedding.refl _)
        ⟨[Component.whole], Value[a, initRows (List.finRange n) [Component.whole]]⟩] := by
  simp only [azizMackenzie, ite_eq_right hn.ne', Replay.time_bind, replay_time_initRows,
    replay_eval_initRows, time_initRows, List.length_finRange, List.length_singleton, mul_one,
    List.drop_zero]

/-- At most one initial evaluation per agent in addition to the cached division. -/
public theorem time_replay_le :
    Complexity[a, tape, azizMackenzie n] ≤ (⟨n, 0⟩ : RWCosts) + bound n := by
  by_cases one : n = 1
  · subst n
    rw [time_replay_one]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  rw [time_replay_eq_add n a (by have := NeZero.pos n; omega)]
  exact add_le_add le_rfl (time_divide_replay_le ..)

variable {n a}
variable {A : Alloc (Fin n) UnitI} {c : RWCosts}

/-- Componentwise budget for a complete execution, including the initial measurements. -/
public theorem cost_of_runs (h : Runs a (azizMackenzie n) A c) :
    c ≤ (⟨n, 0⟩ : RWCosts) + bound n := by
  obtain ⟨tape, _, rfl⟩ := h.replay
  exact time_replay_le n a

/-- Starting with the whole cake charges all initial measurements on every path. -/
public theorem evals_ge_of_runs (hn : 1 < n) (h : Runs a (run n) A c) : n ≤ c.evals := by
  obtain ⟨tape, _, rfl⟩ := h.replay
  rw [time_replay_eq_add n a hn]
  exact Nat.le_add_right ..

/-- Count both kinds of physical queries along the actual path. -/
public theorem queries_of_runs (h : Runs a (run n) A c) :
    c.evals + c.marks ≤ n ^ (5 * n ^ 2 * (20 * n + 1)) := by
  have le := cost_of_runs h
  exact (Nat.add_le_add le.1 le.2).trans (by simpa using queryBound_le_cubic n)

/-- Every legal execution partitions the whole cake without envy. -/
public theorem fairPartition_of_runs
    [∀ agent, NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (h : Runs a (run n) A c) :
    FairPartition a.valFuns A ∅ Set.univ :=
  fairPartition_univ_iff.mpr (azizMackenzie_spec h)

/-- Main satisfies the envy-free division specification and the five-power query bound
for every positive number of agents and every sequence of legal replies. -/
public theorem runs_spec [∀ agent, NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (h : Runs a (run n) A c) :
    A.IsComplete ∧ (Pairwise fun i j ↦ Disjoint (A.alloc i) (A.alloc j)) ∧
      EF ⟨A, a.valFuns⟩ ∧ c.evals + c.marks ≤ n ^ (n ^ (n ^ (n ^ (n ^ n)))) := by
  obtain ⟨cover, disjoint, fair⟩ := azizMackenzie_spec h
  exact ⟨cover, disjoint, fair, azizMackenzie_queries h⟩

variable (n a)

@[simp] public theorem time_run_one (a : AllocInstance (Fin 1) UnitI) :
    Complexity[a, run 1] = 0 := by
  simpa only [Replay.time_nil] using time_replay_one (tape := []) a

/-- Initial evaluations and the cost of the recursive division under Algolean's interpreter. -/
public theorem time_run_le : Complexity[a, run n] ≤ (⟨n, 0⟩ : RWCosts) + bound n :=
  cost_of_runs (azizMackenzie_eval n a)

/-- The combined number of evaluation and mark queries made by Main. -/
public theorem queries_run_le :
    Complexity[a, run n].evals + Complexity[a, run n].marks ≤
      n ^ (n ^ (n ^ (n ^ (n ^ n)))) :=
  azizMackenzie_queries (azizMackenzie_eval n a)

variable [∀ agent, NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]

/-- The allocation remains fair for any list of proposed marks. -/
public theorem replay_spec : FairPartition a.valFuns Value[a, tape, run n] ∅ Set.univ :=
  fairPartition_of_runs (runs_replay a tape _)

/-- The supplied interpreter gives a complete envy-free partition. -/
public theorem run_spec : FairPartition a.valFuns Value[a, run n] ∅ Set.univ :=
  fairPartition_of_runs (azizMackenzie_eval n a)

public theorem isComplete_run : Value[a, run n].IsComplete :=
  (runs_spec (azizMackenzie_eval n a)).1

public theorem pairwiseDisjoint_run :
    Pairwise fun i j ↦ Disjoint (Value[a, run n].alloc i) (Value[a, run n].alloc j) :=
  (run_spec n a).disjoint

public theorem ef_run : EF ⟨Value[a, run n], a.valFuns⟩ := (run_spec n a).fair

end Main
end EnvyFreeCake
