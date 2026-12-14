/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Legal
public import Envyfreecakecutting.Main.Program
import Envyfreecakecutting.Main.Bounds
import Envyfreecakecutting.Main.Verification
import Envyfreecakecutting.Residue.Cache

/-!
# The Aziz–Mackenzie protocol

The cake is the unit interval. Each agent values it by a finite measure that gives
individual points value zero. The protocol asks agents to value intervals and to
mark endpoints. It returns one measurable share per agent.

`azizMackenzie_spec` covers every legal execution, even when an agent gives different
correct answers to the same mark question. The query count includes both kinds of
questions, from the first measurements through the last recursive call.
-/

namespace EnvyFreeCake

open Algolean.Algorithms MeasureTheory Residue

/-- Give a sole agent the whole cake. Otherwise, ask each agent to value
the whole cake and use those answers to start the recursive division. -/
public noncomputable def azizMackenzie (n : ℕ) [NeZero n] :
    Prog (RobertsonWebbQuery (Fin n)) (Alloc (Fin n) UnitI) := do
  if n = 1 then return ⟨fun _ ↦ carrier [Component.whole], fun _ ↦ measurableSet_carrier _⟩
  let rows ← initRows (List.finRange n) [Component.whole]
  Main.divide (Function.Embedding.refl _) ⟨[Component.whole], rows⟩

variable {n : ℕ} [NeZero n] {a : AllocInstance (Fin n) UnitI}
variable {A : Alloc (Fin n) UnitI} {c : RWCosts}

/-- With the parameters used here, the number of queries has a bound with a cubic exponent. -/
public theorem azizMackenzie_queries_cubic (h : Runs a (azizMackenzie n) A c) :
    c.evals + c.marks ≤ n ^ (5 * n ^ 2 * (20 * n + 1)) := by
  obtain ⟨tape, _, rfl⟩ := h.replay
  by_cases one : n = 1
  · subst n
    simp [azizMackenzie]
  simpa [azizMackenzie, one] using Main.queries_divide_le_cubic a tape
    ⟨[Component.whole], Value[a, initRows (List.finRange n) [Component.whole]]⟩

/-- The Aziz–Mackenzie bound counts all evaluations and marks in a legal execution. -/
public theorem azizMackenzie_queries (h : Runs a (azizMackenzie n) A c) :
    c.evals + c.marks ≤ n ^ (n ^ (n ^ (n ^ (n ^ n)))) :=
  (azizMackenzie_queries_cubic h).trans (Main.cubic_le_tower n)

/-- Every legal execution divides the whole cake into disjoint shares without envy. -/
public theorem azizMackenzie_spec
    [∀ agent, NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (h : Runs a (azizMackenzie n) A c) :
    A.IsComplete ∧ (Pairwise fun i j ↦ Disjoint (A.alloc i) (A.alloc j)) ∧ EF ⟨A, a.valFuns⟩ := by
  obtain ⟨tape, rfl, _⟩ := h.replay
  by_cases one : n = 1
  · subst n
    simp [azizMackenzie, Alloc.IsComplete, Pairwise, EF, EFAgents]
  apply Allocation.fairPartition_univ_iff.mp
  simpa [azizMackenzie, one] using Main.divide_whole_spec (tape := tape) a

end EnvyFreeCake
