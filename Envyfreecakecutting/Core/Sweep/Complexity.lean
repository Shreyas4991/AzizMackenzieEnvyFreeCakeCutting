module

public import Envyfreecakecutting.Core.Sweep.Program
public import Envyfreecakecutting.Core.Complexity
import Envyfreecakecutting.Residue.Cache
import all Envyfreecakecutting.Core.Sweep.Program

/-!
# Query cost of a sweep

Each listed cutter incurs at most the cost of one Core call. Passing the cache between calls
and combining the shares require no queries. Starting from the whole cake also costs one
evaluation per agent to initialize the cache.
-/

namespace EnvyFreeCake.Core.Sweep

open Algolean.Algorithms Residue SubCore.Recursive

variable {n : ℕ} (a : AllocInstance (Fin n) UnitI)

/-- Bound for an arbitrary list of cutters when the input values are already available. -/
public theorem time_iterate_le (cutters : List (Fin n)) (cache : Fin n → Component → ℝ)
    (cs : List Component) :
    let k := n - 1 + markBound n (n - 1)
    Complexity[a, iterate cutters cache cs] ≤ cutters.length • (⟨n * k, k⟩ : RWCosts) := by
  dsimp only
  induction cutters generalizing cs cache with
  | nil => simp [iterate]
  | cons agent rest ih =>
    have step := Core.time_run_le a agent cache cs
    simp only [iterate, Prog.time_bind, List.length_cons, succ_nsmul']
    cases Value[a, Core.run agent cache cs] with
    | none =>
      simp only [Prog.time_pure, add_zero]
      exact ⟨step.1.trans (Nat.le_add_right ..), step.2.trans (Nat.le_add_right ..)⟩
    | some round =>
      simp only [Prog.time_bind, Prog.time_pure, add_zero]
      have tail := ih round.history.cache round.residue
      exact ⟨Nat.add_le_add step.1 tail.1, Nat.add_le_add step.2 tail.2⟩

private theorem time_initialRows (agents : List (Fin n)) :
    Complexity[a, initialRows agents] = ⟨agents.length, 0⟩ := by
  induction agents with
  | nil => rfl
  | cons agent rest ih =>
    ext <;> simp [initialRows, ih, Nat.add_comm]

/-- From scratch the sweep uses at most `n` Core calls and `n` initial evaluations. -/
public theorem time_run_le :
    let k := n - 1 + markBound n (n - 1)
    Complexity[a, run n] ≤ ⟨n + n * (n * k), n * k⟩ := by
  simp only [run, Prog.time_bind, time_initialRows, List.length_finRange]
  have h := time_iterate_le a (List.finRange n) Value[a, initialRows (List.finRange n)] [Component.whole]
  constructor
  · simpa using Nat.add_le_add_left h.1 n
  · simpa using h.2

/-- A proportional sweep starting from scratch uses at most `n³ (n²)ⁿ` primitive queries. -/
public theorem total_run_le (hn : 0 < n) :
    let cost := Complexity[a, run n]
    cost.evals + cost.marks ≤ n ^ 3 * (n ^ 2) ^ n := by
  have h := time_run_le a
  refine (Nat.add_le_add h.1 h.2).trans ?_
  let k := n - 1 + markBound n (n - 1)
  change n + n * (n * k) + n * k ≤ _
  calc
    _ = n * (1 + (n + 1) * k) := by ring
    _ ≤ n * (n ^ 2) ^ (n + 1) := Nat.mul_le_mul_left _ (Core.queryBound_add_one_le hn)
    _ = _ := by ring

end EnvyFreeCake.Core.Sweep
