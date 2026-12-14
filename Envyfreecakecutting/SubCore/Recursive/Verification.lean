/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History
public import Envyfreecakecutting.SubCore.Trim.Verification

/-!
# Recording marks and assigning uncontested favorites

SubCore remembers each mark and how much the agent who made it values the cake on its right.
These lemmas describe what changes when the program records a mark or a tentative assignment. If
all agents start with different favorite pieces, the program assigns those favorites whole and
returns the original history.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms Residue

variable {tape : List UnitI}

variable {α ι : Type}

@[simp] public theorem suffix_root_whole (cache : α → Component → ℝ) (pieces : ι → List Component)
    (label : ι) : (History.root cache pieces).suffix ⟨label, 0⟩ = pieces label := by
  simp [History.suffix, History.root]

@[simp] public theorem suffix_root_empty (cache : α → Component → ℝ) (pieces : ι → List Component)
    (label : ι) : (History.root cache pieces).suffix ⟨label, 1⟩ = [] := by
  simp [History.suffix, History.root]

public theorem favorite_spec {history : History α ι} {agent : α} {available : List (Entry ι)}
    {e : Entry ι} (h : history.favorite agent available = some e) :
    e ∈ available ∧ ∀ d ∈ available, history.value d agent ≤ history.value e agent :=
  ⟨List.argmax_mem h, fun _ hd ↦ List.le_of_mem_argmax hd h⟩

@[simp] public theorem physical_atDepth (d : ℕ) (x : SymbolicValue) :
    (ofLex (atDepth d x)).1 = (ofLex x).1 := by rfl

variable [DecidableEq α] [DecidableEq ι]

@[simp] public theorem suffix_record (history : History α ι) (matched : List (α × Entry ι)) (e) :
    (history.record matched).suffix e = history.suffix e := by rfl

@[simp] public theorem record_own {history : History α ι} {matched : List (α × Entry ι)}
    {agent : α} {e : Entry ι} (h : matched.lookup agent = some e) :
    (history.record matched).value e agent = (history.value e agent).extend 1 := by
  simp [History.record, h]

@[simp] public theorem record_spectator {history : History α ι} {matched : List (α × Entry ι)}
    {agent : α} (e : Entry ι) (h : matched.lookup agent = none) :
    (history.record matched).value e agent = (history.value e agent).extend 0 := by
  simp [History.record, h]

public theorem History.value_record (hist : History α ι)
    (matched : List (α × Entry ι)) (e) (i : α) :
    ∃ q, (hist.record matched).value e i = (hist.value e i).extend q := ⟨_, by rfl⟩

/-- Equality at the old benchmark becomes strict for the owner at recursive entry. -/
public theorem benchmark_lt_record_own {history : History α ι} {matched : List (α × Entry ι)}
    {agent : α} {e : Entry ι} (hm : matched.lookup agent = some e) :
    (history.value e agent).extend 0 < (history.record matched).value e agent := by
  rw [record_own hm]
  exact SymbolicValue.extend_lt_extend_same _ (by decide)

variable (a : AllocInstance α UnitI) (observers : Finset α)

/-- A successful history insertion returns a reference valued at the extended target
by its own marker, and increments the shared depth exactly once. -/
public theorem mark_spec {history next : History α ι} {agent : α} {margin e : Entry ι}
    {target : SymbolicValue} (h : Value[a, tape, history.mark agent observers margin target] =
      some (next, e)) :
    e.label = margin.label ∧ next.depth = history.depth + 1 ∧ next.value e agent =
      target.extend 0 := by
  simp only [History.mark] at h
  split at h
  · simp at h
  · simp only [Replay.eval_bind, Replay.eval_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp

/-- The empty call returns the inherited history. -/
@[simp] public theorem run_nil (available : List (Entry ι)) (b : α → SymbolicValue)
    (history : History α ι) :
    run observers [] available b history = pure (some ⟨history, []⟩) := by
  rw [run, insertAgents]

/-- A singleton call assigns its favorite at the incoming margin and retains all old marks. -/
public theorem run_singleton (agent : α) (available : List (Entry ι)) (b : α → SymbolicValue)
    (history : History α ι) :
    run observers [agent] available b history = pure ((history.favorite agent available).map
      (fun e ↦ ⟨history, [(agent, e)]⟩)) := by
  rw [run, insertAgents]
  cases history.favorite agent available <;> simp [reserved, insertAgents]

private theorem insertAgents_free {n : ℕ} (available : List (Entry ι)) (b : α → SymbolicValue)
    (favorite : α → Option (Entry ι)) (child : SmallerCalls α ι n) (holders todo : List α)
    (hn : holders.length + todo.length ≤ n) (prev : Result α ι) (choice : α → Entry ι)
    (hf : ∀ i ∈ todo, favorite i = some (choice i))
    (hd : (todo.map fun i ↦ (choice i).label).Nodup)
    (hfree : ∀ i ∈ todo, reserved prev.awards (choice i) = false) :
    insertAgents observers available b favorite child holders todo hn prev =
      pure (some { prev with awards := prev.awards ++ todo.map fun i ↦ (i, choice i) }) := by
  induction todo generalizing holders prev with
  | nil => simp [insertAgents]
  | cons i todo ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp hd
    simp only [insertAgents, hf i (by simp), hfree i (by simp)]
    rw [ih _ _ _ (fun j hj ↦ hf j (by simp [hj])) hnd]
    · simp [List.append_assoc]
    · intro j hj
      have hji : (choice j).label ≠ (choice i).label :=
        fun he ↦ hne (List.mem_map.mpr ⟨j, hj, he⟩)
      have hj' := hfree j (by simp [hj])
      simpa [reserved, List.any_append, hji.symm] using hj'

/-- If the agents' launch favorites have distinct labels, SubCore assigns every favorite
and returns the original history, for any number of agents and inherited margins. -/
public theorem run_of_distinct_favorites (players : List α) (available : List (Entry ι))
    (b : α → SymbolicValue) (history : History α ι) (choice : α → Entry ι)
    (hf : ∀ i ∈ players, history.favorite i available = some (choice i))
    (hd : (players.map fun i ↦ (choice i).label).Nodup) :
    run observers players available b history =
      pure (some ⟨history, players.map fun i ↦ (i, choice i)⟩) := by
  rw [run]
  simpa using insertAgents_free observers available b _ _ [] players _ ⟨history, []⟩ choice hf hd
    (by simp [reserved])

end EnvyFreeCake.SubCore.Recursive
