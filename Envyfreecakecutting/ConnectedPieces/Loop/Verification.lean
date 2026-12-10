/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Loop.Allocation
import all Envyfreecakecutting.ConnectedPieces.Loop.Allocation
import all Envyfreecakecutting.ConnectedPieces.Loop.Program
import Mathlib.Topology.UnitInterval

/-!
# Every agent finishes with a connected piece

By the end of an agent's turn they have a piece, and all later rounds preserve that fact.
Visiting every agent once therefore suffices. The resulting shares satisfy the connected
partial-allocation guarantee using each agent's original value for the whole cake.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms MeasureTheory Residue Set

variable {n : ℕ} (a : AllocInstance (Fin n) UnitI)
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

/-- Once every remaining agent holds a piece, the rest of the schedule returns immediately. -/
public theorem iterate_of_all_held (agents : List (Fin n)) (totals : Fin n → ℝ) (b : State n)
    (held : ∀ i ∈ agents, (b.held i).isSome) : iterate agents totals b = pure (some b) := by
  induction agents with
  | nil => simp [iterate]
  | cons i rest ih =>
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (held i List.mem_cons_self)
    simpa [iterate, hp] using ih (List.forall_mem_cons.mp held).2

/-- A single agent receives the entire unit interval, with empty residue. -/
public theorem run_one : run 1 = pure (some ⟨⟨fun _ ↦ univ, fun _ ↦ MeasurableSet.univ⟩, []⟩) := by
  simp [run, whole]

/-- All agents visited by the loop and all agents who held a piece on entry finish with one. -/
public theorem iterate_spec (agents : List (Fin n)) (totals : Fin n → ℝ) (b : State n)
    (recorded : ∀ i, totals i = ((a.valFuns i).val : Measure UnitI).real univ)
    (valid : b.Valid (effectiveProfile a totals) (effectiveTotal ∘ totals)) :
    ∃ final, Value[a, iterate agents totals b] = some final ∧
      final.Valid (effectiveProfile a totals) (effectiveTotal ∘ totals) ∧
      ∀ i, i ∈ agents ∨ (b.held i).isSome → (final.held i).isSome := by
  induction agents generalizing b with
  | nil => exact ⟨b, by simp [iterate], valid, by simp⟩
  | cons agent rest ih =>
    cases h : b.held agent with
    | some p =>
      obtain ⟨final,he,hv,done⟩ := ih b valid
      refine ⟨final, by simpa [iterate,h] using he, hv, fun i hi ↦ done i ?_⟩
      simp only [List.mem_cons] at hi
      rcases hi with (rfl | hi) | hi
      · exact Or.inr (by simp [h])
      · exact Or.inl hi
      · exact Or.inr hi
    | none =>
      obtain ⟨next,hr,hv,holds,keeps⟩ := Round.run_spec a agent totals valid h recorded
      obtain ⟨final,he,hv,done⟩ := ih next hv
      refine ⟨final, by simp [iterate,h,hr,he], hv, fun i hi ↦ done i ?_⟩
      simp only [List.mem_cons] at hi
      rcases hi with (rfl | hi) | hi
      · exact Or.inr holds
      · exact Or.inl hi
      · exact Or.inr (keeps _ hi)

/-- Algorithm 6 succeeds from scratch and returns the partial allocation of Theorem 5.2. -/
public theorem run_spec : ∃ r, Value[a, run n] = some r ∧ IsAllocation a r := by
  by_cases hn : n = 1
  · subst n
    refine ⟨whole 1, by simp [run], ⟨⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
      by simp [whole], by simp [whole, iUnion_const]⟩, by simp [whole], fun i j ↦ le_rfl,
      fun _ ↦ (isConnected_univ (α := ↥unitInterval)), ?_⟩⟩
    intro i
    simp only [whole, Nat.cast_one, mul_one]
    linarith [measureReal_nonneg (μ := ((a.valFuns i).val : Measure UnitI)) (s := univ)]
  let agents := List.finRange n
  let rows := Value[a, initRows agents [Component.whole]]
  let totals i := rows i Component.whole
  have recorded i : totals i = ((a.valFuns i).val : Measure UnitI).real univ := by
    have h := cacheCorrect_cons.mp (cacheCorrect_initRows a i agents [Component.whole]
        (List.mem_finRange i))
    simpa [totals, rows, ← Component.measureReal_carrier] using h.1
  obtain ⟨final,he,hv,held⟩ := iterate_spec a agents totals _ recorded
    (State.start_valid a totals recorded)
  exact ⟨finish final, by simpa [run,hn,agents,totals,rows] using congrArg (Option.map finish) he,
    finish_spec hv recorded (fun i ↦ held i (Or.inl (List.mem_finRange i)))⟩

end EnvyFreeCake.ConnectedPieces
