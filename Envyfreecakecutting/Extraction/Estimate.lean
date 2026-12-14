/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Extraction.Values
public import Envyfreecakecutting.Extraction.Complexity
import all Envyfreecakecutting.Extraction.Program
import all Envyfreecakecutting.Extraction.Pass
import all Envyfreecakecutting.Extraction.Verification

/-!
# How much cake can leave the residue during one attempt

Each accepted strip is below a fixed fraction of the starting value in every agent's eyes.
Thus an upper bound on the number of strips also bounds the total value removed. When a
strip is disputed, someone values it above the resulting lower bound for significance.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms MeasureTheory

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

/-- The residue has decreased by at most one threshold amount per strip removed. -/
private def within (initial current : Fin n → ℝ) (fraction : ℝ) (used : ℕ) : Prop :=
  ∀ i, (1 - used * fraction) * initial i ≤ current i ∧ current i ≤ initial i

private theorem within.mono {initial current : Fin n → ℝ} {f : ℝ} {k m : ℕ}
    (h : within initial current f k) (hm : k ≤ m) (hf : 0 ≤ f) (hi : ∀ i, 0 ≤ initial i) :
    within initial current f m := by
  intro i
  refine ⟨le_trans ?_ (h i).1, (h i).2⟩
  apply mul_le_mul_of_nonneg_right _ (hi i)
  apply sub_le_sub_left
  gcongr

private theorem consider_estimate {marks : Marks n} {passed target initial : Fin n → ℝ}
    (valid : marks.Valid a passed target) {f : ℝ} (hf : 0 ≤ f) (hi : ∀ i, 0 ≤ initial i)
    {k : ℕ} (start : within initial marks.total f k) :
    match consider marks f with
    | .accepted _ rest => within initial rest.value f (k + marks.agents.length)
    | .disputed _ strip _ => ∃ i,
        f * ((1 - (k + marks.agents.length : ℕ) * f) * initial i) ≤ strip.value i := by
  induction marks generalizing passed k with
  | rest p => simpa [consider, Marks.agents, Marks.total] using start
  | strip i p tail ih =>
    by_cases small : ∀ j, p.value j < f * (Marks.strip i p tail).total j
    · have htail : within initial tail.total f (k + 1) := by
        intro j
        have h := start j
        have hs := (small j).le.trans (mul_le_mul_of_nonneg_left h.2 hf)
        simp only [Marks.total] at hs h
        have hp := valid.1.value_nonneg j
        push_cast
        constructor <;> nlinarith [h.1, h.2]
      have h := ih valid.2.2 htail
      simp only [consider, ite_eq_left small, Marks.agents, List.length_cons]
      have shift : k + 1 + tail.agents.length = k + (tail.agents.length + 1) := by omega
      cases he : consider tail f with
      | accepted strips r => simpa only [he, shift] using h
      | disputed j e r => simpa only [he, shift] using h
    · simp only [consider, ite_eq_right small]
      push Not at small
      obtain ⟨j, hj⟩ := small
      exact ⟨j, (mul_le_mul_of_nonneg_left
        ((start.mono (Nat.le_add_right ..) hf hi j).1) hf).trans hj⟩

private theorem extract_estimate (awards : List (Award n)) {p : Piece n} (hp : p.Valid a)
    {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1)
    (saved : ∀ w ∈ awards, ∃ i cs, Core.IsAllocation a i cs w.round)
    {initial : Fin n → ℝ} (hi : ∀ i, 0 ≤ initial i) {k : ℕ} (start : within initial p.value f k) :
    let budget := k + awards.length * (n - 1)
    match Value[a, tape, extract awards p f] with
    | .accepted _ rest => within initial rest.value f budget
    | .disputed _ _ strip _ => ∃ i, f * ((1 - budget * f) * initial i) ≤ strip.value i := by
  induction awards generalizing tape p k with
  | nil => simpa [extract] using start
  | cons w awards ih =>
    obtain ⟨_, _, snap⟩ := saved w List.mem_cons_self
    let m := Value[a, tape, markAward w.round w.owner p f]
    obtain ⟨v, o, _, tot, perm⟩ := markAward_spec (tape := tape) (owner := w.owner) a snap hp hf'
    have h := consider_estimate v hf hi (tot ▸ start)
    have len : m.agents.length ≤ n - 1 :=
      perm.length_eq.trans_le (length_markers_le ..)
    simp only [extract, Replay.eval_bind, List.length_cons, Nat.succ_mul]
    cases he : consider m f with
    | disputed i strip rest =>
      rw [he] at h
      obtain ⟨j, hj⟩ := h
      refine ⟨j, le_trans ?_ hj⟩
      gcongr
      · exact hi j
      · exact len.trans (Nat.le_add_left ..)
    | accepted strips rest =>
      rw [he] at h
      have part := consider_partition v o f
      rw [he] at part
      have sub := ih (tape := tape.drop Complexity[a, tape, markAward w.round w.owner p f].marks)
        (part.valid_of_mem (by simp)) (fun w hw ↦ saved w (List.mem_cons_of_mem _ hw))
        (h.mono (Nat.add_le_add_left len k) hf hi)
      have shift : k + (n - 1) + awards.length * (n - 1) =
          k + (awards.length * (n - 1) + (n - 1)) := by omega
      cases hx : Value[a, tape.drop Complexity[a, tape, markAward w.round w.owner p f].marks,
          extract awards rest f] with
      | disputed j strip final => simpa only [Replay.eval_bind, hx,
          Replay.eval_pure, shift] using sub
      | accepted xs final => simpa only [Replay.eval_bind, hx, Replay.eval_pure, shift] using sub

/-- The final residue of a successful pass loses at most one threshold amount per strip. -/
public theorem le_accepted_residue_value (awards : List (Award n)) {p : Piece n} (hp : p.Valid a)
    {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1)
    (saved : ∀ w ∈ awards, ∃ i cs, Core.IsAllocation a i cs w.round)
    {entries : List (Association n)} {rest : Piece n}
    (h : Value[a, tape, extract awards p f] = .accepted entries rest) (agent : Fin n) :
    (1 - (awards.length * (n - 1) : ℕ) * f) * p.value agent ≤ rest.value agent := by
  have est := extract_estimate (tape := tape) awards hp hf hf' saved (initial := p.value)
    hp.value_nonneg (k := 0) (by intro i; simp)
  simp only [h, Nat.zero_add] at est
  exact (est agent).1

/-- Some observer found the disputed strip significant while the residue still had at least
the stated fraction of their original value. Earlier accepted strips have all been returned. -/
public theorem disputed_witness (awards : List (Award n)) {p : Piece n} (hp : p.Valid a)
    {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1)
    (saved : ∀ w ∈ awards, ∃ i cs, Core.IsAllocation a i cs w.round)
    {w : Award n} {agent : Fin n} {strip rest : Piece n}
    (h : Value[a, tape, extract awards p f] = .disputed w agent strip rest) :
    ∃ i, f * ((1 - (awards.length * (n - 1) : ℕ) * f) * p.value i) ≤ strip.value i := by
  have est := extract_estimate (tape := tape) awards hp hf hf' saved (initial := p.value)
    hp.value_nonneg (k := 0) (by intro i; simp)
  simpa [h] using est

end EnvyFreeCake.Extraction
