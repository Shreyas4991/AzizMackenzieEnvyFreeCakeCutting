/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Extraction.Partition
import all Envyfreecakecutting.Extraction.Pass
import all Envyfreecakecutting.Extraction.Verification

/-!
# What the accepted and disputed strips are worth

A strip ending at an agent's mark is only the last part of their marked prefix. Its value
cannot exceed their bonus. If the pass accepts all the strips, they occur in the same order
as the marks and each was below every observer's threshold at the moment it was removed.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms MeasureTheory Residue

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

/-- Reassemble the list of marks from the accepted strips and the untouched remainder. -/
public def ofStrips (strips : List (Fin n × Piece n)) (rest : Piece n) : Marks n :=
  strips.foldr (fun (i, p) tail ↦ .strip i p tail) (.rest rest)

@[simp] public theorem components_ofStrips (strips : List (Fin n × Piece n)) (rest : Piece n) :
    (ofStrips strips rest).components =
      (strips.flatMap fun e ↦ e.2.components) ++ rest.components := by
  induction strips with
  | nil => rfl
  | cons p tail ih =>
    change p.2.components ++ (ofStrips tail rest).components = _
    simp [ih, List.append_assoc]

omit [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)] in
public theorem valid_of_mem_strips {strips : List (Fin n × Piece n)} {rest : Piece n}
    {passed target : Fin n → ℝ} (h : (ofStrips strips rest).Valid a passed target)
    {e : Fin n × Piece n} (he : e ∈ strips) : e.2.Valid a := by
  induction strips generalizing passed with
  | nil => contradiction
  | cons p tail ih =>
    rcases List.mem_cons.mp he with rfl | hm
    · exact h.1
    · exact ih h.2.2 hm

/-- Each candidate was insignificant relative to all the cake present before removing it. -/
public def Marks.Small (fraction : ℝ) (marks : Marks n) : Prop :=
  match marks with
  | .rest _ => True
  | .strip _ p tail => (∀ i, p.value i < fraction * marks.total i) ∧ tail.Small fraction

/-- An accepted award keeps exactly the strips delimited by the original marks. -/
public theorem consider_accepted {marks : Marks n} {fraction : ℝ}
    {strips : List (Fin n × Piece n)} {rest : Piece n}
    (h : consider marks fraction = .accepted strips rest) :
    ofStrips strips rest = marks ∧ marks.Small fraction := by
  induction marks generalizing strips rest with
  | rest p =>
    obtain ⟨rfl, rfl⟩ := Decision.accepted.inj h
    exact ⟨rfl, trivial⟩
  | strip i p tail ih =>
    simp only [consider] at h
    split at h
    · rename_i small
      cases ht : consider tail fraction with
      | disputed j e r => simp [ht] at h
      | accepted xs r =>
        rw [ht] at h
        obtain ⟨rfl, rfl⟩ := Decision.accepted.inj h
        obtain ⟨eq, small'⟩ := ih ht
        exact ⟨congrArg (Marks.strip i p) eq, small, small'⟩
    · contradiction

/-- The requesting agent values a disputed strip at most at their marked target. -/
public theorem consider_disputed_le {marks : Marks n} {passed target : Fin n → ℝ}
    (v : marks.Valid a passed target) (nonneg : ∀ i, 0 ≤ passed i) {fraction : ℝ}
    {agent : Fin n} {strip rest : Piece n}
    (h : consider marks fraction = .disputed agent strip rest) :
    strip.value agent ≤ target agent := by
  induction marks generalizing passed rest with
  | rest => contradiction
  | strip i p tail ih =>
    simp only [consider] at h
    split at h
    · cases ht : consider tail fraction with
      | accepted xs left => simp [ht] at h
      | disputed j e left =>
        rw [ht] at h
        obtain ⟨rfl, rfl, _⟩ := Decision.disputed.inj h
        exact ih v.2.2 (fun i ↦ add_nonneg (nonneg i) (v.1.value_nonneg i)) ht
    · obtain ⟨rfl, rfl, _⟩ := Decision.disputed.inj h
      exact v.2.1 ▸ le_add_of_nonneg_left (nonneg _)

/-- The marks for one award record the actual partition and the threshold tests made
before each strip was removed. -/
public structure MarkedAward (a : AllocInstance (Fin n) UnitI) (fraction : ℝ)
    (round : Core.Result n) (owner : Fin n) (strips : List (Fin n × Piece n))
    (before after : Piece n) : Prop where
  valid : before.Valid a
  marks : (ofStrips strips after).Valid a (fun _ ↦ 0) (fun i ↦ round.bonus i owner)
  ordered : Ordered (ofStrips strips after).components
  covers : carrier (ofStrips strips after).components = carrier before.components
  small : (ofStrips strips after).Small fraction
  total : (ofStrips strips after).total = before.value
  markers : (ofStrips strips after).agents.Perm (Extraction.markers round owner before fraction)

/-- Each accepted association comes from the marks made on one intermediate residue.
That residue is contained in the input, even after earlier awards took strips from it. -/
public theorem extract_accepted (awards : List (Award n)) {p : Piece n} (hp : p.Valid a)
    {fraction : ℝ} (hf : fraction ≤ 1)
    (saved : ∀ w ∈ awards, ∃ i cs, Core.IsAllocation a i cs w.round)
    {entries : List (Association n)} {rest : Piece n}
    (h : Value[a, tape, extract awards p fraction] = .accepted entries rest) {e : Association n}
    (mem : e ∈ entries) :
    ∃ before after : Piece n, carrier before.components ⊆ carrier p.components ∧
      carrier rest.components ⊆ carrier before.components ∧
      MarkedAward a fraction e.award.round e.award.owner e.strips before after := by
  induction awards generalizing tape p entries rest with
  | nil =>
    simp only [extract, Replay.eval_pure] at h
    obtain ⟨rfl, _⟩ := PassResult.accepted.inj h
    contradiction
  | cons w awards ih =>
    obtain ⟨_, _, snap⟩ := saved w List.mem_cons_self
    let m := Value[a, tape, markAward w.round w.owner p fraction]
    obtain ⟨v, o, c, t, perm⟩ := markAward_spec (tape := tape) (owner := w.owner) a snap hp hf
    simp only [extract, Replay.eval_bind] at h
    cases hc : consider m fraction with
    | disputed i strip left => rw [hc] at h; contradiction
    | accepted strips left =>
      rw [hc] at h
      simp only [Replay.eval_bind] at h
      cases he : Value[a, tape.drop Complexity[a, tape, markAward w.round w.owner p fraction].marks,
          extract awards left fraction] with
      | disputed j i strip r => rw [he] at h; contradiction
      | accepted es r =>
        rw [he] at h
        obtain ⟨rfl, rfl⟩ := PassResult.accepted.inj h
        have part := consider_partition v o fraction
        rw [hc, c] at part
        have inside := part.subset (p := left) (by simp)
        have vl := part.valid_of_mem (p := left) (by simp)
        have tailSaved w hw := saved w (List.mem_cons_of_mem _ hw)
        rcases List.mem_cons.mp mem with rfl | later
        · obtain ⟨eq, small⟩ := consider_accepted hc
          have tail := extract_partition (tape := tape.drop Complexity[a,
            tape, markAward w.round w.owner p fraction].marks) awards vl hf tailSaved
          rw [he] at tail
          exact ⟨p, left, Set.Subset.rfl, (tail.2.subset (by simp)).trans inside,
            hp, eq ▸ v, eq ▸ o, eq ▸ c, eq ▸ small, eq ▸ t, eq ▸ perm⟩
        · obtain ⟨before, after, sub, final, vals⟩ := ih vl tailSaved he later
          exact ⟨before, after, sub.trans inside, final, vals⟩

private theorem mem_agents_of_disputed {marks : Marks n} {f : ℝ} {i : Fin n} {p q : Piece n}
    (cut : consider marks f = .disputed i p q) : i ∈ marks.agents := by
  induction marks generalizing q with
  | rest => contradiction
  | strip j head tail ih =>
    simp only [consider] at cut
    split at cut
    · cases h : consider tail f with
      | accepted xs r => simp [h] at cut
      | disputed k strip rest =>
        rw [h] at cut
        obtain ⟨rfl, rfl, _⟩ := Decision.disputed.inj cut
        exact List.mem_cons_of_mem _ (ih h)
    · obtain ⟨rfl, _, _⟩ := Decision.disputed.inj cut
      exact List.mem_cons_self

/-- Finishing the pass or hitting a dispute always refers back to the original saved values. -/
private theorem extract_disputed_bounds (awards : List (Award n)) {p : Piece n} (hp : p.Valid a)
    {fraction : ℝ} (hf : fraction ≤ 1)
    (saved : ∀ w ∈ awards, ∃ i cs, Core.IsAllocation a i cs w.round)
    {w : Award n} {agent : Fin n} {strip rest : Piece n}
    (h : Value[a, tape, extract awards p fraction] = .disputed w agent strip rest) :
    strip.value agent ≤ w.round.bonus agent w.owner ∧
      (0 ≤ fraction → w.round.bonus agent w.owner < fraction * p.value agent) := by
  induction awards generalizing tape p rest with
  | nil => simp [extract] at h
  | cons award awards ih =>
    simp only [extract, Replay.eval_bind] at h
    obtain ⟨_, _, snap⟩ := saved award List.mem_cons_self
    obtain ⟨v, o, cover, _, perm⟩ := markAward_spec (tape := tape)
      (owner := award.owner) a snap hp hf
    cases hc : consider Value[a, tape, markAward award.round award.owner p fraction] fraction with
    | disputed i e left =>
      rw [hc] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := PassResult.disputed.inj h
      exact ⟨consider_disputed_le v (fun _ ↦ le_rfl) hc, fun _ ↦
        (mem_markers.mp (perm.mem_iff.mp (mem_agents_of_disputed hc))).2⟩
    | accepted strips left =>
      rw [hc] at h
      simp only [Replay.eval_bind] at h
      have part := consider_partition v o fraction
      rw [hc, cover] at part
      cases he : Value[a, tape.drop Complexity[a, tape, markAward
        award.round award.owner p fraction].marks,
          extract awards left fraction] with
      | accepted xs r => simp [he] at h
      | disputed next j e r =>
        rw [he] at h
        obtain ⟨rfl, rfl, rfl, _⟩ := PassResult.disputed.inj h
        have valid := part.valid_of_mem (p := left) (by simp)
        obtain ⟨le, small⟩ := ih valid (fun w hw ↦ saved w (List.mem_cons_of_mem _ hw)) he
        exact ⟨le, fun hf ↦ (small hf).trans_le (mul_le_mul_of_nonneg_left
          (valid.value_mono hp (part.subset (by simp)) _) hf)⟩

public theorem extract_disputed_le (awards : List (Award n)) {p : Piece n} (hp : p.Valid a)
    {fraction : ℝ} (hf : fraction ≤ 1)
    (saved : ∀ w ∈ awards, ∃ i cs, Core.IsAllocation a i cs w.round)
    {w : Award n} {agent : Fin n} {strip rest : Piece n}
    (h : Value[a, tape, extract awards p fraction] = .disputed w agent strip rest) :
    strip.value agent ≤ w.round.bonus agent w.owner :=
  (extract_disputed_bounds awards hp hf saved h).1

/-- Only an agent with a bonus below the threshold at the start can trigger a dispute. -/
public theorem bonus_lt_of_disputed (awards : List (Award n)) {p : Piece n} (hp : p.Valid a)
    {fraction : ℝ} (hf : fraction ∈ Set.Icc (0 : ℝ) 1)
    (saved : ∀ w ∈ awards, ∃ i cs, Core.IsAllocation a i cs w.round)
    {w : Award n} {agent : Fin n} {strip rest : Piece n}
    (h : Value[a, tape, extract awards p fraction] = .disputed w agent strip rest) :
    w.round.bonus agent w.owner < fraction * p.value agent :=
  (extract_disputed_bounds awards hp hf.2 saved h).2 hf.1

end EnvyFreeCake.Extraction
