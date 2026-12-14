/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Agents.Core
public import Envyfreecakecutting.Extraction.Loop.Preparation
import all Envyfreecakecutting.Agents.Comparison
import all Envyfreecakecutting.Extraction.Program
import all Envyfreecakecutting.Extraction.Pass
import all Envyfreecakecutting.Discrepancy.Program
import all Envyfreecakecutting.Extraction.Attempt
import all Envyfreecakecutting.Extraction.Loop.Program
import all Envyfreecakecutting.Extraction.Loop.Preparation

/-!
# Extraction within a subgroup

The saved rounds and all decisions about strips refer to local participants. Each mark,
cache update and extra cutter turn uses their original names. A retry therefore sees
the same residue and bonuses as a run on the restricted valuations.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms Comparison Core.Sweep Discrepancy Residue

variable {tape : List UnitI}

variable {n : ℕ} {β : Type} {a : AllocInstance β UnitI} {e : Fin n ↪ β}

private theorem agrees_cut (i : Fin n) (p : Piece n) (t : ℝ) :
    (subgroup a e).Agrees (cut i p t e) (cut i p t) := by
  unfold cut
  apply (agrees_split subgroup_queries ..).bind
  intro k
  exact (agrees_rows subgroup_queries ..).bind fun _ ↦ agrees_pure _

private theorem agrees_insert (m : Marks n) (i : Fin n) (t : ℝ) :
    (subgroup a e).Agrees (m.insert i t e) (m.insert i t) := by
  induction m generalizing t with
  | rest p =>
    rw [Marks.insert, Marks.insert]
    apply (agrees_cut ..).bind
    rintro ⟨_, _⟩
    exact agrees_pure _
  | strip owner p tail ih =>
    rw [Marks.insert, Marks.insert]
    split
    · apply (agrees_cut ..).bind
      rintro ⟨_, _⟩
      exact agrees_pure _
    · exact (ih _).bind fun _ ↦ agrees_pure _

private theorem agrees_marks (agents : List (Fin n)) (target : Fin n → ℝ) (m : Marks n) :
    (subgroup a e).Agrees (markAgents agents target m e) (markAgents agents target m) := by
  induction agents generalizing m with
  | nil => exact agrees_pure _
  | cons i rest ih => exact (agrees_insert ..).bind ih

private theorem agrees_extract (awards : List (Award n)) (p : Piece n) (f : ℝ) :
    (subgroup a e).Agrees (extract awards p f e) (extract awards p f) := by
  induction awards generalizing p with
  | nil => exact agrees_pure _
  | cons w awards ih =>
    rw [extract, extract]
    unfold markAward
    apply (agrees_marks ..).bind
    intro m
    split
    · exact agrees_pure _
    · apply (ih _).bind
      intro result
      cases result <;> exact agrees_pure _

private theorem agrees_iterate (turns : List (Fin n)) (cache : Fin n → Component → ℝ)
    (cs : List Component) :
    (subgroup a e).Agrees (iterate turns cache cs e) (iterate turns cache cs) :=
  ⟨fun _ _ ↦ iterate_embed a e turns cache cs⟩

private theorem agrees_close (strip : Piece n) (block fuel : ℕ) (r : Result n) :
    (subgroup a e).Agrees (closeGap strip block fuel r e) (closeGap strip block fuel r) := by
  induction fuel generalizing r with
  | zero => exact agrees_pure _
  | succ k ih =>
    rw [closeGap, closeGap]
    split
    · exact agrees_pure _
    · apply (agrees_iterate ..).bind
      rintro (_ | next)
      · exact agrees_pure _
      · exact ih _

private theorem agrees_dispute (strip rest : Piece n) (block : ℕ) :
    (subgroup a e).Agrees (Discrepancy.run strip rest block e)
      (Discrepancy.run strip rest block) := by
  unfold Discrepancy.run
  apply (agrees_iterate ..).bind
  rintro (_ | r)
  · exact agrees_pure _
  · exact agrees_close ..

private theorem agrees_attempt (rs : List (ℕ × Core.Result n)) (p : Piece n) (block : ℕ) :
    (subgroup a e).Agrees (attempt rs p block e) (attempt rs p block) := by
  unfold attempt
  apply (agrees_extract ..).bind
  intro result
  cases result with
  | accepted =>
    dsimp only
    split <;> exact agrees_pure _
  | disputed =>
    apply (agrees_dispute ..).bind
    rintro (_ | r)
    · exact agrees_pure _
    · dsimp only
      split <;> exact agrees_pure _

namespace Loop

private theorem agrees_shrink (i : Fin n) (bonus upper : ℝ) (fuel : ℕ)
    (A : Alloc (Fin n) UnitI) (p : Piece n) :
    (subgroup a e).Agrees (shrink i bonus upper fuel A p e) (shrink i bonus upper fuel A p) := by
  induction fuel generalizing A p with
  | zero => exact agrees_pure _
  | succ k ih =>
    rw [shrink, shrink]
    split
    · exact agrees_pure _
    · apply (agrees_iterate ..).bind
      rintro (_ | r)
      · exact agrees_pure _
      · exact ih ..

private theorem agrees_visit (rs : List (ℕ × Core.Result n)) (block fuel : ℕ)
    (A : Alloc (Fin n) UnitI) (p : Piece n) :
    (subgroup a e).Agrees (visit rs block fuel A p e) (visit rs block fuel A p) := by
  induction fuel generalizing A p with
  | _ =>
    rw [visit, visit]
    split
    · first
      | exact agrees_pure _
      | apply (agrees_shrink ..).bind
        rintro (_ | ⟨_, _⟩) <;> first | exact agrees_pure _ | solve_by_elim
    · apply (agrees_attempt ..).bind
      rintro (_ | (_ | _ | _)) <;> first | exact agrees_pure _ | solve_by_elim

private theorem agrees_prepare [NeZero n] (p : Piece n) :
    (subgroup a e).Agrees (prepare n p e) (prepare n p) := by
  unfold prepare
  apply Agrees.bind
  · exact ⟨fun _ _ ↦ iterateWithSnapshots_embed a e _ _ _ _ _⟩
  rintro (_ | record)
  · exact agrees_pure _
  · unfold run
    apply (agrees_visit ..).bind
    rintro (_ | _) <;> exact agrees_pure _

/-- Renaming participants preserves the saved awards, extraction outcome and query counts. -/
public theorem prepare_embed [NeZero n] (a : AllocInstance β UnitI) (e : Fin n ↪ β) (p : Piece n) :
    Value[a, tape, prepare n p e] = Value[restrict a e, tape, prepare n p] ∧
      Complexity[a, tape, prepare n p e] = Complexity[restrict a e, tape, prepare n p] :=
  (agrees_prepare (a := a) (e := e) p).run tape trivial

end Loop
end EnvyFreeCake.Extraction
