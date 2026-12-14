/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Call
import all Envyfreecakecutting.SubCore.Recursive.Call
import all Envyfreecakecutting.SubCore.Recursive.Benchmarks
import all Envyfreecakecutting.SubCore.Recursive.Margins
import all Envyfreecakecutting.SubCore.Recursive.Round
import all Envyfreecakecutting.SubCore.Recursive.Marking
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Trim.Symbolic

/-!
# Setting a target when a favorite is already taken

When a new agent wants a piece someone holds, SubCore distinguishes the pieces held so far from
those still free. Each agent's target is the larger of their inherited minimum value and the
value of their favorite free piece. There is always a free piece to compare against, and every
current holder can mark their own piece at their target.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {tape : List UnitI}

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {a : AllocInstance α UnitI} {observers : Finset α} {pieces : ι → List Component}

/-- The available pieces whose labels occur among the current awards. -/
public abbrev contested (ms : List (Entry ι)) (awards : List (α × Entry ι)) :=
  ms.filter (reserved awards)

/-- The available pieces whose labels do not occur among the current awards. -/
public abbrev free (ms : List (Entry ι)) (awards : List (α × Entry ι)) :=
  ms.filter fun e ↦ !reserved awards e

private noncomputable abbrev target (s : History α ι) (free : List (Entry ι))
    (b : α → SymbolicValue) (i : α) :=
  match s.favorite i free with
  | none => atDepth s.depth (b i)
  | some e => max (atDepth s.depth (b i)) (s.value e i)

variable {s : History α ι} {r : Result α ι} {holders : List α} {agent : α}
variable {ms : List (Entry ι)} {b : α → SymbolicValue}

omit [DecidableEq α] in
@[simp, grind =] public theorem reserved_iff {awards : List (α × Entry ι)} {e : Entry ι} :
    reserved awards e = true ↔ e.label ∈ awards.map fun p ↦ p.2.label := by simp [reserved]

omit [DecidableEq α] in
@[simp] public theorem reserved_eq_false {awards : List (α × Entry ι)} {e : Entry ι} :
    reserved awards e = false ↔ ∀ p ∈ awards, p.2.label ≠ e.label := by
  simp [reserved]

omit [DecidableEq α] in
/-- A contested label occurs both in the available pieces and in the awards. -/
public theorem mem_labels_contested {awards : List (α × Entry ι)} {l : ι} :
    l ∈ (contested ms awards).map Entry.label ↔
      l ∈ ms.map Entry.label ∧ l ∈ awards.map fun p ↦ p.2.label := by
  simp only [contested, List.mem_map, List.mem_filter, reserved_iff]
  grind only

omit [DecidableEq α] in
private theorem contested_length {players : List α} {awards : List (α × Entry ι)}
    (hd : (ms.map Entry.label).Nodup) (h : ValidAwards players ms awards) :
    (contested ms awards).length = players.length := by
  have unique : ((contested ms awards).map Entry.label).Nodup :=
    ((List.filter_sublist ..).map _).nodup hd
  have perm : ((contested ms awards).map Entry.label).Perm (awards.map fun p ↦ p.2.label) := by
    apply (List.perm_ext_iff_of_nodup unique h.distinct).mpr
    intro l
    rw [mem_labels_contested, and_iff_right_of_imp]
    exact List.forall_mem_map.mpr h.labels l
  simpa [← h.participants.length_eq] using perm.length_eq

omit [DecidableEq α] in
private theorem exists_free {awards : List (α × Entry ι)} (aw : ValidAwards holders ms awards)
    (hd : (ms.map Entry.label).Nodup) (room : holders.length < ms.length) : free
      ms awards ≠ [] := by
  have split : (contested ms awards ++ free ms awards).Perm ms := List.filter_append_perm _ _
  intro empty
  simpa [empty, contested_length hd aw, room.ne] using split.length_eq

omit [DecidableEq α] [DecidableEq ι] in
private theorem target_spec {u : History α ι} (val : u.Valid a observers pieces)
    {ls : List (Entry ι)}
    (hm : ∀ m ∈ ls, u.IsMargin m) (hne : ls ≠ []) (i : α) (hi : i ∈ observers)
    (fit : (ofLex (b i)).2.length ≤ u.depth) :
    ∃ e, u.favorite i ls = some e ∧ e ∈ ls ∧ target u ls b i =
      max (atDepth u.depth (b i)) (u.value e i) ∧
      (ofLex (target u ls b i)).2.length = u.depth ∧
      ∀ m ∈ ls, u.value m i ≤ u.value e i := by
  obtain ⟨e,he⟩ : ∃ e, u.favorite i ls = some e :=
    Option.ne_none_iff_exists'.mp fun h ↦ hne (List.argmax_eq_none.mp h)
  obtain ⟨mem,best⟩ := favorite_spec he
  refine ⟨e,he,mem,by simp [target,he],?_,best⟩
  simp only [target, he]
  rcases max_cases (atDepth u.depth (b i)) (u.value e i) with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h]
  · exact length_atDepth fit
  · exact val.valued.depth_margin (hm _ mem) hi

/-- All agent–label pairs in the concrete contested call are eligible marking tasks.
The target is at least the value of an actual free piece, including on zero-mass cake. -/
private theorem contest_marks [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (input : CallInput a observers pieces (holders ++ [agent]) ms b s)
    (prev : CallResult a observers pieces holders ms b s r) :
    let players := holders ++ [agent]
    let u := r.history.record r.awards
    let cs := contested ms r.awards
    let fs := free ms r.awards
    let goal := target u fs b
    ∃ t marks, Value[a, tape, markStage observers goal (tasksFor players cs) u] = some (t,marks) ∧
      t.Valid a observers pieces ∧ MarksFor goal (tasksFor players cs) u t marks := by
  dsimp only
  let u := r.history.record r.awards
  have valid := prev.valid.record prev.preferences.saved
  have margin m (hm : m ∈ ms) : u.IsMargin m :=
    (History.isMargin_record ..).mpr (prev.refines.margin (input.margins m hm))
  have room : holders.length < ms.length := by simpa using input.room
  have hfree := exists_free prev.awards input.labels room
  have hd : ((contested ms r.awards).map Entry.label).Nodup :=
    ((List.filter_sublist ..).map _).nodup input.labels
  apply markStage_spec valid _ _ (tasksFor_nodup input.agents hd)
  rintro ⟨i,m⟩ hp
  obtain ⟨hi,hm⟩ := List.pair_mem_product.mp hp
  have ha := input.observed _ hi
  have fit : (ofLex (b i)).2.length ≤ u.depth :=
    ((input.feasible _ hi).1.trans prev.refines.depth).step
  obtain ⟨e,_,he,hgoal,hdepth,_⟩ := target_spec valid (fun m h ↦
    margin m (List.mem_of_mem_filter h)) hfree i ha fit
  refine ⟨ha, margin m (List.mem_of_mem_filter hm), hdepth.le, ?_, ?_⟩
  · simp [valid.valued.terminal _ _ ha]
  · change u.value ⟨m.label,1⟩ i < atDepth u.depth (target u _ b i)
    rw [← hdepth, atDepth_length, hgoal]
    rw [valid.valued.terminal _ _ ha, ← valid.valued.terminal e.label i ha]
    exact (valid.valued.terminal_lt_margin valid.keys
      (margin _ (List.mem_of_mem_filter he)) ha).trans_le (le_max_right ..)

private theorem record_free {aw : List (α × Entry ι)} {m : Entry ι}
    (h : reserved aw m = false) (i : α) : (s.record aw).value m i = (s.value m i).extend 0 := by
  cases he : aw.lookup i with
  | none => exact record_spectator m he
  | some e =>
    obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp he
    have free := reserved_eq_false.mp h
    have ne := free (i,e) (by simp [eq])
    have notEq : m ≠ e := fun hh ↦ ne (congrArg Entry.label hh.symm)
    have no : aw.any (fun p ↦ decide (p.2 = m)) = false := List.any_eq_false.mpr
      fun p hp ↦ by simpa using fun h ↦ free p hp (congrArg Entry.label h)
    simp [History.record,he,notEq,no]

private theorem old_above_target
    (input : CallInput a observers pieces (holders ++ [agent]) ms b s)
    (prev : CallResult a observers pieces holders ms b s r)
    {i : α} {e : Entry ι} (member : (i, e) ∈ r.awards) (look : r.awards.lookup i = some e) :
    let u := r.history.record r.awards
    target u (free ms r.awards) b i < u.value e i := by
  let u := r.history.record r.awards
  have valid := prev.valid.record prev.preferences.saved
  have hi := prev.awards.participants.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) member)
  have part : i ∈ holders ++ [agent] := List.mem_append_left _ hi
  have ha := input.observed i part
  have fit := (input.feasible _ part).1.trans prev.refines.depth
  have margin (m) (hm : m ∈ ms) := prev.refines.margin (input.margins m hm)
  have hfree := exists_free prev.awards input.labels (by simpa using input.room)
  obtain ⟨f,_,hf,eq,_,_⟩ := target_spec valid (fun m h ↦ (History.isMargin_record ..).mpr
    (margin m (List.mem_of_mem_filter h))) hfree i ha fit.step
  dsimp only
  rw [eq, max_lt_iff, record_own look]
  obtain ⟨hf,hnot⟩ := List.mem_filter.mp hf
  have no : reserved r.awards f = false := by simpa using hnot
  have depth := prev.valid.valued.depth_margin (prev.preferences.saved _ member) ha
  have boost := SymbolicValue.extend_lt_extend_same (r.history.value e i)
      (show (0 : ℚ) < 1 by decide)
  constructor
  · rw [show (r.history.record r.awards).depth = r.history.depth + 1 from rfl, atDepth_succ fit]
    exact (SymbolicValue.extend_le_extend ((length_atDepth fit).trans depth.symm)
      (prev.preferences.meets _ member) 0).trans_lt boost
  · rw [record_free no]
    apply lt_of_le_of_lt _ boost
    apply SymbolicValue.extend_le_extend ((prev.valid.valued.depth_margin
      (margin _ hf) ha).trans depth.symm)
    exact prev.preferences.unallocated _ member f hf (reserved_eq_false.mp no)

end EnvyFreeCake.SubCore.Recursive
