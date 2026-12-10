/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Recursive.Round
import all Envyfreecakecutting.SubCore.Recursive.Round
import all Envyfreecakecutting.SubCore.Recursive.Marking
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History

/-!
# How much cake is available to the smaller group

During a contest, SubCore temporarily sets some agents aside. On each contested piece, the
smaller group may use the cake to the right of the rightmost mark made by those agents. If none
of them marked the piece, its earlier boundary still applies. Each agent set aside values the
portion available to the group at no more than their target.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {α ι : Type} {a : AllocInstance α UnitI} {observers : Finset α}
variable {s t : History α ι} {pieces : ι → List Component}

/-- The suffix at `e` is contained in the suffix at `m` on the same input label. -/
public structure Entry.Within (e m : Entry ι) : Prop where
  label : e.label = m.label
  position : m.position ≤ e.position

public theorem Entry.Within.refl (e : Entry ι) : e.Within e := ⟨rfl, le_rfl⟩

public theorem Entry.Within.trans {e m l : Entry ι} (h : e.Within m) (g : m.Within l) :
    e.Within l := ⟨h.label.trans g.label, g.position.trans h.position⟩

public theorem History.Valued.value_le_of_within (h : s.Valued a observers) (keys : s.OrderedKeys)
    {e m : Entry ι} (he : s.IsMargin e) (hm : s.IsMargin m) (hw : e.Within m)
    {agent : α} (ha : agent ∈ observers) : s.value e agent ≤ s.value m agent :=
  le_of_not_gt fun hlt ↦ hw.position.not_gt ((h.lt_iff_position keys hm he hw.label.symm ha).mp hlt)

private abbrev tasksFor (players : List α) (margins : List (Entry ι)) :=
  players.flatMap fun i ↦ margins.map (i, ·)

private theorem mem_tasksFor {players : List α} {ms : List (Entry ι)} {i : α} {m : Entry ι} :
    (i,m) ∈ tasksFor players ms ↔ i ∈ players ∧ m ∈ ms := by
  simp [tasksFor]

private theorem tasksFor_nodup {players : List α} {ms : List (Entry ι)} (hp : players.Nodup)
    (hm : (ms.map Entry.label).Nodup) : ((tasksFor players ms).map taskKey).Nodup := by
  induction players with
  | nil => simp [tasksFor]
  | cons i rest ih =>
    obtain ⟨hi, hd⟩ := List.nodup_cons.mp hp
    rw [tasksFor, List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨?_, ih hd, ?_⟩
    · simpa [List.map_map, Function.comp_def, taskKey] using hm.map (f :=
        Prod.mk i) (fun _ _ h ↦ congrArg Prod.snd h)
    · intro x hx y hy he
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp ‹m ∈ _›
      obtain ⟨⟨j,f⟩, hj, rfl⟩ := List.mem_map.mp hy
      have eq : i = j := congrArg Prod.fst he
      exact hi (eq ▸ (mem_tasksFor.mp hj).1)

variable [DecidableEq α] [DecidableEq ι]

private abbrev outsiderMarks (marks : List (α × Entry ι)) (outside : List α) :=
  marks.filter fun p ↦ p.1 ∈ outside

private noncomputable abbrev outsiderMargin (marks : List (α × Entry ι))
    (outside : List α) (m : Entry ι) :=
  ((rightmost (outsiderMarks marks outside) m).map Prod.snd).getD m

omit [DecidableEq α] in
private theorem rightmost_spec {ms : List (α × Entry ι)} {m : Entry ι} {p : α × Entry ι}
    (h : rightmost ms m = some p) :
    p ∈ ms ∧ p.2.label = m.label ∧ ∀ q ∈ ms, q.2.label = m.label → q.2.position ≤ p.2.position := by
  have hm := List.mem_filter.mp (List.argmax_mem (by exact h))
  exact ⟨hm.1, of_decide_eq_true hm.2, fun q hq hl ↦
    List.le_of_mem_argmax (f := fun p : α × Entry ι ↦
      p.2.position) (List.mem_filter.mpr ⟨hq, decide_eq_true hl⟩) (by exact h)⟩

omit [DecidableEq α] in
private theorem rightmost_none {ms : List (α × Entry ι)} {m : Entry ι} :
    rightmost ms m = none ↔ ∀ p ∈ ms, p.2.label ≠ m.label := by
  simp [rightmost, List.argmax_eq_none, List.filter_eq_nil_iff]

variable {players outsiders : List α} {ms : List (Entry ι)} {b : α → SymbolicValue}
variable {marks : List (α × Entry ι)}

omit [DecidableEq α] [DecidableEq ι] in
private theorem MarksFor.within (h : MarksFor b (tasksFor players ms) s t marks)
    (hd : (ms.map Entry.label).Nodup) {p : α × Entry ι} (hp : p ∈ marks)
    {m : Entry ι} (hm : m ∈ ms) (hl : p.2.label = m.label) : p.2.Within m := by
  obtain ⟨d, ht, hd', hpos⟩ := h.source p hp
  obtain rfl : d = m := List.inj_on_of_nodup_map hd (mem_tasksFor.mp ht).2 hm (hd'.symm.trans hl)
  exact ⟨hl, hpos.le⟩

private theorem MarksFor.margin_within (h : MarksFor b (tasksFor players ms) s t marks)
    (hd : (ms.map Entry.label).Nodup) {m : Entry ι} (hm : m ∈ ms) (hs : s.IsMargin m) :
    let e := outsiderMargin marks outsiders m
    t.IsMargin e ∧ e.Within m := by
  simp only [outsiderMargin]
  cases he : rightmost (outsiderMarks marks outsiders) m with
  | none => exact ⟨h.frame.margin hs, .refl m⟩
  | some p =>
    obtain ⟨hp, hl, _⟩ := rightmost_spec he
    have hh := List.mem_of_mem_filter hp
    exact ⟨h.saved p hh, h.within hd hh hm hl⟩

/-- An outsider values every suffix available to the child at most at its own target.
This includes an untouched margin on a label the outsider could not afford to trim. -/
private theorem MarksFor.outsider_le (h : MarksFor b (tasksFor players ms) s t marks)
    (valid : t.Valid a observers pieces) (hd : (ms.map Entry.label).Nodup)
    {m : Entry ι} (hm : m ∈ ms) (hs : s.IsMargin m) {i : α} (hi : i ∈ players)
    (ho : i ∈ outsiders) (ha : i ∈ observers) :
    t.value (outsiderMargin marks outsiders m) i ≤ atDepth t.depth (b i) := by
  obtain ⟨saved,within⟩ := h.margin_within (outsiders := outsiders) hd hm hs
  rcases h.covers (i,m) (mem_tasksFor.mpr ⟨hi, hm⟩) with small | ⟨e,he,hl⟩
  · exact (valid.valued.value_le_of_within valid.keys saved
      (h.frame.margin hs) within ha).trans small.le
  · have hh : (i, e) ∈ outsiderMarks marks outsiders := List.mem_filter.mpr ⟨he, by simpa using ho⟩
    cases hr : rightmost (outsiderMarks marks outsiders) m with
    | none => exact (rightmost_none.mp hr _ hh hl).elim
    | some p =>
      obtain ⟨hp,hp',hmax⟩ := rightmost_spec hr
      rw [outsiderMargin, hr]
      exact (valid.valued.value_le_of_within valid.keys (h.saved _ (List.mem_of_mem_filter hp))
        (h.saved _ he) ⟨hp'.trans hl.symm, hmax _ hh hl⟩ ha).trans_eq (h.exactTarget (i,e) he)

omit [DecidableEq α] in
private theorem rightmost_exists {all : List (α × Entry ι)} {m : Entry ι} {p : α × Entry ι}
    (hp : p ∈ all) (hl : p.2.label = m.label) : ∃ q, rightmost all m = some q :=
  Option.ne_none_iff_exists'.mp fun he ↦ rightmost_none.mp he p hp hl

omit [DecidableEq α] [DecidableEq ι] in
/-- A holder who strictly prefers its old share to the target places a trim on or to
the right of that share. Thus its old label always has a candidate for promotion. -/
private theorem MarksFor.trim_beyond (h : MarksFor b (tasksFor players ms) s t marks)
    (v : t.Valid a observers pieces) {i : α} (hi : i ∈ players) (ha : i ∈ observers)
    {e m : Entry ι} (hm : m ∈ ms) (saved : t.IsMargin e) (input : t.IsMargin m) (hw : e.Within m)
    (hb : atDepth t.depth (b i) < t.value e i) :
    ∃ d, (i,d) ∈ marks ∧ d.label = m.label ∧ e.position < d.position := by
  rcases h.covers (i,m) (mem_tasksFor.mpr ⟨hi,hm⟩) with small | ⟨d,hd,hl⟩
  · exact ((hb.trans_le (v.valued.value_le_of_within v.keys saved input hw ha)).not_gt small).elim
  · exact ⟨d,hd,hl,
      (v.valued.lt_iff_position v.keys (h.saved _ hd) saved (hl.trans hw.label.symm) ha).mp
      ((h.exactTarget (i,d) hd).trans_lt hb)⟩

omit [DecidableEq α] in
/-- If only one agent values a particular suffix above its target, that agent wins
the label outright. This is the protected-suffix argument for inherited benchmarks. -/
private theorem MarksFor.wins_protected (h : MarksFor b (tasksFor players ms) s t marks)
    (v : t.Valid a observers pieces) (ha : ∀ i ∈ players, i ∈ observers)
    {i : α} (hi : i ∈ players) {e m : Entry ι} (hm : m ∈ ms)
    (saved : t.IsMargin e) (input : t.IsMargin m) (hw : e.Within m)
    (hb : atDepth t.depth (b i) < t.value e i)
    (low : ∀ j ∈ players, j ≠ i → t.value e j < atDepth t.depth (b j)) :
    ∃ d, rightmost marks m = some (i,d) := by
  obtain ⟨d,hd,hl,hpos⟩ := h.trim_beyond v hi (ha _ hi) hm saved input hw hb
  obtain ⟨⟨j,f⟩,hf⟩ := rightmost_exists hd hl
  obtain ⟨mem,lab,best⟩ := rightmost_spec hf
  obtain ⟨g,ht,_⟩ := h.source _ mem
  have hj := (mem_tasksFor.mp ht).1
  by_cases he : j = i
  · exact he ▸ ⟨f,hf⟩
  · have small := (low j hj he).trans_eq (h.exactTarget (j,f) mem).symm
    have left := (v.valued.lt_iff_position v.keys saved (h.saved _ mem)
      (hw.label.trans lab.symm) (ha _ hj)).mp small
    exact (left.not_ge (hpos.le.trans (best _ hd hl))).elim

end EnvyFreeCake.SubCore.Recursive
