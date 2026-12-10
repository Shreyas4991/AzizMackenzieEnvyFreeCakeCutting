/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Recursive.Growth
import all Envyfreecakecutting.SubCore.Recursive.Growth
import all Envyfreecakecutting.SubCore.Recursive.Leaders
import all Envyfreecakecutting.SubCore.Recursive.Advance
import all Envyfreecakecutting.SubCore.Recursive.Contest
import all Envyfreecakecutting.SubCore.Recursive.Margins
import all Envyfreecakecutting.SubCore.Recursive.Awards
import all Envyfreecakecutting.SubCore.Recursive.History

/-!
# Assigning the last agent a free piece

When only one agent remains outside the smaller SubCore call, that call assigns all the
contested pieces. The remaining agent takes their favorite free piece whole. They value it at
least as highly as every assigned share, and every member of the smaller group values their own
share at least as highly as that free piece.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {a : AllocInstance α UnitI} {observers : Finset α} {pieces : ι → List Component}
variable {g : RoundData α ι} {out : List α} {matched : List (α × Entry ι)} {b : α → SymbolicValue}
variable {s : History α ι} {r : Result α ι}
variable (ready : g.Ready a observers pieces) (h : Growing g a observers pieces out matched b s)
variable (child : CallResult a observers pieces (g.ws out) (g.ms out) b (s.record matched) r)

include ready h child

private theorem Growing.childFrame : g.marked.Refines r.history (activeOn (g.ws out) g.cs) := by
  apply (h.frame.trans (Growing.record_frame ready h)).trans
  exact child.refines.mono fun i l ⟨hi,hl⟩ ↦ ⟨hi,Ready.margin_labels ready out ▸ hl⟩

private theorem Growing.child_meets_goal {p : α × Entry ι} (hp : p ∈ r.awards) :
    atDepth r.history.depth (g.goal p.1) ≤ r.history.value p.2 p.1 := by
  have hw := child.awards.participants.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) hp)
  have goalFits := (ready.goalFits p.1 (List.mem_of_mem_filter hw)).trans h.frame.depth
  exact (atDepth_le_atDepth_of_le goalFits (h.fits _ hw)
    ((Nat.le_succ s.depth).trans child.refines.depth) (h.above _ hw)).trans
      (child.preferences.meets _ hp)

private theorem Growing.child_outsider_le {i : α} (ho : i ∈ out) (hi : i ∈ g.players)
    {p : α × Entry ι} (hp : p ∈ r.awards) : r.history.value p.2 i ≤
      atDepth r.history.depth (g.goal i) := by
  let frame := Growing.childFrame ready h child
  obtain ⟨m,hm,hw⟩ := child.preferences.within _ hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
  have hm' := (ready.restricted out _ hc).1
  have ha := ready.observed _ hi
  exact (child.valid.valued.value_le_of_within child.valid.keys (child.preferences.saved _ hp)
    (frame.margin hm') hw ha).trans
    (frame.le_fixed_benchmark hm' (by simp [activeOn,RoundData.ws,winners,ho])
      (ready.valid.valued.depth_margin hm' ha)
      (ready.goalFits _ hi) (ready.outsiderCap out i ho hi c hc))

private theorem Growing.child_free_le {i : α} (hi : i ∈ g.players) {m : Entry ι} (hm : m ∈ g.fs) :
    r.history.value m i ≤ atDepth r.history.depth (g.goal i) := by
  have saved := ready.wholeSaved m (List.mem_of_mem_filter hm)
  exact (Growing.childFrame ready h child).le_fixed_benchmark saved (fun mem ↦
    label_not_mem_contested_of_mem_free hm mem.2)
    (ready.valid.valued.depth_margin saved (ready.observed _ hi)) (ready.goalFits _ hi)
      (ready.freeCap _ hi _ hm)

private theorem Growing.child_choice {i : α} (ho : i ∈ out) (hi : i ∈ g.players) :
    ∃ f ∈ g.fs, g.outside i = some f ∧ r.history.value f i =
      atDepth r.history.depth (g.goal i) := by
  obtain ⟨f,hf,choice,eq⟩ := ready.outsideExact i hi (h.unled i ho)
  have saved := ready.wholeSaved f (List.mem_of_mem_filter hf)
  let frame := Growing.childFrame ready h child
  exact ⟨f,hf,choice,by rw [frame.fixed saved i (fun mem ↦
    label_not_mem_contested_of_mem_free hf mem.2)
    (ready.valid.valued.depth_margin saved (ready.observed _ hi)),eq,
      atDepth_atDepth (ready.goalFits _ hi) frame.depth]⟩

omit ready h child

omit [DecidableEq α] [DecidableEq ι] in
/-- When the number of participants equals the number of available pieces, every label is used. -/
public theorem ValidAwards.all_labels {players : List α} {ms : List (Entry ι)}
    {awards : List (α × Entry ι)}
    (aw : ValidAwards players ms awards) (size : players.length = ms.length) :
    ∀ m ∈ ms, m.label ∈ awards.map fun p ↦ p.2.label := by
  classical
  let used := (awards.map fun p ↦ p.2.label).toFinset
  let available := (ms.map Entry.label).toFinset
  have sub : used ⊆ available := by
    intro l hl
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
    exact List.mem_toFinset.mpr (aw.labels _ hp)
  have len : awards.length = players.length := by simpa using aw.participants.length_eq
  have eq : used = available := Finset.eq_of_subset_of_card_le sub (by
    simp only [used,List.toFinset_card_of_nodup aw.distinct,List.length_map,len,size]
    simpa [available] using List.toFinset_card_le (ms.map Entry.label))
  intro m hm
  apply List.mem_toFinset.mp
  change m.label ∈ used
  rw [eq]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem hm)

private theorem settle (ready : g.Ready a observers pieces) {i : α}
    (h : Growing g a observers pieces [i] matched b s) (hi : i ∈ g.players)
    (child : CallResult a observers pieces (g.ws [i]) (g.ms [i]) b (s.record matched) r) :
    ∃ f, g.outside i = some f ∧
      CallResult a observers pieces g.players g.available g.benchmark g.marked
        {r with awards := r.awards ++ [(i,f)]} := by
  let frame := Growing.childFrame ready h child
  obtain ⟨f,hf,choice,hvalue⟩ := Growing.child_choice ready h child (by simp : i ∈ [i]) hi
  have domain := filter_append_singleton ready.agents hi
  have equal : (g.ws [i]).length = (g.ms [i]).length := by
    have d := domain.length_eq
    change (g.ws [i] ++ [i]).length = g.players.length at d
    simp only [List.length_append,List.length_singleton] at d
    change _ = (g.cs.map _).length
    rw [List.length_map]
    have := ready.count
    omega
  have memLabel p (hp : p ∈ r.awards) : p.2.label ∈ g.cs.map Entry.label :=
    Ready.margin_labels ready [i] ▸ child.awards.labels _ hp
  have nonreserved m (empty : ∀ q ∈ r.awards, q.2.label ≠ m.label)
      (hm : m ∈ g.available) : m ∈ g.fs := by
    apply List.mem_filter.mpr
    refine ⟨hm,?_⟩
    by_contra! hres
    have hc : m ∈ g.cs := List.mem_filter.mpr ⟨hm,by simpa using hres⟩
    have hall := child.awards.all_labels equal _ (List.mem_map_of_mem (f :=
        outsiderMargin g.marks [i]) hc)
    rw [(ready.restricted [i] m hc).2.label] at hall
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hall
    exact empty p hp he
  have lower i (hi : i ∈ g.players) :=
    atDepth_le_atDepth_of_le (ready.benchFits i hi) (ready.goalFits i hi) frame.depth
      (ready.benchLe i hi)
  have pref : r.Preferences g.available g.benchmark := by
    refine ⟨child.preferences.saved,?_,?_,child.preferences.envyFree,?_⟩
    · intro p hp
      obtain ⟨e,he,hin⟩ := child.preferences.within _ hp
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp he
      exact ⟨m,List.mem_of_mem_filter hm,hin.trans (ready.restricted [i] _ hm).2⟩
    · intro p hp
      have hw := child.awards.participants.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) hp)
      exact (lower _ (List.mem_of_mem_filter hw)).trans (Growing.child_meets_goal ready h child hp)
    · intro p hp m hm empty
      have hw := child.awards.participants.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) hp)
      exact (Growing.child_free_le ready h child (List.mem_of_mem_filter hw)
        (nonreserved m empty hm)).trans
        (Growing.child_meets_goal ready h child hp)
  have notHeld q (hq : q ∈ r.awards) : q.2.label ≠ f.label := fun eq ↦
      label_not_mem_contested_of_mem_free hf (eq ▸ memLabel q hq)
  have saved := frame.margin (ready.wholeSaved f (List.mem_of_mem_filter hf))
  refine ⟨f,choice,child.valid,frame.mono ?_,?_,pref.append_free
    (List.mem_of_mem_filter hf) saved notHeld
    ((lower _ hi).trans_eq hvalue.symm) (fun p hp ↦
      (Growing.child_outsider_le ready h child (by simp) hi hp).trans_eq hvalue.symm)
    (fun m hm empty ↦
      (Growing.child_free_le ready h child hi (nonreserved m empty hm)).trans_eq hvalue.symm)⟩
  · intro j l h
    obtain ⟨m,hm,hl⟩ := List.mem_map.mp h.2
    exact ⟨List.mem_of_mem_filter h.1,List.mem_map.mpr ⟨m,List.mem_of_mem_filter hm,hl⟩⟩
  · refine append_whole child.awards.participants domain child.awards.distinct ?_
      (List.mem_of_mem_filter hf) ?_
    · intro p hp
      obtain ⟨m,hm,eq⟩ := List.mem_map.mp (memLabel p hp)
      exact List.mem_map.mpr ⟨m,List.mem_of_mem_filter hm,eq⟩
    · simpa using notHeld

end EnvyFreeCake.SubCore.Recursive
