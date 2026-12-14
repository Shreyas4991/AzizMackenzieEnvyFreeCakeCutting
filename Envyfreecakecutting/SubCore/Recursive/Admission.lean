/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Recursive.Settlement
import all Envyfreecakecutting.SubCore.Recursive.Settlement
import all Envyfreecakecutting.SubCore.Recursive.Growth
import all Envyfreecakecutting.SubCore.Recursive.Advance
import all Envyfreecakecutting.SubCore.Recursive.Contest
import all Envyfreecakecutting.SubCore.Recursive.Margins
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History

/-!
# Adding another agent to the group

If at least two agents remain outside the smaller SubCore call, that call leaves a contested
piece unused. The agent with the rightmost outside mark on that piece joins the group. The
enlarged group still has distinct tentative pieces, and the minimum values passed to its next
call are attainable.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {a : AllocInstance α UnitI} {observers : Finset α} {pieces : ι → List Component}
variable {g : RoundData α ι} {out : List α} {matched : List (α × Entry ι)} {b : α → SymbolicValue}
variable {s : History α ι} {r : Result α ι}
variable (ready : g.Ready a observers pieces) (h : Growing g a observers pieces out matched b s)
variable (child : CallResult a observers pieces (g.ws out) (g.ms out) b (s.record matched) r)

omit [DecidableEq ι] in
/-- Separating out a list of distinct participants preserves the population. -/
public theorem filter_notMem_append_perm {players : List α} (hp : players.Nodup) (ho : out.Nodup)
    (sub : out ⊆ players) : ((players.filter fun i ↦ i ∉ out) ++ out).Perm players := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨hp.filter _,ho,?_⟩) hp).mpr
  · intro i
    simp only [List.mem_append,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h ↦ h.elim And.left (fun h ↦ sub h),fun hi ↦ by
      by_cases ho : i ∈ out
      · exact .inr ho
      · exact .inl ⟨hi,ho⟩⟩
  · intro i hi j hj eq
    exact (of_decide_eq_true (List.mem_filter.mp hi).2) (eq ▸ hj)

include ready h child

private theorem next_outsider (sub : out ⊆ g.players) (many : 2 ≤ out.length) :
    ∃ m p, g.cs.find? (fun e ↦ !reserved r.awards e) = some m ∧
      rightmost (outsiderMarks g.marks out) m = some p := by
  have pm : (g.ws out ++ out).length = g.players.length :=
    (filter_notMem_append_perm ready.agents h.outsiders sub).length_eq
  have count := ready.count
  have oldLen : r.awards.length = (g.ws out).length := by
    simpa using child.awards.participants.length_eq
  have nd : (g.cs.map Entry.label).Nodup := ((List.filter_sublist ..).map _).nodup ready.labels
  have existsFree : ∃ m, g.cs.find? (fun e ↦ !reserved r.awards e) = some m := by
    apply Option.ne_none_iff_exists'.mp
    intro empty
    have cl := nd.length_le_of_subset (l₂ := r.awards.map fun p ↦ p.2.label) (by
      intro l hl
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
      apply reserved_iff.mp
      simpa using List.find?_eq_none.mp empty m hm)
    simp only [List.length_map, List.length_append] at cl pm
    omega
  obtain ⟨m,hfind⟩ := existsFree
  have hm := List.mem_of_find?_eq_some hfind
  have frame := Growing.childFrame ready h child
  obtain ⟨p,hp⟩ := outsider_on_unused child.valid (fun i hi ↦ ready.observed _ (ready.oldSub hi))
    ready.agents ready.oldAgents ready.oldSub ready.oldAwards rfl child.awards
      child.preferences ready.labels
    (fun p hp ↦ frame.margin (ready.oldSaved p hp)) (fun e he ↦
      frame.margin (ready.wholeSaved _ (List.mem_of_mem_filter he)))
    ready.oldWithin (fun p hp q hq ne ↦ by
      have ha := ready.observed p.1 (ready.oldSub (ready.oldAwards.participants.mem_iff.mp
          (List.mem_map_of_mem hp)))
      exact frame.lt (ready.oldSaved _ hq) (ready.oldSaved _ hp)
        ((ready.valid.valued.depth_margin (ready.oldSaved _ hq) ha).trans
          (ready.valid.valued.depth_margin (ready.oldSaved _ hp) ha).symm)
            (ready.oldOwn p hp q hq ne))
    ready.trimmed (fun e he ↦ (ready.restricted out _ he).2.label) hm
    (by simpa using List.find?_some hfind)
  exact ⟨m,p,hfind,hp⟩

omit ready h child

private theorem margin_relax (ready : g.Ready a observers pieces) {more fewer : List α}
    (sub : fewer ⊆ more) {m : Entry ι} (hm : m ∈ g.cs) :
    (outsiderMargin g.marks more m).Within (outsiderMargin g.marks fewer m) := by
  have hl := (ready.restricted more m hm).2.label.trans (ready.restricted fewer m hm).2.label.symm
  refine ⟨hl,?_⟩
  cases hnew : rightmost (outsiderMarks g.marks fewer) m with
  | none => simpa [outsiderMargin,hnew] using (ready.restricted more m hm).2.position
  | some p =>
    obtain ⟨hp,lab,_⟩ := rightmost_spec hnew
    obtain ⟨hp,ho⟩ := List.mem_filter.mp hp
    have hb : p ∈ outsiderMarks g.marks more :=
        List.mem_filter.mpr ⟨hp,decide_eq_true (sub (of_decide_eq_true ho))⟩
    obtain ⟨q,hq⟩ := rightmost_exists hb lab
    simpa [outsiderMargin,hnew,hq] using (rightmost_spec hq).2.2 _ hb lab

include ready h child

private theorem promoted_domain {i : α} (e : Entry ι) (ho : i ∈ out) (hi : i ∈ g.players) :
    ((r.awards ++ [(i, e)]).map Prod.fst).Perm (g.ws (out.erase i)) := by
  have nd := ready.agents.filter fun j ↦ decide (j ∉ out)
  have oldNot : i ∉ g.ws out := by simp [RoundData.ws,winners,ho]
  simp only [List.map_append,List.map_singleton]
  apply (child.awards.participants.append_right [i]).trans
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨nd,by simp,?_⟩)
    (ready.agents.filter _)).mpr
  · intro j
    by_cases eq : j = i
    · subst j
      simp [h.outsiders.erase_eq_filter,hi]
    · simp [h.outsiders.erase_eq_filter,eq]
  · simpa using fun j (hj : j ∈ g.ws out) (eq : j = i) ↦ oldNot (eq ▸ hj)

omit h in
private theorem promoted_within {i : α} {e : Entry ι} (eMem : e ∈ g.ms out)
    (p : α × Entry ι) (hp : p ∈ r.awards ++ [(i, e)]) :
    ∃ d ∈ g.ms (out.erase i), p.2.Within d := by
  have relaxed (c) (hc : c ∈ g.cs) := margin_relax ready (fun _ hx ↦
      List.mem_of_mem_erase hx : out.erase i ⊆ out) hc
  have oldWithin : ∃ d ∈ g.ms out, p.2.Within d := by
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hh | rfl
    · exact child.preferences.within _ hh
    · exact ⟨e,eMem,.refl _⟩
  obtain ⟨d,hd,within⟩ := oldWithin
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  exact ⟨_,List.mem_map_of_mem hc,within.trans (relaxed c hc)⟩

private theorem promote_award (many : 2 ≤ out.length) {i : α} {e : Entry ι}
    (ho : i ∈ out) (hi : i ∈ g.players) (mark : (i, e) ∈ g.marks)
    (eMem : e ∈ g.ms out) (unowned : ∀ q ∈ r.awards, q.2.label ≠ e.label)
    (eExact : r.history.value e i = atDepth r.history.depth (g.goal i)) :
    let awards := r.awards ++ [(i,e)]
    Growing g a observers pieces (out.erase i) awards
      (copyBenchmarks r.history awards b) r.history := by
  intro awards
  have dom : (awards.map Prod.fst).Perm _ := promoted_domain ready h child e ho hi
  have newNd := dom.nodup_iff.mpr (ready.agents.filter _)
  have frame := Growing.childFrame ready h child
  have saved := frame.margin (ready.markSaved _ mark)
  have ndLabels : (awards.map fun p ↦ p.2.label).Nodup := by
    simp only [awards, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨child.awards.distinct, by simp, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    exact List.forall_mem_map.mpr unowned
  have get p (hp : p ∈ awards) : copyBenchmarks r.history awards b p.1 =
      r.history.value p.2 p.1 := by
    rcases p with ⟨j,d⟩
    simp [copyBenchmarks, lookup_of_mem newNd hp]
  have cases' p (hp : p ∈ awards) : p ∈ r.awards ∨ p = (i,e) := by simpa [awards] using hp
  have saves p (hp : p ∈ awards) : r.history.IsMargin p.2 := by
    rcases cases' p hp with hh | rfl
    · exact child.preferences.saved _ hh
    · exact saved
  have observes p (hp : p ∈ awards) := ready.observed p.1
    (List.mem_of_mem_filter (dom.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) hp)))
  have targetEq p (hp : p ∈ awards) : atDepth r.history.depth
      (copyBenchmarks r.history awards b p.1) = r.history.value p.2 p.1 := by
    rw [get p hp,← child.valid.valued.depth_margin (saves _ hp) (observes _ hp),atDepth_length]
  refine ⟨child.valid,frame.mono ?_,h.outsiders.erase _,?_,fun j hj ↦
    h.unled j (List.mem_of_mem_erase hj),
    dom,ndLabels,saves,promoted_within ready child eMem,fun p hp ↦ (targetEq p hp).symm,?_,?_,?_⟩
  · rintro j l ⟨hw,hc⟩
    refine ⟨List.mem_filter.mpr ⟨List.mem_of_mem_filter hw,?_⟩,hc⟩
    exact decide_eq_true fun he ↦
      (of_decide_eq_true (List.mem_filter.mp hw).2) (List.mem_of_mem_erase he)
  · exact List.ne_nil_of_length_pos (by rw [List.length_erase_of_mem ho]; omega)
  · intro p hp q hq
    rcases cases' p hp with hp | rfl <;> rcases cases' q hq with hq | rfl
    · exact child.preferences.envyFree _ hp _ hq
    · exact child.preferences.unallocated _ hp _ eMem unowned
    · exact (Growing.child_outsider_le ready h child ho hi hq).trans_eq eExact.symm
    · rfl
  · intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (dom.mem_iff.mpr hj)
    exact (get p hp) ▸ (child.valid.valued.depth_margin (saves p hp) (observes p hp)).le
  · intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (dom.mem_iff.mpr hj)
    rw [targetEq p hp]
    rcases cases' p hp with hp | rfl
    · exact Growing.child_meets_goal ready h child hp
    · exact eExact.ge

private theorem promote (sub : out ⊆ g.players) (many : 2 ≤ out.length)
    {m : Entry ι} {i : α} {e : Entry ι}
    (free : g.cs.find? (fun e ↦ !reserved r.awards e) = some m)
    (trim : rightmost (outsiderMarks g.marks out) m = some (i, e)) :
    let awards := r.awards ++ [(i,e)]
    Growing g a observers pieces (out.erase i) awards
      (copyBenchmarks r.history awards b) r.history := by
  have hm := List.mem_of_find?_eq_some free
  have unused : reserved r.awards m = false := by simpa using List.find?_some free
  obtain ⟨hin,hl,_⟩ := rightmost_spec trim
  obtain ⟨mark,ho⟩ := List.mem_filter.mp hin
  have ho : i ∈ out := of_decide_eq_true ho
  have hi := sub ho
  have oldNot : i ∉ g.ws out := by simp [RoundData.ws,winners,ho]
  have frame := Growing.childFrame ready h child
  have eqMargin : outsiderMargin g.marks out m = e := by simp [outsiderMargin,trim]
  have eMem : e ∈ g.ms out := eqMargin ▸ List.mem_map_of_mem hm
  have eExact : r.history.value e i = atDepth r.history.depth (g.goal i) := by
    rw [frame.fixed (ready.markSaved _ mark) i (fun hh ↦ oldNot hh.1)
      (ready.valid.valued.depth_margin (ready.markSaved _ mark) (ready.observed _ hi)),
        ready.markExact (i,e) mark,
      atDepth_atDepth (ready.goalFits _ hi) frame.depth]
  have unowned q (hq : q ∈ r.awards) : q.2.label ≠ e.label := fun he ↦ Bool.false_ne_true
    (unused.symm.trans (reserved_iff.mpr (List.mem_map.mpr ⟨q,hq,he.trans hl⟩)))
  exact promote_award ready h child many ho hi mark eMem unowned eExact

end EnvyFreeCake.SubCore.Recursive
