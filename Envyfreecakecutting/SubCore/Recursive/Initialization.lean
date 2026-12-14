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
import all Envyfreecakecutting.SubCore.Recursive.Round
import all Envyfreecakecutting.SubCore.Recursive.Benchmarks
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Trim.Symbolic

/-!
# Choosing the first group in a contest

After the agents mark the contested pieces, SubCore selects the rightmost mark on each piece. An
agent who leads on several pieces is tentatively matched to one of them. These matches give the
first group its starting shares and minimum values, and at least one agent remains outside the
group.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {a : AllocInstance α UnitI} {observers : Finset α} {pieces : ι → List Component}

private noncomputable abbrev roundData (holders : List α) (agent : α) (ms : List (Entry ι))
    (b : α → SymbolicValue) (prev : Result α ι) (t : History α ι)
    (marks : List (α × Entry ι)) : RoundData α ι :=
  let u := prev.history.record prev.awards
  let fs := free ms prev.awards
  ⟨holders ++ [agent],holders,ms,prev.awards,marks,t,b,target u fs b,fun i ↦ u.favorite i fs⟩

private abbrev initialOut (g : RoundData α ι) (ls : List (α × Entry ι)) := g.players.filter fun i ↦
    (ls.lookup i).isNone
private abbrev initialMatch (g : RoundData α ι) (ls : List (α × Entry ι)) :=
    g.players.filterMap fun i ↦ (ls.lookup i).map (i,·)

variable {s t : History α ι} {r : Result α ι} {ms : List (Entry ι)} {b : α → SymbolicValue}
variable {holders : List α} {agent : α} {marks : List (α × Entry ι)}

section

variable (input : CallInput a observers pieces (holders ++ [agent]) ms b s)
    (prev : CallResult a observers pieces holders ms b s r) (v : t.Valid a observers pieces)
    (marked : MarksFor (target (r.history.record r.awards) (free ms r.awards) b)
      (tasksFor (holders ++ [agent]) (contested ms r.awards)) (r.history.record r.awards) t marks)

include prev in
private theorem record_frame (agent : α) :
    r.history.Refines (r.history.record r.awards) (activeOn (holders ++ [agent]) ms) := by
  have dom := prev.awards.participants
  have member p (hp : p ∈ r.awards) : p.1 ∈ holders := dom.mem_iff.mp (List.mem_map_of_mem hp)
  exact History.Refines.record r.history r.awards _ (by
    intro i e he ⟨p,hp,eq⟩
    obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp he
    exact ⟨List.mem_append_left _ (member _ (lookup_mem hd)), eq ▸ prev.awards.labels _ hp⟩)

include input prev v marked

private theorem marked_owners
    (toRecord : s.Refines (r.history.record r.awards) (activeOn (holders ++ [agent]) ms))
    (goalFits : ∀ i ∈ holders ++ [agent],
      (ofLex (target (r.history.record r.awards) (free ms r.awards) b i)).2.length =
        (r.history.record r.awards).depth) :
    (∀ p ∈ r.awards, ∀ q ∈ r.awards, p.1 ≠ q.1 → t.value q.2 p.1 < t.value p.2 p.1) ∧
    ∀ p ∈ r.awards, ∃ d, (p.1, d) ∈ marks ∧ d.label = p.2.label ∧ p.2.position ≤ d.position := by
  let g := roundData holders agent ms b r t marks
  let u := r.history.record r.awards
  have observed i (hi : i ∈ holders) := input.observed i (List.mem_append_left _ hi)
  have oldN := (List.nodup_append.mp input.agents).1
  have dom := prev.awards.participants
  have nd := dom.nodup_iff.mpr oldN
  have member p (hp : p ∈ r.awards) : p.1 ∈ holders := dom.mem_iff.mp (List.mem_map_of_mem hp)
  have recordFrame := record_frame prev agent
  have vu := prev.valid.record prev.preferences.saved
  have margin m (hm : m ∈ ms) := toRecord.margin (input.margins _ hm)
  have old p (hp : p ∈ r.awards) := recordFrame.margin (prev.preferences.saved _ hp)
  constructor
  · intro p hp q hq neq
    have ha := observed _ (member _ hp)
    apply marked.frame.lt (old _ hq) (old _ hp)
      ((vu.valued.depth_margin (old _ hq) ha).trans (vu.valued.depth_margin (old _ hp) ha).symm)
    have own := lookup_of_mem nd (show (p.1,p.2) ∈ r.awards from hp)
    have diff : q.2 ≠ p.2 := fun hh ↦ neq (congrArg Prod.fst
      (List.inj_on_of_nodup_map prev.awards.distinct hp hq (congrArg Entry.label hh.symm)))
    rw [record_own own, record_other own diff ⟨q,hq,rfl⟩]
    exact (SymbolicValue.extend_le_extend ((prev.valid.valued.depth_margin
      (prev.preferences.saved _ hq) ha).trans
      (prev.valid.valued.depth_margin (prev.preferences.saved _ hp) ha).symm)
        (prev.preferences.envyFree _ hp _ hq) (-1)).trans_lt
      (SymbolicValue.extend_lt_extend_same _ (by decide))
  · intro p hp
    obtain ⟨m,hm,hw⟩ := prev.preferences.within _ hp
    have hc : m ∈ g.cs :=
        List.mem_filter.mpr ⟨hm,reserved_iff.mpr (List.mem_map.mpr ⟨p,hp,hw.label⟩)⟩
    have high := old_above_target input prev hp (lookup_of_mem nd hp)
    have hi : p.1 ∈ g.players := List.mem_append_left _ (member _ hp)
    have hs : atDepth u.depth (g.goal p.1) < u.value p.2 p.1 := by
      rwa [← goalFits _ hi,atDepth_length]
    obtain ⟨d,hd,hl,hpos⟩ := marked.trim_beyond v hi (input.observed _ hi) hc
      (marked.frame.margin (old _ hp))
      (marked.frame.margin (margin m hm)) hw (marked.frame.benchmark_lt (old _ hp)
        (vu.valued.depth_margin (old _ hp) (input.observed _ hi)) (goalFits _ hi).le hs)
    exact ⟨d,hd,hl.trans hw.label.symm,hpos.le⟩

private theorem marked_targets
    (toRecord : s.Refines (r.history.record r.awards) (activeOn (holders ++ [agent]) ms))
    (i : α) (hi : i ∈ holders ++ [agent]) :
    let g := roundData holders agent ms b r t marks
    (ofLex (g.goal i)).2.length = (r.history.record r.awards).depth ∧
    (∀ m ∈ g.fs, t.value m i ≤ atDepth t.depth (g.goal i)) ∧
    ((leaders g.cs marks).lookup i = none →
      ∃ f ∈ g.fs, g.outside i = some f ∧ t.value f i = atDepth t.depth (g.goal i)) ∧
    atDepth t.depth (b i) ≤ atDepth t.depth (g.goal i) := by
  intro g
  let u := r.history.record r.awards
  have vu := prev.valid.record prev.preferences.saved
  have margin m (hm : m ∈ ms) := toRecord.margin (input.margins _ hm)
  have subFs {m} (hm : m ∈ g.fs) : m ∈ ms := List.mem_of_mem_filter hm
  have fs_ne : g.fs ≠ [] := exists_free prev.awards input.labels (by simpa using input.room)
  have fit := (input.feasible _ hi).1.trans toRecord.depth
  obtain ⟨f, hf, hfree, eq, hd, best⟩ := target_spec (b := b) vu
    (fun m (hm : m ∈ g.fs) ↦ margin m (subFs hm)) fs_ne i (input.observed _ hi) fit
  have fixed (m) (hm : m ∈ g.fs) : t.value m i =
      atDepth t.depth (u.value m i) := by
    apply marked.frame.fixed (margin _ (subFs hm)) _ _ (vu.valued.depth_margin
      (margin _ (subFs hm)) (input.observed _ hi))
    intro hl
    obtain ⟨⟨j,e⟩,hp,eq⟩ := List.mem_map.mp hl
    exact label_not_mem_contested_of_mem_free hm (List.mem_map.mpr ⟨e,
      (List.pair_mem_product.mp hp).2,congrArg Prod.snd eq⟩)
  refine ⟨hd, ?_, ?_, ?_⟩
  · intro m hm
    rw [fixed m hm]
    exact atDepth_le_atDepth ((vu.valued.depth_margin (margin _ (subFs hm))
      (input.observed _ hi)).trans hd.symm)
      ((best m hm).trans ((le_max_right ..).trans_eq eq.symm)) _
  · intro absent
    have safe := input.feasible.refines toRecord input.valid.valued input.observed input.margins
    have split : (g.cs ++ g.fs).Perm ms := List.filter_append_perm (reserved r.awards) ms
    have attainable := outside_attains (cs := g.cs) (fs := g.fs)
      (fun _ hm ↦ List.mem_append.mp (split.mem_iff.mpr hm)) (fun _ hm ↦ subFs hm)
      margin (fun m hh ↦ margin _ (subFs hh)) input.observed fs_ne vu v safe marked hi absent hf
    exact ⟨f,hfree,hf,
      (fixed _ hfree).trans (congrArg (atDepth _) (eq.trans (max_eq_right attainable)).symm)⟩
  · rw [← atDepth_atDepth fit marked.frame.depth]
    exact atDepth_le_atDepth ((length_atDepth fit).trans hd.symm)
      ((le_max_left ..).trans_eq eq.symm) _

private theorem ready_of_marks :
    let g := roundData holders agent ms b r t marks
    s.Refines t (activeOn g.players ms) ∧ g.Ready a observers pieces := by
  intro g
  let u := r.history.record r.awards
  have oldN := (List.nodup_append.mp input.agents).1
  have recordFrame := record_frame prev agent
  have toRecord : s.Refines u (activeOn g.players ms) :=
    (prev.refines.mono (fun _ _ h ↦ ⟨List.mem_append_left _ h.1,h.2⟩)).trans recordFrame
  have margin m (hm : m ∈ ms) := toRecord.margin (input.margins _ hm)
  have old p (hp : p ∈ r.awards) := recordFrame.margin (prev.preferences.saved _ hp)
  have subCs {m} (hm : m ∈ g.cs) : m ∈ ms := List.mem_of_mem_filter hm
  have markFrame : u.Refines t (activeOn g.players ms) := marked.frame.mono (by
    intro i l h
    obtain ⟨⟨j,e⟩,hp,eq⟩ := List.mem_map.mp h
    obtain ⟨hj,hm⟩ := List.pair_mem_product.mp hp
    have hi : j = i := congrArg Prod.fst eq
    have hl : e.label = l := congrArg Prod.snd eq
    exact ⟨hi ▸ hj,hl ▸ List.mem_map_of_mem (subCs hm)⟩)
  have targets := marked_targets input prev v marked toRecord
  have goalFits i hi := (targets i hi).1
  obtain ⟨own, trimmed⟩ := marked_owners input prev v marked toRecord goalFits
  have fit i (hi : i ∈ g.players) := (input.feasible _ hi).1.trans toRecord.depth
  have dcs : (g.cs.map Entry.label).Nodup := ((List.filter_sublist ..).map _).nodup input.labels
  refine ⟨toRecord.trans markFrame,v,input.agents,oldN,fun _ hi ↦
    List.mem_append_left _ hi,input.observed,
    ?_,input.labels,prev.awards,fun p hp ↦ marked.frame.margin (old p hp),
    fun m hm ↦ marked.frame.margin (margin m hm),prev.preferences.within,own,trimmed,?_,
      marked.saved,marked.exactTarget,
    ?_,?_,?_,?_,fun i hi ↦ (goalFits i hi).le.trans marked.frame.depth,
    fun i hi ↦ (fit i hi).trans marked.frame.depth,?_⟩
  · simp [g, RoundData.cs, contested_length input.labels prev.awards]
  · intro p hp
    obtain ⟨m,ht,_⟩ := marked.source _ hp
    exact (List.pair_mem_product.mp ht).1
  · exact fun out m hm ↦ marked.margin_within dcs hm (margin _ (subCs hm))
  · exact fun out i ho hi m hm ↦ marked.outsider_le v dcs hm (margin _ (subCs hm)) hi ho
      (input.observed _ hi)
  · exact fun i hi ↦ (targets i hi).2.1
  · exact fun i hi ↦ (targets i hi).2.2.1
  · exact fun i hi ↦ (targets i hi).2.2.2

end

omit [DecidableEq α] [DecidableEq ι] in
/-- The agents in the matching are precisely those for whom lookup succeeds. -/
public theorem match_domain {β : Type} (players : List α) (lookup : α → Option β) :
    ((players.filterMap fun i ↦ (lookup i).map (i,·)).map Prod.fst) = players.filter (fun i ↦
      (lookup i).isSome) := by
  induction players with
  | nil => rfl
  | cons i rest ih => cases h : lookup i <;> simp [h,ih]

private theorem initial_source {g : RoundData α ι} (ready : g.Ready a observers pieces)
    {p : α × Entry ι} (hp : p ∈ initialMatch g (leaders g.cs g.marks)) :
    ∃ c ∈ g.cs, rightmost g.marks c = some p ∧ p.2 = outsiderMargin g.marks g.players c := by
  let ls := leaders g.cs g.marks
  let matched := initialMatch g ls
  have lookup {p : α × Entry ι} (hp : p ∈ matched) : ls.lookup p.1 = some p.2 := by
    obtain ⟨i,hi,hl⟩ := List.mem_filterMap.mp hp
    cases eq : ls.lookup i with
    | none => simp [eq] at hl
    | some e =>
      obtain rfl : (i,e) = p := by simpa [eq] using hl
      exact eq
  have full : outsiderMarks g.marks g.players = g.marks :=
    List.filter_eq_self.mpr fun p hp ↦ decide_eq_true (ready.markSource p hp)
  obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp (lookup_mem (lookup hp))
  exact ⟨c,hc,he,by simp [outsiderMargin,full,he]⟩

private theorem initial_distinct {g : RoundData α ι} (ready : g.Ready a observers pieces)
    {out : List α}
    (dom : (initialMatch g (leaders g.cs g.marks)).map Prod.fst = g.ws out) :
    ((initialMatch g (leaders g.cs g.marks)).map fun p ↦ p.2.label).Nodup ∧ out ≠ [] := by
  let ls := leaders g.cs g.marks
  let matched := initialMatch g ls
  have dcs : (g.cs.map Entry.label).Nodup := ((List.filter_sublist ..).map _).nodup ready.labels
  have uniq : (matched.map fun p ↦ p.2.label).Nodup := by
    have d : (matched.map Prod.fst).Nodup := by rw [dom]; exact ready.agents.filter _
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp (show (matched.map Prod.fst).Nodup from d)).imp_of_mem
    intro x y hx hy ne eq
    obtain ⟨c,hc,hx',_⟩ := initial_source ready hx
    obtain ⟨m,hm,hy',_⟩ := initial_source ready hy
    have cm : c = m := List.inj_on_of_nodup_map dcs hc hm
      ((rightmost_spec hx').2.1.symm.trans (eq.trans (rightmost_spec hy').2.1))
    subst m
    exact ne (congrArg Prod.fst (Option.some.inj (hx'.symm.trans hy')))
  refine ⟨uniq, ?_⟩
  intro empty
  have everyone : g.ws out = g.players := by simp [RoundData.ws,winners,empty]
  change matched.map Prod.fst = _ at dom
  have same := congrArg List.length (dom.trans everyone)
  have size := uniq.length_le_of_subset (l₂ := g.cs.map Entry.label) (by
    intro l hl
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    obtain ⟨c,hc,eq,_⟩ := initial_source ready hp
    exact List.mem_map.mpr ⟨c,hc,(rightmost_spec eq).2.1.symm⟩)
  simp only [List.length_map] at size same
  have := ready.count
  omega

private theorem initial_growing {g : RoundData α ι} (ready : g.Ready a observers pieces) :
    let ls := leaders g.cs g.marks
    Growing g a observers pieces (initialOut g ls) (initialMatch g ls) g.goal g.marked := by
  intro ls
  let out := initialOut g ls
  let matched := initialMatch g ls
  have wh (i) (hi : i ∈ g.players) :
      (decide (i ∉ out)) = (ls.lookup i).isSome := by
    cases he : ls.lookup i <;> simp [out,initialOut,hi,he]
  have dom : matched.map Prod.fst = g.ws out :=
    (match_domain g.players (fun i ↦ ls.lookup i)).trans (List.filter_congr fun i hi ↦
      (wh i hi).symm)
  obtain ⟨uniq,notEmpty⟩ := initial_distinct ready dom
  have marked {p : α × Entry ι} (hp : p ∈ matched) : p ∈ g.marks := by
    obtain ⟨_,_,he,_⟩ := initial_source ready hp
    exact (rightmost_spec he).1
  have own p (hp : p ∈ matched) := ready.markExact p (marked hp)
  refine ⟨ready.valid,.refl ..,ready.agents.filter _,notEmpty,?_,List.Perm.of_eq dom,uniq,
    fun p hp ↦ ready.markSaved _ (marked hp),?_,own,?_,fun i hi ↦
      ready.goalFits _ (List.mem_of_mem_filter hi),
    fun _ _ ↦ le_rfl⟩
  · intro i hi
    exact Option.isNone_iff_eq_none.mp (List.mem_filter.mp hi).2
  · intro p hp
    obtain ⟨m,hm,right,all⟩ := initial_source ready hp
    refine ⟨_,List.mem_map_of_mem (f := outsiderMargin g.marks out) hm,?_,?_⟩
    · exact (rightmost_spec right).2.1.trans (ready.restricted out _ hm).2.label.symm
    · cases choose : rightmost (outsiderMarks g.marks out) m with
      | none => simpa [outsiderMargin,choose,all] using (ready.restricted g.players m hm).2.position
      | some q =>
        obtain ⟨hq,hl,_⟩ := rightmost_spec choose
        simpa [outsiderMargin,choose] using
          (rightmost_spec right).2.2 _ (List.mem_of_mem_filter hq) hl
  · intro p hp q hq
    obtain ⟨c,hc,_,he⟩ := initial_source ready hq
    rw [own p hp,he]
    exact ready.outsiderCap g.players p.1 (ready.markSource _ (marked hp))
      (ready.markSource _ (marked hp)) _ hc

end EnvyFreeCake.SubCore.Recursive
