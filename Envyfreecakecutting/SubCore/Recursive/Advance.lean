/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Recursive.Contest
public import Envyfreecakecutting.SubCore.Recursive.Promotion
import all Envyfreecakecutting.SubCore.Recursive.Contest
import all Envyfreecakecutting.SubCore.Recursive.Margins
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History

/-!
# Finding who marked a piece the smaller group left unused

When a smaller SubCore call leaves a contested piece unused, the next agent to join must have
marked that piece. This module applies the counting argument of Claim 8 to the assignments and
marks stored by the program. It shows that the search for the rightmost mark from outside the
group succeeds on any such piece.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {a : AllocInstance α UnitI} {observers : Finset α} {pieces : ι → List Component}

private theorem lookup_mem {β : Type} {awards : List (α × β)} {i : α} {e : β}
    (h : awards.lookup i = some e) : (i, e) ∈ awards := by
  obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp h
  simp [eq]

private theorem lookup_of_mem {β : Type} {awards : List (α × β)} (h : (awards.map Prod.fst).Nodup)
    {i : α} {e : β} (hm : (i, e) ∈ awards) : awards.lookup i = some e := by
  cases eq : awards.lookup i with
  | none => simpa using List.lookup_eq_none_iff.mp eq (i,e) hm
  | some f =>
    exact congrArg (fun p : α × β ↦ some p.2)
      (List.inj_on_of_nodup_map h (lookup_mem eq) hm rfl)

omit [DecidableEq ι] in
/-- Each participant in a valid list of awards can look up their assigned piece. -/
public theorem awards_on {players : List α} {ms : List (Entry ι)} {awards : List (α × Entry ι)}
    (aw : ValidAwards players ms awards) (dp : players.Nodup) {i : α} (hi : i ∈ players) :
    ∃ e, awards.lookup i = some e := by
  obtain ⟨⟨j,e⟩,hp,rfl⟩ := List.mem_map.mp (aw.participants.mem_iff.mpr hi)
  exact ⟨e,lookup_of_mem (aw.participants.nodup_iff.mpr dp) hp⟩

private abbrev winners (players outsiders : List α) := players.filter fun i ↦ i ∉ outsiders

private noncomputable abbrev margins (cs : List (Entry ι)) (marks : List (α × Entry ι))
    (out : List α) :=
  cs.map (outsiderMargin marks out)

variable {s : History α ι} {r : Result α ι} {ms cs : List (Entry ι)}
variable {players holders out : List α} {marks old : List (α × Entry ι)} {b : α → SymbolicValue}

/-- The finite injection in Claim 8 supplies the very outsider selected by `grow`,
for every unused label, even if a winner has moved to another owner's old piece. -/
private theorem outsider_on_unused
    (valid : r.history.Valid a observers pieces) (ha : ∀ i ∈ holders, i ∈ observers)
    (players' : players.Nodup) (holders' : holders.Nodup) (sub : holders ⊆ players)
    (oldAwards : ValidAwards holders ms old) (cs_eq : cs = contested ms old)
    (aw : ValidAwards (winners players out) (margins cs marks out) r.awards)
    (pref : r.Preferences (margins cs marks out) b)
    (labels : (ms.map Entry.label).Nodup)
    (oldSaved : ∀ p ∈ old, r.history.IsMargin p.2)
    (marginSaved : ∀ m ∈ cs, r.history.IsMargin m)
    (oldWithin : ∀ p ∈ old, ∃ m ∈ ms, p.2.Within m)
    (oldOwn : ∀ p ∈ old, ∀ q ∈ old, p.1 ≠ q.1 → r.history.value q.2 p.1 < r.history.value p.2 p.1)
    (trimmed : ∀ p ∈ old, ∃ d, (p.1, d) ∈ marks ∧ d.label = p.2.label ∧ p.2.position ≤ d.position)
    (source : ∀ p ∈ marks, p.1 ∈ players)
    (marginLabel : ∀ m ∈ cs, (outsiderMargin marks out m).label = m.label)
    {m : Entry ι} (hm : m ∈ cs) (unused : reserved r.awards m = false) :
    ∃ p, rightmost (outsiderMarks marks out) m = some p := by
  classical
  have reservedOld := (List.mem_filter.mp (cs_eq ▸ hm)).2
  obtain ⟨p,hp,hpl⟩ := List.mem_map.mp (reserved_iff.mp reservedOld)
  let own (i : α) := (old.lookup i).getD m
  let new (i : α) := (r.awards.lookup i).getD m
  let owner (l : ι) := ((old.find? (fun p ↦ p.2.label = l)).map Prod.fst).getD p.1
  let W := (winners players out).toFinset
  let H := holders.toFinset
  have ownMem i (hi : i ∈ H) : (i, own i) ∈ old := by
    obtain ⟨e,he⟩ := awards_on oldAwards holders' (List.mem_toFinset.mp hi)
    simpa [own,he] using lookup_mem he
  have newMem i (hi : i ∈ W) : (i, new i) ∈ r.awards := by
    obtain ⟨e,he⟩ := awards_on aw (players'.filter _) (List.mem_toFinset.mp hi)
    simpa [new,he] using lookup_mem he
  have owners q (hq : q ∈ old) : owner q.2.label = q.1 ∧ own q.1 = q.2 := by
    have findSome : ∃ t, old.find? (fun p ↦ p.2.label = q.2.label) = some t :=
      Option.ne_none_iff_exists'.mp fun hh ↦ List.find?_eq_none.mp hh q hq (by simp)
    obtain ⟨t,ht⟩ := findSome
    have lab : t.2.label = q.2.label := by simpa using List.find?_some ht
    obtain rfl : t = q := List.inj_on_of_nodup_map oldAwards.distinct
      (List.mem_of_find?_eq_some ht) hq
      lab
    exact ⟨by simp [owner,ht], by simp [own,
      lookup_of_mem (oldAwards.participants.nodup_iff.mpr holders') hq]⟩
  have origin i (hi : i ∈ W) : ∃ q ∈ old, q.2.label = (new i).label := by
    obtain ⟨e,he,hin⟩ := pref.within _ (newMem _ hi)
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    have hh := reserved_iff.mp (List.mem_filter.mp (cs_eq ▸ hc)).2
    exact List.mem_map.mp ((hin.label.trans (marginLabel _ hc)).symm ▸ hh)
  have promo : Promotion r.history H W own new owner := by
    constructor
    · intro i hi j hj eq
      exact congrArg Prod.fst (List.inj_on_of_nodup_map aw.distinct (newMem i hi) (newMem j hj) eq)
    · intro i hi
      obtain ⟨q,hq,hl⟩ := origin i hi
      rw [← hl, (owners q hq).1, (owners q hq).2]
      exact ⟨List.mem_toFinset.mpr (oldAwards.participants.mem_iff.mp (List.mem_map_of_mem hq)),rfl⟩
    · intro i hi j hj hl k hk
      exact valid.valued.lt_iff_position valid.keys (oldSaved _ (ownMem _ hj))
        (pref.saved _ (newMem _ hi))
        hl.symm (ha k (List.mem_toFinset.mp hk))
    · intro i hi j hj ne
      exact oldOwn _ (ownMem i hi) _ (ownMem j hj) ne
    · intro i hi j hj hl lost
      have outside : j ∈ out := by
        by_contra hn
        exact lost (by simp [W,sub (List.mem_toFinset.mp hj),hn])
      obtain ⟨d,hd,hdl,hdpos⟩ := trimmed _ (ownMem _ hj)
      obtain ⟨e,he,hin⟩ := pref.within _ (newMem _ hi)
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
      have hdl' := hdl.trans (hl.symm.trans (hin.label.trans (marginLabel c hc)))
      have hh : (j,d) ∈ outsiderMarks marks out := List.mem_filter.mpr ⟨hd,by simpa using outside⟩
      obtain ⟨q,hq⟩ := rightmost_exists hh hdl'
      have hpos := hin.position
      simp only [outsiderMargin,hq,Option.map_some,Option.getD_some] at hpos
      exact hdpos.trans (((rightmost_spec hq).2.2 _ hh hdl').trans hpos)
    · exact fun i hi j hj ↦ pref.envyFree _ (newMem i hi) _ (newMem j hj)
  have p_mem : p.1 ∈ H := List.mem_toFinset.mpr (oldAwards.participants.mem_iff.mp
      (List.mem_map_of_mem hp))
  have p_own := (owners p hp).2
  have unowned (q) (hq : q ∈ r.awards) : q.2.label ≠ m.label := by
    simpa [reserved] using fun he ↦ (Bool.false_ne_true (unused.symm.trans
      (reserved_iff.mpr (List.mem_map.mpr ⟨q,hq,he⟩))))
  obtain ⟨d,hd,hdl,_⟩ := trimmed _ hp
  let didTrim (i : α) (l : ι) := ∃ d, (i,d) ∈ marks ∧ d.label = l
  obtain ⟨j,hj,e,he,hel⟩ := promo.exists_outsider_trim didTrim p_mem
    (show didTrim p.1 (own p.1).label from ⟨d, hd,hdl.trans (congrArg Entry.label p_own).symm⟩)
    (fun i hi eq ↦ unowned _ (newMem i hi) (eq.trans ((congrArg Entry.label p_own).trans hpl))) (by
      intro hi noTrims
      have nr : rightmost (outsiderMarks marks out) m = none := rightmost_none.mpr (by
        intro q hq hl
        obtain ⟨hq,hout⟩ := List.mem_filter.mp hq
        have outMem : q.1 ∈ out := of_decide_eq_true hout
        have hn : q.1 ∉ W := by simp [W, outMem]
        exact noTrims q.1 hn ⟨q.2,hq,hl.trans (hpl.symm.trans (congrArg Entry.label p_own).symm)⟩)
      have whole : m ∈ margins cs marks out := by
        simpa [outsiderMargin,nr] using List.mem_map_of_mem (f := outsiderMargin marks out) hm
      obtain ⟨c,hc,hin⟩ := oldWithin _ hp
      have same : c = m := List.inj_on_of_nodup_map labels hc (List.mem_of_mem_filter (cs_eq ▸ hm))
        (hin.label.symm.trans hpl)
      subst c
      rw [p_own]
      exact (valid.valued.value_le_of_within valid.keys (oldSaved _ hp) (marginSaved _ hm) hin
        (ha _ (List.mem_toFinset.mp p_mem))).trans (pref.unallocated _
          (newMem _ hi) m whole unowned))
  have jOut : j ∈ out := by
    by_contra hn
    exact hj (by simp [W,source _ he,hn])
  exact rightmost_exists (List.mem_filter.mpr ⟨he,by simpa using jOut⟩)
    (hel.trans ((congrArg Entry.label p_own).trans hpl))

end EnvyFreeCake.SubCore.Recursive
