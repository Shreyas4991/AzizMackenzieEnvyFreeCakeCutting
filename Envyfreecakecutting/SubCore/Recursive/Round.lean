/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Refinement
public import Envyfreecakecutting.SubCore.Recursive.SuffixValue
import all Envyfreecakecutting.SubCore.Recursive.SuffixValue
import all Envyfreecakecutting.SubCore.Recursive.Marking
import all Envyfreecakecutting.SubCore.Recursive.Physical
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History

/-!
# What a full round of marking achieves

For each contested piece, SubCore asks each agent to mark where the cake on the right is worth
their target, provided the available portion is worth enough. After all agents have had their
turn, every mark still denotes a portion worth its maker's original target to that agent. The
recorded positions and stored cake values remain consistent throughout.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {tape : List UnitI}

variable {α ι : Type} {a : AllocInstance α UnitI} {observers : Finset α} {pieces : ι →
    List Component}

/-- The geometric partition, cache and symbolic value table agree throughout the call. -/
public structure History.Valid (a : AllocInstance α UnitI) (observers : Finset α)
    (pieces : ι → List Component) (hist : History α ι) : Prop where
  keys : hist.OrderedKeys
  physical : hist.Physical a observers pieces
  valued : hist.Valued a observers
  disjoint : hist.DisjointGaps

public theorem History.valid_root [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {cache : α → Component → ℝ} (ho : ∀ l, Ordered (pieces l))
    (hc : ∀ l i, i ∈ observers → CacheCorrect (a.valFuns i) (cache i) (pieces l)) :
    (History.root cache pieces).Valid a observers pieces :=
  ⟨History.orderedKeys_root cache pieces, History.physical_root a observers ho hc,
    History.valued_root ho hc, History.disjointGaps_root cache pieces⟩

variable [DecidableEq α] [DecidableEq ι]

public theorem History.Valid.record {s : History α ι} (h : s.Valid a observers pieces)
    {matched : List (α × Entry ι)} (hm : ∀ p ∈ matched, s.IsMargin p.2) :
    (s.record matched).Valid a observers pieces :=
  ⟨h.keys.record _, ⟨h.physical.subset, h.physical.ordered, h.physical.cacheCorrect⟩,
    h.valued.record h.keys hm, h.disjoint⟩

public theorem History.Valid.mark [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {s t : History α ι} (h : s.Valid a observers pieces) {agent : α} (ha : agent ∈ observers)
    {m e : Entry ι} {b : SymbolicValue} (hd : (ofLex b).2.length = s.depth)
    (hb : s.value ⟨m.label, 1⟩ agent < b) (he : Value[a, tape, s.mark agent observers m b] =
      some (t, e)) :
    t.Valid a observers pieces :=
  ⟨(h.keys.mark a agent observers he).1, physical_mark h.physical _ _ _ _ _ he,
    h.valued.mark h.keys h.physical ha hd hb he, h.disjoint.mark h.keys h.physical he⟩

private abbrev taskKey (p : α × Entry ι) := (p.1, p.2.label)

private structure MarksFor (b : α → SymbolicValue) (tasks : List (α × Entry ι))
    (s t : History α ι) (marks : List (α × Entry ι)) : Prop where
  frame : s.Refines t (fun i l ↦ (i,l) ∈ tasks.map taskKey)
  distinct : (marks.map Prod.snd).Nodup
  fresh : ∀ p ∈ marks, ¬ s.IsMargin p.2
  saved : ∀ p ∈ marks, t.IsMargin p.2
  source : ∀ p ∈ marks, ∃ m, (p.1,m) ∈ tasks ∧ p.2.label = m.label ∧ m.position < p.2.position
  exactTarget : ∀ p ∈ marks, t.value p.2 p.1 = atDepth t.depth (b p.1)
  covers : ∀ p ∈ tasks, t.value p.2 p.1 < atDepth t.depth (b p.1) ∨
    ∃ e, (p.1,e) ∈ marks ∧ e.label = p.2.label

private theorem MarksFor.cons {s u t : History α ι} {b : α → SymbolicValue}
    {agent : α} {m e : Entry ι} {tail ms : List (α × Entry ι)}
    (valid : s.Valid a observers pieces) (ha : agent ∈ observers) (hm : Eligible s b (agent, m))
    (huniq : (agent, m.label) ∉ tail.map taskKey)
    (he : Value[a, tape, s.mark agent observers m (atDepth s.depth (b agent))] = some (u, e))
    (hu : u.Valid a observers pieces) (hs : MarksFor b tail u t ms) :
    MarksFor b ((agent, m) :: tail) s t ((agent, e) :: ms) := by
  obtain ⟨hlabel,hdepth,hval⟩ := mark_spec a observers he
  have step := History.Refines.mark valid.keys he
  have saved := (isMargin_mark a agent observers he).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply History.Refines.trans _ (hs.frame.mono fun _ _ h ↦ List.mem_cons_of_mem _ h)
    exact step.mono (fun _ _ h ↦ List.mem_cons.mpr (.inl (Prod.ext h.1 h.2)))
  · refine List.nodup_cons.mpr ⟨?_, hs.distinct⟩
    rintro h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact hs.fresh p hp saved
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact valid.keys.mark_fresh he
    · exact fun h ↦ hs.fresh p hp (step.margin h)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hs.frame.margin saved
    · exact hs.saved p hp
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨m, by simp, hlabel, (valid.keys.mark a agent observers he).2⟩
    · obtain ⟨l,hl,hl',hr⟩ := hs.source p hp
      exact ⟨l, List.mem_cons_of_mem _ hl, hl', hr⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · change t.value e agent = _
      have no : (agent,e.label) ∉ tail.map taskKey := hlabel ▸ huniq
      rw [hs.frame.fixed saved _ no (hu.valued.depth_margin saved ha), hval,
        ← atDepth_succ hm.fits, ← hdepth, atDepth_atDepth
          (hm.fits.trans step.depth) hs.frame.depth]
    · exact hs.exactTarget p hp
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inr ⟨e, List.mem_cons_self, hlabel⟩
    · rcases hs.covers p hp with h | ⟨d,hd,hl⟩
      · exact Or.inl h
      · exact Or.inr ⟨d,List.mem_cons_of_mem _ hd,hl⟩

private theorem markStage_spec [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {s : History α ι} (valid : s.Valid a observers pieces) (b : α → SymbolicValue)
    (tasks : List (α × Entry ι)) (hd : (tasks.map taskKey).Nodup)
    (ok : ∀ p ∈ tasks, p.1 ∈ observers ∧ Eligible s b p) :
    ∃ t marks, Value[a, tape, markStage observers b tasks s] = some (t,marks) ∧
      t.Valid a observers pieces ∧ MarksFor b tasks s t marks := by
  induction tasks generalizing tape s with
  | nil =>
    exact ⟨s, [], by simp [markStage], valid, .mk (.refl s _) .nil (by simp) (by simp)
      (by simp) (by simp) (by simp)⟩
  | cons p tail ih =>
    obtain ⟨agent,m⟩ := p
    have ⟨ha, hm⟩ := ok (agent,m) (by simp)
    obtain ⟨huniq, htail⟩ := List.nodup_cons.mp hd
    have small {s t : History α ι} (h : s.Refines t (fun i l ↦ (i,l) ∈ tail.map taskKey)) :
        s.Refines t (fun i l ↦ (i,l) ∈ ((agent,m)::tail).map taskKey) :=
      h.mono (fun _ _ h ↦ List.mem_cons_of_mem _ h)
    rw [markStage]
    split
    · rename_i hskip
      have hlt : s.value m agent < atDepth s.depth (b agent) := by simpa using hskip
      obtain ⟨t,ms,he,hv,hs⟩ := ih (tape := tape) valid htail (fun p hp ↦ ok p (by simp [hp]))
      refine ⟨t,ms,he,hv,small hs.frame,hs.distinct,hs.fresh,hs.saved,?_,hs.exactTarget,?_⟩
      · intro p hp
        obtain ⟨m,hm,hl,hr⟩ := hs.source p hp
        exact ⟨m, List.mem_cons_of_mem _ hm, hl, hr⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inl (hs.frame.lt_benchmark hm.margin
            (valid.valued.depth_margin hm.margin ha) hm.fits hlt)
        · exact hs.covers p hp
    · rename_i hle
      obtain ⟨u,e,he⟩ := valid.keys.mark_exists (tape := tape) a agent observers m _ hm.margin
        (of_decide_eq_true hle) hm.positive
      have hu := valid.mark ha (length_atDepth hm.fits) hm.positive he
      obtain ⟨t,ms,hh,hv,hs⟩ := ih (tape := Replay.remaining he) hu htail (by
        intro p hp
        obtain ⟨hi,hp⟩ := ok p (List.mem_cons_of_mem _ hp)
        exact ⟨hi, hp.mark valid.keys he⟩)
      exact ⟨t, (agent, e) :: ms, by simp only [Replay.eval_bind, he, hh, Replay.eval_pure],
        hv, hs.cons valid ha hm huniq he hu⟩

end EnvyFreeCake.SubCore.Recursive
