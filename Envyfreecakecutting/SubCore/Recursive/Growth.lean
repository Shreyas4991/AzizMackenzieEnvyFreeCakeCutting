/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Recursive.Leaders
import all Envyfreecakecutting.SubCore.Recursive.Leaders
import all Envyfreecakecutting.SubCore.Recursive.Advance
import all Envyfreecakecutting.SubCore.Recursive.Contest
import all Envyfreecakecutting.SubCore.Recursive.Margins
import all Envyfreecakecutting.SubCore.Recursive.Benchmarks
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History

/-!
# What the next group needs before it divides the cake

In a SubCore contest, a smaller group divides the portions available after the other agents have
marked. As agents join the group, its tentative assignments change. Before each recursive call,
every member holds a different piece and can point to an available portion worth at least the
minimum they must receive.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

private abbrev activeOn (players : List α) (ms : List (Entry ι)) (i : α) (l : ι) :=
  i ∈ players ∧ l ∈ ms.map Entry.label

/-- Data fixed between the first marking round and the final award of a free piece. -/
private structure RoundData (α ι : Type) where
  players : List α
  holders : List α
  available : List (Entry ι)
  old : List (α × Entry ι)
  marks : List (α × Entry ι)
  marked : History α ι
  benchmark : α → SymbolicValue
  goal : α → SymbolicValue
  outside : α → Option (Entry ι)

private abbrev RoundData.cs (g : RoundData α ι) := contested g.available g.old
private abbrev RoundData.fs (g : RoundData α ι) := free g.available g.old
private abbrev RoundData.ws (g : RoundData α ι) (out : List α) := winners g.players out
private noncomputable abbrev RoundData.ms (g : RoundData α ι)
    (out : List α) := margins g.cs g.marks out

private structure RoundData.Ready (g : RoundData α ι) (a : AllocInstance α UnitI)
    (observers : Finset α)
    (pieces : ι → List Component) : Prop where
  valid : g.marked.Valid a observers pieces
  agents : g.players.Nodup
  oldAgents : g.holders.Nodup
  oldSub : g.holders ⊆ g.players
  observed : ∀ i ∈ g.players, i ∈ observers
  count : g.cs.length + 1 = g.players.length
  labels : (g.available.map Entry.label).Nodup
  oldAwards : ValidAwards g.holders g.available g.old
  oldSaved : ∀ p ∈ g.old, g.marked.IsMargin p.2
  wholeSaved : ∀ m ∈ g.available, g.marked.IsMargin m
  oldWithin : ∀ p ∈ g.old, ∃ m ∈ g.available, p.2.Within m
  oldOwn : ∀ p ∈ g.old, ∀ q ∈ g.old, p.1 ≠ q.1 → g.marked.value q.2 p.1 < g.marked.value p.2 p.1
  trimmed : ∀ p ∈ g.old, ∃ d, (p.1, d) ∈ g.marks ∧ d.label = p.2.label ∧ p.2.position ≤ d.position
  markSource : ∀ p ∈ g.marks, p.1 ∈ g.players
  markSaved : ∀ p ∈ g.marks, g.marked.IsMargin p.2
  markExact : ∀ p ∈ g.marks, g.marked.value p.2 p.1 = atDepth g.marked.depth (g.goal p.1)
  restricted : ∀ (out : List α) m, m ∈ g.cs → g.marked.IsMargin (outsiderMargin g.marks out m) ∧
    (outsiderMargin g.marks out m).Within m
  outsiderCap : ∀ (out : List α) i, i ∈ out → i ∈ g.players → ∀ m ∈ g.cs,
    g.marked.value (outsiderMargin g.marks out m) i ≤ atDepth g.marked.depth (g.goal i)
  freeCap : ∀ i ∈ g.players, ∀ m ∈ g.fs, g.marked.value m i ≤ atDepth g.marked.depth (g.goal i)
  outsideExact : ∀ i ∈ g.players, (leaders g.cs g.marks).lookup i = none →
    ∃ f ∈ g.fs, g.outside i = some f ∧ g.marked.value f i = atDepth g.marked.depth (g.goal i)
  goalFits : ∀ i ∈ g.players, (ofLex (g.goal i)).2.length ≤ g.marked.depth
  benchFits : ∀ i ∈ g.players, (ofLex (g.benchmark i)).2.length ≤ g.marked.depth
  benchLe : ∀ i ∈ g.players, atDepth g.marked.depth (g.benchmark i) ≤
    atDepth g.marked.depth (g.goal i)

private structure Growing (g : RoundData α ι) (a : AllocInstance α UnitI) (observers : Finset α)
    (pieces : ι → List Component) (out : List α) (matched : List (α × Entry ι))
    (b : α → SymbolicValue) (s : History α ι) : Prop where
  valid : s.Valid a observers pieces
  frame : g.marked.Refines s (activeOn (g.ws out) g.cs)
  outsiders : out.Nodup
  nonempty : out ≠ []
  unled : ∀ i ∈ out, (leaders g.cs g.marks).lookup i = none
  domain : (matched.map Prod.fst).Perm (g.ws out)
  distinct : (matched.map fun p ↦ p.2.label).Nodup
  saved : ∀ p ∈ matched, s.IsMargin p.2
  within : ∀ p ∈ matched, ∃ m ∈ g.ms out, p.2.Within m
  exactTarget : ∀ p ∈ matched, s.value p.2 p.1 = atDepth s.depth (b p.1)
  fair : ∀ p ∈ matched, ∀ q ∈ matched, s.value q.2 p.1 ≤ s.value p.2 p.1
  fits : ∀ i ∈ g.ws out, (ofLex (b i)).2.length ≤ s.depth
  above : ∀ i ∈ g.ws out, atDepth s.depth (g.goal i) ≤ atDepth s.depth (b i)

variable {a : AllocInstance α UnitI} {observers : Finset α} {pieces : ι → List Component}
variable {g : RoundData α ι} {out : List α} {matched : List (α × Entry ι)} {b : α → SymbolicValue}
variable {s : History α ι} (ready : g.Ready a observers pieces)
    (h : Growing g a observers pieces out matched b s)

omit [DecidableEq α] in
/-- A free piece has a different label from every contested piece. -/
public theorem label_not_mem_contested_of_mem_free {ms : List (Entry ι)}
    {awards : List (α × Entry ι)} {m : Entry ι} (hm : m ∈ free ms awards) :
    m.label ∉ (contested ms awards).map Entry.label := by
  intro eq
  obtain ⟨e,he,hl⟩ := List.mem_map.mp eq
  have yes := reserved_iff.mp (List.mem_filter.mp he).2
  have unused : reserved awards m = false := by simpa using (List.mem_filter.mp hm).2
  exact Bool.false_ne_true (unused.symm.trans (reserved_iff.mpr (hl ▸ yes)))

private theorem Ready.margin_labels (ready : g.Ready a observers pieces) (out : List α) :
    (g.ms out).map Entry.label = g.cs.map Entry.label := by
  simp only [RoundData.ms,margins,List.map_map]
  exact List.map_congr_left fun m hm ↦ (ready.restricted out _ hm).2.label

include ready h

private theorem Growing.record_frame :
    s.Refines (s.record matched) (activeOn (g.ws out) g.cs) := by
  apply History.Refines.record
  intro i e he ⟨p,hp,eq⟩
  subst e
  obtain ⟨m,hm,hw⟩ := h.within _ hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
  obtain ⟨f,hf⟩ := Option.ne_none_iff_exists'.mp he
  exact ⟨h.domain.mem_iff.mp (List.mem_map_of_mem (lookup_mem hf)),
    (hw.label.trans (ready.restricted out _ hc).2.label) ▸ List.mem_map_of_mem hc⟩

private theorem Growing.childInput (sub : out ⊆ g.players) :
    CallInput a observers pieces (g.ws out) (g.ms out) b (s.record matched) := by
  have obs i (hi : i ∈ g.ws out) := ready.observed _ (List.mem_of_mem_filter hi)
  have size : (g.ws out).length < g.players.length := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil out h.nonempty
    exact List.length_filter_lt_length_iff_exists.mpr ⟨i,sub hi,by simpa using hi⟩
  have nd := ready.agents.filter fun i ↦ decide (i ∉ out)
  refine ⟨h.valid.record h.saved, nd, obs, ?_, ?_, ?_, ?_⟩
  · rw [Ready.margin_labels ready]
    exact ((List.filter_sublist ..).map _).nodup ready.labels
  · change (g.ws out).length ≤ (g.cs.map _).length
    rw [List.length_map]
    have := ready.count
    omega
  · intro m hm
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
    exact (History.isMargin_record ..).mpr (h.frame.margin (ready.restricted out _ hc).1)
  · refine feasible_record h.valid obs ?_ h.fits ?_ ?_
    · intro i hi
      obtain ⟨⟨j,e⟩,hp,rfl⟩ := List.mem_map.mp (h.domain.mem_iff.mpr hi)
      exact ⟨e,lookup_of_mem (h.domain.nodup_iff.mpr nd) hp,h.saved _ hp,h.within _ hp,
        h.exactTarget _ hp⟩
    · intro i hi j hj ne e f he hf ef
      exact ne (congrArg Prod.fst (List.inj_on_of_nodup_map h.distinct (lookup_mem he)
        (lookup_mem hf)
        (congrArg Entry.label ef)))
    · intro i hi j hj e he
      obtain ⟨⟨k,f⟩,hp,rfl⟩ := List.mem_map.mp (h.domain.mem_iff.mpr hi)
      exact (h.fair _ hp _ (lookup_mem he)).trans_eq (h.exactTarget _ hp)

end EnvyFreeCake.SubCore.Recursive
