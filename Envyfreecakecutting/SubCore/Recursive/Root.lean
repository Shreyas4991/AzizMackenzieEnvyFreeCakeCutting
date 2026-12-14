/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Awards
public import Envyfreecakecutting.SubCore.Recursive.Physical
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup

/-!
# What SubCore assigns when it starts with whole pieces

At the start of a root call, each label denotes an entire input piece. After a successful call,
each share lies within its original piece, and at least one participant receives a whole piece
if the group is nonempty. If the agents have distinct favorites, they all receive their favorite
whole pieces.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms Residue MeasureTheory

variable {tape : List UnitI}

variable {α ι : Type} [DecidableEq α] [LinearOrder ι]
variable (a : AllocInstance α UnitI) (observers : Finset α)
variable (players : List α) (cache : α → Component → ℝ) (pieces : ι →
    List Component) (available : Finset ι)

/-- Successful root calls use distinct original labels and assign a whole input suffix. -/
public theorem root_validAwards (hp : players.Nodup) {r : Result α ι}
    (hr : Value[a, tape, root observers players cache pieces available] = some r) :
    ValidAwards players (available.sort.map fun l ↦ ⟨l, 0⟩) r.awards :=
  run_validAwards a observers players hp _ _ _ hr

/-- A surplus input label remains free even when some awarded suffixes are empty. -/
public theorem root_exists_unallocated (hp : players.Nodup) (hs : players.length < available.card)
    {r : Result α ι} (hr : Value[a, tape, root observers players cache pieces available] = some r) :
    ∃ l ∈ available, ∀ p ∈ r.awards, p.2.label ≠ l := by
  let used := r.awards.map fun p ↦ p.2.label
  have ha :=
      (root_validAwards a observers players cache pieces available hp hr).participants.length_eq
  have hlen : used.toFinset.card < available.card := by
    apply (List.toFinset_card_le used).trans_lt
    simpa [used] using (show r.awards.length = players.length by simpa using ha).trans_lt hs
  obtain ⟨l, hl, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlen
  exact ⟨l, hl, fun p hm he ↦ hf (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hm, he⟩))⟩

/-- Each physical share stays within the assigned original label, through all promotions
and recursive calls. -/
public theorem root_share_subset [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (ho : ∀ l, Ordered (pieces l))
    (hc : ∀ l i, i ∈ observers → CacheCorrect (a.valFuns i) (cache i) (pieces l))
    {r : Result α ι} (hr : Value[a, tape, root observers players cache pieces available] = some r)
    {agent : α} {l : ι} {cs : List Component} (hs : r.share agent = some (l, cs)) :
    carrier cs ⊆ carrier (pieces l) := by
  have hh := (History.physical_root a observers ho hc).run (by unfold root at hr; exact hr)
  cases he : r.awards.lookup agent with
  | none => simp [Result.share, he] at hs
  | some e =>
    obtain ⟨rfl, rfl⟩ : e.label = l ∧ r.history.suffix e =
      cs := by simpa [Result.share, he] using hs
    exact hh.suffix_subset e

/-- Physical awards on disjoint original labels remain disjoint, including their endpoints. -/
public theorem root_disjoint [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (hp : players.Nodup) (ho : ∀ l, Ordered (pieces l))
    (hc : ∀ l i, i ∈ observers → CacheCorrect (a.valFuns i) (cache i) (pieces l))
    (hd : Pairwise fun l k ↦ Disjoint (carrier (pieces l)) (carrier (pieces k)))
    {r : Result α ι} (hr : Value[a, tape, root observers players cache pieces available] = some r)
    {p q : α × Entry ι} (hpa : p ∈ r.awards) (hqa : q ∈ r.awards) (hne : p.1 ≠ q.1) :
    Disjoint (carrier (r.history.suffix p.2)) (carrier (r.history.suffix q.2)) := by
  have hh := (History.physical_root a observers ho hc).run (by unfold root at hr; exact hr)
  have hv := root_validAwards a observers players cache pieces available hp hr
  have hlabel : p.2.label ≠ q.2.label := fun he ↦
    hne (congrArg Prod.fst (List.inj_on_of_nodup_map hv.distinct hpa hqa he))
  exact (hd hlabel).mono (hh.suffix_subset p.2) (hh.suffix_subset q.2)

/-- The whole suffix award covers its original physical piece, even after descendants
have refined the elementary intervals on that label. -/
public theorem root_hasWhole (hp : players.Nodup) (hne : players ≠ []) {r : Result α ι}
    (hr : Value[a, tape, root observers players cache pieces available] = some r) :
    ∃ p ∈ r.awards, p.2.label ∈ available ∧
      carrier (r.history.suffix p.2) = carrier (pieces p.2.label) := by
  obtain ⟨p, hm, hw⟩ :=
    (root_validAwards a observers players cache pieces available hp hr).whole hne
  obtain ⟨label, hl, he⟩ := List.mem_map.mp hw
  refine ⟨p, hm, ?_⟩
  rw [← he]
  refine ⟨(Finset.mem_sort _).mp hl, ?_⟩
  simpa using (History.orderedKeys_root cache pieces).carrier_suffix_run
    (History.isMargin_root cache pieces label) (by unfold root at hr; exact hr)

/-- With distinct launch favorites, the concrete root program returns the favorite
whole pieces and they form a neat, physically envy-free allocation. -/
public theorem root_neat_of_distinct_favorites
    [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (choice : α → ι) (hf : ∀ i ∈ players, (History.root cache pieces).favorite i
      (available.sort.map fun l ↦ ⟨l, 0⟩) = some ⟨choice i, 0⟩)
    (hd : (players.map choice).Nodup) (ho : ∀ l ∈ available, Ordered (pieces l))
    (hc : ∀ i ∈ players, ∀ l ∈ available, CacheCorrect (a.valFuns i) (cache i) (pieces l)) :
    let secondary := fun (_ : α) (_ : ι) ↦ [(1 : ℚ)]
    let assign := fun i ↦ Share.whole pieces secondary (choice i)
    Value[a, tape, root observers players cache pieces available] =
      some ⟨History.root cache pieces, players.map fun i ↦ (i, ⟨choice i, 0⟩)⟩ ∧
      Neat a secondary available players.toFinset assign ∧
      MeetsBenchmarks a (fun _ ↦ toLex (0, [0])) players.toFinset assign ∧
      (players ≠ [] → HasWhole secondary players.toFinset assign) := by
  dsimp only
  constructor
  · rw [root, run_of_distinct_favorites observers _ _ _ _ (fun i ↦
      ⟨choice i, 0⟩) hf hd, Replay.eval_pure]
  have member i (hi : i ∈ players) : choice i ∈ available := by
    simpa [Finset.mem_sort] using (favorite_spec (hf i hi)).1
  have best i (hi : i ∈ players) l (hl : l ∈ available) :
      (Share.whole pieces (fun _ _ ↦ [1]) l).value a i ≤
        (Share.whole pieces (fun _ _ ↦ [1]) (choice i)).value a i := by
    have hm : (⟨l, 0⟩ : Entry ι) ∈ available.sort.map (fun k ↦ ⟨k, 0⟩) :=
      List.mem_map.mpr ⟨l, (Finset.mem_sort _).mpr hl, rfl⟩
    simpa only [History.root, ite_true, Share.value_whole,
      sum_cache_eq_measureReal _ (ho l hl) (hc i hi l hl),
      sum_cache_eq_measureReal _ (ho _ (member i hi)) (hc i hi _ (member i hi))] using
      (favorite_spec (hf i hi)).2 _ hm
  refine ⟨?_, meetsBenchmarks_iff.mpr (fun i _ ↦ ?_), ?_⟩
  · constructor
    · simpa only [List.mem_toFinset, Share.label_whole] using member
    · intro i hi j hj he
      exact List.inj_on_of_nodup_map hd (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
        (by simpa only [Share.label_whole] using he)
    · intro i hi l hl _
      exact best i (List.mem_toFinset.mp hi) l hl
    · intro i hi j hj
      exact best i (List.mem_toFinset.mp hi) _ (member j (List.mem_toFinset.mp hj))
  · rw [Share.value_whole]
    exact Prod.Lex.toLex_mono ⟨measureReal_nonneg, (by decide : ([0] : List ℚ) ≤ [1])⟩
  · intro hn
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil players hn
    exact hasWhole_iff.mpr ⟨i, List.mem_toFinset.mpr hi, by simp⟩

end EnvyFreeCake.SubCore.Recursive
