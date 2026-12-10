/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Recursive.History

/-!
# Why an unused contested piece has an outsider's mark

A smaller SubCore call can leave a previously held piece unused. The proof compares each
returning holder's old and new shares. If that holder's old piece is now unused, the holder must
be strictly worse off. This is the counting argument behind Aziz and Mackenzie's Claim 8, which
guarantees a mark on that piece from an agent outside the group.
-/

namespace EnvyFreeCake.SubCore.Recursive

variable {α ι : Type}

/-- Hypotheses about the two tentative allocations at a winner promotion. All values
refer to the common retained history after the child returns. -/
public structure Promotion (history : History α ι) (holders winners : Finset α)
    (old new : α → Entry ι) (owner : ι → α) : Prop where
  /-- The child uses distinct labels from the old allocation. -/
  distinct : Set.InjOn (fun i ↦ (new i).label) winners
  source : ∀ i ∈ winners, owner (new i).label ∈ holders ∧
    (old (owner (new i).label)).label = (new i).label
  /-- Strict comparison on one label is precisely the reverse order of its suffix keys. -/
  suffixOrder : ∀ i ∈ winners, ∀ j ∈ holders, (new i).label = (old j).label →
    ∀ k ∈ holders, history.value (old j) k < history.value (new i) k ↔
      (new i).position < (old j).position
  /-- Ownership refinement strictly favors each holder's old award over the other awards. -/
  owns : ∀ i ∈ holders, ∀ j ∈ holders, i ≠ j → history.value (old j) i < history.value (old i) i
  /-- A non-winner's old label remains restricted by its owner's trim. -/
  restricted : ∀ i ∈ winners, ∀ j ∈ holders, (new i).label = (old j).label → j ∉ winners →
    (old j).position ≤ (new i).position
  envyFree : ∀ i ∈ winners, ∀ j ∈ winners, history.value (new j) i ≤ history.value (new i) i

/-- An old owner in the winner set whose label is now unused strictly lost value.
In particular its old piece cannot have been available in full in a neat child call. -/
public theorem Promotion.lt_old_of_unallocated {history : History α ι} {holders winners : Finset α}
    {old new : α → Entry ι} {owner : ι → α} (p : Promotion history holders winners old new owner)
    {k : α} (hh : k ∈ holders) (hw : k ∈ winners)
    (hfree : ∀ i ∈ winners, (new i).label ≠ (old k).label) :
    history.value (new k) k < history.value (old k) k := by
  classical
  by_contra! hgain
  let improved := holders.filter fun i ↦ i ∈ winners ∧ history.value (old i) i ≤
      history.value (new i) i
  let f i := owner (new i).label
  have inside {i} (hi : i ∈ improved) := (Finset.mem_filter.mp hi).2.1
  have label {i} (hi : i ∈ improved) : (old (f i)).label = (new i).label :=
      (p.source _ (inside hi)).2
  have closed : Set.MapsTo f (↑improved : Set α) improved := by
    intro i hi
    obtain ⟨hih, hiw, hiGain⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, he⟩ := p.source i hiw
    by_cases h : i = f i
    · exact h ▸ hi
    have hpos :=
        (p.suffixOrder i hiw (f i) hj he.symm i hih).mp ((p.owns i hih _ hj h).trans_le hiGain)
    have hw' : f i ∈ winners := by
      by_contra hn
      exact hpos.not_ge (p.restricted i hiw _ hj he.symm hn)
    have hbetter := (p.suffixOrder i hiw _ hj he.symm (f i) hj).mpr hpos
    exact Finset.mem_filter.mpr ⟨hj, hw', hbetter.le.trans (p.envyFree _ hw' i hiw)⟩
  have inj : Set.InjOn f (↑improved : Set α) := by
    intro i hi j hj he
    exact p.distinct (inside hi) (inside hj) ((label hi).symm.trans (he ▸ label hj))
  obtain ⟨i, hi, he⟩ := Finset.surjOn_of_injOn_of_card_le f closed inj le_rfl
    (show k ∈ improved from Finset.mem_filter.mpr ⟨hh, hw, hgain⟩)
  exact hfree i (inside hi) (he ▸ (label hi).symm)

/-- Claim 8. Every unused contested label has an outsider trim. If it had none, its
old owner would be a winner, and the child could have taken the piece up to its original margin. -/
public theorem Promotion.exists_outsider_trim {history : History α ι} {holders winners : Finset α}
    {old new : α → Entry ι} {owner : ι → α} (p : Promotion history holders winners old new owner)
    (trimmed : α → ι → Prop) {k : α} (hh : k ∈ holders) (htrim : trimmed k (old k).label)
    (hfree : ∀ i ∈ winners, (new i).label ≠ (old k).label)
    (hwhole : k ∈ winners → (∀ i ∉ winners, ¬ trimmed i (old k).label) →
      history.value (old k) k ≤ history.value (new k) k) :
    ∃ i ∉ winners, trimmed i (old k).label := by
  by_contra! hn
  have hw : k ∈ winners := by by_contra h; exact hn k h htrim
  exact (p.lt_old_of_unallocated hh hw hfree).not_ge (hwhole hw hn)

end EnvyFreeCake.SubCore.Recursive
