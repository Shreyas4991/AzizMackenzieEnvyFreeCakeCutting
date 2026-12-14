/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Extraction.Attempt
public import Envyfreecakecutting.Extraction.Values
public import Envyfreecakecutting.Core.Sweep.CutterBonus
public import Envyfreecakecutting.GoLeft.Holdings
import Envyfreecakecutting.Extraction.Complexity
import all Envyfreecakecutting.Extraction.Values
import all Envyfreecakecutting.Extraction.Verification
import all Envyfreecakecutting.Extraction.Pass
import all Envyfreecakecutting.Extraction.Program
import all Envyfreecakecutting.GoLeft.Program
import all Envyfreecakecutting.GoLeft.Holders

/-!
# The extraction orders passed to GoLeft

Each nonowner can mark an award once. On at least one family the original cutter had a
large bonus, so that family lacks a marker. These are the facts about a saved round that
ensure the exchange schedule ends with a smaller group.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms MeasureTheory Residue GoLeft

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

@[simp] public theorem agents_ofStrips (strips : List (Fin n × Piece n)) (rest : Piece n) :
    (ofStrips strips rest).agents = strips.map Prod.fst := by
  induction strips with
  | nil => rfl
  | cons s tail ih => exact congrArg (s.1 :: ·) ih

/-- A snapshot assembled from accepted awards has distinct extractors on each family and
at least one family with fewer than n − 1 extractors. The cutter witnesses the omission. -/
public theorem extractor_orders {s : Snapshot n} {round : Core.Result n} {cutter : Fin n}
    {cs : List Component} (snap : Core.IsAllocation a cutter cs round) (hn : 1 < n) {f : ℝ}
    (scale : n * f ≤ 1)
    (marked : ∀ k, ∃ p : Piece n, p.Valid a ∧ carrier p.components ⊆ carrier round.residue ∧
      (s.order k).Perm (markers round k p f)) :
    DistinctOrders s.order ∧ (∀ k, (s.order k).length ≤ n - 1) ∧
      ∃ k, (s.order k).length < n - 1 := by
  have distinct : DistinctOrders s.order := by
    intro k
    obtain ⟨p, _, _, perm⟩ := marked k
    apply List.nodup_cons.mpr
    refine ⟨fun h ↦ (mem_markers.mp (perm.mem_iff.mp h)).1 rfl, perm.nodup_iff.mpr ?_⟩
    exact List.Nodup.filter _ (by simp [List.nodup_finRange])
  refine ⟨distinct, distinct.length_le, ?_⟩
  obtain ⟨k, hk, bonus⟩ := snap.exists_cutter_bonus hn
  obtain ⟨p, hp, sub, perm⟩ := marked k
  have pos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  have residue : p.value cutter ≤
      ((a.valFuns cutter).val : Measure UnitI).real (carrier round.residue) := by
    rw [hp.value_eq]
    exact measureReal_mono sub
  have big : f * p.value cutter ≤ round.bonus cutter k := by
    apply le_of_mul_le_mul_left _ pos
    calc
      _ = (n * f) * p.value cutter := (mul_assoc ..).symm
      _ ≤ 1 * p.value cutter := mul_le_mul_of_nonneg_right scale (hp.value_nonneg cutter)
      _ ≤ _ := by simpa using residue.trans bonus
  have absent : cutter ∉ k :: s.order k := by
    rintro mem
    rcases List.mem_cons.mp mem with eq | hm
    · exact hk eq.symm
    · exact big.not_gt (mem_markers.mp (perm.mem_iff.mp hm)).2
  have hlen := (List.nodup_cons.mpr ⟨absent, distinct k⟩).length_le_card
  simp only [List.length_cons, Fintype.card_fin] at hlen
  exact ⟨k, by omega⟩

@[simp] public theorem mem_awardsOf {rounds : List (ℕ × Core.Result n)} {w : Award n} :
    w ∈ awardsOf rounds ↔ (w.number, w.round) ∈ rounds := by
  cases w
  simp [awardsOf]

/-- Each saved round is a Core allocation whose residue contains the cake for extraction. -/
public abbrev SavedOn (a : AllocInstance (Fin n) UnitI) (rounds : List (ℕ × Core.Result n))
    (cake : Set UnitI) : Prop :=
  ∀ j r, (j, r) ∈ rounds → ∃ i cs, Core.IsAllocation a i cs r ∧ cake ⊆ carrier r.residue

omit [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)] in
public theorem SavedOn.award {rounds : List (ℕ × Core.Result n)} {cake : Set UnitI}
    (saved : SavedOn a rounds cake) {w : Award n} (hw : w ∈ awardsOf rounds) :
    ∃ i cs, Core.IsAllocation a i cs w.round := by
  obtain ⟨i, cs, spec, _⟩ := saved _ _ (mem_awardsOf.mp hw)
  exact ⟨i, cs, spec⟩

private theorem round_entries {rounds : List (ℕ × Core.Result n)} {entries : List (Association n)}
    (awards : entries.map Association.award = awardsOf rounds) {j : ℕ} {r : Core.Result n}
    (mem : (j, r) ∈ rounds) (unique : (rounds.map Prod.fst).Nodup) :
    ∃ s, Snapshot.ofRound j r entries = some s ∧ s.round = r ∧
      ∀ k, ∃ e ∈ entries, e.award = ⟨j, k, r⟩ ∧ s.strips k = e.strips := by
  let entry k := entries.find? fun e ↦ e.award.number == j && e.award.owner == k
  have found k : (entry k).isSome := by
    have haveAward : (⟨j, k, r⟩ : Award n) ∈ entries.map Association.award :=
      awards ▸ mem_awardsOf.mpr mem
    obtain ⟨e, he, eq⟩ := List.mem_map.mp haveAward
    simp only [entry, List.isSome_find?]
    exact List.any_eq_true.mpr ⟨e, he, by simp [eq]⟩
  refine ⟨⟨r, fun k ↦ ((entry k).get (found k)).strips⟩, by
    unfold Snapshot.ofRound
    exact dite_eq_left found,
    rfl, ?_⟩
  intro k
  let e := (entry k).get (found k)
  have he : entry k = some e := (Option.some_get _).symm
  have eq := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  have em := List.mem_of_find?_eq_some he
  have mem' := mem_awardsOf.mp (awards ▸ List.mem_map_of_mem (f := Association.award) em)
  have er : e.award.round = r := by
    have inj := List.inj_on_of_nodup_map unique mem' mem eq.1
    exact congrArg Prod.snd inj
  refine ⟨e, em, ?_, rfl⟩
  change Award.mk e.award.number e.award.owner e.award.round = _
  rw [eq.1, eq.2, er]

/-- A saved Core round with the actual marks made on each of its awards. The residue
at the time of each marking lies between the initial and final residues of the pass. -/
public structure Extracted (a : AllocInstance (Fin n) UnitI) (f : ℝ) (start rest : Piece n)
    (s : Snapshot n) : Prop where
  snapshot : ∃ cutter cs, Core.IsAllocation a cutter cs s.round
  residue : carrier start.components ⊆ carrier s.round.residue
  family : ∀ k, ∃ before after : Piece n,
    carrier before.components ⊆ carrier start.components ∧
    carrier rest.components ⊆ carrier before.components ∧
    MarkedAward a f s.round k (s.strips k) before after

variable {start rest : Piece n} {s : Snapshot n} {f : ℝ}

omit [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)] in
/-- Each prefix has the marked value, and its strips are disjoint from the original award.
This allows GoLeft to add the two values when it freezes a physical share. -/
public theorem Extracted.measured (h : Extracted a f start rest s) : s.Measured a := by
  obtain ⟨i, cs, snap⟩ := h.snapshot
  refine ⟨h.snapshot, ?_, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨_, _, _, _, e⟩ := h.family k
    exact (ordered_append_iff.mp ((components_ofStrips _ _) ▸ e.ordered)).1
  · intro k t ht
    obtain ⟨_, _, _, _, e⟩ := h.family k
    exact valid_of_mem_strips e.marks ht
  · intro k
    obtain ⟨_, _, incl, _, e⟩ := h.family k
    have cover := e.covers
    rw [components_ofStrips, carrier_append] at cover
    exact (snap.disjointResidue k).mono_right
      ((Set.subset_union_left.trans_eq cover).trans (incl.trans h.residue))
  · intro k agent mem
    obtain ⟨_, _, _, _, e⟩ := h.family k
    exact prefixValue_at_rank e.marks mem

/-- The matching-round input of a successful pass has full orders with no duplicate agents,
and has a missing extractor in every round. All facts follow from the saved Core executions. -/
public theorem accepted_snapshots {rounds : List (ℕ × Core.Result n)} {p : Piece n}
    (hp : p.Valid a) (hn : 1 < n) {f : ℝ} (hf : f ≤ 1) (scale : n * f ≤ 1)
    (unique : (rounds.map Prod.fst).Nodup)
    (saved : SavedOn a rounds (carrier p.components))
    {entries : List (Association n)} {rest : Piece n}
    (h : Value[a, tape, extract (awardsOf rounds) p f] = .accepted entries rest) :
    ∃ snaps, rounds.mapM (fun (j, r) ↦ Snapshot.ofRound j r entries) = some snaps ∧
      snaps.map Snapshot.round = rounds.map Prod.snd ∧
      ∀ s ∈ snaps, Extracted a f p rest s ∧ DistinctOrders s.order ∧
        (∀ k, (s.order k).length ≤ n - 1) ∧ ∃ k, (s.order k).length < n - 1 := by
  have part := extract_partition (tape := tape) _ hp hf (fun _ hw ↦ saved.award hw)
  rw [h] at part
  have one (jr : ℕ × Core.Result n) (mem : jr ∈ rounds) :
      ∃ s, Snapshot.ofRound jr.1 jr.2 entries = some s ∧ s.round = jr.2 ∧
        Extracted a f p rest s ∧
        DistinctOrders s.order ∧
        (∀ k, (s.order k).length ≤ n - 1) ∧ ∃ k, (s.order k).length < n - 1 := by
    obtain ⟨s, he, sr, assoc⟩ := round_entries part.1 mem unique
    obtain ⟨i, cs, snap, sub⟩ := saved _ _ mem
    have extracted : Extracted a f p rest s := by
      refine ⟨⟨i, cs, sr ▸ snap⟩, sr ▸ sub, fun k ↦ ?_⟩
      obtain ⟨e, em, eq, strips⟩ := assoc k
      obtain ⟨before, after, inside, final, marks⟩ :=
        extract_accepted _ hp hf (fun _ hw ↦ saved.award hw) h em
      exact ⟨before, after, inside, final, by simpa only [sr, strips, eq] using marks⟩
    refine ⟨s, he, sr, extracted, extractor_orders snap hn scale ?_⟩
    intro k
    obtain ⟨before, _, incl, _, e⟩ := extracted.family k
    exact ⟨before, e.valid, incl.trans sub, by
      simpa only [sr, Snapshot.order, agents_ofStrips] using e.markers⟩
  clear h part saved unique
  induction rounds with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons jr rounds ih =>
    obtain ⟨s, he, sr, spec⟩ := one jr List.mem_cons_self
    obtain ⟨tail, ht, len, specs⟩ := ih (fun x hx ↦ one x (List.mem_cons_of_mem _ hx))
    exact ⟨s :: tail, by simp [List.mapM_cons, he, ht], by simp [len, sr],
      fun x hx ↦ (List.mem_cons.mp hx).elim (fun eq ↦ eq ▸ spec) (specs x)⟩

end EnvyFreeCake.Extraction
