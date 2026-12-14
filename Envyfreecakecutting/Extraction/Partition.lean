/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Extraction.Pass
public import Envyfreecakecutting.Extraction.Verification
import all Envyfreecakecutting.Extraction.Pass
import all Envyfreecakecutting.Extraction.Verification

/-!
# Accounting for cake during extraction

Putting a strip back preserves its interval values. Successful extraction partitions the
input between the labelled strips and the residue. When extraction stops early, only the
disputed strip remains separate.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms MeasureTheory Residue Set

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}

@[simp] public theorem Piece.carrier_join (p q : Piece n) :
    carrier (p.join q).components = carrier p.components ∪ carrier q.components := by
  ext x
  simp only [join, mem_union, mem_carrier_iff, List.mem_mergeSort, List.mem_append]
  grind

public theorem Piece.Valid.join {p q : Piece n} (hp : p.Valid a) (hq : q.Valid a)
    (sep : Disjoint (carrier p.components) (carrier q.components)) : (p.join q).Valid a := by
  constructor
  · apply ordered_mergeSort
    apply List.pairwise_append.mpr
    refine ⟨(ordered_iff_pairwise.mp hp.ordered).imp (fun h ↦ h.disjoint),
      (ordered_iff_pairwise.mp hq.ordered).imp (fun h ↦ h.disjoint), ?_⟩
    intro c hc d hd
    exact sep.mono (fun _ hx ↦ mem_carrier_iff.mpr ⟨c, hc, hx⟩)
      (fun _ hx ↦ mem_carrier_iff.mpr ⟨d, hd, hx⟩)
  · intro i
    apply cacheCorrect_iff.mpr
    intro c hc
    simp only [Piece.join, List.mem_mergeSort, List.mem_append] at hc ⊢
    split
    · exact cacheCorrect_iff.mp (hp.cached i) _ ‹_›
    · exact cacheCorrect_iff.mp (hq.cached i) _ (hc.resolve_left ‹_›)

public theorem Piece.Valid.value_join [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {p q : Piece n} (hp : p.Valid a) (hq : q.Valid a)
    (dis : Disjoint (carrier p.components) (carrier q.components)) (agent : Fin n) :
    (p.join q).value agent = p.value agent + q.value agent := by
  rw [(hp.join hq dis).value_eq, Piece.carrier_join, measureReal_union dis
    (measurableSet_carrier _), hp.value_eq, hq.value_eq]

/-- The listed pieces cover the cake without overlap and carry correct interval values. -/
public inductive Partition (a : AllocInstance (Fin n) UnitI) :
    List (Piece n) → Set UnitI → Prop where
  | nil : Partition a [] ∅
  | cons {p tail cake} : p.Valid a → Partition a tail cake →
      Disjoint (carrier p.components) cake →
      Partition a (p :: tail) (carrier p.components ∪ cake)

public theorem Partition.subset {pieces : List (Piece n)} {cake : Set UnitI}
    (h : Partition a pieces cake) {p : Piece n} (hp : p ∈ pieces) :
    carrier p.components ⊆ cake := by
  induction h with
  | nil => simp at hp
  | cons _ _ _ ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · exact subset_union_left
    · exact (ih h).trans subset_union_right

private theorem restore_spec {strips : List (Fin n × Piece n)} {p : Piece n} {cake : Set UnitI}
    (h : Partition a (strips.map Prod.snd ++ [p]) cake) :
    (restore strips p).Valid a ∧ carrier (restore strips p).components = cake := by
  induction strips generalizing cake with
  | nil =>
    cases h with
    | cons hp ht => cases ht; simpa [restore] using hp
  | cons s tail ih =>
    cases h with
    | cons hp ht sep =>
      obtain ⟨v, e⟩ := ih ht
      refine ⟨hp.join v (e ▸ sep), ?_⟩
      change carrier (s.2.join (restore tail p)).components = _
      rw [Piece.carrier_join, e]

private theorem Marks.restore_spec {marks : Marks n} {passed target : Fin n → ℝ}
    (valid : marks.Valid a passed target) (ordered : Ordered marks.components) :
    marks.restore.Valid a ∧ carrier marks.restore.components = carrier marks.components := by
  induction marks generalizing passed with
  | rest p => exact ⟨valid, rfl⟩
  | strip i p tail ih =>
    obtain ⟨_, ht, hb⟩ := ordered_append_iff.mp ordered
    obtain ⟨v, e⟩ := ih valid.2.2 ht
    exact ⟨valid.1.join v (e ▸ hb.disjoint), by simp [Marks.restore, Marks.components, e,
      carrier_append]⟩

private theorem Partition.pair {p q : Piece n} {cake : Set UnitI}
    (hp : p.Valid a) (hq : q.Valid a) (sep : Disjoint (carrier p.components) (carrier q.components))
    (eq : carrier p.components ∪ carrier q.components = cake) : Partition a [p, q] cake := by
  subst cake
  exact .cons hp (by simpa using Partition.cons hq .nil (disjoint_empty _)) sep

public theorem Partition.pair_spec {p q : Piece n} {cake : Set UnitI}
    (h : Partition a [p, q] cake) : p.Valid a ∧ q.Valid a ∧
      Disjoint (carrier p.components) (carrier q.components) ∧
      carrier p.components ∪ carrier q.components = cake := by
  cases h with
  | cons hp ht sep =>
    cases ht with
    | cons hq hn =>
      cases hn
      simpa using And.intro hp (And.intro hq sep)

/-- An accepted decision retains every strip. On a dispute, it returns all cake except the
single strip being considered. In both cases each piece carries valid values. -/
public theorem consider_partition {marks : Marks n} {passed target : Fin n → ℝ}
    (valid : marks.Valid a passed target) (ordered : Ordered marks.components) (fraction : ℝ) :
    match consider marks fraction with
    | .accepted strips rest =>
      Partition a (strips.map Prod.snd ++ [rest]) (carrier marks.components)
    | .disputed _ strip rest => Partition a [strip, rest] (carrier marks.components) := by
  induction marks generalizing passed with
  | rest p => simpa [consider, Marks.components] using Partition.cons valid .nil (disjoint_empty _)
  | strip i p tail ih =>
    obtain ⟨_, ot, hb⟩ := ordered_append_iff.mp ordered
    have sep := hb.disjoint
    simp only [Marks.components, carrier_append, consider]
    by_cases small : ∀ j, p.value j < fraction * (Marks.strip i p tail).total j
    · rw [ite_eq_left small]
      have h := ih valid.2.2 ot
      cases he : consider tail fraction with
      | accepted strips rest =>
        rw [he] at h
        exact .cons valid.1 h sep
      | disputed j strip rest =>
        rw [he] at h
        obtain ⟨vs, vr, ds, eq⟩ := h.pair_spec
        rw [← eq, disjoint_union_right] at sep
        apply Partition.pair vs (valid.1.join vr sep.2)
        · simpa using disjoint_union_right.mpr ⟨sep.1.symm, ds⟩
        · rw [Piece.carrier_join, ← eq, union_left_comm]
    · rw [ite_eq_right small]
      obtain ⟨vt, et⟩ := Marks.restore_spec valid.2.2 ot
      exact Partition.pair valid.1 vt (et ▸ sep) (by rw [et])

private theorem Partition.singleton {p : Piece n} (hp : p.Valid a) :
    Partition a [p] (carrier p.components) := by
  simpa using Partition.cons hp .nil (disjoint_empty _)

public theorem Partition.valid_of_mem {pieces : List (Piece n)} {cake : Set UnitI}
    (h : Partition a pieces cake) {p : Piece n} (hp : p ∈ pieces) : p.Valid a := by
  induction h with
  | nil => simp at hp
  | cons hv _ _ ih => exact (List.mem_cons.mp hp).elim (fun e ↦ e ▸ hv) ih

private theorem Partition.pairwise {xs : List (Piece n)} {cake : Set UnitI}
    (h : Partition a xs cake) :
    xs.Pairwise (fun p q ↦ Disjoint (carrier p.components) (carrier q.components)) := by
  induction h with
  | nil => exact .nil
  | cons _ tail dis ih =>
    exact List.pairwise_cons.mpr ⟨fun _ h ↦ dis.mono_right (tail.subset h), ih⟩

/-- Selecting and reordering any of the pieces gives a partition of their union.
Using a subpermutation keeps track of repeated empty pieces as well. -/
public theorem Partition.subperm {xs ys : List (Piece n)} {cake : Set UnitI}
    (h : Partition a xs cake) (sel : ys.Subperm xs) :
    Partition a ys (⋃ p ∈ ys, carrier p.components) := by
  obtain ⟨zs, perm, incl⟩ := List.subperm_iff.mp sel
  have pair := ((perm.pairwise_iff (fun h ↦ h.symm)).mpr h.pairwise).sublist incl
  have valid p (hp : p ∈ ys) := h.valid_of_mem (perm.mem_iff.mp (incl.subset hp))
  clear incl perm sel h
  induction ys with
  | nil => simpa using (Partition.nil (a := a))
  | cons p ys ih =>
    obtain ⟨sep, tail⟩ := List.pairwise_cons.mp pair
    have eq : (⋃ q ∈ p :: ys, carrier q.components) =
        carrier p.components ∪ ⋃ q ∈ ys, carrier q.components := by
      ext x
      simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union]
      grind
    rw [eq]
    exact .cons (valid p List.mem_cons_self) (ih tail (fun q hq ↦ valid q (by simp [hq])))
      (Set.disjoint_iUnion_right.mpr fun q ↦ Set.disjoint_iUnion_right.mpr (sep q))

private theorem Partition.replaceLast {pieces : List (Piece n)} {p : Piece n} {cake : Set UnitI}
    (h : Partition a (pieces ++ [p]) cake) {ys : List (Piece n)}
    (hy : Partition a ys (carrier p.components)) : Partition a (pieces ++ ys) cake := by
  induction pieces generalizing cake with
  | nil =>
    cases h with
    | cons _ ht => cases ht; simpa using hy
  | cons head tail ih =>
    cases h with
    | cons hp ht sep => exact .cons hp (ih ht) sep

private theorem Partition.restore_others {xs : List (Fin n × Piece n)} {strip rest : Piece n}
    {cake : Set UnitI} (h : Partition a (xs.map Prod.snd ++ [strip, rest]) cake) :
    Partition a [strip, restore xs rest] cake := by
  induction xs generalizing cake with
  | nil => exact h
  | cons x xs ih =>
    cases h with
    | cons hp ht sep =>
      obtain ⟨hs, hr, ds, eq⟩ := (ih ht).pair_spec
      rw [← eq, disjoint_union_right] at sep
      change Partition a [strip, x.2.join (restore xs rest)] _
      apply Partition.pair hs (hp.join hr sep.2)
      · simpa using disjoint_union_right.mpr ⟨sep.1.symm, ds⟩
      · rw [Piece.carrier_join, ← eq, union_left_comm]

/-- Every saved award is visited on success. Its strips and the final remainder account
for the whole input. A dispute returns exactly the disputed strip and its complement. -/
public theorem extract_partition [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (awards : List (Award n)) {p : Piece n} (hp : p.Valid a) {fraction : ℝ} (hf : fraction ≤ 1)
    (saved : ∀ w ∈ awards, ∃ cutter cs, Core.IsAllocation a cutter cs w.round) :
    match Value[a, tape, extract awards p fraction] with
    | .accepted entries rest => entries.map Association.award = awards ∧
        Partition a (entries.flatMap (fun e ↦ e.strips.map Prod.snd) ++ [rest])
          (carrier p.components)
    | .disputed award _ strip rest => award ∈ awards ∧ Partition a [strip, rest]
        (carrier p.components) := by
  induction awards generalizing tape p with
  | nil =>
    simp only [extract, Replay.eval_pure]
    exact ⟨rfl, Partition.singleton hp⟩
  | cons w awards ih =>
    obtain ⟨cutter, cs, hs⟩ := saved w List.mem_cons_self
    let marks := Value[a, tape, markAward w.round w.owner p fraction]
    obtain ⟨v, o, c, _⟩ := markAward_spec (tape := tape) (owner := w.owner) a hs hp hf
    have parts := consider_partition v o fraction
    rw [c] at parts
    simp only [extract, Replay.eval_bind]
    cases he : consider marks fraction with
    | disputed i strip rest =>
      rw [he] at parts
      simp only [Replay.eval_pure, List.mem_cons_self, true_and]
      exact parts
    | accepted strips rest =>
      rw [he] at parts
      have hr := parts.valid_of_mem (p := rest) (by simp)
      have ht := ih (tape := tape.drop Complexity[a, tape, markAward
        w.round w.owner p fraction].marks)
        hr fun w hw ↦ saved w (List.mem_cons_of_mem _ hw)
      cases hx : Value[a, tape.drop Complexity[a, tape, markAward w.round w.owner p fraction].marks,
          extract awards rest fraction] with
      | disputed next i strip left =>
        rw [hx] at ht
        simp only [Replay.eval_bind, hx, Replay.eval_pure]
        exact ⟨List.mem_cons_of_mem _ ht.1, (parts.replaceLast ht.2).restore_others⟩
      | accepted entries left =>
        rw [hx] at ht
        simp only [Replay.eval_bind, hx, Replay.eval_pure, List.map_cons, ht.1, List.flatMap_cons,
          List.append_assoc, true_and]
        exact parts.replaceLast ht.2

end EnvyFreeCake.Extraction
