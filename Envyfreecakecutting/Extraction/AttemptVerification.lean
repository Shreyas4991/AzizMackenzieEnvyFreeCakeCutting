/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Extraction.Snapshots
public import Envyfreecakecutting.Discrepancy.AfterExtraction
public import Envyfreecakecutting.Core.Sweep.Snapshots.Verification
import all Envyfreecakecutting.Extraction.Attempt
import all Envyfreecakecutting.Discrepancy.Program

/-!
# Extraction and Discrepancy on saved Core rounds

An attempt starting on the residue of a recorded sweep succeeds. It either produces labelled
rounds for GoLeft, separates two groups, or restores the disputed strip after allocating
more cake. On a restart the marker's recorded bonus has grown relative to the residue.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms MeasureTheory Core.Sweep GoLeft Residue Set

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

/-- The three possible continuations of a real extraction attempt on the saved rounds.
The numerical hypotheses bound the length of a block and the total size of earlier strips. -/
public theorem attempt_spec {record : WithSnapshots n} {keep : Finset ℕ}
    {cutters : List (Fin n)} {cs : List Component} {cache : Fin n → Component → ℝ} {first : ℕ}
    (ordered : Ordered cs) (cached : ∀ i, CacheCorrect (a.valFuns i) (cache i) cs)
    (sweep : Value[a, iterateWithSnapshots keep cutters cache cs first] = some record)
    (hn : 1 < n) (block : ℕ) {p : Piece n} (hp : p.Valid a)
    (sub : carrier p.components ⊆ carrier record.final.residue)
    (f : ℝ) (fraction : f = (((n : ℝ) - 2) / n) ^ block)
    (shrink : (n : ℝ) ^ 2 * f ≤ 1) (loss : ((awardsOf record.snapshots).length * (n - 1) : ℕ)
      * f ≤ 1 / 2) :
    ∃ outcome, Value[a, attempt record.snapshots p block] = some outcome ∧
      match outcome with
      | .ready snaps rest => snaps.length = record.snapshots.length ∧ rest.Valid a ∧
          ∀ s ∈ snaps, DistinctOrders s.order ∧ (∀ k, (s.order k).length ≤ n - 1) ∧
            ∃ k, (s.order k).length < n - 1
      | .retry A rest => Allocation.Partitions A (carrier rest.components) (carrier p.components) ∧
          EF ⟨A, a.valFuns⟩ ∧ rest.Valid a ∧ ∃ w ∈ awardsOf record.snapshots, ∃ i,
            f * rest.value i ≤ (1 + f) * w.round.bonus i w.owner
      | .split A members strip rest => members.Nonempty ∧ membersᶜ.Nonempty ∧
          Allocation.Partitions A (carrier strip.components ∪ carrier rest.components)
            (carrier p.components) ∧ EF ⟨A, a.valFuns⟩ ∧ Disjoint (carrier strip.components)
              (carrier rest.components) ∧ strip.Valid a ∧ rest.Valid a ∧
          (∀ i ∈ members, n * rest.value i ≤ strip.value i) ∧
          ∀ i ∉ members, n * strip.value i < rest.value i := by
  let awards := awardsOf record.snapshots
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : 0 ≤ f := fraction ▸ pow_nonneg (div_nonneg (sub_nonneg.mpr hn') (Nat.cast_nonneg _)) _
  have small : n * f ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) ^ 2 - n by nlinarith) hf]
  have hf' : f ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr (show (1 : ℝ) ≤ n by linarith)) hf]
  have saved j r (hm : (j, r) ∈ record.snapshots) := snapshot_spec ordered cached sweep hm
  have good w (hw : w ∈ awards) : ∃ i ds, Core.IsAllocation a i ds w.round := by
    obtain ⟨i, ds, h, _⟩ := saved _ _ (mem_awardsOf.mp hw)
    exact ⟨i, ds, h⟩
  have parts := extract_partition awards hp hf' good
  simp only [attempt, ← fraction, Prog.eval_bind]
  cases he : Value[a, extract awards p f] with
  | accepted xs rest =>
    rw [he] at parts
    have unique : (record.snapshots.map Prod.fst).Nodup := by
      rw [snapshot_numbers sweep]
      exact List.Nodup.filter _ List.nodup_range'
    obtain ⟨snaps, hs, len, orders⟩ := accepted_snapshots hp hn hf' small unique
      (fun j r h ↦ by
        obtain ⟨i, ds, s, incl⟩ := saved j r h
        exact ⟨i, ds, s, sub.trans incl⟩) he
    change record.snapshots.mapM (fun x ↦ Snapshot.ofRound x.1 x.2 xs) = some snaps at hs
    exact ⟨.ready snaps rest, by simp only [hs, Prog.eval_pure], len,
      parts.2.valid_of_mem (by simp), orders⟩
  | disputed w i strip rest =>
    rw [he] at parts
    obtain ⟨vs, _, dis, cover⟩ := parts.2.pair_spec
    obtain ⟨r, hr, part, fair, dec⟩ := Discrepancy.resolve_dispute awards hp good hn f fraction
      shrink loss he
    have sep : Disjoint (carrier strip.components) (carrier r.residue) :=
      dis.mono_right part.residue_subset
    have full : Allocation.Partitions r.allocation (carrier strip.components ∪ carrier r.residue)
        (carrier p.components) := by
      refine ⟨part.disjoint, fun j ↦ disjoint_union_right.mpr ⟨?_, part.disjointResidue j⟩, ?_⟩
      · exact (dis.mono_right (part.share_subset j)).symm
      · rw [union_left_comm, part.covers, cover]
    simp only [Prog.eval_bind, hr]
    cases hg : Discrepancy.splitGroup strip (Discrepancy.remainder r) f with
    | none =>
      rw [hg] at dec
      refine ⟨.retry _ _, rfl, ?_, fair, dec.1, w, parts.1, i, dec.2⟩
      simpa only [Piece.carrier_join, Discrepancy.remainder] using full
    | some members =>
      rw [hg] at dec
      have valid : (Discrepancy.remainder r).Valid a := by
        obtain ⟨s, _, hs, _, spec, _⟩ := Discrepancy.run_spec (strip := strip)
          parts.2.pair_spec.2.1 block hn (fraction ▸ shrink)
        obtain rfl := Option.some.inj (hr.symm.trans hs)
        exact ⟨spec.ordered, spec.cached⟩
      exact ⟨.split _ members strip _, rfl, dec.1, dec.2.1, full, fair, sep, vs, valid, dec.2.2⟩

end EnvyFreeCake.Extraction
