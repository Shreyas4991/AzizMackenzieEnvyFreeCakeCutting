/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.GoLeft.Freeze
import all Envyfreecakecutting.Core.Program
import all Envyfreecakecutting.GoLeft.Program
import all Envyfreecakecutting.GoLeft.Holders
import all Envyfreecakecutting.GoLeft.Schedule
import all Envyfreecakecutting.GoLeft.Freeze

/-!
# The value of an actual frozen share

The holder keeps the original Core award and the strips ending at their own mark. The
intervals making up those strips are disjoint from the award. Their measured values
therefore add to the value recorded for the award.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms MeasureTheory Extraction Residue Set

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}

private def stripComponents (xs : List (Fin n × Piece n)) : List Component :=
  xs.flatMap fun e ↦ e.2.components

private theorem strips_value [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (xs : List (Fin n × Piece n)) (agent : Fin n)
    (ordered : Ordered (stripComponents xs)) (valid : ∀ e ∈ xs, e.2.Valid a) :
    ((a.valFuns agent).val : Measure UnitI).real (carrier (stripComponents xs)) =
      (xs.map fun e ↦ e.2.value agent).sum := by
  induction xs with
  | nil => simp [stripComponents]
  | cons p xs ih =>
    change Ordered (p.2.components ++ stripComponents xs) at ordered
    obtain ⟨_, ot, sep⟩ := ordered_append_iff.mp ordered
    simp only [List.map_cons, List.sum_cons]
    rw [(valid p List.mem_cons_self).value_eq]
    change (↑(a.valFuns agent).val : Measure UnitI).real
      (carrier (p.2.components ++ stripComponents xs)) = _
    rw [carrier_append, measureReal_union sep.disjoint (measurableSet_carrier _),
      ih ot (fun e h ↦ valid e (List.mem_cons_of_mem _ h))]

/-- The measured award and the marked intervals have the values recorded by extraction.
The base share and the strips following it are physically disjoint. -/
public structure Snapshot.Measured (a : AllocInstance (Fin n) UnitI) (s : Snapshot n) : Prop where
  snapshot : ∃ cutter cs, Core.IsAllocation a cutter cs s.round
  ordered : ∀ k, Ordered ((s.strips k).flatMap fun e ↦ e.2.components)
  cached : ∀ k e, e ∈ s.strips k → e.2.Valid a
  disjoint : ∀ k, Disjoint (s.round.allocation.alloc k)
    (carrier ((s.strips k).flatMap fun e ↦ e.2.components))
  mark : ∀ k i, i ∈ k :: s.order k →
    s.prefixValue k i (rank s.order k i) = s.round.bonus i k

public theorem Snapshot.Measured.monotone_prefixValue
    [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {s : Snapshot n} (h : s.Measured a) (owner agent : Fin n) :
    Monotone (s.prefixValue owner agent) :=
  GoLeft.monotone_prefixValue fun e he ↦ (h.cached owner e he).value_nonneg agent

private theorem Snapshot.Measured.freeze_value
    [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {s : Snapshot n} (h : s.Measured a) (holder : Equiv.Perm (Fin n)) (i k : Fin n) :
    ((a.valFuns i).val : Measure UnitI).real ((s.freeze holder).alloc (holder k)) =
      s.round.awardValue i k + s.prefixValue k i (rank s.order k (holder k)) := by
  obtain ⟨_, _, snap⟩ := h.snapshot
  let t := rank s.order k (holder k)
  let xs := (s.strips k).take t
  have eq : stripComponents xs ++ stripComponents ((s.strips k).drop t) =
      stripComponents (s.strips k) := by
    simp only [stripComponents, xs, ← List.flatMap_append, List.take_append_drop]
  have allOrd : Ordered (stripComponents (s.strips k)) := h.ordered k
  have ord := (ordered_append_iff.mp (eq ▸ allOrd)).1
  have sub : carrier (stripComponents xs) ⊆ carrier (stripComponents (s.strips k)) := by
    rw [← eq, carrier_append]
    exact subset_union_left
  rw [snap.awardValue_eq]
  simp only [Snapshot.freeze, Equiv.symm_apply_apply]
  exact (measureReal_union ((h.disjoint k).mono_right sub)
    (measurableSet_carrier _)).trans (congrArg (_ + ·)
      (strips_value xs i ord (fun e he ↦ h.cached k e (List.mem_of_mem_take he))))

/-- The numerical gain used in the proof is exactly the difference between the values
of the two physical shares frozen by GoLeft. -/
public theorem Snapshot.Measured.gain_eq
    [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {s : Snapshot n} (h : s.Measured a) (holder : Equiv.Perm (Fin n))
    (eligible : ∀ k, holder k ∈ k :: s.order k) (i j : Fin n) :
    let μ : Measure UnitI := (a.valFuns i).val
    μ.real ((s.freeze holder).alloc i) - μ.real ((s.freeze holder).alloc j) =
      s.gain i j holder := by
  have val (agent : Fin n) := h.freeze_value holder i (holder.symm agent)
  simp only [Equiv.apply_symm_apply] at val
  have mem := eligible (holder.symm i)
  rw [Equiv.apply_symm_apply] at mem
  dsimp only
  rw [val i, val j, h.mark _ _ mem]
  unfold Snapshot.gain
  simp only [Core.Result.bonus]
  ring

end EnvyFreeCake.GoLeft
