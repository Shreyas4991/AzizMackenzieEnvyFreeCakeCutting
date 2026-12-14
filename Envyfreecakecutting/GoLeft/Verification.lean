/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.GoLeft.Execution
public import Envyfreecakecutting.GoLeft.Selection
public import Envyfreecakecutting.Core.Sweep.Snapshots.Partition
import all Envyfreecakecutting.GoLeft.Execution
import all Envyfreecakecutting.GoLeft.Selection
import all Envyfreecakecutting.GoLeft.AttachmentPartition
import all Envyfreecakecutting.GoLeft.FreezePartition
import all Envyfreecakecutting.GoLeft.Physical
import all Envyfreecakecutting.GoLeft.Program
import all Envyfreecakecutting.GoLeft.Freeze
import all Envyfreecakecutting.GoLeft.Advantage
import all Envyfreecakecutting.GoLeft.Schedule

/-!
# Correctness of GoLeft

The original Core awards and the extracted strips account for all the active cake.
Rounds outside the chosen working set keep their original awards. Executing the
schedule leaves a fair partition and gives every outsider a lead over the selected group.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms MeasureTheory Core.Sweep Extraction Allocation Residue Set

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable {α : Type} {source : AllocInstance α UnitI}

/-- The saved awards partition the original cake. The preparation loop divided part
of the final Core residue before the last extraction attempt. -/
public structure Input (a : AllocInstance (Fin n) UnitI) (f : ℝ) (start rest : Piece n)
    (rounds : List (Snapshot n)) (previous : Alloc (Fin n) UnitI) (cake : Set UnitI) : Prop where
  ready : Ready a f start rest rounds
  gap : SeparatedBonuses f start rounds
  enough : (n + 1) ^ ((n - 1) * n) * workingSize n ≤ rounds.length
  original : ∃ residue, RoundPartition (rounds.map Snapshot.round) residue cake ∧
    FairPartition a.valFuns previous (carrier start.components) residue

private theorem round_count {rs : List (Core.Result n)} {rest cake : Set UnitI}
    (h : RoundPartition rs rest cake) (x : UnitI) :
    (rs.map fun r ↦ Allocation.multiplicity r.allocation x).sum + hit x rest = hit x cake := by
  induction h with
  | nil => simp
  | cons part _ ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_assoc, ih]
    exact partitions_iff_multiplicity.mp part x

private theorem Input.layout {f start rest rounds previous cake}
    (h : Input a f start rest rounds previous cake) :
    Layout a cake (carrier start.components) rounds ⟨previous, rest⟩ := by
  obtain ⟨rem, orig, prior⟩ := h.original
  refine ⟨h.ready.rest_valid, h.ready.partition.subset (by simp), fun x ↦ ?_⟩
  have base := round_count orig x
  have past := partitions_iff_multiplicity.mp prior.toPartitions x
  have strips := piece_partition_count h.ready.partition x
  simp only [List.map_map, Function.comp_def] at base
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, sum_flatMap] at strips
  simp_rw [extracted_count] at strips
  change (rounds.map (fun s ↦ Allocation.multiplicity s.round.allocation x +
    ∑ k, stripCount x (s.strips k))).sum + (Allocation.multiplicity previous x +
    pieceHit x rest) = _
  rw [List.sum_map_add]
  change _ + pieceHit x rest = pieceHit x start at strips
  change _ + pieceHit x start = _ at past
  omega

@[simp] public theorem Snapshot.freeze_refl (s : Snapshot n) :
    s.freeze (Equiv.refl _) = s.round.allocation := by
  cases eq : s.round.allocation with
  | mk sets meas =>
    simp [Snapshot.freeze, eq]

private theorem initial_safe {f start rest rounds previous cake}
    (input : Input a f start rest rounds previous cake) (xs unused : List (Snapshot n))
    (arrange : (xs ++ unused).Perm rounds) :
    let d := freezeMany (Equiv.refl _) none unused ⟨previous, rest⟩
    Layout a cake (carrier start.components) xs d ∧ Secured a xs (fun _ ↦ 0) d := by
  intro d
  have all := input.layout
  have count x : stock xs x + stock unused x + (Division.mk previous rest).multiplicity x =
      hit x cake := by
    exact (congrArg (· + (Division.mk previous rest).multiplicity x)
      (by simpa only [List.map_append, List.sum_append] using
        (arrange.map (·.multiplicity x)).sum_eq)).trans (all.count x)
  have selected s (hs : s ∈ xs) := arrange.mem_iff.mp (List.mem_append_left unused hs)
  have ignored s (hs : s ∈ unused) := arrange.mem_iff.mp (List.mem_append_right xs hs)
  have frozen : Frozen a _ _ _ _ _ d := freezeMany_spec (Equiv.refl _) none unused _
    all.valid all.inside (fun s hs ↦ ready_strips input.ready (ignored s hs))
    (fun x ↦ by have := count x; have := hit_le_one x cake; omega)
  refine ⟨⟨frozen.valid, frozen.inside, fun x ↦ ?_⟩, fun i j ↦ ?_⟩
  · have eq : d.multiplicity x = stock unused x + (Division.mk previous rest).multiplicity x :=
      by simpa [total, reserved] using frozen.balance x
    rw [eq, ← Nat.add_assoc]
    exact count x
  · let μ : Measure UnitI := (a.valFuns i).val
    have zero s (hs : s ∈ xs) : s.required i j (fun _ ↦ 0) = 0 := by
      obtain ⟨c, cs, spec⟩ := (input.ready.extracted s (selected s hs)).snapshot
      simp [Snapshot.required, required, Snapshot.prefixValue, spec.bonus_nonneg i]
    have base := input.original.choose_spec.2.fair i j
    have pref := efAgents_iff_measureReal.mp base
    have more : (unused.map fun s ↦ μ.real ((s.freeze (Equiv.refl _)).alloc j)).sum ≤
        (unused.map fun s ↦ μ.real ((s.freeze (Equiv.refl _)).alloc i)).sum := by
      apply List.sum_le_sum
      intro s hs
      obtain ⟨c, cs, spec⟩ := (input.ready.extracted s (ignored s hs)).snapshot
      simpa only [Snapshot.freeze_refl] using efAgents_iff_measureReal.mp (spec.envyFree i j)
    change _ ≤ μ.real (d.allocation.alloc i) - μ.real (d.allocation.alloc j)
    rw [frozen.value, frozen.value, List.map_congr_left zero]
    simp only [List.map_const', List.sum_replicate, nsmul_zero]
    exact sub_nonneg.mpr (add_le_add pref more)

variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

/-- GoLeft succeeds on the actual extracted snapshots and earlier awards. Every returned
share is disjoint from the other shares and the residue, and the separated group is proper. -/
public theorem run_spec {share : Share n α}
    (correct : share.Correct a source)
    {f start rest rounds previous cake} (input : Input a f start rest rounds previous cake) :
    ∃ group d, Value[source, tape, run share rounds rest previous] =
      some (group, d) ∧ group.Nonempty ∧
      group ≠ Finset.univ ∧ SeparatedDivision a f start cake group d := by
  let same (s t : Snapshot n) := decide (∀ i, s.order i = t.order i)
  obtain ⟨x, hx, enough⟩ := matching_exists rounds
    (fun s hs ↦ (input.ready.distinct s hs).length_le) input.enough
  cases found : rounds.find? (fun s ↦ decide (workingSize n ≤ (rounds.filter (same s)).length)) with
  | none => exact False.elim (List.find?_eq_none.mp found x hx (decide_eq_true enough))
  | some s =>
    have mem := List.mem_of_find?_eq_some found
    have size : workingSize n ≤ (rounds.filter (same s)).length := by
      simpa only [decide_eq_true_eq] using List.find?_some found
    let matching := rounds.filter (same s)
    let xs := matching.take (workingSize n)
    let unused := matching.drop (workingSize n) ++ rounds.filter (fun t ↦ !(same s t))
    have perm : (xs ++ unused).Perm rounds := by
      simpa only [xs, unused, ← List.append_assoc, List.take_append_drop, matching] using
        List.filter_append_perm (same s) rounds
    have chosen := (List.sublist_append_left xs unused).subperm.trans perm.subperm
    have agree t (ht : t ∈ xs) : t.order = s.order := by
      have h := List.mem_filter.mp (List.mem_of_mem_take ht : t ∈ matching)
      exact funext fun k ↦ (of_decide_eq_true h.2 k).symm
    obtain ⟨plan, hp, _, ne, proper, _⟩ := schedule_spec s.order (input.ready.missing s mem)
    have distinct := input.ready.distinct s mem
    have legal := legalSchedule distinct (input.ready.missing s mem) hp
    obtain ⟨layout, safe⟩ := initial_safe input xs unused perm
    have count : xs.length = (⟨Equiv.refl _, fun _ ↦ 0⟩ : Families n).workingSize := by
      simpa [xs, matching, List.length_take] using min_eq_left size
    have final := execute_spec (tape := tape) correct distinct legal
      (by simp) count agree input.ready chosen
      input.gap layout safe
    refine ⟨plan.group s.order, _, ?_, ne, proper, final⟩
    rw [run]
    change Value[source, tape, match rounds.find? _ with | none => _ | some t => _] = _
    rw [found]
    simp [hp, List.partition_eq_filter_filter, List.splitAt_eq, xs, matching, unused, same,
      freezeMany, Function.comp_def]

end EnvyFreeCake.GoLeft
