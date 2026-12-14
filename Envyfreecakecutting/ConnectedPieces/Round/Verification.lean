/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Round.Geometry
import all Envyfreecakecutting.ConnectedPieces.Round.Program
import all Envyfreecakecutting.ConnectedPieces.Round.Decision
import all Envyfreecakecutting.ConnectedPieces.Round.Layout
import all Envyfreecakecutting.ConnectedPieces.Round.Length
import all Envyfreecakecutting.ConnectedPieces.Round.LengthExecution
import all Envyfreecakecutting.ConnectedPieces.Round.Ownership
import all Envyfreecakecutting.ConnectedPieces.Round.Geometry
import all Envyfreecakecutting.ConnectedPieces.Verification
import all Envyfreecakecutting.ConnectedPieces.Program
import all Envyfreecakecutting.Core.Program
import all Envyfreecakecutting.Residue.Basic

/-!
# Why another cutter can take a turn

After a round the cutter holds a connected piece, and every previous holder still has one.
Holders meet their targets and weakly prefer their pieces to every other holding. Each
agent still waiting values every holding at most at their target, so they can be the next cutter.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms MeasureTheory Residue Set

variable {n : ℕ}

private noncomputable def mass (a : AllocInstance (Fin n) UnitI) (i : Fin n)
    (p : List Component) : ℝ :=
  ((a.valFuns i).val : Measure UnitI).real (carrier p)

/-- The input and output invariant of a round, using the profile and totals for comparisons. -/
public structure State.Valid (a : AllocInstance (Fin n) UnitI) (totals : Fin n → ℝ)
    (b : State n) : Prop where
  ordered : Ordered b.layout.cells
  covers : carrier b.layout.cells = univ
  accounted : b.Accounted
  cached : ∀ i, CacheCorrect (a.valFuns i) (b.cache i) b.layout.cells
  connected : ∀ i p, b.held i = some p → IsConnected (carrier p)
  fair : Fair (fun i p ↦ ((a.valFuns i).val : Measure UnitI).real (carrier p))
    (fun i ↦ totals i / (3 * n)) b.held

private theorem effective_recorded (a : AllocInstance (Fin n) UnitI) (totals : Fin n → ℝ)
    (recorded : ∀ i, totals i = ((a.valFuns i).val : Measure UnitI).real univ) (i : Fin n) :
    effectiveTotal (totals i) =
      (((effectiveProfile a totals).valFuns i).val : Measure UnitI).real univ ∧
      0 < effectiveTotal (totals i) := by
  by_cases hz : totals i = 0
  · simp [effectiveProfile, lengthValuation, effectiveTotal, hz, Measure.real]
  · have hn : 0 ≤ totals i := recorded i ▸ measureReal_nonneg
    simpa only [effectiveProfile, effectiveTotal, hz, ite_false] using
      And.intro (recorded i) (lt_of_le_of_ne hn (Ne.symm hz))

@[simp] public theorem State.held_start (totals : Fin n → ℝ) (i : Fin n) :
    (State.start totals).held i = none := by
  simp [State.start]

public theorem State.start_valid (a : AllocInstance (Fin n) UnitI) (totals : Fin n → ℝ)
    (recorded : ∀ i, totals i = ((a.valFuns i).val : Measure UnitI).real univ) :
    (State.start totals).Valid (effectiveProfile a totals) (effectiveTotal ∘ totals) := by
  refine ⟨by simp [State.start, Layout.cells], by simp [State.start, Layout.cells],
    ?_, ?_, by simp [State.start], ⟨by simp [State.start], by simp [State.start]⟩⟩
  · simp [State.Accounted, State.start, Layout.entries, claims]
  · intro i
    apply cacheCorrect_effectiveCache
    change CacheCorrect _ _ [Component.whole]
    have full : Icc Component.whole.left Component.whole.right = univ := Component.carrier_whole
    simpa [intervalValue_eq, full] using recorded i

/-- The round's target and envy comparisons also hold for the original valuations. An agent
who assigns zero to the whole cake assigns zero to every holding. -/
public theorem State.Valid.fair_original {a : AllocInstance (Fin n) UnitI}
    {totals : Fin n → ℝ} {b : State n}
    (h : b.Valid (effectiveProfile a totals) (effectiveTotal ∘ totals))
    (recorded : ∀ i, totals i = ((a.valFuns i).val : Measure UnitI).real univ) :
    Fair (fun i p ↦ ((a.valFuns i).val : Measure UnitI).real (carrier p)) (fun i ↦
      totals i / (3 * n)) b.held := by
  have zero i (hz : totals i = 0) (p : List Component) :
      ((a.valFuns i).val : Measure UnitI).real (carrier p) = 0 :=
    measureReal_mono_null (subset_univ _) ((recorded i).symm.trans hz)
  constructor
  · intro i p hp
    by_cases hz : totals i = 0
    · simp [hz, zero i hz]
    · simpa [effectiveProfile, effectiveTotal, hz] using h.fair.meets i p hp
  · intro i j p hp
    by_cases hz : totals i = 0
    · cases e : b.held i <;> simp [benchmark, e, hz, zero i hz]
    · cases e : b.held i <;> simpa [benchmark, e, effectiveProfile, effectiveTotal, hz] using
        h.fair.prefers i j p hp

namespace Round

variable (a : AllocInstance (Fin n) UnitI) [∀ i, NullSingletonClass
    ((a.valFuns i).val : Measure UnitI)]
variable (agent : Fin n) (totals : Fin n → ℝ) {b : State n}

private theorem prepare_spec (h : b.Valid a totals) (free : b.held agent = none)
    (recorded : totals agent = ((a.valFuns agent).val : Measure UnitI).real univ)
      (pos : 0 < totals agent) :
    ∃ s rows, Value[a, prepare agent b (totals agent)] = some (s,rows) ∧
      IsPreparation a agent (cs := b.layout.cells) (totals agent) b.cache s rows := by
  have parts := b.layout.holdings_parts
  have result := candidates_spec a agent b.layout.holdings b.cache (totals agent)
      (h.covers ▸ recorded)
    h.ordered (h.covers ▸ ordConnected_univ) (fun hz ↦ (pos.ne' hz).elim)
    (by rw [parts.1]; exact fun i ↦
      (b.layout.parts (h.cached i) (fun h ↦ cacheCorrect_append.mp h)).1)
    (by rw [parts.2, List.length_map]; exact h.accounted.room agent free)
    (by
      rw [parts.2]
      intro p hp
      obtain ⟨⟨j,q⟩,hm,rfl⟩ := List.mem_map.mp hp
      simpa [cuttingValue, targetShare, pos.ne'] using
        h.fair.le_target_of_unassigned free (h.accounted.mem.mp hm))
  unfold candidates at result
  rw [parts.1] at result
  exact result

private theorem accepts_eq (h : b.Valid a totals) {rows}
    {s : Selection b.layout.gaps n}
    (prep : IsPreparation a agent (cs := b.layout.cells) (totals agent) b.cache s rows)
    {r : Core.Result n} (offers : Core.IsOffer a agent rows s.piece r) (target : Fin n → ℝ) :
    accepts agent (fun i p ↦ (p.map (r.history.cache i)).sum) target b.held (share r) =
      accepts agent (mass a) target b.held (share r) := by
  have oldOrd := (b.layout.parts h.ordered (fun ho ↦ ⟨(ordered_append_iff.mp ho).1,
    (ordered_append_iff.mp ho).2.1⟩)).2
  have own i : ((share r i).map (r.history.cache i)).sum = mass a i (share r i) :=
    sum_cache_eq_measureReal _ (share_interval prep offers i).1 (cacheCorrect_append.mp
      ((split_facts offers i).2 i)).2
  have old i p (hm : b.held i = some p) : (p.map (r.history.cache i)).sum = mass a i p := by
    have mem := h.accounted.mem.mpr hm
    have hc := (b.layout.parts (h.cached i) (fun h ↦ cacheCorrect_append.mp h)).2 _ mem
    exact sum_cache_eq_measureReal _ (oldOrd _ mem) (offers.preserves i _ (prep.preserves i _ hc))
  funext i
  cases hm : b.held i with
  | none => simp [accepts, benchmark, hm, own]
  | some p => simp [accepts, benchmark, hm, own, old i _ hm]

private theorem step_spec (h : b.Valid a totals) (free : b.held agent = none)
    (recorded : ∀ i, totals i =
      ((a.valFuns i).val : Measure UnitI).real univ) (pos : ∀ i, 0 < totals i) :
    ∃ next, Value[a, step agent totals b] = some next ∧ next.Valid a totals ∧
      (next.held agent).isSome ∧ ∀ i, (b.held i).isSome → (next.held i).isSome := by
  obtain ⟨s,rows,he,prep⟩ := prepare_spec a agent totals h free (recorded agent) (pos agent)
  obtain ⟨r,hr,offers⟩ := Core.offer_spec (tape := []) a agent rows s.piece (fun l ↦
    prep.ordered _ (s.piece_mem l))
    (fun l i ↦ prep.cached i _ (List.mem_append_left _ (s.piece_mem l)))
    (fun l j ↦ (prep.value _ (s.piece_mem l)).trans (prep.value _ (s.piece_mem j)).symm)
  let target (i : Fin n) := totals i / (3 * n)
  let take := accepts agent (mass a) target b.held (share r)
  have test : accepts agent (fun i p ↦ (p.map (r.history.cache i)).sum) target b.held (share r) =
      take := accepts_eq a agent totals h prep offers target
  let next := finish agent totals b s r
  have fields : next.layout =
      Layout.pack (s.render (blocks agent r take) (b.layout.boundaries take)) ∧
      next.held = update take b.held (share r) := by
    unfold next finish
    simp only [← test]
    exact ⟨rfl,rfl⟩
  simp only [Replay.eval_nil] at hr
  have whole : mass a agent (share r agent) = target agent := by
    change ((a.valFuns agent).val : Measure UnitI).real (r.allocation.alloc agent) = _
    rw [offers.cutterWhole]
    exact prep.value _ (s.piece_mem _)
  have fair := h.fair.after_offers agent (share r) free whole
      (Allocation.ef_iff_measureReal.mp offers.envyFree)
  obtain ⟨refines,cached⟩ := rebuild_geometry prep offers take h.cached
  refine ⟨next, by simp [step, allocate, he, hr, next], ?_, ?_, ?_⟩
  · refine ⟨fields.1 ▸ refines.ordered h.ordered, fields.1 ▸ refines.carrier_eq.trans h.covers,
      ?_, fields.1 ▸ cached, ?_, fields.2 ▸ fair⟩
    · change next.layout.entries.Perm (claims _ next.held)
      rw [fields.1, fields.2]
      exact rebuild_accounted h.accounted _ _ _ offers.labels _
    · intro i p hp
      rw [fields.2] at hp
      cases eq : take i with
      | false => exact h.connected i p (by simpa [update, eq] using hp)
      | true =>
        obtain rfl : share r i = p := by simpa [update, eq] using hp
        have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt agent.isLt
        have positive : 0 < mass a i (share r i) :=
          lt_of_lt_of_le (div_pos (pos i) (by positivity)) (fair.meets i _ hp)
        refine ⟨?_, (isPreconnected_iff_ordConnected (α := ↥unitInterval)).mpr
          (share_interval prep offers i).2⟩
        by_contra! empty
        simp [mass, empty] at positive
  · simp [fields.2, update, take]
  · intro i hi
    cases eq : take i <;> simp_all [fields.2, update]

/-- Every unassigned agent can complete a round. The returned state satisfies the same
invariant, the cutter now holds a piece, and all previous holders still hold pieces. -/
public theorem run_spec (h : b.Valid (effectiveProfile a totals) (effectiveTotal ∘ totals))
    (free : b.held agent = none) (recorded : ∀ i, totals i =
      ((a.valFuns i).val : Measure UnitI).real univ) :
    ∃ next, Value[a, run agent totals b] = some next ∧
      next.Valid (effectiveProfile a totals) (effectiveTotal ∘ totals) ∧
      (next.held agent).isSome ∧ ∀ i, (b.held i).isSome → (next.held i).isSome := by
  rw [eval_run_effective, run_effectiveTotal]
  exact step_spec _ agent _ h free (fun i ↦ (effective_recorded a totals recorded i).1)
    (fun i ↦ (effective_recorded a totals recorded i).2)

end Round
end EnvyFreeCake.ConnectedPieces
