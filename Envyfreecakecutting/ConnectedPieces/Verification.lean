/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Selection
public import Envyfreecakecutting.EqualPieces.Verification
import Mathlib.Topology.UnitInterval
import all Envyfreecakecutting.ConnectedPieces.Program
import all Envyfreecakecutting.EqualPieces.CachedProgram
import all Envyfreecakecutting.EqualPieces.Verification

/-!
# Why an agent can cut enough connected candidates

A held interval costs the cutter at most one target share. Passing over a free gap costs
less than one more. With fewer holders than agents and a target of one share in three times
the number of agents, enough cake remains to cut all the candidates. The same count applies
to interval length when the cutter assigns zero value to the whole cake.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms MeasureTheory Residue Set

/-- The quantity used to size a candidate. An indifferent cutter uses interval length. -/
public noncomputable def cuttingValue (v : ValFunction UnitI) (byLength : Bool)
    (g : List Component) : ℝ :=
  if byLength then physicalLength g else (v.val : Measure UnitI).real (carrier g)

variable {n : ℕ} (a : AllocInstance (Fin n) UnitI) (agent : Fin n)
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

/-- The candidates have the requested value, and the final rows are valid on both the
selected and unselected cake. -/
private structure CutValues (byLength : Bool) (target : ℝ) {gs k} (s : Selection gs k)
    (rows : Fin n → Component → ℝ) : Prop where
  value : ∀ p ∈ s.pieces, cuttingValue (a.valFuns agent) byLength p = target
  cached : ∀ i p, p ∈ s.pieces ++ s.unused → CacheCorrect (a.valFuns i) (rows i) p

private theorem cachedMass_eq (mode : Bool) (row : Component → ℝ) {g : List Component}
    (ho : Ordered g) (hc : CacheCorrect (a.valFuns agent) row g) :
    cachedMass mode row g = cuttingValue (a.valFuns agent) mode g := by
  cases mode <;> simp [cachedMass, cuttingValue, sum_cache_eq_measureReal _ ho hc]

private theorem cut_value (mode : Bool) (target : ℝ) (row : Component → ℝ) {g : List Component}
    (ho : Ordered g) (hc : CacheCorrect (a.valFuns agent) row g) (ht : 0 ≤ target)
    (fit : target ≤ cuttingValue (a.valFuns agent) mode g) :
    let cut := Value[a, EqualPieces.nextCut agent mode target g row]
    cuttingValue (a.valFuns agent) mode cut.prefix = target := by
  cases mode with
  | false => simpa only [EqualPieces.nextCut,
      Replay.eval_nil, cuttingValue, Bool.false_eq_true, ite_false] using
      measureReal_prefix_splitPrefix (tape := []) a agent row ho hc ht fit
  | true => exact EqualPieces.lengthCut_prefix ht fit

private theorem cuttingValue_add (v : ValFunction UnitI) (mode : Bool) {g : List Component}
    (cut : PrefixCut g) (ho : Ordered g) :
    cuttingValue v mode cut.prefix + cuttingValue v mode cut.suffix = cuttingValue v mode g := by
  cases mode with
  | false => exact cut.measureReal_prefix_add_suffix ho _
  | true => exact cut.physicalLength_prefix_add_suffix

private theorem refreshed_rows {g : List Component} (cut : PrefixCut g)
    (cache : Fin n → Component → ℝ) (hc : ∀ i, CacheCorrect (a.valFuns i) (cache i) g) :
    let rows := Value[a, cut.refreshRows (List.finRange n) cache]
    (∀ i, CacheCorrect (a.valFuns i) (rows i) cut.prefix ∧
      CacheCorrect (a.valFuns i) (rows i) cut.suffix) ∧
    ∀ i ds, CacheCorrect (a.valFuns i) (cache i) ds → CacheCorrect (a.valFuns i) (rows i) ds := by
  intro rows
  simp only [rows, PrefixCut.eval_refreshRows, List.mem_finRange, ↓reduceIte]
  exact ⟨fun i ↦ cacheCorrect_append.mp (cut.cacheCorrect_refreshCache a i (cache i) (hc i)),
    fun i _ h ↦ cut.cacheCorrect_refreshCache_of_cacheCorrect a i (cache i) (hc i) h⟩

omit [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)] in
private theorem CutValues.skip {mode : Bool} {target : ℝ} {gs k}
    {s : Selection gs (k + 1)} {rows}
    (ok : CutValues a agent mode target s rows) {g}
    (cached : ∀ i, CacheCorrect (a.valFuns i) (rows i) g) :
    CutValues a agent mode target (.skip g s) rows := by
  refine ⟨ok.value, ?_⟩
  · intro i p hp
    simp only [Selection.pieces, Selection.unused, List.mem_append, List.mem_cons] at hp
    rcases hp with h | rfl | h
    · exact ok.cached i _ (List.mem_append_left _ h)
    · exact cached i
    · exact ok.cached i _ (List.mem_append_right _ h)

private theorem collect_spec (mode : Bool) (target : ℝ) (ht : 0 < target) (k : ℕ)
    (gs : List (List Component)) (cache : Fin n → Component → ℝ)
    (ordered : ∀ g ∈ gs, Ordered g)
    (cached : ∀ i g, g ∈ gs → CacheCorrect (a.valFuns i) (cache i) g)
    (room : (k + (gs.length : ℝ)) * target ≤ (gs.map (cuttingValue (a.valFuns agent) mode)).sum) :
    ∃ s rows, Value[a, collect agent mode target k gs cache] = some (s, rows) ∧
      CutValues a agent mode target s rows ∧ ∀ i ds, CacheCorrect (a.valFuns i) (cache i) ds →
        CacheCorrect (a.valFuns i) (rows i) ds := by
  match k, gs with
  | 0, gs =>
    exact ⟨.done gs, cache, by rw [collect, Prog.eval_pure],
      ⟨by simp [Selection.pieces], by simpa [Selection.pieces, Selection.unused] using
        cached⟩, fun _ _ h ↦ h⟩
  | k + 1, [] =>
    simp only [List.length_nil, Nat.cast_zero, add_zero, List.map_nil, List.sum_nil] at room
    exact False.elim ((by positivity : 0 < ((k + 1 : ℕ) : ℝ) * target).not_ge room)
  | k + 1, g :: gs =>
    let mass := cuttingValue (a.valFuns agent) mode
    have ho := ordered g List.mem_cons_self
    have hc i := cached i g List.mem_cons_self
    have tailOrd := (List.forall_mem_cons.mp ordered).2
    have tailCache i := (List.forall_mem_cons.mp (cached i)).2
    have eq := cachedMass_eq a agent mode (cache agent) ho (hc agent)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons] at room
    by_cases fit : target ≤ cachedMass mode (cache agent) g
    · let cut := Value[a, EqualPieces.nextCut agent mode target g (cache agent)]
      let updated := Value[a, cut.refreshRows (List.finRange n) cache]
      obtain ⟨both, keeps⟩ := refreshed_rows a cut cache hc
      have pre : mass cut.prefix = target := cut_value a agent mode target _ ho
          (hc agent) ht.le (eq ▸ fit)
      have sum := cuttingValue_add (a.valFuns agent) mode cut ho
      obtain ⟨s, rows, he, ok, saved⟩ := collect_spec mode target ht k (cut.suffix :: gs) updated
        (List.forall_mem_cons.mpr ⟨cut.ordered_suffix ho, tailOrd⟩)
        (fun i ↦ List.forall_mem_cons.mpr ⟨(both i).2, fun d hd ↦
          keeps i d (tailCache i d hd)⟩)
        (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
            dsimp only [mass] at pre
            linarith)
      refine ⟨.take cut s, rows, ?_, ⟨List.forall_mem_cons.mpr ⟨pre, ok.value⟩, ?_⟩,
        fun i ds h ↦ saved i ds (keeps i ds h)⟩
      · simp only [collect, fit, ↓reduceIte, Prog.eval_bind]
        dsimp only [updated, cut] at he
        simp [he, cut]
      · intro i p hp
        obtain rfl | hm := List.mem_cons.mp hp
        · exact saved i _ ((both i).1)
        · exact ok.cached i p hm
    · obtain ⟨s, rows, he, ok, saved⟩ :=
        collect_spec mode target ht (k + 1) gs cache tailOrd tailCache
        (by rw [eq] at fit; push_cast; linarith)
      exact ⟨.skip g s, rows, by simp [collect, fit, he],
        ok.skip a agent (fun i ↦ saved i _ (hc i)), saved⟩
termination_by (k, gs.length)

private theorem nonempty_of_cuttingValue_pos (v : ValFunction UnitI) (mode : Bool)
    (p : List Component) (hp : 0 < cuttingValue v mode p) : (carrier p).Nonempty := by
  by_contra! empty
  cases mode with
  | false => simp [cuttingValue, empty] at hp
  | true =>
    simp [cuttingValue, physicalLength_eq_zero_of_carrier_eq_empty empty] at hp

/-- All information needed to give the candidate intervals to SubCore and to continue
tracking the remaining cake after SubCore returns. -/
public structure IsPreparation {cs : List Component} (total : ℝ) (cache : Fin n → Component → ℝ)
    {gs : List (List Component)} (s : Selection gs n) (rows : Fin n → Component → ℝ) : Prop where
  ordered : ∀ p ∈ s.pieces, Ordered p
  connected : ∀ p ∈ s.pieces, IsConnected (carrier p)
  disjoint : s.pieces.Pairwise (fun p q ↦ Disjoint (carrier p) (carrier q))
  value : ∀ p ∈ s.pieces, ((a.valFuns agent).val : Measure UnitI).real (carrier p) = total / (3 * n)
  effectiveValue : ∀ p ∈ s.pieces, cuttingValue (a.valFuns agent) (decide (total = 0)) p =
    targetShare n cs total
  cached : ∀ i p, p ∈ s.pieces ++ s.unused → CacheCorrect (a.valFuns i) (rows i) p
  preserves : ∀ i ds, CacheCorrect (a.valFuns i) (cache i) ds →
    CacheCorrect (a.valFuns i) (rows i) ds


/-- An agent with no holding can produce all `n` candidates when each held piece is worth
at most the target. Each candidate is a connected portion of a single free gap. Its value
in the agent's original measure is exactly one third of a proportional share. -/
public theorem candidates_spec {cs : List Component} (h : Holdings cs)
    (cache : Fin n → Component → ℝ)
    (total : ℝ) (recorded : total = ((a.valFuns agent).val : Measure UnitI).real (carrier cs))
    (ho : Ordered cs) (hc : OrdConnected (carrier cs)) (length_pos : total = 0 →
      0 < physicalLength cs)
    (cached : ∀ i g, g ∈ h.gaps → CacheCorrect (a.valFuns i) (cache i) g)
    (holders : h.held.length < n) (small : ∀ p ∈ h.held,
      cuttingValue (a.valFuns agent) (decide (total = 0)) p ≤ targetShare n cs total) :
    ∃ s rows, Value[a, candidates agent h total cache] = some (s, rows) ∧
      IsPreparation a agent (cs := cs) total cache s rows := by
  let mode := decide (total = 0)
  let mass := cuttingValue (a.valFuns agent) mode
  let t := targetShare n cs total
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt agent.isLt
  have positive : 0 < t := by
    apply div_pos _ (by positivity : 0 < 3 * (n : ℝ))
    by_cases hz : total = 0
    · simpa [hz] using length_pos hz
    · simpa [hz] using lt_of_le_of_ne (recorded ▸ measureReal_nonneg) (Ne.symm hz)
  have totalMass : mass cs = (3 * n) * t := by
    dsimp [mass, mode, cuttingValue, t, targetShare]
    rw [mul_div_cancel₀ _ (by positivity)]
    split <;> simp_all
  have all := h.sum_gaps_add_held ho mass (fun cut ↦ cuttingValue_add _ _ cut)
  have heldMass : (h.held.map mass).sum ≤ h.held.length * t := by
    simpa using (h.held.map mass).sum_le_length_nsmul t (by simpa using small)
  have room : ((n : ℝ) + h.gaps.length) * t ≤ (h.gaps.map mass).sum := by
    have count : (h.held.length : ℝ) + 1 ≤ n := by exact_mod_cast holders
    rw [Holdings.length_gaps, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr count) positive.le]
  obtain ⟨gaps, sep⟩ := h.gaps_spec ho hc
  obtain ⟨s, rows, he, ok, saved⟩ := collect_spec a agent mode t positive n h.gaps cache
    (fun g hg ↦ (gaps g hg).1) cached room
  obtain ⟨good, dis⟩ := s.pieces_spec gaps sep
  refine ⟨s, rows, he, fun p hp ↦ (good p hp).1, fun p hp ↦
    ⟨nonempty_of_cuttingValue_pos _ _ _ ((ok.value p hp).symm ▸ positive),
      (isPreconnected_iff_ordConnected (α := ↥unitInterval)).mpr (good p hp).2⟩,
    dis, ?_, ok.value, ok.cached, saved⟩
  intro p hp
  by_cases hz : total = 0
  · obtain ⟨g, hg, sub⟩ := s.piece_subset_gap hp
    simpa [hz] using measureReal_mono_null (sub.trans (h.gap_subset hg)) (recorded.symm.trans hz)
  · simpa [mode, cuttingValue, t, targetShare, hz] using ok.value p hp

end EnvyFreeCake.ConnectedPieces
