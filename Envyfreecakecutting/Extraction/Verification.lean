/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Extraction.Program
public import Envyfreecakecutting.Core.Verification
import all Envyfreecakecutting.Extraction.Program
import Envyfreecakecutting.Residue.Cache

/-!
# Values and costs of extraction marks

All strips and the final remainder together partition the original residue. For each marker,
the strips through their own mark are worth exactly their bonus. Only one strip ever needs
a new boundary for each agent.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms MeasureTheory Residue

variable {tape : List UnitI}

variable {n : ℕ} (a : AllocInstance (Fin n) UnitI)
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

/-- The measured values agree with the physical intervals of this piece. -/
public structure Piece.Valid (p : Piece n) : Prop where
  ordered : Ordered p.components
  cached : ∀ i, CacheCorrect (a.valFuns i) (p.cache i) p.components

public theorem Piece.Valid.value_eq {p : Piece n} (h : p.Valid a) (agent : Fin n) :
    p.value agent = ((a.valFuns agent).val : Measure UnitI).real (carrier p.components) :=
  sum_cache_eq_measureReal _ h.ordered (h.cached agent)

variable {a} in
public theorem Piece.Valid.value_nonneg {p : Piece n} (hp : p.Valid a) (agent : Fin n) :
    0 ≤ p.value agent :=
  hp.value_eq a agent ▸ measureReal_nonneg

grind_pattern Piece.Valid.value_nonneg => p.Valid a, p.value agent

variable {a} in
public theorem Piece.Valid.value_mono {p q : Piece n} (hp : p.Valid a) (hq : q.Valid a)
    (sub : carrier p.components ⊆ carrier q.components) (agent : Fin n) :
    p.value agent ≤ q.value agent := by
  rw [hp.value_eq, hq.value_eq]
  exact measureReal_mono sub

/-- The original residue in the order its intervals appear after cutting. -/
public def Marks.components (marks : Marks n) : List Component :=
  match marks with
  | .rest p => p.components
  | .strip _ p tail => p.components ++ tail.components

/-- Every strip has correct recorded values. Each marked prefix, including the value already
passed on the left, has the target value of its marker. -/
public def Marks.Valid (marks : Marks n) (passed target : Fin n → ℝ) : Prop :=
  match marks with
  | .rest p => p.Valid a
  | .strip i p tail => p.Valid a ∧ passed i + p.value i = target i ∧
      tail.Valid (fun j ↦ passed j + p.value j) target

private theorem cut_spec {p : Piece n} (hp : p.Valid a) (agent : Fin n) {t : ℝ}
    (ht : 0 ≤ t) (fits : t ≤ p.value agent) :
    let halves := Value[a, tape, cut agent p t]
    let l := halves.1
    let r := halves.2
    l.Valid a ∧ r.Valid a ∧ Ordered (l.components ++ r.components) ∧
      carrier (l.components ++ r.components) = carrier p.components ∧ l.value agent = t ∧
      ∀ i, l.value i + r.value i = p.value i := by
  let k := Value[a, tape, splitPrefix agent (p.cache agent) p.components t]
  let rows := Value[a, k.refreshRows (List.finRange n) p.cache]
  let l : Piece n := ⟨k.prefix, rows⟩
  let r : Piece n := ⟨k.suffix, rows⟩
  have hc i : CacheCorrect (a.valFuns i) (rows i) (k.prefix ++ k.suffix) := by
    simpa [rows, PrefixCut.eval_refreshRows] using
      k.cacheCorrect_refreshCache a i (p.cache i) (hp.cached i)
  have hl : l.Valid a := ⟨k.ordered_prefix hp.ordered, fun i ↦ (cacheCorrect_append.mp (hc i)).1⟩
  have hr : r.Valid a := ⟨k.ordered_suffix hp.ordered, fun i ↦ (cacheCorrect_append.mp (hc i)).2⟩
  simp only [cut, Replay.eval_bind, Replay.eval_pure, PrefixCut.replay_eval_refreshRows]
  refine ⟨hl, hr, k.ordered_append hp.ordered, ?_, ?_, ?_⟩
  · rw [carrier_append, PrefixCut.carrier_prefix_union_suffix]
  · change l.value agent = t
    rw [hl.value_eq]
    exact measureReal_prefix_splitPrefix a agent _ hp.ordered (hp.cached agent) ht
      (fits.trans_eq (hp.value_eq a agent))
  · intro i
    change l.value i + r.value i = p.value i
    rw [hl.value_eq, hr.value_eq, hp.value_eq]
    exact k.measureReal_prefix_add_suffix hp.ordered _

/-- The agents who marked this award, listed in the physical order of their marks. -/
public def Marks.agents (marks : Marks n) : List (Fin n) :=
  match marks with
  | .rest _ => []
  | .strip i _ tail => i :: tail.agents

/-- Inserting a mark preserves the partition, the recorded totals and all earlier marks. -/
public theorem Marks.insert_spec {marks : Marks n} {passed target : Fin n → ℝ}
    (valid : marks.Valid a passed target) (ordered : Ordered marks.components)
    (agent : Fin n) {t : ℝ} (nonneg : 0 ≤ t) (fits : t ≤ marks.total agent)
    (goal : passed agent + t = target agent) :
    let next := Value[a, tape, marks.insert agent t]
    next.Valid a passed target ∧ Ordered next.components ∧
      carrier next.components = carrier marks.components ∧ next.total = marks.total ∧
      next.agents.Perm (agent :: marks.agents) := by
  induction marks generalizing passed t with
  | rest p =>
    obtain ⟨hl, hr, ho, hc, hv, hs⟩ := cut_spec a valid agent nonneg fits
    simp only [insert, Replay.eval_bind, Replay.eval_pure, Valid, components, total, agents]
    exact ⟨⟨hl, (congrArg (passed agent + ·) hv).trans goal, hr⟩, ho, hc, funext hs, .refl _⟩
  | strip owner p tail ih =>
    obtain ⟨hp, hold, htail⟩ := valid
    obtain ⟨ho, hot, before⟩ := ordered_append_iff.mp ordered
    simp only [insert, total, components, agents]
    split
    · rename_i h
      obtain ⟨hl, hr, hor, hc, hv, hs⟩ := cut_spec a hp agent nonneg h
      simp only [Replay.eval_bind, Replay.eval_pure, Valid, components, agents, total]
      have shift i := hs i
      simp only [← List.append_assoc, carrier_append] at hc ⊢
      refine ⟨⟨hl, (congrArg (passed agent + ·) hv).trans goal, hr, ?_, ?_⟩, ?_,
        by rw [hc], ?_, .refl _⟩
      · simpa only [add_assoc, shift] using hold
      · simpa only [add_assoc, shift] using htail
      · apply ordered_append_iff.mpr ⟨hor, hot, ?_⟩
        rwa [carrier_append, hc]
      · funext i
        simp only [← add_assoc, shift]
    · rename_i h
      obtain ⟨v, o, c, s, perm⟩ := ih htail hot (t := t - p.value agent)
        (sub_nonneg.mpr (le_of_not_ge h)) (by change t ≤ _ + _ at fits; linarith)
        (by linarith)
      simp only [Replay.eval_bind, Replay.eval_pure, Valid, components, total, agents]
      refine ⟨⟨hp, hold, v⟩, ordered_append_iff.mpr ⟨ho, o, ?_⟩, ?_, ?_, ?_⟩
      · rwa [c]
      · simp only [carrier_append, c]
      · simp only [s]
      · exact (perm.cons owner).trans (.swap ..)

private theorem markAgents_spec (agents : List (Fin n)) (target : Fin n → ℝ)
    {marks : Marks n} (valid : marks.Valid a (fun _ ↦ 0) target)
    (ordered : Ordered marks.components)
    (fits : ∀ i ∈ agents, 0 ≤ target i ∧ target i ≤ marks.total i) :
    let next := Value[a, tape, markAgents agents target marks]
    next.Valid a (fun _ ↦ 0) target ∧ Ordered next.components ∧
      carrier next.components = carrier marks.components ∧ next.total = marks.total ∧
      next.agents.Perm (agents ++ marks.agents) := by
  induction agents generalizing tape marks with
  | nil => simpa [markAgents] using And.intro valid ordered
  | cons i agents ih =>
    obtain ⟨hl, hu⟩ := fits i List.mem_cons_self
    obtain ⟨v, o, c, t, p⟩ := marks.insert_spec (tape := tape) a valid ordered i hl hu (zero_add _)
    obtain ⟨v', o', c', t', p'⟩ := ih (tape := tape.drop Complexity[a, tape, marks.insert i
      (target i)].marks) v o fun j hj ↦ t ▸ fits j (List.mem_cons_of_mem _ hj)
    simp only [markAgents, Replay.eval_bind]
    refine ⟨v', o', c'.trans c, t'.trans t, ?_⟩
    exact (p'.trans (p.append_left agents)).trans List.perm_middle

@[simp, grind =]
public theorem mem_markers {round : Core.Result n} {owner agent : Fin n} {piece : Piece n}
    {fraction : ℝ} : agent ∈ markers round owner piece fraction ↔
      agent ≠ owner ∧ round.bonus agent owner < fraction * piece.value agent := by
  simp [markers]

@[simp] public theorem nodup_markers (round : Core.Result n) (owner : Fin n) (piece : Piece n)
    (fraction : ℝ) : (markers round owner piece fraction).Nodup :=
  List.Nodup.filter _ (by simp [List.nodup_finRange])

/-- Every eligible agent marks once, and their measured prefix equals their saved bonus.
The strips and the leftover cake are ordered, cover the residue, and preserve its value. -/
public theorem markAward_spec {round : Core.Result n} {cutter owner : Fin n} {cs : List Component}
    (snapshot : Core.IsAllocation a cutter cs round) {piece : Piece n} (hp : piece.Valid a)
    {fraction : ℝ} (hf : fraction ≤ 1) :
    let next := Value[a, tape, markAward round owner piece fraction]
    next.Valid a (fun _ ↦ 0) (fun i ↦ round.bonus i owner) ∧ Ordered next.components ∧
      carrier next.components = carrier piece.components ∧ next.total = piece.value ∧
      next.agents.Perm (markers round owner piece fraction) := by
  simpa only [markAward, Marks.components, Marks.total, Marks.agents, List.append_nil] using
    markAgents_spec a (markers round owner piece fraction) (fun i ↦ round.bonus i owner)
      (marks := .rest piece) hp hp.ordered fun i hi ↦
        ⟨snapshot.bonus_nonneg i owner, (mem_markers.mp hi).2.le.trans
          (mul_le_of_le_one_left (hp.value_nonneg i) hf)⟩

omit [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

private theorem time_cut_le (agent : Fin n) (piece : Piece n) (target : ℝ) :
    Complexity[a, tape, cut agent piece target] ≤ ⟨n, 1⟩ := by
  simp only [cut, Replay.time_bind, Replay.time_pure, add_zero, time_splitPrefix,
    PrefixCut.replay_time_refreshRows, PrefixCut.time_refreshRows, List.length_finRange]
  split <;> constructor <;> simp

public theorem Marks.time_insert_le (marks : Marks n) (agent : Fin n) (target : ℝ) :
    Complexity[a, tape, marks.insert agent target] ≤ ⟨n, 1⟩ := by
  induction marks generalizing target with
  | rest p => simpa [insert] using time_cut_le a agent p target
  | strip owner p tail ih =>
    simp only [insert]
    split
    · simpa using time_cut_le a agent p target
    · simpa using ih (target - p.value agent)

private theorem time_markAgents_le (agents : List (Fin n)) (target : Fin n → ℝ) (marks : Marks n) :
    Complexity[a, tape, markAgents agents target marks] ≤ agents.length • (⟨n, 1⟩ : RWCosts) := by
  induction agents generalizing tape marks with
  | nil => simp [markAgents]
  | cons i agents ih =>
    simp only [markAgents, Replay.time_bind, List.length_cons, succ_nsmul']
    have step := marks.time_insert_le (tape := tape) a i (target i)
    have tail := ih (tape := tape.drop Complexity[a, tape, marks.insert i (target i)].marks)
      Value[a, tape, marks.insert i (target i)]
    exact ⟨Nat.add_le_add step.1 tail.1, Nat.add_le_add step.2 tail.2⟩

/-- Each eligible agent needs at most one mark and one evaluation per observer. -/
public theorem time_markAward_le (round : Core.Result n) (owner : Fin n) (piece : Piece n)
    (fraction : ℝ) : Complexity[a, tape, markAward round owner piece fraction] ≤
      (markers round owner piece fraction).length • (⟨n, 1⟩ : RWCosts) :=
  time_markAgents_le a _ _ _

end EnvyFreeCake.Extraction
