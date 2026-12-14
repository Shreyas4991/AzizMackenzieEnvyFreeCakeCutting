/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Residue.SplitPrefix
import all Envyfreecakecutting.Residue.Program

/-!
# Keeping interval values correct after a cut

A cache records one agent's value for each interval of leftover cake. Initializing it costs one
evaluation per interval. A cut between intervals preserves the cache. A cut inside an interval
needs just one new evaluation because the values of the two parts add up to the stored value.
-/

namespace EnvyFreeCake.Residue

open Algolean.Algorithms MeasureTheory Set

variable {α : Type}

variable (a : AllocInstance α UnitI) (agent : α)

public theorem cacheCorrect_initCache (cs : List Component) :
    CacheCorrect (a.valFuns agent) Value[a, initCache agent cs] cs := by
  classical
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [initCache, Prog.eval_bind, Prog.eval_pure, Prog.eval_lift, evalQuery_eval]
    rw [cacheCorrect_iff]
    intro d hd
    by_cases h : d = c
    · simp [h]
    · rw [Function.update_of_ne h]
      exact cacheCorrect_iff.mp ih d (List.mem_cons.mp hd |>.resolve_left h)

@[simp] public theorem time_initCache (cs : List Component) :
    Complexity[a, initCache agent cs] = ⟨cs.length, 0⟩ := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [initCache, Prog.time_bind, Prog.time_lift, Prog.time_pure, add_zero, ih]
    ext <;> simp [RobertsonWebbModel, Nat.add_comm]

public theorem cacheCorrect_initRows [DecidableEq α] (agents : List α) (cs : List Component)
    (hi : agent ∈ agents) : CacheCorrect (a.valFuns agent) (Value[a,
      initRows agents cs] agent) cs := by
  induction agents with
  | nil => simp at hi
  | cons i rest ih =>
    by_cases h : agent = i
    · simpa [initRows, h] using cacheCorrect_initCache a i cs
    · simpa [initRows, h] using ih ((List.mem_cons.mp hi).resolve_left h)

@[simp] public theorem time_initRows [DecidableEq α] (agents : List α) (cs : List Component) :
    Complexity[a, initRows agents cs] = ⟨agents.length * cs.length, 0⟩ := by
  induction agents with
  | nil => ext <;> simp [initRows]
  | cons i rest ih => ext <;> simp [initRows, ih, Nat.succ_mul, Nat.add_comm]

namespace PrefixCut

variable {cs : List Component} (k : PrefixCut cs) (cache : Component → ℝ)

private theorem refreshCache_correct_at [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (hc : CacheCorrect (a.valFuns agent) cache cs) (d : Component)
    (hd : cache d = intervalValue (a.valFuns agent) d.left d.right ∨ d ∈ k.prefix ++ k.suffix) :
    Value[a, k.refreshCache agent cache] d =
      intervalValue (a.valFuns agent) d.left d.right := by
  classical
  induction k with
  | start =>
    exact hd.elim id fun h ↦ cacheCorrect_iff.mp hc d (by simpa using h)
  | skip c k ih =>
    obtain ⟨hh, ht⟩ := cacheCorrect_cons.mp hc
    apply ih ht
    simp only [prefix_skip, suffix_skip, List.cons_append, List.mem_cons] at hd
    grind only
  | split c cs z =>
    obtain ⟨hh, ht⟩ := cacheCorrect_cons.mp hc
    simp only [refreshCache, Prog.eval_bind, Prog.eval_pure, Prog.eval_lift, evalQuery_eval,
      Function.Embedding.refl_apply]
    by_cases hl : d = c.take z
    · simp [hl]
    rw [Function.update_of_ne hl]
    by_cases hr : d = c.drop z
    · simp only [hr, Function.update_self, Component.drop_left, Component.drop_right, hh]
      linarith [intervalValue_add_intervalValue (a.valFuns agent) z.property.1 z.property.2]
    rw [Function.update_of_ne hr]
    exact hd.elim id fun h ↦ cacheCorrect_iff.mp ht d (by simpa [hl, hr] using h)

/-- The refreshed row is valid on both outputs, so each can be split again. -/
public theorem cacheCorrect_refreshCache
    [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (hc : CacheCorrect (a.valFuns agent) cache cs) :
    CacheCorrect (a.valFuns agent) Value[a, k.refreshCache agent cache]
      (k.prefix ++ k.suffix) :=
  cacheCorrect_iff.mpr fun d hd ↦ refreshCache_correct_at a agent k cache hc d (Or.inr hd)

/-- Subdividing one component preserves every already correct entry of the cache. -/
public theorem cacheCorrect_refreshCache_of_cacheCorrect
    [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (hc : CacheCorrect (a.valFuns agent) cache cs) {ds : List Component}
    (hd : CacheCorrect (a.valFuns agent) cache ds) :
    CacheCorrect (a.valFuns agent) Value[a, k.refreshCache agent cache] ds :=
  cacheCorrect_iff.mpr fun d h ↦ refreshCache_correct_at a agent k cache hc d
    (Or.inl (cacheCorrect_iff.mp hd d h))

@[simp] public theorem time_refreshCache :
    Complexity[a, k.refreshCache agent cache] =
      ⟨if k.hasSplit then 1 else 0, 0⟩ := by
  induction k with
  | start => simp [refreshCache]; rfl
  | skip c k ih => simpa only [refreshCache, hasSplit_skip] using ih
  | split c cs z =>
    simp [refreshCache, RobertsonWebbModel]

section Rows

variable [DecidableEq α] (agents : List α)
    (cache : α → Component → ℝ) {cs : List Component}

public theorem eval_refreshRows (cut : PrefixCut cs) (i : α) :
    Value[a, refreshRows cut agents cache] i =
      if i ∈ agents then Value[a, cut.refreshCache i (cache i)] else cache i := by
  induction agents with
  | nil => simp [refreshRows]
  | cons j js ih =>
    by_cases h : i = j
    · subst j
      simp [refreshRows]
    · simp [refreshRows, h, ih]

public theorem time_refreshRows (cut : PrefixCut cs) :
    Complexity[a, refreshRows cut agents cache] =
      ⟨if cut.hasSplit then agents.length else 0, 0⟩ := by
  induction agents with
  | nil => simp [refreshRows]; rfl
  | cons i agents ih =>
    simp only [refreshRows, Prog.time_bind, Prog.time_pure, add_zero,
      PrefixCut.time_refreshCache, ih]
    cases cut.hasSplit <;> ext <;> simp [Nat.add_comm]

end Rows

end PrefixCut
@[simp] public theorem replay_eval_initRows (tape : List UnitI)
    [DecidableEq α] (agents : List α) (cs : List Component) :
    Value[a, tape, initRows agents cs] = Value[a, initRows agents cs] :=
  Replay.eval_of_no_marks _ _ _ (by rw [time_initRows])

@[simp] public theorem replay_time_initRows (tape : List UnitI)
    [DecidableEq α] (agents : List α) (cs : List Component) :
    Complexity[a, tape, initRows agents cs] = Complexity[a, initRows agents cs] :=
  Replay.time_of_no_marks _ _ _ (by rw [time_initRows])

@[simp] public theorem PrefixCut.replay_eval_refreshCache (tape : List UnitI)
    {cs} (k : PrefixCut cs) (cache : Component → ℝ) :
    Value[a, tape, k.refreshCache agent cache] = Value[a, k.refreshCache agent cache] :=
  Replay.eval_of_no_marks _ _ _ (by rw [PrefixCut.time_refreshCache])

@[simp] public theorem PrefixCut.replay_time_refreshCache (tape : List UnitI)
    {cs} (k : PrefixCut cs) (cache : Component → ℝ) :
    Complexity[a, tape, k.refreshCache agent cache] = Complexity[a, k.refreshCache agent cache] :=
  Replay.time_of_no_marks _ _ _ (by rw [PrefixCut.time_refreshCache])

@[simp] public theorem PrefixCut.replay_eval_refreshRows (tape : List UnitI)
    [DecidableEq α] {cs} (k : PrefixCut cs) (agents : List α)
    (cache : α → Component → ℝ) :
    Value[a, tape, PrefixCut.refreshRows k agents cache] =
      Value[a, PrefixCut.refreshRows k agents cache] :=
  Replay.eval_of_no_marks _ _ _ (by rw [PrefixCut.time_refreshRows])

@[simp] public theorem PrefixCut.replay_time_refreshRows (tape : List UnitI)
    [DecidableEq α] {cs} (k : PrefixCut cs) (agents : List α)
    (cache : α → Component → ℝ) :
    Complexity[a, tape, PrefixCut.refreshRows k agents cache] =
      Complexity[a, PrefixCut.refreshRows k agents cache] :=
  Replay.time_of_no_marks _ _ _ (by rw [PrefixCut.time_refreshRows])

@[simp] public theorem replay_eval_initCache (tape : List UnitI) (cs : List Component) :
    Value[a, tape, initCache agent cs] = Value[a, initCache agent cs] :=
  Replay.eval_of_no_marks _ _ _ (by rw [time_initCache])

@[simp] public theorem replay_time_initCache (tape : List UnitI) (cs : List Component) :
    Complexity[a, tape, initCache agent cs] = Complexity[a, initCache agent cs] :=
  Replay.time_of_no_marks _ _ _ (by rw [time_initCache])

end EnvyFreeCake.Residue
