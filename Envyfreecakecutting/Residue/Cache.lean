module

public import Envyfreecakecutting.Residue.SplitPrefix
import all Envyfreecakecutting.Residue.Program

/-!
# Query costs of maintaining a residue's value table

One row belongs to one agent. Initialize it once, then retain it between calls. A prefix cut
moves whole components without changing their entries. When it subdivides a component,
one child evaluation and subtraction from the cached parent value determine both new entries.
-/

namespace EnvyFreeCake.Residue

open Algolean.Algorithms MeasureTheory Set Classical

variable {α : Type}

variable (a : AllocInstance α UnitI) (agent : α)

public theorem cacheCorrect_initCache (cs : List Component) :
    CacheCorrect (a.valFuns agent) Value[a, initCache agent cs] cs := by
  induction cs with
  | nil => simp [cacheCorrect_iff]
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

namespace PrefixCut

variable {cs : List Component} (k : PrefixCut cs) (cache : Component → ℝ)

private theorem refreshCache_correct_at [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (hc : CacheCorrect (a.valFuns agent) cache cs) (d : Component)
    (hd : cache d = intervalValue (a.valFuns agent) d.left d.right ∨ d ∈ k.prefix ++ k.suffix) :
    Value[a, k.refreshCache agent cache] d =
      intervalValue (a.valFuns agent) d.left d.right := by
  induction k with
  | start =>
    exact hd.elim id fun h ↦ cacheCorrect_iff.mp hc d (by simpa using h)
  | skip c k ih =>
    obtain ⟨hh, ht⟩ := cacheCorrect_cons.mp hc
    apply ih ht
    simp only [prefix_skip, suffix_skip, List.cons_append, List.mem_cons] at hd
    rcases hd with h | rfl | h
    · exact Or.inl h
    · exact Or.inl hh
    · exact Or.inr h
  | split c cs z =>
    obtain ⟨hh, ht⟩ := cacheCorrect_cons.mp hc
    simp only [refreshCache, Prog.eval_bind, Prog.eval_pure, Prog.eval_lift, evalQuery_eval]
    by_cases hl : d = c.take z
    · simp [hl]
    rw [Function.update_of_ne hl]
    by_cases hr : d = c.drop z
    · simp only [hr, Function.update_self, Component.drop_left, Component.drop_right, hh]
      linarith [intervalValue_add_intervalValue (a.valFuns agent) z.property.1 z.property.2]
    rw [Function.update_of_ne hr]
    exact hd.elim id fun h ↦ cacheCorrect_iff.mp ht d (by simpa [hl, hr] using h)

/-- The refreshed row is valid on both outputs, so each can be split again. -/
public theorem cacheCorrect_refreshCache [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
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

end PrefixCut
end EnvyFreeCake.Residue
