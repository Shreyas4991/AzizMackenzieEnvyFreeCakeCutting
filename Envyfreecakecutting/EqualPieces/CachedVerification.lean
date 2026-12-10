/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.EqualPieces.CachedProgram
public import Envyfreecakecutting.EqualPieces.Verification
import all Envyfreecakecutting.EqualPieces.CachedProgram
import all Envyfreecakecutting.EqualPieces.Verification
import all Envyfreecakecutting.EqualPieces.Program

/-!
# Equal pieces and their cached values

Updating every observer's row gives the same pieces as the cutter's ordinary equal division.
Every row stays correct on the pieces already set aside and on the cake still to divide.
Each cut costs at most one mark and one evaluation per observer.
-/

namespace EnvyFreeCake.EqualPieces

open Algolean.Algorithms MeasureTheory Residue

variable {α : Type} [DecidableEq α] (a : AllocInstance α UnitI) (agent : α) (observers : List α)

private theorem pieces_divideWithCache (ha : agent ∈ observers) (mode : Bool) (share : ℝ) (k : ℕ)
    (cs : List Component) (cache : α → Component → ℝ) (row : Component → ℝ)
    (hr : mode = false → row = cache agent) :
    (Value[a, divideWithCache agent observers mode share k cs cache]).1 =
      Value[a, divide (if mode then lengthStep share else valueStep agent share) k cs row] := by
  induction k generalizing cs cache row with
  | zero => rfl
  | succ k ih =>
    rw [eval_divide_succ]
    cases mode with
    | true =>
      simp only [divideWithCache,nextCut,ite_true,lengthStep,Prog.eval_bind,Prog.eval_pure]
      exact congrArg (Fin.cons _) (ih _ _ _ (by simp))
    | false =>
      obtain rfl := hr rfl
      simp only [divideWithCache,nextCut,Bool.false_eq_true,ite_false,valueStep,
        Prog.eval_bind,Prog.eval_pure]
      apply congrArg (Fin.cons _)
      apply ih
      simp [PrefixCut.eval_refreshRows,ha]

/-- The extra row updates preserve the actual output of equal division. -/
public theorem pieces_equalPiecesWithCache (ha : agent ∈ observers) (cache : α → Component → ℝ)
    (cs : List Component) (n : ℕ) (hn : 0 < n) :
    (Value[a, equalPiecesWithCache agent observers cache cs n hn]).1 =
      Value[a, equalPieces agent (cache agent) cs n hn] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [equalPiecesWithCache,equalPieces]
  split
  · exact pieces_divideWithCache a agent observers ha true _ _ _ _ _ (by simp)
  · exact pieces_divideWithCache a agent observers ha false _ _ _ _ _ (fun _ ↦ rfl)

private theorem cache_divideWithCache (mode : Bool) (share : ℝ) (k : ℕ)
    (cs : List Component) (cache : α → Component → ℝ) (i : α) (hi : i ∈ observers)
    [NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (hc : CacheCorrect (a.valFuns i) (cache i) cs) :
    let result := Value[a, divideWithCache agent observers mode share k cs cache]
    (∀ l, CacheCorrect (a.valFuns i) (result.2 i) (result.1 l)) ∧
      ∀ ds, CacheCorrect (a.valFuns i) (cache i) ds →
        CacheCorrect (a.valFuns i) (result.2 i) ds := by
  induction k generalizing cs cache with
  | zero => exact ⟨fun _ ↦ hc,fun _ h ↦ h⟩
  | succ k ih =>
    let cut := Value[a, nextCut agent mode share cs (cache agent)]
    let updated := Value[a, cut.refreshRows observers cache]
    have row : updated i = Value[a, cut.refreshCache i (cache i)] := by
      simp [updated,PrefixCut.eval_refreshRows,hi]
    have both := cacheCorrect_append.mp (cut.cacheCorrect_refreshCache a i (cache i) hc)
    obtain ⟨pieces,keeps⟩ := ih cut.suffix updated (row ▸ both.2)
    simp only [divideWithCache,Prog.eval_bind,Prog.eval_pure]
    constructor
    · exact Fin.forall_fin_succ.mpr ⟨keeps _ (row ▸ both.1),pieces⟩
    · exact fun ds hd ↦ keeps ds (row ▸ cut.cacheCorrect_refreshCache_of_cacheCorrect a i
        (cache i) hc hd)

/-- A correct row on the incoming residue is correct on each returned piece. -/
public theorem cacheCorrect_equalPiecesWithCache (cache : α → Component → ℝ) (cs : List Component)
    (n : ℕ) (hn : 0 < n) (i : α) (hi : i ∈ observers)
    [NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (hc : CacheCorrect (a.valFuns i) (cache i) cs) :
    let result := Value[a, equalPiecesWithCache agent observers cache cs n hn]
    ∀ l, CacheCorrect (a.valFuns i) (result.2 i) (result.1 l) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [equalPiecesWithCache]
  split <;> exact (cache_divideWithCache a agent observers _ _ k cs cache i hi hc).1

private theorem time_divideWithCache (mode : Bool) (share : ℝ) (k : ℕ) (cs : List Component)
    (cache : α → Component → ℝ) :
    Complexity[a, divideWithCache agent observers mode share k cs cache] ≤
      ⟨observers.length * k,k⟩ := by
  induction k generalizing cs cache with
  | zero => simp [divideWithCache]
  | succ k ih =>
    have step : Complexity[a, nextCut agent mode share cs (cache agent)] ≤ ⟨0,1⟩ := by
      cases mode
      · exact time_splitPrefix_le ..
      · exact ⟨le_rfl, Nat.zero_le _⟩
    let cut := Value[a, nextCut agent mode share cs (cache agent)]
    have rows : Complexity[a, cut.refreshRows observers cache] ≤ ⟨observers.length,0⟩ := by
      rw [PrefixCut.time_refreshRows]
      split
      · exact le_rfl
      · exact ⟨Nat.zero_le _,le_rfl⟩
    have tail := ih cut.suffix Value[a, cut.refreshRows observers cache]
    simp only [divideWithCache,Prog.time_bind,Prog.time_pure,add_zero]
    constructor
    · simpa [Nat.mul_succ,Nat.add_comm] using Nat.add_le_add step.1 (Nat.add_le_add rows.1 tail.1)
    · simpa [Nat.add_comm] using Nat.add_le_add step.2 (Nat.add_le_add rows.2 tail.2)

/-- The bound includes the row updates even when a zero-value cutter divides by length. -/
public theorem time_equalPiecesWithCache (cache : α → Component → ℝ) (cs : List Component)
    (n : ℕ) (hn : 0 < n) : Complexity[a, equalPiecesWithCache agent observers cache cs n hn] ≤
      ⟨observers.length * (n - 1),n - 1⟩ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [equalPiecesWithCache]
  split <;> exact time_divideWithCache a agent observers _ _ k cs cache

end EnvyFreeCake.EqualPieces
