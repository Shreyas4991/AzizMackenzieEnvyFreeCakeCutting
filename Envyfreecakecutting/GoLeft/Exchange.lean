/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.List.FinRange

/-!
# Finding a cycle of exchanges

Follow each holder to the agent who may take their family of pieces. A holder whose family
has already been offered to everyone may give it to any agent. Direct such holders back to
one unfinished holder. Some cycle then contains an unfinished holder, even when that cycle
consists of a single agent keeping their piece.
-/

namespace EnvyFreeCake.GoLeft

open Function

variable {n : ℕ}

/-- The first positive return time, searched only up to the number of holders. -/
private def period? (f : Fin n → Fin n) (i : Fin n) : Option ℕ :=
  (List.range' 1 n).find? fun k ↦ f^[k] i == i

/-- The ordered list of holders on a cycle, beginning at the chosen unfinished holder. -/
private def orbit (f : Fin n → Fin n) (i : Fin n) : List (Fin n) :=
  (List.range ((period? f i).getD 0)).map fun k ↦ f^[k] i

/-- A cycle exchange and the unfinished holder selected on it. The permutation maps the
old holder to the new holder of the same family. -/
public structure Exchange (n : ℕ) where
  focus : Fin n
  giveTo : Equiv.Perm (Fin n)

/-- Choose an unfinished holder on a cycle and rotate the families on that cycle. -/
public def exchange (unfinished : Fin n → Bool) (next : Fin n → Fin n) :
    Option (Exchange n) := do
  let root ← (List.finRange n).find? unfinished
  let f i := if unfinished i then next i else root
  let focus ← (List.finRange n).find? fun i ↦ unfinished i &&
    (period? f i).isSome
  return ⟨focus, (orbit f focus).formPerm⟩

private theorem exists_periodic (f : Fin n → Fin n) (root : Fin n) :
    ∃ i, i ∈ periodicPts f := by
  obtain ⟨m, k, eq, ne⟩ : ∃ m k, f^[m] root = f^[k] root ∧ m ≠ k := by
    simpa [Injective] using not_injective_infinite_finite (f^[·] root)
  wlog lt : m < k generalizing m k
  · exact this k m eq.symm ne.symm (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)
  refine ⟨f^[m] root, mk_mem_periodicPts (Nat.sub_pos_of_lt lt) ?_⟩
  change f^[k - m] (f^[m] root) = f^[m] root
  rw [← iterate_add_apply, Nat.sub_add_cancel lt.le]
  exact eq.symm

open Classical in
private theorem period?_eq (f : Fin n → Fin n) (i : Fin n) :
    period? f i = if i ∈ periodicPts f then some (minimalPeriod f i) else none := by
  classical
  split
  · rename_i hi
    have pos := minimalPeriod_pos_of_mem_periodicPts hi
    have bound : minimalPeriod f i ≤ n := by simpa using minimalPeriod_le_card (f := f) (x := i)
    apply List.find?_range'_eq_some.mpr
    refine ⟨by simp, by simp only [List.mem_range'_1]; omega, ?_⟩
    intro k hk lt
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    exact fun eq ↦ lt.not_ge (IsPeriodicPt.minimalPeriod_le hk eq)
  · rename_i hi
    apply List.find?_eq_none.mpr
    intro k hk eq
    simp only [List.mem_range'_1] at hk
    exact hi (mk_mem_periodicPts hk.1 (eq_of_beq eq))

private theorem orbit_eq (f : Fin n → Fin n) (i : Fin n) : orbit f i =
    (List.range (minimalPeriod f i)).map fun k ↦ f^[k] i := by
  classical
  by_cases h : i ∈ periodicPts f <;> simp [orbit, period?_eq, h,
    minimalPeriod_eq_zero_of_notMem_periodicPts]

private theorem orbit_gives {f : Fin n → Fin n} {focus i : Fin n} (hi : i ∈ orbit f focus) :
    (orbit f focus).formPerm i = f i := by
  have nodup : (orbit f focus).Nodup := orbit_eq f focus ▸
    nodup_periodicOrbit (f := f) (x := focus)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
  rw [List.formPerm_apply_getElem _ nodup k hk]
  simp [orbit_eq, iterate_mod_minimalPeriod_eq, iterate_succ_apply']

/-- If any family is unfinished, a cycle is found. The chosen holder gives the family to its
designated agent. Every other unfinished holder either keeps theirs or does the same. -/
public theorem exchange_spec {unfinished : Fin n → Bool} (live : ∃ i, unfinished i = true)
    (next : Fin n → Fin n) :
    ∃ e, exchange unfinished next = some e ∧ unfinished e.focus = true ∧
      e.giveTo e.focus = next e.focus ∧
      ∀ i, unfinished i = true → e.giveTo i = i ∨ e.giveTo i = next i := by
  obtain ⟨root, hr⟩ : ∃ root, (List.finRange n).find? unfinished = some root := by
    cases h : (List.finRange n).find? unfinished with
    | some i => exact ⟨i, rfl⟩
    | none =>
      obtain ⟨i, hi⟩ := live
      exact False.elim (List.find?_eq_none.mp h _ (List.mem_finRange i) hi)
  have hu := List.find?_some hr
  let f i := if unfinished i then next i else root
  obtain ⟨p, hp⟩ := exists_periodic f root
  have ex : ∃ i, unfinished i = true ∧ i ∈ periodicPts f := by
    cases hh : unfinished p with
    | true => exact ⟨p, hh, hp⟩
    | false =>
      refine ⟨root, hu, ?_⟩
      simpa [f, hh] using (bijOn_periodicPts f).mapsTo hp
  let test i := unfinished i && (period? f i).isSome
  have check i : test i = true ↔ unfinished i = true ∧ i ∈ periodicPts f := by
    classical
    by_cases h : i ∈ periodicPts f <;> simp [test, period?_eq, h]
  obtain ⟨focus, hf⟩ : ∃ i, (List.finRange n).find? test = some i := by
    cases h : (List.finRange n).find? test with
    | some i => exact ⟨i, rfl⟩
    | none =>
      obtain ⟨i, hui, hpi⟩ := ex
      exact False.elim (List.find?_eq_none.mp h _ (List.mem_finRange i) ((check i).mpr ⟨hui, hpi⟩))
  obtain ⟨huf, hpf⟩ := (check focus).mp (List.find?_some hf)
  have hm : focus ∈ orbit f focus := orbit_eq f focus ▸ self_mem_periodicOrbit hpf
  refine ⟨⟨focus, (orbit f focus).formPerm⟩, ?_, huf, ?_, ?_⟩
  · simp only [exchange, hr, bind, Option.bind_some]
    change ((List.finRange n).find? test).bind _ = _
    rw [hf]
    rfl
  · simpa [f, huf] using orbit_gives hm
  · intro i hi
    by_cases h : i ∈ orbit f focus
    · exact Or.inr (by simpa [f, hi] using orbit_gives h)
    · exact Or.inl (List.formPerm_apply_of_notMem h)

end EnvyFreeCake.GoLeft
