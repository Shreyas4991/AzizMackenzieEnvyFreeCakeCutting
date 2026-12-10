/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Allocation

/-!
# Ordering marks when cake values tie

Two cuts can leave the same value of cake on their right. SubCore compares that value first,
then compares a list of rational numbers to break ties. Appending a number can settle a tie
while preserving earlier strict preferences. This lets a new mark rank strictly between its
neighbors even when their physical values agree.
-/

namespace EnvyFreeCake.SubCore.SymbolicValue

/-- Append a least-significant coordinate to an entry or a numerical benchmark. -/
public def extend (x : SymbolicValue) (q : ℚ) : SymbolicValue :=
  toLex ((ofLex x).1, (ofLex x).2 ++ [q])

@[simp] public theorem physical_extend (x : SymbolicValue) (q : ℚ) :
    (ofLex (extend x q)).1 = (ofLex x).1 := by rfl

@[simp] public theorem secondary_extend (x : SymbolicValue) (q : ℚ) :
    (ofLex (extend x q)).2 = (ofLex x).2 ++ [q] := by rfl

public theorem extend_lt_extend {x y : SymbolicValue} (hd : (ofLex x).2.length = (ofLex y).2.length)
    (h : x < y) (p q : ℚ) : extend x p < extend y q := by
  rcases Prod.Lex.lt_iff.mp h with h | ⟨he, h⟩
  · exact Prod.Lex.lt_iff.mpr (Or.inl h)
  · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨he,
      (List.append_lt_append_iff_of_length_eq hd).2 (Or.inl h)⟩)

public theorem extend_le_extend {x y : SymbolicValue} (hd : (ofLex x).2.length = (ofLex y).2.length)
    (h : x ≤ y) (q : ℚ) : extend x q ≤ extend y q := by
  rcases h.lt_or_eq with h | rfl
  · exact (extend_lt_extend hd h q q).le
  · exact le_rfl

public theorem extend_lt_extend_same (x : SymbolicValue) {p q : ℚ} (h : p < q) :
    extend x p < extend x q :=
  Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, List.Lex.append_left _ (List.Lex.rel h) _⟩)

/-- Old entries matching the target are bumped for the marking agent. -/
public noncomputable def refine (entry target : SymbolicValue) : SymbolicValue :=
  extend entry (if entry = target then 1 else 0)

@[simp] public theorem refine_of_ne {x b : SymbolicValue} (h : x ≠ b) :
    x.refine b = x.extend 0 := by simp [refine, h]

@[simp] public theorem physical_refine (x b : SymbolicValue) :
    (ofLex (x.refine b)).1 = (ofLex x).1 := by simp [refine]

@[simp] public theorem length_refine (x b : SymbolicValue) :
    (ofLex (x.refine b)).2.length = (ofLex x).2.length + 1 := by simp [refine]

public theorem extend_lt_refine {target upper : SymbolicValue}
    (hd : (ofLex target).2.length = (ofLex upper).2.length) (h : target ≤ upper) :
    extend target 0 < refine upper target := by
  rcases h.lt_or_eq with h | rfl
  · exact extend_lt_extend hd h _ _
  · simpa [refine] using extend_lt_extend_same target (show (0 : ℚ) < 1 by decide)

/-- Section 3.1.1 uses the coordinatewise midpoint for a spectator indifferent physically
between both endpoints. Otherwise only the final coordinate may need adjustment. -/
public noncomputable def between (lower upper : SymbolicValue) (physical : ℝ) : SymbolicValue :=
  let lo := ofLex lower
  let hi := ofLex upper
  let coords :=
    if physical = hi.1 then
      if physical = lo.1 then (List.zipWith (fun x y : ℚ ↦ (x + y) / 2) lo.2 hi.2) ++ [0]
      else hi.2 ++ [-1]
    else if physical = lo.1 then lo.2 ++ [1]
    else List.replicate (lo.2.length + 1) 0
  toLex (physical, coords)

private theorem midpoint_between {xs ys : List ℚ} (hd : xs.length = ys.length) (h : xs < ys) :
    xs < List.zipWith (fun x y : ℚ ↦ (x + y) / 2) xs ys ∧
      List.zipWith (fun x y : ℚ ↦ (x + y) / 2) xs ys < ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons u us ih =>
    cases ys with
    | nil => simp at hd
    | cons v vs =>
      cases h with
      | rel h => exact ⟨List.Lex.rel (by dsimp; linarith), List.Lex.rel (by dsimp; linarith)⟩
      | cons h =>
        obtain ⟨hl, hu⟩ := ih (by simpa using hd) h
        simp only [List.zipWith_cons_cons, show (u + u) / 2 = u by ring]
        exact ⟨List.Lex.cons hl, List.Lex.cons hu⟩

@[simp] public theorem physical_between (l u : SymbolicValue) (x : ℝ) :
    (ofLex (between l u x)).1 = x := by rfl

public theorem length_between (l u : SymbolicValue) (x : ℝ)
    (hd : (ofLex l).2.length = (ofLex u).2.length) :
    (ofLex (between l u x)).2.length = (ofLex l).2.length + 1 := by
  simp only [between, ofLex_toLex]
  split <;> split <;> simp [hd]

public theorem between_spec {l u : SymbolicValue} (hd : (ofLex l).2.length = (ofLex u).2.length)
    (h : l < u) {x : ℝ} (hl : (ofLex l).1 ≤ x) (hu : x ≤ (ofLex u).1) :
    extend l 0 < between l u x ∧ between l u x < extend u 0 := by
  rcases hl.lt_or_eq with hl | hl <;> rcases hu.lt_or_eq with hu | hu
  · exact ⟨Prod.Lex.lt_iff.mpr (.inl hl), Prod.Lex.lt_iff.mpr (.inl hu)⟩
  · refine ⟨Prod.Lex.lt_iff.mpr (.inl hl), ?_⟩
    simpa [between, extend, hu, (hl.trans_eq hu).ne'] using
      extend_lt_extend_same u (show (-1 : ℚ) < 0 by decide)
  · refine ⟨?_, Prod.Lex.lt_iff.mpr (.inl hu)⟩
    simpa [between, extend, ← hl, (hl.trans_lt hu).ne] using
      extend_lt_extend_same l (show (0 : ℚ) < 1 by decide)
  · have hre := hl.trans hu
    have hc : (ofLex l).2 < (ofLex u).2 :=
      (Prod.Lex.lt_iff.mp h).resolve_left hre.not_lt |>.2
    obtain ⟨hm, hn⟩ := midpoint_between hd hc
    have hh : (List.zipWith (fun x y : ℚ ↦ (x + y) / 2) (ofLex l).2 (ofLex u).2).length =
        (ofLex l).2.length := by simp [List.length_zipWith, hd]
    constructor
    · refine Prod.Lex.lt_iff.mpr (.inr ⟨hl, ?_⟩)
      simpa [between, extend, hu, hre] using
        (List.append_right_lt_iff_of_length_eq [0] hh.symm).2 hm
    · refine Prod.Lex.lt_iff.mpr (.inr ⟨hu, ?_⟩)
      simpa [between, extend, hu, hre] using
        (List.append_right_lt_iff_of_length_eq [0] (hh.trans hd)).2 hn

end EnvyFreeCake.SubCore.SymbolicValue
