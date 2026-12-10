/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Recursive.Advance
import all Envyfreecakecutting.SubCore.Recursive.Advance
import all Envyfreecakecutting.SubCore.Recursive.Contest
import all Envyfreecakecutting.SubCore.Recursive.Margins
import all Envyfreecakecutting.SubCore.Recursive.Round
import all Envyfreecakecutting.SubCore.Recursive.Benchmarks
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History

/-!
# What an agent can take if they win no piece

The agent with the rightmost mark on a contested piece leads on that piece. An agent who leads
on none still has a free piece worth at least their inherited minimum value. The proof shows
that if their favorite free piece fell short, they would have the rightmost mark on a contested
piece.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {a : AllocInstance α UnitI} {observers : Finset α} {pieces : ι → List Component}
variable {s t : History α ι} {players holders : List α} {agent : α} {ms : List (Entry ι)}
variable {r : Result α ι} {b : α → SymbolicValue} {marks : List (α × Entry ι)}

private noncomputable abbrev leaders (cs : List (Entry ι)) (marks : List (α × Entry ι)) :=
  cs.filterMap (rightmost marks)

public theorem atDepth_le_atDepth_of_le {x y : SymbolicValue} {d n : ℕ}
    (hx : (ofLex x).2.length ≤ d) (hy : (ofLex y).2.length ≤ d) (hd : d ≤ n)
    (h : atDepth d x ≤ atDepth d y) : atDepth n x ≤ atDepth n y := by
  rw [← atDepth_atDepth hx hd, ← atDepth_atDepth hy hd]
  exact atDepth_le_atDepth ((length_atDepth hx).trans (length_atDepth hy).symm) h _

/-- Claim 7. An agent absent from the rightmost trims attains its inherited benchmark
on its favorite free piece. This holds for nested calls with positive benchmarks. -/
private theorem outside_attains {cs fs : List (Entry ι)} (partition : ∀ m ∈ ms, m ∈ cs ∨ m ∈ fs)
    (freeSub : fs ⊆ ms)
    (all : ∀ m ∈ ms, s.IsMargin m) (hm : ∀ m ∈ fs, s.IsMargin m)
    (observed : ∀ i ∈ players, i ∈ observers) (free_ne : fs ≠ [])
    (valid : s.Valid a observers pieces) (next : t.Valid a observers pieces)
      (safe : s.Feasible players ms b)
    (h : MarksFor (target s fs b) (tasksFor players cs) s t marks)
    {i : α} (hi : i ∈ players) (outside : (leaders cs marks).lookup i = none) {f : Entry ι}
    (hf : s.favorite i fs = some f) :
    atDepth s.depth (b i) ≤ s.value f i := by
  by_contra! less
  obtain ⟨len, hsafe⟩ := safe i hi
  obtain ⟨hfmem,hbest⟩ := favorite_spec hf
  have goalEq : target s fs b i = atDepth s.depth (b i) := by simp [target,hf,less.le]
  rcases hsafe with every | ⟨e,he,⟨m,hin,hw⟩,high,small⟩
  · exact less.not_ge (every f (freeSub hfmem)).le
  · rcases partition m hin with hcs | hfs
    · have hFits j (hj : j ∈ players) : (ofLex (target s fs b j)).2.length ≤ s.depth := by
        obtain ⟨_,_,_,_,len,_⟩ := target_spec valid hm free_ne j (observed _ hj) (safe _ hj).1
        exact len.le
      have depth i' (h' : i' ∈ players) := valid.valued.depth_margin he (observed _ h')
      have wins := h.wins_protected next observed hi hcs (h.frame.margin he)
          (h.frame.margin (all m hin)) hw
        (by
          rw [goalEq, atDepth_atDepth len h.frame.depth]
          exact h.frame.benchmark_lt he (depth i hi) len high)
        (by
          intro j hj ne
          apply h.frame.lt_benchmark he (depth j hj) (hFits j hj)
          obtain ⟨g,hg,_,eq,hlen,_⟩ := target_spec valid hm free_ne j (observed _ hj) (safe _ hj).1
          rw [← hlen,atDepth_length,eq]
          exact (small j hj ne).trans_le (le_max_left ..))
      obtain ⟨d,hd⟩ := wins
      have member : (i,d) ∈ leaders cs marks := List.mem_filterMap.mpr ⟨m,hcs,hd⟩
      simpa using List.lookup_eq_none_iff.mp outside _ member
    · exact (high.trans_le ((valid.valued.value_le_of_within valid.keys he (hm _ hfs) hw
        (observed _ hi)).trans
        (hbest _ hfs))).not_gt less

end EnvyFreeCake.SubCore.Recursive
