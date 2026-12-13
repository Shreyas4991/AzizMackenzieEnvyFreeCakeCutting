/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Main.Completion
import Envyfreecakecutting.Residue.Cache
import all Envyfreecakecutting.Main.Program
import all Envyfreecakecutting.Main.Groups
import all Envyfreecakecutting.Main.Completion

/-!
# Correctness of recursive Main

One participant receives everything. With two participants, Core gives both a whole
piece. For larger groups, every recursive call has fewer participants, including the
calls that divide pools of strips inside GoLeft. The final shares partition the cake.
-/

namespace EnvyFreeCake

open Algolean.Algorithms MeasureTheory Allocation Extraction Residue Set

/-- With two participants Core awards both labels whole, even on zero-valued cake. -/
public theorem Core.IsAllocation.complete_two {a : AllocInstance (Fin 2) UnitI} {cs}
    {r : Core.Result 2} (h : Core.IsAllocation a 0 cs r) :
    FairPartition a.valFuns r.allocation ∅ (carrier cs) := by
  obtain ⟨i, ne, whole⟩ := h.otherWhole (by decide)
  have full (j : Fin 2) : r.allocation.alloc j = carrier (r.pieces (r.award j).label) := by
    rcases show j = 0 ∨ j = i by omega with rfl | rfl
    · exact h.cutterWhole
    · exact whole
  refine ⟨⟨h.disjoint, by simp, ?_⟩, h.envyFree⟩
  rw [union_empty, ← h.partition.covers, ← h.labels.surjective.iUnion_comp
    (fun l ↦ carrier (r.pieces l))]
  exact iUnion_congr full

namespace Main

variable {α : Type} {n : ℕ} (a : AllocInstance α UnitI)
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

private theorem alone_spec (v : Fin 1 → ValFunction UnitI) (cs : List Component) :
    FairPartition v (alone cs) ∅ (carrier cs) := by
  refine ⟨⟨?_, by simp, by simp [alone, iUnion_const]⟩, fun _ _ ↦ le_rfl⟩
  intro i j ne
  exact (ne (Subsingleton.elim _ _)).elim

private theorem two_spec (embed : Fin 2 ↪ α) (p : Piece 2)
    (valid : p.Valid (restrict a embed)) :
    FairPartition (restrict a embed).valFuns Value[a, divide embed p] ∅ (carrier p.components) := by
  obtain ⟨r, hr, spec⟩ := Core.run_spec (restrict a embed) 0 p.cache p.components
    valid.ordered valid.cached
  rw [divide, Prog.eval_bind, (Core.run_embed a embed ..).1, hr]
  exact spec.complete_two

/-- Divide any cached piece among the listed participants using only original-agent queries. -/
public theorem divide_spec (hn : 0 < n) (embed : Fin n ↪ α) (p : Piece n)
    (valid : p.Valid (restrict a embed)) :
    FairPartition (restrict a embed).valFuns Value[a, divide embed p] ∅ (carrier p.components) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [divide, Prog.eval_pure]
      exact alone_spec ..
    | 2 => exact two_spec a embed p valid
    | k + 3 =>
      rw [divide]
      apply finish_spec (by omega) _ valid
      apply share_correct
      exact fun m lt pos e q hq ↦ ih m lt pos e q hq

variable (n : ℕ) [NeZero n] (a : AllocInstance (Fin n) UnitI)
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

/-- Main starts with one interval and produces a complete envy-free partition. -/
public theorem run_spec :
    FairPartition a.valFuns Value[a, run n] ∅ Set.univ := by
  by_cases one : n = 1
  · subst n
    simpa [run, alone] using alone_spec a.valFuns [Component.whole]
  let rows := Value[a, initRows (List.finRange n) [Component.whole]]
  have valid : Piece.Valid a ⟨[Component.whole], rows⟩ :=
    ⟨by simp, fun i ↦ cacheCorrect_initRows a i _ _ (List.mem_finRange i)⟩
  have spec := divide_spec a (NeZero.pos n) (Function.Embedding.refl _)
    ⟨[Component.whole], rows⟩ (by simpa using valid)
  simpa [run, one, rows] using spec

public theorem isComplete_run : Value[a, run n].IsComplete := by
  intro x
  have cover := (run_spec n a).covers
  rw [union_empty] at cover
  exact mem_iUnion.mp (cover.symm ▸ mem_univ x)

public theorem pairwiseDisjoint_run :
    Pairwise fun i j ↦ Disjoint (Value[a, run n].alloc i) (Value[a, run n].alloc j) :=
  (run_spec n a).disjoint

public theorem ef_run : EF ⟨Value[a, run n], a.valFuns⟩ := (run_spec n a).fair

end Main
end EnvyFreeCake
