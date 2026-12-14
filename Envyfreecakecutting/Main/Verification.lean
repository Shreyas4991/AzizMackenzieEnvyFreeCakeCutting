/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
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

variable {tape : List UnitI}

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

/-- A fair partition of the whole cake with no residue gives exactly the three
properties required of a final allocation. -/
public theorem Allocation.fairPartition_univ_iff {α X : Type} [MeasurableSpace X]
    {v : α → ValFunction X} {A : Alloc α X} :
    FairPartition v A ∅ univ ↔
      A.IsComplete ∧ (Pairwise fun i j ↦ Disjoint (A.alloc i) (A.alloc j)) ∧ EF ⟨A, v⟩ := by
  constructor
  · intro h
    refine ⟨?_, h.disjoint, h.fair⟩
    simpa [Alloc.IsComplete, Set.eq_univ_iff_forall] using h.covers
  · rintro ⟨cover, disjoint, fair⟩
    refine ⟨⟨disjoint, by simp, ?_⟩, fair⟩
    simpa [Alloc.IsComplete, Set.eq_univ_iff_forall] using cover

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
    FairPartition (restrict a embed).valFuns Value[a, tape, divide
      embed p] ∅ (carrier p.components) := by
  obtain ⟨r, hr, spec⟩ := Core.run_spec (tape := tape) (restrict a embed) 0 p.cache p.components
    valid.ordered valid.cached
  rw [divide, Replay.eval_bind, (Core.run_embed_replay a embed ..).1, hr]
  exact spec.complete_two

/-- Divide any cached piece among the listed participants using only original-agent queries. -/
public theorem divide_replay_spec (hn : 0 < n) (embed : Fin n ↪ α) (p : Piece n)
    (valid : p.Valid (restrict a embed)) :
    FairPartition (restrict a embed).valFuns Value[a, tape, divide
      embed p] ∅ (carrier p.components) := by
  induction n using Nat.strong_induction_on generalizing tape with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [divide, Replay.eval_pure]
      exact alone_spec ..
    | 2 => exact two_spec a embed p valid
    | k + 3 =>
      rw [divide]
      apply finish_spec (by omega) _ valid
      apply share_correct
      exact fun m lt pos e q hq ↦ ih m lt pos e q hq

/-- A cached division under the supplied interpreter. -/
public theorem divide_spec (hn : 0 < n) (embed : Fin n ↪ α) (p : Piece n)
    (valid : p.Valid (restrict a embed)) :
    FairPartition (restrict a embed).valFuns Value[a, divide embed p] ∅ (carrier p.components) := by
  simpa only [Replay.eval_nil] using divide_replay_spec (tape := []) a hn embed p valid

/-- Measuring the whole interval for every agent supplies a valid input to `divide`. -/
public theorem divide_whole_spec [NeZero n] (a : AllocInstance (Fin n) UnitI)
    [∀ agent, NullSingletonClass ((a.valFuns agent).val : Measure UnitI)] :
    FairPartition a.valFuns Value[a, tape, divide (Function.Embedding.refl _)
      ⟨[Component.whole], Value[a, initRows (List.finRange n) [Component.whole]]⟩] ∅ univ := by
  let rows := Value[a, initRows (List.finRange n) [Component.whole]]
  have valid : Piece.Valid a ⟨[Component.whole], rows⟩ :=
    ⟨by simp, fun i ↦ cacheCorrect_initRows a i _ _ (List.mem_finRange i)⟩
  simpa [rows] using divide_replay_spec (tape := tape) a (NeZero.pos n)
    (Function.Embedding.refl _) ⟨[Component.whole], rows⟩ (by simpa using valid)

end Main
end EnvyFreeCake
