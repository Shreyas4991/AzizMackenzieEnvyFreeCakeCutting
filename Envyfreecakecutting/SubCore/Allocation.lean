/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Residue.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Basic

/-!
# What counts as a fair SubCore allocation

SubCore tentatively gives each participant the right-hand part of a different input piece. Each
piece keeps its label even if the share is empty. In a `Neat` allocation, each participant
values their share at least as highly as anyone else's share or any unused piece. A benchmark is
the minimum value the participant must receive.
-/

namespace EnvyFreeCake.SubCore

open Algolean.Algorithms MeasureTheory Residue

/-- Symbolic values are ordered lexicographically, starting with the physical value. -/
public abbrev SymbolicValue := ℝ ×ₗ List ℚ

variable {α ι : Type} {pieces : ι → List Component}

/-- An assigned suffix of one of this call's input pieces, with its current tie coordinates. -/
public structure Share (α : Type) {ι : Type} (pieces : ι → List Component) where
  label : ι
  cut : PrefixCut (pieces label)
  secondary : α → List ℚ

/-- Take the entire available input at this label, including its inherited coordinates. -/
public def Share.whole (pieces : ι → List Component) (secondary : α → ι → List ℚ)
    (label : ι) : Share α pieces :=
  ⟨label, .start, fun agent ↦ secondary agent label⟩

@[simp, grind =] public theorem Share.label_whole (secondary : α → ι → List ℚ) (label : ι) :
    (Share.whole pieces secondary label).label = label := by rfl

/-- The value of the assigned suffix from the specified agent's perspective. -/
public noncomputable def Share.value (share : Share α pieces) (a : AllocInstance α UnitI)
    (agent : α) : SymbolicValue :=
  toLex (((a.valFuns agent).val : Measure UnitI).real (carrier share.cut.suffix),
    share.secondary agent)

@[simp] public theorem Share.value_mk (a : AllocInstance α UnitI) (agent : α)
    (label : ι) (cut : PrefixCut (pieces label)) (secondary : α → List ℚ) :
    (Share.mk label cut secondary).value a agent =
      toLex (((a.valFuns agent).val : Measure UnitI).real (carrier cut.suffix),
        secondary agent) := by rfl

@[simp] public theorem Share.value_whole (a : AllocInstance α UnitI) (agent : α)
    (secondary : α → ι → List ℚ) (label : ι) :
    (Share.whole pieces secondary label).value a agent =
      toLex (((a.valFuns agent).val : Measure UnitI).real (carrier (pieces label)),
        secondary agent label) := by
  simp [Share.value, Share.whole]

/-- Symbolic preference implies the same weak preference between the physical suffixes. -/
public theorem Share.measureReal_le_of_value_le {a : AllocInstance α UnitI} {agent : α}
    {s t : Share α pieces} (h : s.value a agent ≤ t.value a agent) :
    ((a.valFuns agent).val : Measure UnitI).real (carrier s.cut.suffix) ≤
      ((a.valFuns agent).val : Measure UnitI).real (carrier t.cut.suffix) :=
  Prod.Lex.monotone_fst _ _ h

/-- Every holder attains its incoming symbolic benchmark. -/
public def MeetsBenchmarks (a : AllocInstance α UnitI) (benchmark : α → SymbolicValue)
    (agents : Finset α) (assign : α → Share α pieces) : Prop :=
  ∀ i ∈ agents, benchmark i ≤ (assign i).value a i

/-- Some holder receives a whole input piece relative to this call's starting margins. -/
public def HasWhole (secondary : α → ι → List ℚ) (agents : Finset α)
    (assign : α → Share α pieces) : Prop :=
  ∃ i ∈ agents, assign i = Share.whole pieces secondary (assign i).label

public theorem meetsBenchmarks_iff {a : AllocInstance α UnitI} {benchmark : α → SymbolicValue}
    {agents : Finset α} {assign : α → Share α pieces} :
    MeetsBenchmarks a benchmark agents assign ↔
      ∀ i ∈ agents, benchmark i ≤ (assign i).value a i := by rfl

/-- An allocation that meets each holder's benchmark also meets any lower benchmarks. -/
public theorem MeetsBenchmarks.mono {a : AllocInstance α UnitI} {b c : α → SymbolicValue}
    {agents : Finset α} {assign : α → Share α pieces} (h : MeetsBenchmarks a b agents assign)
    (hle : ∀ i ∈ agents, c i ≤ b i) : MeetsBenchmarks a c agents assign :=
  fun i hi ↦ (hle i hi).trans (h i hi)

public theorem hasWhole_iff {secondary : α → ι → List ℚ} {agents : Finset α}
    {assign : α → Share α pieces} :
    HasWhole secondary agents assign ↔
      ∃ i ∈ agents, assign i = Share.whole pieces secondary (assign i).label := by rfl

variable [DecidableEq ι]

/-- Labels reserved by current holders. -/
public def occupied (agents : Finset α) (assign : α → Share α pieces) : Finset ι :=
  agents.image fun agent ↦ (assign agent).label

public theorem mem_occupied {agents : Finset α} {assign : α → Share α pieces}
    {label : ι} : label ∈ occupied agents assign ↔ ∃ agent ∈ agents, (assign agent).label = label :=
  Finset.mem_image

@[simp] public theorem occupied_singleton (agent : α) (assign : α → Share α pieces) :
    occupied {agent} assign = {(assign agent).label} := by simp [occupied]

public theorem label_mem_occupied {agents : Finset α} (assign : α → Share α pieces)
    {i : α} (hi : i ∈ agents) : (assign i).label ∈ occupied agents assign :=
  mem_occupied.mpr ⟨i, hi, rfl⟩

@[simp] public theorem occupied_insert_update [DecidableEq α] {agent : α} {agents : Finset α}
    (hfresh : agent ∉ agents) (assign : α → Share α pieces) (share : Share α pieces) :
    occupied (insert agent agents) (Function.update assign agent share) =
      insert share.label (occupied agents assign) := by
  simp only [occupied, Finset.image_insert, Function.update_self]
  congr 1
  apply Finset.image_congr
  intro i hi
  have hne : i ≠ agent := fun he ↦ hfresh (he ▸ hi)
  simp [hne]

/-- More input labels than holders guarantees an unallocated label (Definition 3.1(ii)). -/
public theorem exists_unallocated {agents : Finset α} (assign : α → Share α pieces)
    {available : Finset ι} (h : agents.card < available.card) :
    ∃ label ∈ available, label ∉ occupied agents assign :=
  Finset.exists_mem_notMem_of_card_lt_card (Finset.card_image_le.trans_lt h)

/-- Neatness for the call's current agents and available whole pieces (Definition 3.1).
The value comparisons use the agents' symbolic order and hence imply physical envy-freeness. -/
public structure Neat (a : AllocInstance α UnitI) (secondary : α → ι → List ℚ)
    (available : Finset ι) (agents : Finset α) (assign : α → Share α pieces) : Prop where
  label_mem : ∀ i ∈ agents, (assign i).label ∈ available
  distinct : Set.InjOn (fun i ↦ (assign i).label) agents
  unallocated_le : ∀ i ∈ agents, ∀ l ∈ available, l ∉ occupied agents assign →
    (Share.whole pieces secondary l).value a i ≤ (assign i).value a i
  envyFree : ∀ i ∈ agents, ∀ j ∈ agents, (assign j).value a i ≤ (assign i).value a i

/-- Extend a neat allocation by giving a new agent a free favorite whole piece. For this
agent, every previously assigned suffix must rank below or equal to its whole piece. -/
public theorem Neat.insert_whole [DecidableEq α] {a : AllocInstance α UnitI}
    {secondary : α → ι → List ℚ} {available : Finset ι} {agents : Finset α}
    {assign : α → Share α pieces} (hneat : Neat a secondary available agents assign)
    {agent : α} (hfresh : agent ∉ agents) {chosen : ι} (hm : chosen ∈ available)
    (hfree : chosen ∉ occupied agents assign)
    (hbest : ∀ l ∈ available, (Share.whole pieces secondary l).value a agent ≤
      (Share.whole pieces secondary chosen).value a agent)
    (hwhole : ∀ i ∈ agents, (assign i).value a agent ≤
      (Share.whole pieces secondary (assign i).label).value a agent) :
    Neat a secondary available (insert agent agents)
      (Function.update assign agent (Share.whole pieces secondary chosen)) := by
  have old {i} (hi : i ∈ agents) : i ≠ agent := fun he ↦ hfresh (he ▸ hi)
  constructor
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa using hm
    · simpa [old hi] using hneat.label_mem i hi
  · rw [Finset.coe_insert, Set.injOn_insert hfresh]
    constructor
    · exact hneat.distinct.congr (fun i hi ↦ by simp [old hi])
    · rintro ⟨i, hi, he⟩
      exact hfree (mem_occupied.mpr ⟨i, hi, by simpa [old hi] using he⟩)
  · intro i hi l hl hunused
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa using hbest l hl
    · have hprev : l ∉ occupied agents assign := fun hl ↦
        hunused (by rw [occupied_insert_update hfresh]; exact Finset.mem_insert_of_mem hl)
      simpa [old hi] using hneat.unallocated_le i hi l hl hprev
  · intro i hi j hj
    rcases Finset.mem_insert.mp hi with hiNew | hiOld <;>
      rcases Finset.mem_insert.mp hj with hjNew | hjOld
    · simp [hiNew, hjNew]
    · subst i
      simpa [old hjOld] using (hwhole j hjOld).trans (hbest _ (hneat.label_mem j hjOld))
    · subst j
      simpa [old hiOld] using hneat.unallocated_le i hiOld chosen hm hfree
    · simpa [old hiOld, old hjOld] using hneat.envyFree i hiOld j hjOld

end EnvyFreeCake.SubCore
