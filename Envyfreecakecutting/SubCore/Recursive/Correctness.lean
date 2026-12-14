/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Call
public import Envyfreecakecutting.SubCore.Recursive.Root
import all Envyfreecakecutting.SubCore.Recursive.Initialization
import all Envyfreecakecutting.SubCore.Recursive.Admission
import all Envyfreecakecutting.SubCore.Recursive.Settlement
import all Envyfreecakecutting.SubCore.Recursive.Growth
import all Envyfreecakecutting.SubCore.Recursive.Contest
import all Envyfreecakecutting.SubCore.Recursive.Call
import all Envyfreecakecutting.SubCore.Recursive.Benchmarks
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History

/-!
# Why recursive SubCore succeeds

Under the assumptions in `CallInput`, `run_spec` proves that SubCore gives each participant a
share worth at least their required minimum. Each agent values their share at least as highly as
every other share and every unused piece. The proof counts the agents in two places. Each
recursive call has fewer participants, and each round that continues brings one waiting agent
into the group.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {tape : List UnitI}

variable {α ι : Type} [DecidableEq α]
variable {a : AllocInstance α UnitI} {observers : Finset α} {pieces : ι → List Component}

section Inherited

variable [DecidableEq ι]

private def Solves {n : ℕ} (a : AllocInstance α UnitI) (observers : Finset α)
    (pieces : ι → List Component)
    (child : SmallerCalls α ι n) : Prop :=
  ∀ {tape : List UnitI} group h m b s, CallInput a observers pieces group m b s →
    ∃ r, Value[a, tape, child group h m b s] = some r ∧
    CallResult a observers pieces group m b s r

private theorem grow_spec {tape : List UnitI} {g : RoundData α ι} (ready :
    g.Ready a observers pieces)
    (child : SmallerCalls α ι g.players.length) (solves : Solves a observers pieces child)
    (out : List α) (sub : out ⊆ g.players) (matched : List (α × Entry ι)) (b : α → SymbolicValue)
    (s : History α ι) (h : Growing g a observers pieces out matched b s) :
    ∃ r, Value[a, tape, grow g.players g.cs g.marks g.outside child out sub matched b s] = some r ∧
      CallResult a observers pieces g.players g.available g.benchmark g.marked r := by
  match out with
  | [] => exact (h.nonempty rfl).elim
  | [i] =>
    have hi := sub (List.mem_singleton_self i)
    have less : (g.ws [i]).length < g.players.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨i,hi,by simp⟩
    obtain ⟨r,exec,hr⟩ := solves (tape := tape) _ less _ _ _ (Growing.childInput ready h sub)
    obtain ⟨f,choice,result⟩ := settle ready h hi hr
    refine ⟨_,?_,result⟩
    rw [grow.eq_def]
    simp only [choice,Replay.eval_bind]
    split
    · rename_i he; cases he.symm.trans exec
    · rename_i he
      cases Option.some.inj (he.symm.trans exec)
      rfl
  | i :: j :: tail =>
    let out := i :: j :: tail
    have less : (g.ws out).length < g.players.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨i,sub List.mem_cons_self,by simp [out]⟩
    have many : 2 ≤ out.length := by simp [out]
    obtain ⟨r,exec,hr⟩ := solves (tape := tape) _ less _ _ _ (Growing.childInput ready h sub)
    obtain ⟨m,⟨k,e⟩,free,trim⟩ := next_outsider ready h hr sub many
    have hk : k ∈ out := of_decide_eq_true (List.mem_filter.mp (rightmost_spec trim).1).2
    have hs : out.erase k ⊆ g.players := fun _ h ↦ sub (List.mem_of_mem_erase h)
    obtain ⟨final,done,contract⟩ := grow_spec (tape := Replay.remaining exec)
      ready child solves (out.erase k) hs _ _ _
      (promote ready h hr sub many free trim)
    refine ⟨final,?_,contract⟩
    rw [grow.eq_def]
    simp only [Replay.eval_bind]
    split
    · rename_i he; cases he.symm.trans exec
    · rename_i returned he
      obtain rfl : returned = r := Option.some.inj (he.symm.trans exec)
      simp only [free]
      split
      · rename_i he; cases he.symm.trans trim
      · rename_i agent margin he
        obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans trim))
        subst agent margin
        exact done
termination_by out.length
decreasing_by
  change (out.erase k).length < out.length
  rw [List.length_erase_of_mem hk]
  omega

variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

private theorem contest_spec {s : History α ι} {ms : List (Entry ι)} {holders : List α} {agent : α}
    {b : α → SymbolicValue} {prev : Result α ι}
    (input : CallInput a observers pieces (holders ++ [agent]) ms b s)
    (prior : CallResult a observers pieces holders ms b s prev)
    (child : SmallerCalls α ι (holders ++ [agent]).length)
      (solves : Solves a observers pieces child) :
    ∃ r, Value[a, tape, contest observers (holders ++ [agent]) ms b prev child] = some r ∧
      CallResult a observers pieces (holders ++ [agent]) ms b s r := by
  obtain ⟨t,marks,exec,valid,marked⟩ := contest_marks (tape := tape) input prior
  obtain ⟨frame,ready⟩ := ready_of_marks input prior valid marked
  obtain ⟨r,done,result⟩ := grow_spec (tape := Replay.remaining exec)
    ready child solves _ (fun _ hx ↦
    List.mem_of_mem_filter hx) _ _ _ (initial_growing ready)
  refine ⟨r,?_,{result with refines := frame.trans result.refines}⟩
  simp only [contest,Replay.eval_bind]
  split
  · rename_i he; cases he.symm.trans exec
  · rename_i next outputs he
    obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans exec))
    subst next outputs
    exact done

/-- SubCore returns a neat allocation at every valid inherited call. The same execution
respects the benchmarks, preserves saved margins, and has the query bound of `time_run_le`. -/
public theorem run_spec {tape : List UnitI} {players : List α} {ms :
    List (Entry ι)} {b : α → SymbolicValue}
    {s : History α ι}
    (input : CallInput a observers pieces players ms b s) :
    ∃ r, Value[a, tape, run observers players ms b s] = some r ∧
      CallResult a observers pieces players ms b s r := by
  rw [run]
  refine insertAgents_spec _ [] players _ (by simpa using input) (CallResult.empty input.valid) ?_
  intro _ holders agent prev bound prefixInput prior
  apply contest_spec prefixInput prior
  intro _ group less margins targets hist hgroup
  have smaller : group.length < players.length := less.trans_le bound
  exact run_spec hgroup
termination_by players.length

end Inherited

variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

omit [DecidableEq α] in
/-- Ordered whole pieces and correct cached values supply the initial benchmarks for SubCore. -/
public theorem CallInput.root [LinearOrder ι] (players : List α) (hp : players.Nodup)
    (ha : ∀ i ∈ players, i ∈ observers) {cache : α → Component → ℝ}
    (ordered : ∀ l, Ordered (pieces l))
    (cached : ∀ l i, i ∈ observers → CacheCorrect (a.valFuns i) (cache i) (pieces l))
    (available : Finset ι) (room : players.length ≤ available.card) :
    CallInput a observers pieces players (available.sort.map fun l ↦ ⟨l,0⟩)
      (fun _ ↦ toLex (0,[0])) (.root cache pieces) := by
  have valid := History.valid_root ordered cached
  exact ⟨valid,hp,ha,by simp [List.map_map,Function.comp_def],by simpa using room, fun m hm ↦ by
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hm
    exact History.isMargin_root ..,History.feasible_root available.sort valid ha⟩

/-- With distinct observed participants and enough labels, root SubCore always succeeds.
Every participant receives a distinct label and weakly prefers its award both to every
other award and to every unallocated whole piece. -/
public theorem root_spec [LinearOrder ι] (players : List α) (hp : players.Nodup)
    (ha : ∀ i ∈ players, i ∈ observers) {cache : α → Component → ℝ}
    (ordered : ∀ l, Ordered (pieces l))
    (cached : ∀ l i, i ∈ observers → CacheCorrect (a.valFuns i) (cache i) (pieces l))
    (available : Finset ι) (room : players.length ≤ available.card) :
    ∃ r, Value[a, tape, root observers players cache pieces available] = some r ∧
      CallResult a observers pieces players (available.sort.map fun l ↦ ⟨l,0⟩)
        (fun _ ↦ toLex (0,[0])) (.root cache pieces) r :=
  run_spec (CallInput.root players hp ha ordered cached available room)

end EnvyFreeCake.SubCore.Recursive
