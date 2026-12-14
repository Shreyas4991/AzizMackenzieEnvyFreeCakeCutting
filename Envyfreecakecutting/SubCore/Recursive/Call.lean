/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Benchmarks
import all Envyfreecakecutting.SubCore.Recursive.Benchmarks
import all Envyfreecakecutting.SubCore.Recursive.Awards
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Recursive.History

/-!
# What a SubCore call requires and guarantees

`CallInput` describes the pieces, participants, and minimum values that a caller can pass to
SubCore. `CallResult` describes the shares returned and the marks the caller can still use. The
preference guarantees apply to the agents' measures of the actual cake, including the value of
any piece left unused.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {tape : List UnitI}

variable {α ι : Type} {a : AllocInstance α UnitI} {observers : Finset α} {pieces : ι →
    List Component}

/-- Preconditions at launch, including the feasibility of benchmarks inherited from a parent call.
-/
public structure CallInput (a : AllocInstance α UnitI) (observers : Finset α)
    (pieces : ι → List Component) (players : List α) (ms : List (Entry ι))
    (b : α → SymbolicValue) (s : History α ι) : Prop where
  valid : s.Valid a observers pieces
  agents : players.Nodup
  observed : ∀ i ∈ players, i ∈ observers
  labels : (ms.map Entry.label).Nodup
  room : players.length ≤ ms.length
  margins : ∀ m ∈ ms, s.IsMargin m
  feasible : s.Feasible players ms b

/-- Postconditions on the actual awards and history returned to the calling protocol. -/
public structure CallResult (a : AllocInstance α UnitI) (observers : Finset α)
    (pieces : ι → List Component) (players : List α) (ms : List (Entry ι))
    (b : α → SymbolicValue) (s : History α ι) (r : Result α ι) : Prop where
  valid : r.history.Valid a observers pieces
  refines : s.Refines r.history (fun i l ↦ i ∈ players ∧ l ∈ ms.map Entry.label)
  awards : ValidAwards players ms r.awards
  preferences : r.Preferences ms b

variable {s : History α ι} {players holders : List α} {ms : List (Entry ι)} {b : α → SymbolicValue}
variable {r : Result α ι}

/-- Envy-freeness in the agents' original measures, evaluated on the returned physical suffixes. -/
public theorem CallResult.physical_envyFree (h : CallResult a observers pieces players ms b s r)
    (observed : ∀ i ∈ players, i ∈ observers) {p q : α × Entry ι} (hp : p ∈ r.awards)
      (hq : q ∈ r.awards) :
    ((a.valFuns p.1).val : Measure UnitI).real (carrier (r.history.suffix q.2)) ≤
      ((a.valFuns p.1).val : Measure UnitI).real (carrier (r.history.suffix p.2)) :=
  h.preferences.physical_envyFree h.valid hp hq
    (observed _ (h.awards.participants.mem_iff.mp (List.mem_map_of_mem hp)))

/-- An agent weakly prefers its award to the entire physical suffix that was available
at launch on any label left unallocated. -/
public theorem CallResult.physical_unallocated (h : CallResult a observers pieces players ms b s r)
    (input : CallInput a observers pieces players ms b s) {p : α × Entry ι} (hp : p ∈ r.awards)
    {m : Entry ι} (hm : m ∈ ms) (free : ∀ q ∈ r.awards, q.2.label ≠ m.label) :
    ((a.valFuns p.1).val : Measure UnitI).real (carrier (s.suffix m)) ≤
      ((a.valFuns p.1).val : Measure UnitI).real (carrier (r.history.suffix p.2)) := by
  have ha := input.observed p.1 (h.awards.participants.mem_iff.mp
      (List.mem_map_of_mem (f := Prod.fst) hp))
  obtain ⟨qs,eq⟩ := h.refines.extendsValue (input.margins _ hm) p.1
  simpa only [eq,ofLex_toLex,input.valid.valued.physical_suffix input.valid.keys
    input.valid.disjoint
    (input.margins m hm) ha,h.valid.valued.physical_suffix h.valid.keys h.valid.disjoint
    (h.preferences.saved p hp) ha] using
      Prod.Lex.monotone_fst _ _ (h.preferences.unallocated _ hp _ hm free)

/-- The physical value of every award meets the real coordinate of its incoming benchmark. -/
public theorem CallResult.physical_meets (h : CallResult a observers pieces players ms b s r)
    (observed : ∀ i ∈ players, i ∈ observers) {p : α × Entry ι} (hp : p ∈ r.awards) :
    (ofLex (b p.1)).1 ≤
      ((a.valFuns p.1).val : Measure UnitI).real (carrier (r.history.suffix p.2)) := by
  have ha := observed p.1 (h.awards.participants.mem_iff.mp (List.mem_map_of_mem
      (f := Prod.fst) hp))
  simpa only [physical_atDepth,h.valid.valued.physical_suffix h.valid.keys h.valid.disjoint
    (h.preferences.saved p hp) ha]
    using Prod.Lex.monotone_fst _ _ (h.preferences.meets _ hp)

private theorem CallResult.empty (valid : s.Valid a observers pieces) :
    CallResult a observers pieces [] ms b s ⟨s,[]⟩ :=
  ⟨valid, .refl .., ⟨.nil, .nil, by simp, by simp⟩,
    ⟨by simp, by simp, by simp, by simp, by simp⟩⟩

private theorem CallInput.prefix (h : CallInput a observers pieces players ms b s) {tail : List α}
    (eq : players = holders ++ tail) : CallInput a observers pieces holders ms b s := by
  subst players
  exact {h with
    agents := (List.nodup_append.mp h.agents).1
    observed := fun i hi ↦ h.observed i (List.mem_append_left _ hi)
    room := (by simp : holders.length ≤ (holders ++ tail).length).trans h.room
    feasible := fun i hi ↦ by
      obtain ⟨len, h | ⟨e,he,hin,hb,hj⟩⟩ := h.feasible i (List.mem_append_left _ hi)
      · exact ⟨len,.inl h⟩
      · exact ⟨len,.inr ⟨e,he,hin,hb, fun j hm ↦ hj j (List.mem_append_left _ hm)⟩⟩ }

private theorem CallResult.append_favorite {agent : α}
    (prev : CallResult a observers pieces holders ms b s r)
    (input : CallInput a observers pieces (holders ++ [agent]) ms b s)
    {e : Entry ι} (hf : s.favorite agent ms = some e) (free : ∀ p ∈ r.awards, p.2.label ≠ e.label) :
    CallResult a observers pieces (holders ++ [agent]) ms b s
      {r with awards := r.awards ++ [(agent,e)]} := by
  have ha := input.observed agent (by simp)
  have new : agent ∉ holders := fun hm ↦
      (List.nodup_append.mp input.agents).2.2 _ hm _ (by simp) rfl
  have fixed (m) (hm : m ∈ ms) :=
    prev.refines.fixed (input.margins _ hm) agent (by simp [new])
      (input.valid.valued.depth_margin (input.margins _ hm) ha)
  obtain ⟨mem,best⟩ := favorite_spec hf
  have maximal m (hm : m ∈ ms) : r.history.value m agent ≤ r.history.value e agent := by
    rw [fixed _ hm, fixed _ mem]
    exact atDepth_le_atDepth ((input.valid.valued.depth_margin (input.margins _ hm) ha).trans
      (input.valid.valued.depth_margin (input.margins _ mem) ha).symm) (best m hm) _
  have no : e.label ∉ r.awards.map (fun p ↦ p.2.label) := by simpa using free
  refine ⟨prev.valid, prev.refines.mono (fun i l h ↦ ⟨List.mem_append_left _ h.1,h.2⟩),
    append_whole prev.awards.participants (List.Perm.refl _) prev.awards.distinct
      prev.awards.labels mem no,
    prev.preferences.append_free mem (prev.refines.margin (input.margins _ mem)) free ?_ ?_
      (fun m hm _ ↦ maximal m hm)⟩
  · exact (prev.refines.benchmark_lt (input.margins _ mem) (input.valid.valued.depth_margin
      (input.margins _ mem) ha)
      (input.feasible _ (by simp)).1 (input.feasible.lt_favorite input.valid input.margins
        (by simp) ha hf)).le
  · intro p hp
    obtain ⟨m,hm,hw⟩ := prev.preferences.within p hp
    exact (prev.valid.valued.value_le_of_within prev.valid.keys (prev.preferences.saved _ hp)
      (prev.refines.margin (input.margins m hm)) hw ha).trans (maximal m hm)

variable [DecidableEq α] [DecidableEq ι]

private theorem insertAgents_spec {n : ℕ} (child : SmallerCalls α ι n)
    (holders todo : List α) (hn : holders.length + todo.length ≤ n)
    (input : CallInput a observers pieces (holders ++ todo) ms b s)
    (prev : CallResult a observers pieces holders ms b s r)
    (conflict : ∀ {tape : List UnitI} (holders : List α) (agent : α) (prev : Result α ι)
      (less : (holders ++ [agent]).length ≤ n),
      CallInput a observers pieces (holders ++ [agent]) ms b s →
      CallResult a observers pieces holders ms b s prev →
      ∃ next, Value[a, tape, contest observers (holders ++ [agent]) ms b prev
        (fun group h ↦ child group (by omega))] = some next ∧
        CallResult a observers pieces (holders ++ [agent]) ms b s next) :
    ∃ next, Value[a, tape, insertAgents observers ms b (fun i ↦
      s.favorite i ms) child holders todo hn r] = some next ∧
      CallResult a observers pieces (holders ++ todo) ms b s next := by
  induction todo generalizing tape holders r with
  | nil => exact ⟨r,by simp [insertAgents],by simpa using prev⟩
  | cons agent rest ih =>
    have eq : holders ++ agent :: rest = (holders ++ [agent]) ++ rest := by simp
    have head := input.prefix eq
    have nonempty : ms ≠ [] := by
      intro h
      simpa [h] using head.room
    obtain ⟨e,he⟩ : ∃ e, s.favorite agent ms = some e :=
      Option.ne_none_iff_exists'.mp (fun h ↦ nonempty (List.argmax_eq_none.mp h))
    have step (ts : List UnitI) {next} (h :
      CallResult a observers pieces (holders ++ [agent]) ms b s next) :=
      ih (tape := ts) (holders ++ [agent]) (by simpa [Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] using hn)
        (eq ▸ input) h conflict
    rw [insertAgents]
    simp only [he]
    split
    · rename_i hfree
      obtain ⟨out,run,hout⟩ := step tape (prev.append_favorite head he
        (by simpa [reserved] using hfree))
      exact ⟨out,run,eq ▸ hout⟩
    · obtain ⟨next,hc,hnext⟩ := conflict (tape := tape) holders agent r
        (by simp at hn ⊢; omega) head prev
      obtain ⟨out,hr,hout⟩ := step (Replay.remaining hc) hnext
      exact ⟨out,by simpa only [Replay.eval_bind, hc] using hr,eq ▸ hout⟩

end EnvyFreeCake.SubCore.Recursive
