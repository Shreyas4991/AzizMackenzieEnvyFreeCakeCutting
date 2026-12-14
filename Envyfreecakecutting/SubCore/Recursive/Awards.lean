/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.SubCore.Recursive.Verification
import all Envyfreecakecutting.SubCore.Recursive.Program
import Mathlib.Data.List.Nodup

/-!
# Which pieces a successful call assigns

A SubCore call may begin with pieces already trimmed by its caller. On success, every
participating agent receives a share with a distinct input label. If anyone participates, at
least one agent receives all of the cake that was available on their piece when the call began.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms

variable {tape : List UnitI}

variable {α ι : Type}

/-- The label and whole-piece clauses of the SubCore contract. Permutation allows
contested rounds to change the order in which the awards are returned. -/
public structure ValidAwards (players : List α) (available : List (Entry ι))
    (awards : List (α × Entry ι)) : Prop where
  participants : (awards.map Prod.fst).Perm players
  distinct : (awards.map fun p ↦ p.2.label).Nodup
  labels : ∀ p ∈ awards, p.2.label ∈ available.map Entry.label
  whole : players ≠ [] → ∃ p ∈ awards, p.2 ∈ available

private theorem append_whole {holders players : List α} {available : List (Entry ι)}
    {awards : List (α × Entry ι)} {agent : α} {e : Entry ι}
    (hdom : (awards.map Prod.fst).Perm holders)
    (hplayers : (holders ++ [agent]).Perm players)
    (hd : (awards.map fun p ↦ p.2.label).Nodup)
    (hl : ∀ p ∈ awards, p.2.label ∈ available.map Entry.label)
    (he : e ∈ available) (hf : e.label ∉ awards.map fun p ↦ p.2.label) :
    ValidAwards players available (awards ++ [(agent, e)]) where
  participants := by simpa using (hdom.append_right [agent]).trans hplayers
  distinct := by
    rw [List.map_append]
    exact ((List.perm_append_singleton ..).nodup_iff).2 (List.nodup_cons.mpr ⟨hf, hd⟩)
  labels p hp := by
    obtain hp | rfl := List.mem_append.mp hp |>.imp_right List.mem_singleton.mp
    · exact hl p hp
    · exact List.mem_map_of_mem he
  whole _ := ⟨(agent, e), by simp, he⟩

variable [DecidableEq α] [DecidableEq ι]

omit [DecidableEq α] in
private theorem label_rightmost {marks : List (α × Entry ι)} {e : Entry ι} :
    (((rightmost marks e).map Prod.snd).getD e).label = e.label := by
  cases h : rightmost marks e with
  | none => rfl
  | some p =>
    have hm : p ∈ marks.filter (fun q ↦ decide (q.2.label = e.label)) := List.argmax_mem h
    exact of_decide_eq_true (List.mem_filter.mp hm).2

private theorem filter_append_singleton {players : List α} (hd : players.Nodup)
    {agent : α} (hm : agent ∈ players) :
    ((players.filter fun i ↦ decide (i ∉ [agent])) ++ [agent]).Perm players := by
  have he : players.filter (fun i ↦ decide (i ∉ [agent])) = players.erase agent := by
    rw [hd.erase_eq_filter]
    congr 1
    funext i
    by_cases h : i = agent <;> simp [h]
  rw [he]
  exact (List.perm_append_singleton ..).trans (List.perm_cons_erase hm).symm

variable (a : AllocInstance α UnitI) (observers : Finset α)

private theorem awards_grow {tape : List UnitI} (players : List α) (hp : players.Nodup)
    (contested available : List (Entry ι))
    (marks : List (α × Entry ι)) (outside : α → Option (Entry ι))
    (hlabel : contested ⊆ available)
    (hfree : ∀ i e, outside i = some e → e ∈ available ∧ e.label ∉ contested.map Entry.label)
    (child : SmallerCalls α ι players.length)
    (hc : ∀ {tape : List UnitI} group h margins b hist r, group.Nodup →
      Value[a, tape, child group h margins b hist] = some r → ValidAwards group margins r.awards)
    (outsiders : List α) (hsub : outsiders ⊆ players) (matched : List (α × Entry ι))
    (b : α → SymbolicValue) (history : History α ι) (res : Result α ι)
    (hr : Value[a, tape, grow players contested marks outside child
      outsiders hsub matched b history] =
      some res) :
    ValidAwards players available res.awards := by
  match outsiders with
  | [] => simp [grow.eq_def] at hr
  | [i] =>
    rw [grow.eq_def] at hr
    dsimp only at hr
    split at hr
    · simp at hr
    · rename_i e he
      simp only [Replay.eval_bind] at hr
      split at hr
      · simp at hr
      · rename_i r h
        have hv := hc _ _ _ _ _ r (hp.filter _) h
        have labels p (hm : p ∈ r.awards) : p.2.label ∈ contested.map Entry.label := by
          simpa [List.map_map, Function.comp_def, label_rightmost] using hv.labels p hm
        obtain ⟨hem, hfree⟩ := hfree i e he
        simp only [Replay.eval_pure, Option.some.injEq] at hr
        subst res
        apply append_whole hv.participants (filter_append_singleton hp (hsub (by simp))) hv.distinct
        · intro p hm
          obtain ⟨l, hl, he⟩ := List.mem_map.mp (labels p hm)
          exact List.mem_map.mpr ⟨l, hlabel hl, he⟩
        · exact hem
        · rintro h
          obtain ⟨p, hm, he⟩ := List.mem_map.mp h
          exact hfree (he ▸ labels p hm)
  | i :: j :: rest =>
    rw [grow.eq_def] at hr
    dsimp only at hr
    simp only [Replay.eval_bind] at hr
    split at hr
    · simp at hr
    · split at hr
      · simp at hr
      · split at hr
        · simp at hr
        · rename_i h
          have hm := (List.mem_filter.mp (mem_of_rightmost h)).2
          exact awards_grow players hp contested available marks outside hlabel
            hfree child hc _ _ _ _ _ res hr
termination_by outsiders.length
decreasing_by simp_all [List.length_erase_of_mem]

private theorem awards_contest (players : List α) (hp : players.Nodup) (available : List (Entry ι))
    (b : α → SymbolicValue) (prev : Result α ι) (child : SmallerCalls α ι players.length)
    (hc : ∀ {tape : List UnitI} group h margins b hist r, group.Nodup →
      Value[a, tape, child group h margins b hist] = some r → ValidAwards group margins r.awards)
    (res : Result α ι) (hr : Value[a, tape, contest observers players available b prev child] =
      some res) :
    ValidAwards players available res.awards := by
  simp only [contest, Replay.eval_bind] at hr
  split at hr
  · simp at hr
  · apply awards_grow a players hp _ available _ _ (fun _ hx ↦ List.mem_of_mem_filter hx) _ child hc
      _ _ _ _ _ res hr
    intro i e he
    obtain ⟨hem, hf⟩ := List.mem_filter.mp (favorite_spec he).1
    refine ⟨hem, ?_⟩
    rintro hl
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp hl
    have hr := (List.mem_filter.mp hd).2
    have hsame : reserved prev.awards d = reserved prev.awards e := by simp [reserved, heq]
    simp_all

private theorem awards_insertAgents {n : ℕ} (available : List (Entry ι)) (b : α → SymbolicValue)
    (favorite : α → Option (Entry ι)) (hf : ∀ i e, favorite i = some e → e ∈ available)
    (child : SmallerCalls α ι n)
    (hc : ∀ {tape : List UnitI} group h margins b hist r, group.Nodup →
      Value[a, tape, child group h margins b hist] = some r → ValidAwards group margins r.awards)
    (holders todo : List α) (hn : holders.length + todo.length ≤ n) (hp : (holders ++ todo).Nodup)
    (prev : Result α ι) (hv : ValidAwards holders available prev.awards) (res : Result α ι)
    (hr : Value[a, tape, insertAgents observers available b favorite child holders todo hn prev] =
      some res) :
    ValidAwards (holders ++ todo) available res.awards := by
  induction todo generalizing tape holders prev with
  | nil => simpa [insertAgents] using (by simpa [insertAgents] using hr : prev = res) ▸ hv
  | cons i todo ih =>
    rw [insertAgents] at hr
    split at hr
    · simp at hr
    · rename_i e he
      have hp' : ((holders ++ [i]) ++ todo).Nodup := by simpa using hp
      split at hr
      · rename_i hfree
        have hfree' : e.label ∉ prev.awards.map fun p ↦ p.2.label := by
          simpa [reserved] using hfree
        simpa using ih _ _ hp' _
          (append_whole hv.participants (List.Perm.refl _) hv.distinct hv.labels
            (hf i e he) hfree') hr
      · simp only [Replay.eval_bind] at hr
        split at hr
        · simp at hr
        · rename_i next h
          have hnext := awards_contest a observers _ (List.nodup_append.mp hp').1
            _ _ _ _ (fun g hg m b s r hd he ↦ hc g _ m b s r hd he) next h
          simpa using ih _ _ hp' _ hnext hr

/-- Every successful recursive allocation awards each participant exactly one distinct
input label and gives some participant an entire available suffix on nonempty input. -/
public theorem run_validAwards {tape : List UnitI} (players : List α) (hp :
    players.Nodup) (available : List (Entry ι))
    (b : α → SymbolicValue) (hist : History α ι) {r : Result α ι}
    (hr : Value[a, tape, run observers players available b hist] = some r) :
    ValidAwards players available r.awards := by
  rw [run] at hr
  apply awards_insertAgents a observers available b _ (fun i e h ↦ (favorite_spec h).1)
    _ (fun g h m b s _ hd he ↦ run_validAwards g hd m b s he) [] players _
      (by simpa using hp) _ _ r hr
  exact ⟨.nil, .nil, by simp, by simp⟩
termination_by players.length

end EnvyFreeCake.SubCore.Recursive
