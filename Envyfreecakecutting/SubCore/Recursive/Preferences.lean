/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Recursive.Margins
public import Envyfreecakecutting.SubCore.Recursive.Awards
import all Envyfreecakecutting.SubCore.Recursive.History

/-!
# How agents compare the shares SubCore returns

An agent must receive at least their benchmark, the minimum value set by the caller. They must
also value their share at least as highly as every other share and every piece left unused. An
unused piece is compared as it stood at the start of this call, including any earlier trims.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {α ι : Type}

/-- Preferences are compared at the depth of the returned history. Unallocated labels
are compared at the incoming margin of this call. -/
public structure Result.Preferences (r : Result α ι) (available : List (Entry ι))
    (benchmark : α → SymbolicValue) : Prop where
  saved : ∀ p ∈ r.awards, r.history.IsMargin p.2
  within : ∀ p ∈ r.awards, ∃ m ∈ available, p.2.Within m
  meets : ∀ p ∈ r.awards, atDepth r.history.depth (benchmark p.1) ≤ r.history.value p.2 p.1
  envyFree : ∀ p ∈ r.awards, ∀ q ∈ r.awards, r.history.value q.2 p.1 ≤ r.history.value p.2 p.1
  unallocated : ∀ p ∈ r.awards, ∀ m ∈ available, (∀ q ∈ r.awards, q.2.label ≠ m.label) →
    r.history.value m p.1 ≤ r.history.value p.2 p.1

variable {a : AllocInstance α UnitI} {observers : Finset α} {pieces : ι → List Component}
variable {r : Result α ι} {ms : List (Entry ι)} {b : α → SymbolicValue}

public theorem Result.Preferences.physical_envyFree (h : r.Preferences ms b)
    (v : r.history.Valid a observers pieces) {p q : α × Entry ι} (hp : p ∈ r.awards)
    (hq : q ∈ r.awards) (ha : p.1 ∈ observers) :
    ((a.valFuns p.1).val : Measure UnitI).real (carrier (r.history.suffix q.2)) ≤
      ((a.valFuns p.1).val : Measure UnitI).real (carrier (r.history.suffix p.2)) := by
  simpa only [v.valued.physical_suffix v.keys v.disjoint (h.saved _ hq) ha,
    v.valued.physical_suffix v.keys v.disjoint (h.saved _ hp) ha] using
    Prod.Lex.monotone_fst _ _ (h.envyFree _ hp _ hq)

/-- Append a whole free margin, after checking the new participant against the existing
awards and the free labels. Existing holders already weakly prefer their awards to it. -/
public theorem Result.Preferences.append_free (h : r.Preferences ms b) {agent : α} {e : Entry ι}
    (mem : e ∈ ms) (saved : r.history.IsMargin e) (free : ∀ p ∈ r.awards, p.2.label ≠ e.label)
    (hb : atDepth r.history.depth (b agent) ≤ r.history.value e agent)
    (held : ∀ p ∈ r.awards, r.history.value p.2 agent ≤ r.history.value e agent)
    (best : ∀ m ∈ ms, (∀ q ∈ r.awards, q.2.label ≠ m.label) → r.history.value m agent ≤
      r.history.value e agent) :
    ({r with awards := r.awards ++ [(agent,e)]} : Result α ι).Preferences ms b := by
  have cases' (p : α × Entry ι) (hp : p ∈ r.awards ++ [(agent,e)]) :
      p ∈ r.awards ∨ p = (agent,e) := by simpa using hp
  constructor
  · intro p hp
    exact (cases' p hp).elim (h.saved p) (fun he ↦ by subst p; exact saved)
  · intro p hp
    exact (cases' p hp).elim (h.within p) (fun he ↦ he ▸ ⟨e, mem, .refl _⟩)
  · intro p hp
    exact (cases' p hp).elim (h.meets p) (fun he ↦ by subst p; exact hb)
  · intro p hp q hq
    rcases cases' p hp with hp | rfl <;> rcases cases' q hq with hq | rfl
    · exact h.envyFree p hp q hq
    · exact h.unallocated p hp e mem free
    · exact held q hq
    · exact le_rfl
  · intro p hp m hm hf
    have old q (hq : q ∈ r.awards) := hf q (List.mem_append_left _ hq)
    exact (cases' p hp).elim (fun hp ↦ h.unallocated p hp m hm old) (fun he ↦
      by subst p; exact best m hm old)

end EnvyFreeCake.SubCore.Recursive
