/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Recursive.Preferences
import all Envyfreecakecutting.SubCore.Recursive.Refinement
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Trim.Symbolic

/-!
# When a recursive call can meet an agent's benchmark

A benchmark is the minimum value an agent must receive. One way to guarantee it is for every
available piece to exceed it. Another is for one available right-hand portion to exceed this
agent's benchmark while falling below every other participant's own benchmark. SubCore preserves
these guarantees when it adds marks and passes benchmarks to a smaller group.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms MeasureTheory Residue

variable {α ι : Type} {s t : History α ι} {players : List α} {ms : List (Entry ι)}
variable {b : α → SymbolicValue} {a : AllocInstance α UnitI} {observers : Finset α}
variable {pieces : ι → List Component}

/-- Either every available piece beats the benchmark, or one available suffix beats it
and every other participant values that suffix strictly below their own benchmark. -/
public def History.Feasible (s : History α ι) (players : List α) (ms : List (Entry ι))
    (b : α → SymbolicValue) : Prop :=
  ∀ i ∈ players, (ofLex (b i)).2.length ≤ s.depth ∧
    ((∀ m ∈ ms, atDepth s.depth (b i) < s.value m i) ∨
      ∃ e, s.IsMargin e ∧ (∃ m ∈ ms, e.Within m) ∧ atDepth s.depth (b i) < s.value e i ∧
        ∀ j ∈ players, j ≠ i → s.value e j < atDepth s.depth (b j))

public theorem History.Feasible.refines {active : α → ι → Prop} (safe : s.Feasible players ms b)
    (ref : s.Refines t active) (val : s.Valued a observers)
    (ha : ∀ i ∈ players, i ∈ observers) (hm : ∀ e ∈ ms,
      s.IsMargin e) : t.Feasible players ms b := by
  intro i hi
  obtain ⟨len, h | ⟨e,he,hin,hb,hj⟩⟩ := safe i hi
  · exact ⟨len.trans ref.depth, .inl fun m hmem ↦ ref.benchmark_lt (hm m hmem)
      (val.depth_margin (hm m hmem) (ha _ hi)) len (h _ hmem)⟩
  · exact ⟨len.trans ref.depth, .inr ⟨e,ref.margin he,hin,
      ref.benchmark_lt he (val.depth_margin he (ha _ hi)) len hb,
      fun j hm hn ↦ ref.lt_benchmark he (val.depth_margin he (ha _ hm)) (safe _ hm).1 (hj _ hm hn)⟩⟩

public theorem History.Feasible.lt_favorite (safe : s.Feasible players ms b)
    (valid : s.Valid a observers pieces) (hm : ∀ m ∈ ms, s.IsMargin m)
    {i : α} (hi : i ∈ players) (ha : i ∈ observers) {f : Entry ι} (hf : s.favorite i ms = some f) :
    atDepth s.depth (b i) < s.value f i := by
  obtain ⟨mem, best⟩ := favorite_spec hf
  rcases (safe i hi).2 with all | ⟨e,he,⟨m,hmem,hin⟩,hb,_⟩
  · exact all f mem
  · exact hb.trans_le ((valid.valued.value_le_of_within valid.keys he
      (hm _ hmem) hin ha).trans (best _ hmem))

public theorem History.feasible_root {cache : α → Component → ℝ} (labels : List ι)
    (v : (History.root cache pieces).Valid a observers pieces) (ha : ∀ i ∈ players, i ∈ observers) :
    (History.root cache pieces).Feasible players (labels.map fun l ↦
      ⟨l,0⟩) (fun _ ↦ toLex (0,[0])) := by
  intro i hi
  refine ⟨by rfl, .inl ?_⟩
  intro m hm
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hm
  exact v.valued.terminal_lt_margin v.keys (History.isMargin_root cache pieces l) (ha _ hi)

variable [DecidableEq α] [DecidableEq ι]

/-- Recording a matched award breaks a weak tie downwards for every other holder. -/
public theorem record_other {matched : List (α × Entry ι)} {i : α} {own e : Entry ι}
    (hi : matched.lookup i = some own) (ne : e ≠ own) (he : ∃ p ∈ matched, p.2 = e) :
    (s.record matched).value e i = (s.value e i).extend (-1) := by
  have hh : matched.any (fun p ↦ decide (p.2 = e)) = true := by simpa using he
  simp [History.record, hi, ne, hh]

/-- Before a child starts, each winner has a suffix witnessing feasibility of its copied
benchmark. The recorded award is strictly valuable to its owner and strictly too small
for every other winner. -/
private theorem feasible_record {matched : List (α × Entry ι)} (v : s.Valid a observers pieces)
    (ha : ∀ i ∈ players, i ∈ observers)
    (matchFor : ∀ i ∈ players, ∃ e, matched.lookup i = some e ∧ s.IsMargin e ∧
      (∃ m ∈ ms, e.Within m) ∧ s.value e i = atDepth s.depth (b i))
    (fits : ∀ i ∈ players, (ofLex (b i)).2.length ≤ s.depth)
    (distinct : ∀ i ∈ players, ∀ j ∈ players, i ≠ j → ∀ e f,
      matched.lookup i = some e → matched.lookup j = some f → e ≠ f)
    (caps : ∀ i ∈ players, ∀ j ∈ players, ∀ e, matched.lookup j = some e →
      s.value e i ≤ atDepth s.depth (b i)) : (s.record matched).Feasible players ms b := by
  intro i hi
  obtain ⟨e,he,hm,hwithin,hval⟩ := matchFor _ hi
  have member : (i, e) ∈ matched := by
    obtain ⟨xs, ys, hxs, _⟩ := List.lookup_eq_some_iff.mp he
    simp [hxs]
  refine ⟨(fits _ hi).step, .inr ⟨e,(History.isMargin_record s matched e).2 hm,hwithin,?_,?_⟩⟩
  · change atDepth (s.depth + 1) _ < _
    rw [atDepth_succ (fits _ hi), ← hval]
    exact benchmark_lt_record_own he
  · intro j hj ne
    obtain ⟨f,hf,_,_,_⟩ := matchFor _ hj
    change _ < atDepth (s.depth + 1) _
    rw [record_other hf (distinct _ hi _ hj ne.symm _ _ he hf) ⟨(i,e),member,rfl⟩,
      atDepth_succ (fits _ hj)]
    exact (SymbolicValue.extend_lt_extend_same _ (show (-1 : ℚ) < 0 by decide)).trans_le
      (SymbolicValue.extend_le_extend ((v.valued.depth_margin hm (ha _ hj)).trans
        (length_atDepth (fits _ hj)).symm)
        (caps _ hj _ hi e he) 0)

end EnvyFreeCake.SubCore.Recursive
