/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.TwoAgent.Program
import all Envyfreecakecutting.SubCore.TwoAgent.Program
import all Envyfreecakecutting.SubCore.Trim.Program
public import Envyfreecakecutting.SubCore.Trim.Verification
public import Envyfreecakecutting.SubCore.Verification

/-!
# Fairness and query counts for two-agent SubCore

Whether the agents choose different favorites or compete for one piece, each values their share
at least as highly as the other's or any unused piece. At least one share is a whole input
piece. With values already stored, different favorites require no queries, and a contest costs
at most two marks and two evaluations per observing agent.
-/

namespace EnvyFreeCake.SubCore.TwoAgent

open Algolean.Algorithms MeasureTheory Residue

variable {α ι : Type} [DecidableEq α] (a : AllocInstance α UnitI) (holder agent : α)
    (agents : Finset α) (cache : α → Component → ℝ)

private theorem add_two_trims {c d : RWCosts} {n : ℕ} (hc : c ≤ ⟨n, 1⟩) (hd : d ≤ ⟨n, 1⟩) :
    c + d ≤ ⟨2 * n, 2⟩ := by
  obtain ⟨hc₁, hc₂⟩ := hc
  obtain ⟨hd₁, hd₂⟩ := hd
  dsimp at hc₁ hc₂ hd₁ hd₂
  exact ⟨by change c.evals + d.evals ≤ 2 * n; omega,
    by change c.marks + d.marks ≤ 2; omega⟩

variable {tape : List UnitI}

public theorem time_markBoth_le (cs : List Component) (target : α → SymbolicValue) :
    Complexity[a, tape, markBoth holder agent agents cache cs target] ≤ ⟨2 * agents.card, 2⟩ := by
  simp only [markBoth, Replay.time_bind]
  split <;> simp only [Replay.time_bind, Replay.time_pure, add_zero] <;>
    exact add_two_trims (time_placeTrim_le ..) (time_placeTrim_le ..)

@[simp] public theorem time_markBoth_nil (target : α → SymbolicValue) :
    Complexity[a, tape, markBoth holder agent agents cache [] target] = 0 := by
  simp only [markBoth, Replay.time_bind, time_placeTrim_nil, zero_add]
  split <;> simp only [Replay.time_bind, Replay.time_pure, add_zero]
  · rw [PrefixCut.prefix_nil, time_placeTrim_nil]
  · rw [PrefixCut.suffix_nil, time_placeTrim_nil]

/-- Every maintained row is valid on the final elementary partition of the contested piece
and still valid on any other previously cached piece. -/
public theorem markBoth_cacheCorrect (cs ds : List Component) (target : α → SymbolicValue)
    (i : α) (hi : i ∈ agents) [NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (hc : CacheCorrect (a.valFuns i) (cache i) cs) (hd : CacheCorrect (a.valFuns i) (cache i) ds) :
    let marks := Value[a, tape, markBoth holder agent agents cache cs target]
    CacheCorrect (a.valFuns i) (marks.cache i) (marks.components ++ ds) := by
  let top j := heldValue holder j (cs.map (cache j)).sum
  let first := Value[a, tape, placeTrim holder agents cache cs
    (fun _ ↦ emptyValue) top (target holder)]
  obtain ⟨hp, hs⟩ := cacheCorrect_append.mp
    (placeTrim_cacheCorrect (tape := tape) a holder agents cache cs (fun _ ↦
      emptyValue) top (target holder) i hi hc)
  have old := placeTrim_cacheCorrect_of_cacheCorrect (tape := tape) a holder agents cache cs
    (fun _ ↦ emptyValue) top (target holder) i hi hc hd
  simp only [markBoth, Replay.eval_bind]
  split <;> simp only [Replay.eval_bind, Replay.eval_pure, Marks.components, Marks.cache]
  · exact cacheCorrect_append.mpr ⟨cacheCorrect_append.mpr
      ⟨placeTrim_cacheCorrect a agent agents first.cache _ _ _ _ i hi hp,
       placeTrim_cacheCorrect_of_cacheCorrect a agent agents first.cache _ _ _ _ i hi hp hs⟩,
      placeTrim_cacheCorrect_of_cacheCorrect a agent agents first.cache _ _ _ _ i hi hp old⟩
  · exact cacheCorrect_append.mpr ⟨cacheCorrect_append.mpr
      ⟨placeTrim_cacheCorrect_of_cacheCorrect a agent agents first.cache _ _ _ _ i hi hs hp,
       placeTrim_cacheCorrect a agent agents first.cache _ _ _ _ i hi hs⟩,
      placeTrim_cacheCorrect_of_cacheCorrect a agent agents first.cache _ _ _ _ i hi hs old⟩

private noncomputable abbrev mass (i : α) (cs : List Component) :=
  ((a.valFuns i).val : Measure UnitI).real (carrier cs)

private theorem root_positive {x : ℝ} (hx : 0 ≤ x) : emptyValue < outsideValue x := by
  rcases hx.lt_or_eq with h | h
  · exact Prod.Lex.lt_iff.mpr (.inl h)
  · exact Prod.Lex.lt_iff.mpr (.inr ⟨h, List.Lex.rel (by decide : (0 : ℚ) < 1)⟩)

private theorem root_feasible {x y : ℝ} (h : x ≤ y)
    (i : α) : outsideValue x ≤ heldValue holder i y := by
  apply Prod.Lex.toLex_mono
  refine ⟨h, ?_⟩
  by_cases he : i = holder <;> simp only [he, ↓reduceIte] <;> decide

/-- Both markers attain their targets. The ordered suffix table distinguishes their
marks for every maintained agent, even when the physical endpoints coincide. -/
public structure Marks.AtTargets {cs : List Component} (marks : Marks α cs)
    (a : AllocInstance α UnitI) (holder agent : α) (agents : Finset α)
    (target : α → SymbolicValue) : Prop where
  physical_margin : ∀ i ∈ agents, (ofLex (marks.marginValue agent (target agent) i)).1 =
    ((a.valFuns i).val : Measure UnitI).real (carrier marks.margin.suffix)
  ordered : ∀ i ∈ agents,
    marks.winningValue agent (target agent) i < marks.marginValue agent (target agent) i
  winner_eq : let w := marks.winner holder agent
    marks.winningValue agent (target agent) w = ((target w).extend 0).extend 0
  loser_eq : let l := marks.loser holder agent
    marks.marginValue agent (target agent) l = ((target l).extend 0).extend 0

/-- The order on the two marks turns the winning mark's equality into a strict guarantee
at the boundary the winner actually receives. -/
public theorem Marks.AtTargets.target_lt_margin {cs : List Component} {marks : Marks α cs}
    {a : AllocInstance α UnitI} {holder agent : α} {agents : Finset α} {target : α → SymbolicValue}
    (h : marks.AtTargets a holder agent agents target)
    (hw : marks.winner holder agent ∈ agents) :
    let w := marks.winner holder agent
    ((target w).extend 0).extend 0 < marks.marginValue agent (target agent) w :=
  h.winner_eq.symm.trans_lt (h.ordered _ hw)

private theorem first_trim_spec [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {cs : List Component}
    (ho : Ordered cs) (hc : ∀ i ∈ agents, CacheCorrect (a.valFuns i) (cache i) cs)
    {x : ℝ} (hn : 0 ≤ x) (hf : x ≤ (cs.map (cache holder)).sum) :
    let target := outsideValue x
    let top i := heldValue holder i (cs.map (cache i)).sum
    let first := Value[a, tape, placeTrim holder agents cache cs
      (fun _ ↦ emptyValue) top target]
    let bot' i := retained holder i emptyValue target
    let top' i := retained holder i (top i) target
    (∀ i ∈ agents, (ofLex (first.value i)).1 = mass a i first.cut.suffix) ∧
    (∀ i ∈ agents, (ofLex (top' i)).1 =
      mass a i first.cut.prefix + (ofLex (first.value i)).1) ∧
    (∀ i ∈ agents, bot' i < first.value i ∧ first.value i < top' i) ∧
    (∀ i ∈ agents, CacheCorrect (a.valFuns i) (first.cache i) first.cut.prefix ∧
      CacheCorrect (a.valFuns i) (first.cache i) first.cut.suffix) ∧
    (∀ i, (ofLex (first.value i)).2.length = 3) := by
  intro target top first bot' top'
  have hpos := root_positive hn
  have htop := root_feasible holder hf holder
  have gap i (h : i ∈ agents) : (ofLex (top i)).1 = mass a i cs + (ofLex emptyValue).1 := by
    simpa [top, heldValue, emptyValue] using sum_cache_eq_measureReal _ ho (hc i h)
  have phys i (h : i ∈ agents) : (ofLex (first.value i)).1 = mass a i first.cut.suffix := by
    simpa [first, emptyValue] using placeTrim_physical (tape := tape) a holder agents cache cs
      (fun _ ↦ emptyValue) top target i h ho (hc i h) (gap i h) hpos htop
  have ordered i (h : i ∈ agents) : bot' i < first.value i ∧ first.value i < top' i := by
    have nonneg : 0 ≤ (cs.map (cache i)).sum := by
      rw [sum_cache_eq_measureReal _ ho (hc i h)]; exact measureReal_nonneg
    exact placeTrim_between (tape := tape) a holder agents cache cs
      (fun _ ↦ emptyValue) top target i h ho
      (hc i h) (gap i h) rfl rfl ((root_positive nonneg).trans_le (root_feasible holder le_rfl i))
      hpos htop
  have rows i (h : i ∈ agents) := cacheCorrect_append.mp
    (placeTrim_cacheCorrect (tape := tape) a holder agents cache cs (fun _ ↦
      emptyValue) top target i h (hc i h))
  have dim i : (ofLex (first.value i)).2.length = 3 :=
    length_placeTrim a holder agents cache cs (fun _ ↦ emptyValue) top target i rfl rfl
  refine ⟨phys, ?_, ordered, rows, dim⟩
  intro i hi
  simpa only [top', physical_retained, gap i hi, phys i hi, emptyValue, ofLex_toLex, add_zero]
    using (first.cut.measureReal_prefix_add_suffix ho ((a.valFuns i).val : Measure UnitI)).symm

/-- At the losing boundary the winner exceeds its own target and the loser is exactly
indifferent to its outside option. Both comparisons include the two new coordinates. -/
public theorem markBoth_spec [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (hne : agent ≠ holder) (hh : holder ∈ agents) (ha : agent ∈ agents) {cs : List Component}
    (ho : Ordered cs) (hc : ∀ i ∈ agents, CacheCorrect (a.valFuns i) (cache i) cs)
    (outside : α → ℝ) (hn : ∀ i ∈ agents, 0 ≤ outside i)
    (hf : ∀ i ∈ ({holder, agent} : Finset α), outside i ≤ (cs.map (cache i)).sum) :
    let target i := outsideValue (outside i)
    let marks := Value[a, tape, markBoth holder agent agents cache cs target]
    marks.AtTargets a holder agent agents target := by
  intro target marks
  let top i := heldValue holder i (cs.map (cache i)).sum
  let first := Value[a, tape, placeTrim holder agents cache cs
    (fun _ ↦ emptyValue) top (target holder)]
  let bot' i := retained holder i emptyValue (target holder)
  let top' i := retained holder i (top i) (target holder)
  let b := (target agent).extend 0
  obtain ⟨phys, gap, ordered, rows, dim⟩ := first_trim_spec (tape := tape) a holder agents
    cache ho hc (hn holder hh) (hf holder (by simp))
  change ∀ i ∈ agents, (ofLex (first.value i)).1 = mass a i first.cut.suffix at phys
  change ∀ i, (ofLex (first.value i)).2.length = 3 at dim
  have botAgent : bot' agent < b := by
    simpa [bot', retained, hne, b] using
      SymbolicValue.extend_lt_extend (by rfl) (root_positive (hn agent ha)) 0 0
  have topAgent : b ≤ top' agent := by
    simpa [top', retained, hne, b] using SymbolicValue.extend_le_extend (by rfl)
      (root_feasible holder (hf agent (by simp)) agent) 0
  simp only [marks, markBoth, Replay.eval_bind]
  by_cases left : first.value agent < b
  · dsimp only [first, top, b] at left
    simp only [decide_eq_true left, Replay.eval_bind, Replay.eval_pure]
    refine ⟨fun i h ↦ ?_, fun i h ↦ ?_, ?_, placeTrim_value_self ..⟩
    · dsimp only [Marks.marginValue, Marks.margin]
      rw [first.cut.measureReal_suffix_withinPrefix _ ho]
      simpa only [phys i h] using placeTrim_physical a agent agents first.cache first.cut.prefix
        first.value top' b i h (first.cut.ordered_prefix ho) (rows i h).1 (gap i h) left topAgent
    · exact (placeTrim_between a agent agents first.cache first.cut.prefix first.value top' b
        i h (first.cut.ordered_prefix ho) (rows i h).1 (gap i h)
        (by simp [dim, top', top, heldValue]) (by simp [b, target, outsideValue,
          top', top, heldValue])
        (ordered i h).2 left topAgent).1
    · simp [Marks.winner, Marks.winningValue, retained, hne.symm, target]
  · dsimp only [first, top, b] at left
    simp only [decide_eq_false left, Replay.eval_bind, Replay.eval_pure]
    refine ⟨fun i h ↦ (physical_retained ..).trans (phys i h), fun i h ↦ ?_,
      placeTrim_value_self .., ?_⟩
    · have gap' : (ofLex (first.value i)).1 = mass a i first.cut.suffix + (ofLex (bot' i)).1 := by
        simp [bot', emptyValue, phys i h]
      exact (placeTrim_between a agent agents first.cache first.cut.suffix bot' first.value b
        i h (first.cut.ordered_suffix ho) (rows i h).2 gap'
        (by simp [bot', emptyValue, dim]) (by simp [b, target, outsideValue, dim])
        (ordered i h).1 botAgent (le_of_not_gt left)).2
    · simp [Marks.loser, Marks.marginValue, retained, hne.symm, target]

variable [LinearOrder ι] (pieces : ι → List Component) (label : ι) (available : Finset ι)
    (h : (available.erase label).Nonempty)

/-- Two root contestants need at most two marks and two evaluations per maintained row. -/
public theorem time_contested_le :
    Complexity[a, contested holder agent agents cache pieces label available h] ≤
      ⟨2 * agents.card, 2⟩ := by
  simp only [contested, Prog.time_bind, time_oneAgent, zero_add, Prog.time_pure, add_zero]
  simpa only [Replay.time_nil] using
    time_markBoth_le (tape := []) a holder agent agents cache (pieces label) _

/-- A contested empty input piece is resolved entirely by the symbolic coordinates. -/
@[simp] public theorem time_contested_of_nil (hempty : pieces label = []) :
    Complexity[a, contested holder agent agents cache pieces label available h] = 0 := by
  simp only [contested, Prog.time_bind, time_oneAgent, zero_add, Prog.time_pure, add_zero]
  rw [hempty, ← Replay.time_nil, time_markBoth_nil]

@[simp] public theorem Marks.pair_winner_loser {cs} (marks : Marks α cs) (holder agent : α) :
    ({marks.winner holder agent, marks.loser holder agent} : Finset α) = {holder, agent} := by
  cases marks <;> simp [Marks.winner, Marks.loser, Finset.pair_comm]

omit [DecidableEq α] in
public theorem Marks.winner_ne_loser {cs} (marks : Marks α cs) {holder agent : α}
    (hne : agent ≠ holder) :
    marks.winner holder agent ≠ marks.loser holder agent := by
  cases marks <;> simp [Marks.winner, Marks.loser, hne, hne.symm]

private theorem pair_contract {pieces : ι → List Component} {available : Finset ι} {w l : α}
    (hne : w ≠ l) (secondary : α → ι → List ℚ) (assign : α → Share α pieces)
    (benchmark : α → SymbolicValue) {c : ι} (hmem : c ∈ available)
    (hw : (assign w).label = c) (hl : (assign l).label ∈ available.erase c)
    (hwhole : assign l = Share.whole pieces secondary (assign l).label)
    (hs : ∀ i ∈ ({w,l} : Finset α), benchmark i ≤ (assign i).value a i)
    (hbest : ∀ i ∈ ({w,l} : Finset α), ∀ j ∈ available.erase c,
      (Share.whole pieces secondary j).value a i ≤ benchmark i)
    (hindiff : (assign w).value a l ≤ benchmark l) :
    Neat a secondary available {w,l} assign ∧ MeetsBenchmarks a benchmark {w,l} assign ∧
      HasWhole secondary {w,l} assign := by
  have roles {i : α} : i ∈ ({w,l} : Finset α) ↔ i = w ∨ i = l := by simp
  have hd := Finset.ne_of_mem_erase hl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, meetsBenchmarks_iff.mpr hs, hasWhole_iff.mpr ⟨l, by simp, hwhole⟩⟩
  · intro i hi
    rcases roles.mp hi with rfl | rfl
    · exact hw ▸ hmem
    · exact Finset.mem_of_mem_erase hl
  · intro i hi j hj he
    rcases roles.mp hi with rfl | rfl <;> rcases roles.mp hj with rfl | rfl <;> grind
  · intro i hi j hj hfree
    have hjc : j ≠ c := fun he ↦
      hfree ((hw.trans he.symm) ▸ label_mem_occupied assign (by simp : w ∈ ({w, l} : Finset α)))
    exact (hbest i hi j (Finset.mem_erase.mpr ⟨hjc,hj⟩)).trans (hs i hi)
  · intro i hi j hj
    rcases roles.mp hi with hi | hi <;> rcases roles.mp hj with hj | hj
    · simp [hi,hj]
    · subst i; subst j
      calc
        _ = _ := congrArg (fun s : Share α pieces ↦ s.value a w) hwhole
        _ ≤ _ := (hbest w (by simp) _ hl).trans (hs w (by simp))
    · subst i; subst j
      exact hindiff.trans (hs l (by simp))
    · simp [hi,hj]

private theorem contest_of_marks (hne : agent ≠ holder) (hm : label ∈ available)
    (marks : Marks α (pieces label)) (outside : α → ι)
    (member : ∀ i, outside i ∈ available.erase label)
    (obs : ({holder, agent} : Finset α) ⊆ agents)
    (amount_eq : ∀ i ∈ agents, ((pieces (outside i)).map (cache i)).sum =
      mass a i (pieces (outside i)))
    (hmarks : marks.AtTargets a holder agent agents
      (fun i ↦ outsideValue ((pieces (outside i)).map (cache i)).sum)) :
    let result : Contest α ι pieces label := ⟨marks, outside⟩
    let secondary := result.secondary holder agent cache
    let assign := result.assign holder agent cache
    let bench i : SymbolicValue := toLex (mass a i (pieces (outside i)), outsideSecondary)
    let players : Finset α := {holder, agent}
    (∀ i ∈ players, ∀ j ∈ available.erase label, (Share.whole pieces secondary j).value a i ≤
      bench i) →
    Neat a secondary available players assign ∧ MeetsBenchmarks a bench players assign ∧
      HasWhole secondary players assign := by
  intro result secondary assign bench players alt
  let amount i := ((pieces (outside i)).map (cache i)).sum
  let target i := outsideValue (amount i)
  let w := marks.winner holder agent
  let l := marks.loser holder agent
  have pair : ({w, l} : Finset α) = players := marks.pair_winner_loser holder agent
  have distinct : w ≠ l := marks.winner_ne_loser hne
  have hw : w ∈ players := pair ▸ Finset.mem_insert_self _ _
  have hl : l ∈ players := pair ▸ (by simp : l ∈ ({w,l} : Finset α))
  have wl : (assign w).label = label := by simp [assign, Contest.assign, w, result]
  have loser : assign l = Share.whole pieces secondary (outside l) := by
    change (if l = w then _ else _) = _
    rw [ite_eq_right distinct.symm]
  have ll : (assign l).label = outside l := by rw [loser]; simp
  have awarded i (hi : i ∈ agents) : (assign w).value a i =
      marks.marginValue agent (target agent) i := by
    simp only [assign, Contest.assign, result, w, ite_true, Share.value_mk]
    change toLex (mass a i marks.margin.suffix,
      (ofLex (marks.marginValue agent (target agent) i)).2) = _
    exact congrArg toLex (Prod.ext (hmarks.physical_margin i hi).symm rfl)
  have payoff i (hi : i ∈ agents) : ((target i).extend 0).extend 0 = bench i := by
    apply ofLex.injective
    apply Prod.ext
    · simp [target, outsideValue, bench, amount, amount_eq i hi]
    · simp [target, outsideValue, outsideSecondary, bench]
  have wholeValue : (assign l).value a l = bench l := by
    rw [loser, Share.value_whole]
    simp [bench, secondary, Contest.secondary, Finset.ne_of_mem_erase (member l)]
  rw [← pair]
  apply pair_contract a distinct secondary assign bench hm wl (ll ▸ member l) (ll ▸ loser)
  · intro i hi
    obtain rfl | rfl : i = w ∨ i = l := by simpa using hi
    · rw [awarded _ (obs hw), ← payoff _ (obs hw)]; exact (hmarks.target_lt_margin (obs hw)).le
    · exact wholeValue.ge
  · intro i hi
    exact alt i (pair ▸ hi)
  · rw [awarded _ (obs hl), ← payoff _ (obs hl)]
    exact hmarks.loser_eq.le

/-- A contested two-agent root insertion gives a neat allocation with a whole outside piece.
Each agent attains the value of its own best uncontested piece, in the final symbolic order. -/
public theorem contested_spec [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (hne : agent ≠ holder) (hh : holder ∈ agents) (ha : agent ∈ agents) (hm : label ∈ available)
    (ho : ∀ j ∈ available, Ordered (pieces j))
    (hc : ∀ i ∈ agents, ∀ j ∈ available, CacheCorrect (a.valFuns i) (cache i) (pieces j))
    (hf : ∀ i ∈ ({holder, agent} : Finset α), ∀ j ∈ available.erase label,
      ((a.valFuns i).val : Measure UnitI).real (carrier (pieces j)) ≤
        ((a.valFuns i).val : Measure UnitI).real (carrier (pieces label))) :
    let result := Value[a, contested holder agent agents cache pieces label available h]
    let secondary := result.secondary holder agent cache
    let assign := result.assign holder agent cache
    let benchmark i := toLex (((a.valFuns i).val : Measure UnitI).real
        (carrier (pieces (result.outside i))),
      outsideSecondary)
    Neat a secondary available {holder, agent} assign ∧
      MeetsBenchmarks a benchmark {holder, agent} assign ∧
        HasWhole secondary {holder, agent} assign := by
  let others := available.erase label
  let favorite i := Value[a, oneAgent i cache pieces others h]
  let outside i := if i = holder then favorite holder else favorite agent
  let amount i := ((pieces (outside i)).map (cache i)).sum
  let target i := outsideValue (amount i)
  let marks := Value[a, markBoth holder agent agents cache (pieces label) target]
  let result : Contest α ι pieces label := ⟨marks, outside⟩
  let assign := result.assign holder agent cache
  let secondary := result.secondary holder agent cache
  let bench i : SymbolicValue := toLex (mass a i (pieces (outside i)), outsideSecondary)
  let players : Finset α := {holder, agent}
  simp only [contested, Prog.eval_bind, Prog.eval_pure]
  change Neat a secondary available players assign ∧ MeetsBenchmarks a bench players assign ∧
    HasWhole secondary players assign
  have member i : outside i ∈ others := by
    simp only [outside]; split <;> exact eval_oneAgent_mem ..
  have obs : players ⊆ agents := Finset.insert_subset hh (Finset.singleton_subset_iff.mpr ha)
  have amount_eq i (hi : i ∈ agents) : amount i = mass a i (pieces (outside i)) :=
    sum_cache_eq_measureReal _ (ho _ (Finset.mem_of_mem_erase (member i)))
      (hc i hi _ (Finset.mem_of_mem_erase (member i)))
  have orig i (hi : i ∈ agents) := sum_cache_eq_measureReal _ (ho _ hm) (hc i hi _ hm)
  have hmarks := markBoth_spec (tape := []) a holder agent agents cache hne hh ha (ho _ hm)
    (fun i hi ↦ hc i hi _ hm) amount (fun i hi ↦ amount_eq i hi ▸ measureReal_nonneg)
    (fun i hi ↦ by rw [amount_eq i (obs hi), orig i (obs hi)]; exact hf i hi _ (member i))
  simp only [Replay.eval_nil] at hmarks
  have option {i} (hi : i ∈ players) : outside i = favorite i := by
    obtain rfl | rfl : i = holder ∨ i = agent := by simpa [players] using hi
    · simp [outside]
    · simp [outside, hne]
  have alt i (hi : i ∈ players) (j) (hj : j ∈ others) :
      (Share.whole pieces secondary j).value a i ≤ bench i := by
    have best := measureReal_le_oneAgent a i cache pieces others h (fun _ ↦ [1])
      (fun k hk ↦ ho k (Finset.mem_of_mem_erase hk))
      (fun k hk ↦ hc i (obs hi) k (Finset.mem_of_mem_erase hk)) hj
    simp only [Share.value_whole, secondary, Contest.secondary,
      ite_eq_right (Finset.ne_of_mem_erase hj), bench]
    apply Prod.Lex.toLex_mono
    refine ⟨?_, le_rfl⟩
    rwa [option hi]
  exact contest_of_marks a holder agent agents cache pieces label available hne hm marks outside
    member obs amount_eq hmarks alt

variable (hn : 1 < available.card)

public theorem time_run_le :
    Complexity[a, run holder agent agents cache pieces available hn] ≤ ⟨2 * agents.card, 2⟩ := by
  simp only [run, Prog.time_bind, time_oneAgent, time_insertIfFree, zero_add]
  split
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · simpa only [Prog.time_bind, Prog.time_pure, add_zero] using time_contested_le ..

/-- Distinct favorites take the free insertion branch with no new queries. -/
public theorem time_run_of_ne {ne : available.Nonempty}
    (hd : Value[a, oneAgent agent cache pieces available ne] ≠
      Value[a, oneAgent holder cache pieces available ne]) :
    Complexity[a, run holder agent agents cache pieces available hn] = 0 := by
  simp only [run, Prog.time_bind, time_oneAgent, time_insertIfFree, zero_add]
  rw [eval_insertIfFree_of_notMem]
  · simp
  · simpa using hd

/-- End-to-end contract for two agents, including empty physical pieces and tied valuations. -/
public theorem run_spec [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (hne : agent ≠ holder) (hh : holder ∈ agents) (ha : agent ∈ agents)
    (ho : ∀ l ∈ available, Ordered (pieces l))
    (hc : ∀ i ∈ agents, ∀ l ∈ available, CacheCorrect (a.valFuns i) (cache i) (pieces l)) :
    let result := Value[a, run holder agent agents cache pieces available hn]
    let assign := result.assign holder agent cache
    let secondary := result.secondary holder agent cache
    Neat a secondary available {holder, agent} assign ∧
      MeetsBenchmarks a (fun _ ↦ result.zeroBenchmark) {holder, agent} assign ∧
      HasWhole secondary {holder, agent} assign := by
  have ne : available.Nonempty := Finset.card_pos.mp (by omega)
  let fav i := Value[a, oneAgent i cache pieces available ne]
  let sec := fun (_ : α) (_ : ι) ↦ [(1 : ℚ)]
  let initial := fun _ : α ↦ Share.whole pieces sec (fav holder)
  let attempt := insertIfFree agent cache pieces available ne sec {holder} initial
  have member i : fav i ∈ available := eval_oneAgent_mem ..
  have best i (hi : i ∈ agents) {l} (hl : l ∈ available) :
      mass a i (pieces l) ≤ mass a i (pieces (fav i)) :=
    measureReal_le_oneAgent a i cache pieces available ne _ ho (hc i hi) hl
  have mem_iff : fav agent ∈ occupied {holder} initial ↔ fav agent = fav holder := by
    simp [initial]
  by_cases same : fav agent = fav holder
  · have branch : Value[a, attempt] = .contested (fav holder) := by
      exact (eval_insertIfFree_of_mem a agent cache pieces available ne sec {holder} initial
        (mem_iff.mpr same)).trans (congrArg Insertion.contested same)
    simp only [run, Prog.eval_bind]
    rw [branch]
    simp only [Prog.eval_bind, Prog.eval_pure, Result.assign, Result.secondary,
      Result.zeroBenchmark]
    have other := (Finset.one_lt_card_iff_nontrivial.mp hn).erase_nonempty (a := fav holder)
    obtain ⟨neat, thresholds, whole⟩ :=
      contested_spec a holder agent agents cache pieces (fav holder)
      available other hne hh ha (member _) ho hc (by
        intro i hi l hl
        obtain rfl | rfl : i = holder ∨ i = agent := by simpa using hi
        · exact best _ hh (Finset.mem_of_mem_erase hl)
        · rw [← same]; exact best _ ha (Finset.mem_of_mem_erase hl))
    refine ⟨neat, thresholds.mono fun i _ ↦ ?_, whole⟩
    exact Prod.Lex.toLex_mono
      ⟨measureReal_nonneg, (by decide : ([0, 0, 0, 0] : List ℚ) ≤ [1, 0, 0, 0])⟩
  · let updated := Function.update initial agent (Share.whole pieces sec (fav agent))
    have branch : Value[a, attempt] = .assigned updated :=
      eval_insertIfFree_of_notMem a agent cache pieces available ne sec {holder} initial
        (fun h ↦ same (mem_iff.mp h))
    let zero := fun _ : α ↦ (toLex ((0 : ℝ), [(0 : ℚ)]) : SymbolicValue)
    have feasible i : ∃ l ∈ available, zero i ≤ (Share.whole pieces sec l).value a i := by
      refine ⟨fav i, member i, ?_⟩
      simp only [Share.value_whole]
      exact Prod.Lex.toLex_mono ⟨measureReal_nonneg, (by decide : ([0] : List ℚ) ≤ [1])⟩
    obtain ⟨prev, thresholds, _⟩ := oneAgent_contract a holder cache pieces available ne sec
      ho (hc _ hh) zero (feasible holder)
    have extended := insertIfFree_spec a agent cache pieces available ne sec {holder} initial
      (by simpa using hne) prev (by intro i hi; simp [initial]) ho (hc _ ha)
      zero thresholds (feasible agent) branch
    simp only [run, Prog.eval_bind]
    rw [branch]
    simpa only [Prog.eval_pure, Result.assign, Result.secondary, Result.zeroBenchmark,
      Finset.pair_comm holder agent] using extended

end EnvyFreeCake.SubCore.TwoAgent
