module

public import Envyfreecakecutting.SubCore.Recursive.Gaps
import all Envyfreecakecutting.SubCore.Recursive.Gaps
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Recursive.Program
import all Envyfreecakecutting.SubCore.Trim.Program
import all Envyfreecakecutting.SubCore.Trim.Symbolic

/-! # The contested marking round

Targets are fixed before the first mark. Later refinements append zeros to each target.
A task either skips a piece that is too small or produces a distinct margin at its
target. Later tasks preserve that equality for the marker.
-/

namespace EnvyFreeCake.SubCore.Recursive

open Algolean.Algorithms

public theorem length_atDepth {d : ℕ} {x : SymbolicValue} (h : (ofLex x).2.length ≤ d) :
    (ofLex (atDepth d x)).2.length = d := by simp [atDepth, Nat.add_sub_of_le h]

@[simp] public theorem atDepth_length (x : SymbolicValue) : atDepth (ofLex x).2.length x = x := by
  apply ofLex.injective
  simp [atDepth]

public theorem atDepth_succ {d : ℕ} {x : SymbolicValue} (h : (ofLex x).2.length ≤ d) :
    atDepth (d + 1) x = (atDepth d x).extend 0 := by
  simp [atDepth, SymbolicValue.extend, Nat.succ_sub h, List.replicate_succ', List.append_assoc]

public theorem atDepth_atDepth {d n : ℕ} {x : SymbolicValue}
    (hx : (ofLex x).2.length ≤ d) (hd : d ≤ n) : atDepth n (atDepth d x) = atDepth n x := by
  induction n, hd using Nat.le_induction with
  | base => simpa only [length_atDepth hx] using atDepth_length (atDepth d x)
  | succ n hn ih => rw [atDepth_succ (by simpa [length_atDepth hx] using hn), ih, ← atDepth_succ (hx.trans hn)]

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {a : AllocInstance α UnitI} {observers : Finset α}

/-- A mark made by another agent or on another label simply pads the value of a saved margin. -/
public theorem History.OrderedKeys.mark_other {hist next : History α ι} (keys : hist.OrderedKeys)
    {agent i : α} {margin e old : Entry ι} {b : SymbolicValue} (ho : hist.IsMargin old)
    (other : i ≠ agent ∨ old.label ≠ margin.label)
    (h : Value[a, hist.mark agent observers margin b] = some (next, e)) :
    next.value old i = (hist.value old i).extend 0 := by
  simp only [History.mark] at h
  split at h
  · simp at h
  · rename_i gap hg
    have hm := List.mem_of_find?_eq_some hg
    have hgap := (keys _).valid_gap hm
    simp only [Prog.eval_bind, Prog.eval_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hne : old ≠ ⟨margin.label, (gap.left + gap.right) / 2⟩ := by
      rintro rfl
      obtain ⟨d, hd, he⟩ := List.mem_map.mp ho
      rcases (keys _).outside_gap hm hd with h | h <;> dsimp at he <;> linarith
    rcases other with hi | hl <;> simp [*, retained]

/-- Every old terminal value acquires a trailing coordinate. The new key is strictly
inside a gap, even if its physical endpoint coincides with the end of the piece. -/
private theorem terminal_mark {hist next : History α ι} (keys : hist.OrderedKeys)
    {agent : α} {margin e : Entry ι} {b : SymbolicValue}
    (h : Value[a, hist.mark agent observers margin b] = some (next, e)) (l : ι) (i : α) :
    ∃ q, next.value ⟨l, 1⟩ i = (hist.value ⟨l, 1⟩ i).extend q := by
  have right_le {lo hi : ℚ} {gs : List Gap} (c : Gap.Chain lo gs hi) :
      ∀ g ∈ gs, g.right ≤ hi := by
    induction c with
    | nil => simp
    | @cons g gs hi hg tail ih =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · rcases tail.start_or_end with hh | hh
        · obtain ⟨t, ht, he⟩ := List.mem_map.mp hh
          exact he ▸ ((tail.valid_gap ht).le.trans (ih _ ht))
        · exact hh.le
      · exact ih _ hd
  simp only [History.mark] at h
  split at h
  · simp at h
  · rename_i gap hg
    have hm := List.mem_of_find?_eq_some hg
    have hv := (keys _).valid_gap hm
    have hmax := right_le (keys _) gap hm
    simp only [Prog.eval_bind, Prog.eval_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hne : (⟨l, 1⟩ : Entry ι) ≠ ⟨margin.label, (gap.left + gap.right) / 2⟩ := by
      intro he
      have hh := congrArg Entry.position he
      dsimp at hh
      linarith
    simp only [ite_eq_right hne]
    split
    · by_cases hi : i = agent <;> simp [retained, SymbolicValue.refine, hi]
    · exact ⟨0, rfl⟩

/-- Each prospective marker has a genuine input margin and its padded target strictly
exceeds the terminal entry on that label. Both compared vectors have the current depth. -/
private structure Eligible (h : History α ι) (b : α → SymbolicValue) (p : α × Entry ι) : Prop where
  margin : h.IsMargin p.2
  fits : (ofLex (b p.1)).2.length ≤ h.depth
  terminalDepth : (ofLex (h.value ⟨p.2.label, 1⟩ p.1)).2.length = h.depth
  positive : h.value ⟨p.2.label, 1⟩ p.1 < atDepth h.depth (b p.1)

private theorem Eligible.mark {hist next : History α ι} (keys : hist.OrderedKeys) {b : α → SymbolicValue}
    {p : α × Entry ι} (old : Eligible hist b p) {agent : α} {margin e} {v}
    (h : Value[a, hist.mark agent observers margin v] = some (next, e)) : Eligible next b p := by
  have hd := (mark_spec a observers h).2.1
  obtain ⟨q, hq⟩ := terminal_mark keys h p.2.label p.1
  refine ⟨(isMargin_mark a _ _ h).2 _ old.margin, hd ▸ old.fits.step, ?_, ?_⟩
  · simp [hq, old.terminalDepth, hd]
  · rw [hq, hd, atDepth_succ old.fits]
    exact SymbolicValue.extend_lt_extend (old.terminalDepth.trans (length_atDepth old.fits).symm)
      old.positive _ _

/-- Every marking task terminates successfully, including in the case of tied
physical values. Skipping an under-valued piece consumes no witness. -/
private theorem markStage_exists {hist : History α ι} (keys : hist.OrderedKeys)
    (b : α → SymbolicValue) (tasks : List (α × Entry ι)) (ok : ∀ p ∈ tasks, Eligible hist b p) :
    ∃ next marks, Value[a, markStage observers b tasks hist] = some (next, marks) := by
  induction tasks generalizing hist with
  | nil => exact ⟨hist, [], by simp [markStage]⟩
  | cons p tail ih =>
    obtain ⟨agent, margin⟩ := p
    have first := ok (agent, margin) (by simp)
    rw [markStage]
    split
    · exact ih keys (fun p hp ↦ ok p (by simp [hp]))
    · rename_i hle
      obtain ⟨next, e, he⟩ := keys.mark_exists a agent observers margin _ first.margin
        (of_decide_eq_true hle) first.positive
      obtain ⟨final, marks, hh⟩ := ih (keys.mark a agent observers he).1
        (fun p hp ↦ (ok p (by simp [hp])).mark keys he)
      exact ⟨final, (agent, e) :: marks, by simp [he, hh]⟩

end EnvyFreeCake.SubCore.Recursive
