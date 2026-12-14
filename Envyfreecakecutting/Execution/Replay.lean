/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Basic

/-!
# Running a protocol with a list of mark replies

A mark may have several correct answers. Each mark consumes one entry from the list,
even if the question has been asked before. Evaluations use the agent's interval value.
Missing or incorrect entries fall back to Algolean's answer. The list is used only
to describe executions in proofs. The program itself never receives it.
-/

namespace EnvyFreeCake

open Algolean.Algorithms Cslib

variable {α X Y : Type} (a : AllocInstance α UnitI) (tape : List UnitI)

namespace Replay

/-- An attainable target requires an exact answer. Otherwise the agent returns one. -/
public def Legal (v : ValFunction UnitI) (x : UnitI) (t : ℝ) (z : UnitI) : Prop :=
  intervalValue v x z = t ∨ (¬ ∃ y, intervalValue v x y = t) ∧ (z : ℝ) = 1

public theorem legal_iff {v : ValFunction UnitI} {x z : UnitI} {t : ℝ} :
    Legal v x t z ↔ intervalValue v x z = t ∨
      (¬ ∃ y, intervalValue v x y = t) ∧ (z : ℝ) = 1 := by rfl

/-- Any endpoint attaining the target is a legal reply, including on a plateau. -/
public theorem Legal.of_eq {v : ValFunction UnitI} {x z : UnitI} {t : ℝ}
    (h : intervalValue v x z = t) : Legal v x t z :=
  legal_iff.mpr (Or.inl h)

public theorem legal_default (agent : α) (x : UnitI) (t : ℝ) :
    Legal (a.valFuns agent) x t ((RobertsonWebbModel a).evalQuery (.mark agent x t)) := by
  classical
  simp only [Legal, intervalValue_eq, RobertsonWebbModel]
  split
  · rename_i h
    exact Or.inl h.choose_spec
  · exact Or.inr ⟨by assumption, rfl⟩

open Classical in
/-- Use a supplied reply precisely when it meets the mark specification. -/
public noncomputable def mark (agent : α) (x : UnitI) (t : ℝ) : UnitI :=
  match tape with
  | [] => (RobertsonWebbModel a).evalQuery (.mark agent x t)
  | z :: _ => if Legal (a.valFuns agent) x t z then z
    else (RobertsonWebbModel a).evalQuery (.mark agent x t)

public theorem legal_mark (agent : α) (x : UnitI) (t : ℝ) :
    Legal (a.valFuns agent) x t (mark a tape agent x t) := by
  cases tape <;> simp only [mark]
  · exact legal_default ..
  split
  · assumption
  · exact legal_default ..

/-- The answer to a single query with the remaining list of proposed marks. -/
public noncomputable def answer (q : RobertsonWebbQuery α X) : X :=
  match q with
  | .eval i x y => (RobertsonWebbModel a).evalQuery (.eval i x y)
  | .mark i x t => mark a tape i x t

private noncomputable def execute (p : Prog (RobertsonWebbQuery α) X)
    (ts : List UnitI) : X × RWCosts :=
  match p with
  | .pure x => (x, 0)
  | .liftBind q f =>
    let c := (RobertsonWebbModel a).cost q
    let r := execute (f (answer a ts q)) (ts.drop c.marks)
    (r.1, c + r.2)

/-- Result when the successive mark replies are drawn from `tape`. -/
public noncomputable def eval (p : Prog (RobertsonWebbQuery α) X) := (execute a p tape).1

/-- Query counts on the same execution. -/
public noncomputable def time (p : Prog (RobertsonWebbQuery α) X) := (execute a p tape).2

end Replay

scoped notation "Value[" a ", " t ", " p "]" => Replay.eval a t p
scoped notation "Complexity[" a ", " t ", " p "]" => Replay.time a t p

namespace Replay

variable (p : Prog (RobertsonWebbQuery α) X) (f : X → Prog (RobertsonWebbQuery α) Y)

@[simp] public theorem eval_pure (x : X) :
    Value[a, tape, (pure x : Prog (RobertsonWebbQuery α) X)] = x := by rfl

@[simp] public theorem time_pure (x : X) :
    Complexity[a, tape, (pure x : Prog (RobertsonWebbQuery α) X)] = 0 := by rfl

@[simp] public theorem eval_lift (q : RobertsonWebbQuery α X) :
    Value[a, tape, FreeM.lift q] = answer a tape q := by rfl

@[simp] public theorem time_lift (q : RobertsonWebbQuery α X) :
    Complexity[a, tape, FreeM.lift q] = (RobertsonWebbModel a).cost q := by
  change (RobertsonWebbModel a).cost q + 0 = _
  rw [add_zero]

private theorem execute_bind :
    execute a (p >>= f) tape =
      let r := execute a p tape
      let s := execute a (f r.1) (tape.drop r.2.marks)
      (s.1, r.2 + s.2) := by
  induction p generalizing tape with
  | pure x =>
    change execute a (f x) tape = ((execute a (f x) tape).1, 0 + (execute a (f x) tape).2)
    simp
  | liftBind q k ih =>
    change execute a (.liftBind q (fun x ↦ k x >>= f)) tape = _
    simp only [execute, ih, List.drop_drop, add_assoc, RWCosts.add_marks]

@[simp] public theorem eval_bind :
    Value[a, tape, p >>= f] =
      Value[a, tape.drop Complexity[a, tape, p].marks, f Value[a, tape, p]] := by
  have h := congrArg Prod.fst (execute_bind a tape p f)
  exact h

@[simp] public theorem time_bind :
    Complexity[a, tape, p >>= f] = Complexity[a, tape, p] +
      Complexity[a, tape.drop Complexity[a, tape, p].marks, f Value[a, tape, p]] :=
  congrArg Prod.snd (execute_bind a tape p f)

@[simp] public theorem eval_map (g : X → Y) :
    Value[a, tape, g <$> p] = g Value[a, tape, p] := by
  rw [← bind_pure_comp, eval_bind, eval_pure]

@[simp] public theorem time_map (g : X → Y) :
    Complexity[a, tape, g <$> p] = Complexity[a, tape, p] := by
  rw [← bind_pure_comp, time_bind, time_pure, add_zero]

/-- The replies still available after the execution recorded by `h`. -/
public noncomputable abbrev remaining {a : AllocInstance α UnitI} {tape : List UnitI}
    {p : Prog (RobertsonWebbQuery α) X} {x : X} (_h : Value[a, tape, p] = x) :=
  tape.drop Complexity[a, tape, p].marks

private theorem execute_eq (h : tape = [] ∨ Complexity[a, p].marks = 0) :
    execute a p tape = (Value[a, p], Complexity[a, p]) := by
  induction p generalizing tape with
  | pure => rfl
  | liftBind q k ih =>
    rw [Prog.eval_liftBind, Prog.time_liftBind]
    rw [Prog.time_liftBind] at h
    have eq : answer a tape q = (RobertsonWebbModel a).evalQuery q := by
      cases q with
      | eval => rfl
      | mark =>
        have : tape = [] := h.resolve_right (by simp [RobertsonWebbModel])
        subst tape
        rfl
    simp only [execute, eq]
    rw [ih _ _ (h.imp (by simp +contextual) fun h ↦ (Nat.add_eq_zero_iff.mp h).2)]

@[simp] public theorem eval_nil : Value[a, [], p] = Value[a, p] :=
  congrArg Prod.fst (execute_eq a [] p (.inl rfl))

@[simp] public theorem time_nil : Complexity[a, [], p] = Complexity[a, p] :=
  congrArg Prod.snd (execute_eq a [] p (.inl rfl))

public theorem eval_of_no_marks (h : Complexity[a, p].marks = 0) :
    Value[a, tape, p] = Value[a, p] :=
  congrArg Prod.fst (execute_eq a tape p (.inr h))

public theorem time_of_no_marks (h : Complexity[a, p].marks = 0) :
    Complexity[a, tape, p] = Complexity[a, p] :=
  congrArg Prod.snd (execute_eq a tape p (.inr h))

end Replay
end EnvyFreeCake
