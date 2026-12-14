/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Basic

/-!
# Counting the questions in a legal execution

Follow the program one question at a time. An evaluation must report the interval's
value. Each mark may independently choose any correct endpoint. The two counters
increase only at the corresponding questions, regardless of earlier answers.
-/

namespace EnvyFreeCake

open Algolean.Algorithms

variable {α X : Type} (a : AllocInstance α UnitI)

/-- A legal path through the query tree, its result and the two counts along the path. -/
public inductive Runs (a : AllocInstance α UnitI) : Prog (RobertsonWebbQuery α) X →
    X → RWCosts → Prop where
  | pure (x : X) : Runs a (.pure x) x ⟨0, 0⟩
  | eval {agent : α} {x y : UnitI} {k : ℝ → Prog (RobertsonWebbQuery α) X}
      {r : X} {e m : ℕ}
      (tail : Runs a (k (intervalValue (a.valFuns agent) x y)) r ⟨e, m⟩) :
      Runs a (.liftBind (.eval agent x y) k) r ⟨e + 1, m⟩
  | mark {agent : α} {x z : UnitI} {t : ℝ} {k : UnitI → Prog (RobertsonWebbQuery α) X}
      {r : X} {e m : ℕ} (ok : Replay.Legal (a.valFuns agent) x t z)
      (tail : Runs a (k z) r ⟨e, m⟩) :
      Runs a (.liftBind (.mark agent x t) k) r ⟨e, m + 1⟩

variable {a} {p : Prog (RobertsonWebbQuery α) X} {r : X} {c : RWCosts}

/-- Every legal path can be reproduced by listing its actual mark answers in order. -/
public theorem Runs.replay (h : Runs a p r c) :
    ∃ tape, Value[a, tape, p] = r ∧ Complexity[a, tape, p] = c := by
  induction h with
  | pure => exact ⟨[], rfl, rfl⟩
  | @eval agent x y k r e m _ ih =>
    obtain ⟨ts, hv, hc⟩ := ih
    refine ⟨ts, ?_, ?_⟩
    · exact hv
    · change (⟨1, 0⟩ : RWCosts) + Complexity[a, ts, k (intervalValue (a.valFuns agent) x y)] = _
      rw [hc]
      ext <;> simp [Nat.add_comm]
  | @mark agent x z t k r e m ok _ ih =>
    obtain ⟨ts, hv, hc⟩ := ih
    have eq : Replay.mark a (z :: ts) agent x t = z := by simp [Replay.mark, ok]
    refine ⟨z :: ts, ?_, ?_⟩
    · change Value[a, ts, k (Replay.mark a (z :: ts) agent x t)] = r
      rw [eq, hv]
    · change (⟨0, 1⟩ : RWCosts) +
        Complexity[a, ts, k (Replay.mark a (z :: ts) agent x t)] = _
      rw [eq, hc]
      ext <;> simp [Nat.add_comm]

/-- Every replay is a legal execution, with exactly the indicated costs. -/
public theorem runs_replay (a : AllocInstance α UnitI) (tape : List UnitI)
    (p : Prog (RobertsonWebbQuery α) X) :
    Runs a p Value[a, tape, p] Complexity[a, tape, p] := by
  induction p generalizing tape with
  | pure => exact .pure _
  | liftBind q k ih =>
    cases q with
    | eval agent x y =>
      have h := ih (intervalValue (a.valFuns agent) x y) tape
      convert Runs.eval (k := k) h using 1
      · rfl
      · ext <;> simp [Replay.time, Replay.execute, Replay.answer, Nat.add_comm,
          RobertsonWebbModel, intervalValue]
    | mark agent x t =>
      have h := ih (Replay.mark a tape agent x t) (tape.drop 1)
      convert Runs.mark (k := k) (Replay.legal_mark a tape agent x t) h using 1
      · rfl
      · ext <;> simp [Replay.time, Replay.execute, Replay.answer, Nat.add_comm, RobertsonWebbModel]

/-- Algolean's interpreter follows one of the legal paths. -/
public theorem runs_default (a : AllocInstance α UnitI) (p : Prog (RobertsonWebbQuery α) X) :
    Runs a p Value[a, p] Complexity[a, p] := by
  simpa only [Replay.eval_nil, Replay.time_nil] using runs_replay a [] p

end EnvyFreeCake
