/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Extraction.Attempt
import all Envyfreecakecutting.Extraction.Attempt

/-!
# The three outcomes of an extraction attempt

Each lemma follows one successful path through the program. The hypotheses record the
answers from extraction and, for a dispute, the result of running Core on the residue.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms Discrepancy GoLeft Core.Sweep

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI} {rounds : List (ℕ × Core.Result n)}
    {p rest : Piece n} {block : ℕ}


public theorem attempt_of_accepted {entries : List (Association n)} {snaps : List (Snapshot n)}
    (cut : Value[a, tape, extract (awardsOf rounds) p (residueFraction n block)] =
      .accepted entries rest)
    (collected : rounds.mapM (fun (j, r) ↦ Snapshot.ofRound j r entries) = some snaps) :
    Value[a, tape, attempt rounds p block] = some (.ready snaps rest) := by
  simp [attempt, cut, collected]

variable {w : Award n} {agent : Fin n} {strip : Piece n} {r : Core.Sweep.Result n}
    (cut : Value[a, tape, extract (awardsOf rounds) p (residueFraction n block)] =
      .disputed w agent strip rest)
    (sweep : Value[a, tape.drop Complexity[a, tape,
      extract (awardsOf rounds) p (residueFraction n block)].marks, run strip rest block] = some r)

include cut sweep in
public theorem attempt_of_retry
    (retry : splitGroup strip (remainder r) (residueFraction n block) = none) :
    Value[a, tape, attempt rounds p block] =
      some (.retry r.allocation (strip.join (remainder r))) := by
  simp [attempt, cut, sweep, retry]

include cut sweep in
public theorem attempt_of_split {members : Finset (Fin n)}
    (split : splitGroup strip (remainder r) (residueFraction n block) = some members) :
    Value[a, tape, attempt rounds p block] =
      some (.split r.allocation members strip (remainder r)) := by
  simp [attempt, cut, sweep, split]

end EnvyFreeCake.Extraction
