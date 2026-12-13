/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Extraction.Program

/-!
# Taking strips from the residue

For each saved award, consider its marked strips from left to right. Keep a strip only if
every agent values it below the threshold for the cake still present. On disagreement, keep
that strip aside and put every earlier strip back for Discrepancy.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms Residue

variable {n : ℕ}

noncomputable section

deriving instance DecidableEq for Component

end

/-- Put two disjoint pieces together in physical order, reusing their recorded values. -/
public noncomputable def Piece.join (p q : Piece n) : Piece n where
  components := (p.components ++ q.components).mergeSort fun c d ↦ decide (c.right ≤ d.right)
  cache i c := if c ∈ p.components then p.cache i c else q.cache i c

/-- Put back a list of strips, starting with the cake that is already left over. -/
public noncomputable def restore (strips : List (Fin n × Piece n)) (rest : Piece n) : Piece n :=
  strips.foldr (fun s p ↦ s.2.join p) rest

/-- Put the entire marked piece back together. -/
public noncomputable def Marks.restore (marks : Marks n) : Piece n :=
  match marks with
  | .rest p => p
  | .strip _ p tail => p.join tail.restore

/-- Either all strips were accepted, or a particular agent's strip was set aside. In the
latter case all the other cake is available as the input for the next Core sweep. -/
public inductive Decision (n : ℕ) (α : Type) where
  | accepted (data : α) (rest : Piece n)
  | disputed (agent : Fin n) (strip rest : Piece n)

/-- Classify each strip against the residue immediately before its removal. -/
public noncomputable def consider (marks : Marks n) (fraction : ℝ) :
    Decision n (List (Fin n × Piece n)) :=
  match marks with
  | .rest p => .accepted [] p
  | .strip agent p tail =>
    if ∀ i, p.value i < fraction * marks.total i then
      match consider tail fraction with
      | .accepted strips rest => .accepted ((agent, p) :: strips) rest
      | .disputed i strip rest => .disputed i strip (p.join rest)
    else .disputed agent p tail.restore

/-- A saved award is identified by its round number and its original owner. -/
public structure Award (n : ℕ) where
  number : ℕ
  owner : Fin n
  round : Core.Result n

/-- The order and pieces of the agents who marked one award. An empty list records an
award with no extractors. -/
public structure Association (n : ℕ) where
  award : Award n
  strips : List (Fin n × Piece n)

/-- The saved award is needed on a dispute so the protocol can recover the marker's bonus. -/
public inductive PassResult (n : ℕ) where
  | accepted (awards : List (Association n)) (rest : Piece n)
  | disputed (award : Award n) (agent : Fin n) (strip rest : Piece n)

/-- Attempt extraction on every supplied award. A disputed strip stops the pass and
returns all other extractions, including those from previous awards. -/
public noncomputable def extract (awards : List (Award n)) (piece : Piece n) (fraction : ℝ)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (PassResult n) := do
  match awards with
  | [] => return .accepted [] piece
  | award :: awards =>
    let marks ← markAward award.round award.owner piece fraction embed
    match consider marks fraction with
    | .disputed i strip rest => return .disputed award i strip rest
    | .accepted strips rest =>
      match ← extract awards rest fraction embed with
      | .accepted entries final => return .accepted (⟨award, strips⟩ :: entries) final
      | .disputed disputed i strip final =>
        return .disputed disputed i strip (restore strips final)

/-- Visit every award in each saved round, in round order and then agent order. -/
public def awardsOf (rounds : List (ℕ × Core.Result n)) : List (Award n) :=
  rounds.flatMap fun (number, round) ↦ (List.finRange n).map fun owner ↦ ⟨number, owner, round⟩

end EnvyFreeCake.Extraction
