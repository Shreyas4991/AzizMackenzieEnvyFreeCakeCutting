/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
import Envyfreecakecutting
import Lean

/-!
# Auditing the boundary between programs and models

Run `lake build` and then `lake env lean scripts/AuditProgs.lean` from the project root.
This standalone test loads private declarations as well as public ones. It follows dependencies
in program signatures, helper bodies, structure fields, and compiler implementations.
A failure prints a path from a program to the declaration that needs inspection.

Function inputs such as a cache require a separate check at their call sites. Their types
describe the data they supply but cannot certify where the caller obtained it.
-/

open Lean Meta Algolean.Algorithms

namespace AuditProgs

private def libraryName := `Envyfreecakecutting

private def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.header.mainModule

private def isProgram (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ result => do
    return (← whnf result).isAppOf ``Cslib.FreeM

/-- Detect a callback taking a raw query and returning its answer, even behind a type alias. -/
private def isResponder (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun args result =>
    args.anyM fun arg => do
      let domain ← whnf (← inferType arg)
      if domain.isAppOfArity ``RobertsonWebbQuery 2 then
        isDefEq domain.appArg! result
      else
        return false

private def dependencies (env : Environment) (c : ConstantInfo) : NameSet := Id.run do
  let mut ds := c.getUsedConstantsAsSet
  if let .recInfo r := c then
    for rule in r.rules do ds := ds ++ rule.rhs.getUsedConstantsAsSet
  if let some impl := Compiler.getImplementedBy? env c.name then ds := ds.insert impl
  return ds

private def review : List Name := [
  ``Model, `Algolean.Algorithms.ModelM, ``RobertsonWebbModel, ``AllocInstance, ``ValFunction,
  ``MeasureTheory.Measure, ``MeasureTheory.FiniteMeasure,
  `EnvyFreeCake.Replay, ``EnvyFreeCake.Runs,
  ``Prog.eval, ``Prog.time, ``Reduction, ``Prog.reduceProg, ``Cslib.FreeM.liftM,
  `Cslib.FreeM.foldFreeM, ``RobertsonWebbQuery.rec, ``RobertsonWebbQuery.casesOn]

/-- Search breadth first so diagnostics give a shortest dependency path. -/
private def inspect (roots : Array Name) : MetaM (Except String Nat) := do
  let env ← getEnv
  let mut queue := roots
  let mut paths : Std.HashMap Name (List Name) := {}
  for r in queue do paths := paths.insert r [r]
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    let path := paths[n]!
    let fail (why : String) := Except.error
      (why ++ "\n  " ++ String.intercalate " → " (path.reverse.map toString))
    let some c := env.find? n | return fail "Missing declaration"
    if review.any (·.isPrefixOf n) then return fail "Interpreter, valuation, or query elimination"
    if c.isAxiom && !([``propext, ``Quot.sound, ``Classical.choice, `lcProof].contains n) then
      return fail "Unreviewed axiom"
    let mod := moduleOf env n
    if (getExternAttrData? env n).isSome && !(`Init).isPrefixOf mod then
      return fail "Unreviewed external implementation"
    let ds := dependencies env c
    if mod != `Cslib.Foundations.Control.Monad.Free then
      if [``Cslib.FreeM.rec, ``Cslib.FreeM.casesOn].any ds.contains then
        return fail "Manual elimination of a program"
    if libraryName.isPrefixOf mod || mod == env.header.mainModule ||
        ds.contains ``RobertsonWebbQuery then
      if ← forallTelescopeReducing c.type fun args _ =>
          args.anyM fun x => do isResponder (← inferType x) then
        return fail "Query-answering callback"
    for d in ds do
      unless paths.contains d do
        paths := paths.insert d (d :: path)
        queue := queue.push d
  return .ok queue.size

run_meta do
  let env ← getEnv
  let dir : System.FilePath := "Envyfreecakecutting"
  for file in ← dir.walkDir do
    if file.extension == some "lean" then
      let modName := (file.withExtension "").components.foldl Name.str .anonymous
      unless env.header.moduleNames.contains modName do
        throwError "Include {modName} in the audit imports"
  let mut roots := #[]
  for (n, ci) in env.constants.toList do
    if libraryName.isPrefixOf (moduleOf env n) && (← isProgram ci.type) then
      roots := roots.push n
  if roots.isEmpty then throwError "No programs found"
  match ← inspect roots with
  | .error msg => throwError "{msg}"
  | .ok count => logInfo m!"Checked {roots.size} program roots (including generated definitions) \
      and {count} reachable declarations."

open EnvyFreeCake

-- Asking twice can give different endpoints. The intervening evaluation consumes
-- no mark, and all three questions are counted even when their answers coincide.
example {α : Type} (a : AllocInstance α UnitI) (agent : α) (x y z : UnitI) (t : ℝ)
    (hy : intervalValue (a.valFuns agent) x y = t)
    (hz : intervalValue (a.valFuns agent) x z = t) :
    Runs a (do
      let u ← RobertsonWebbQuery.mark agent x t
      let v ← RobertsonWebbQuery.eval agent x u
      let w ← RobertsonWebbQuery.mark agent x t
      return (u, v, w)) (y, t, z) ⟨1, 2⟩ := by
  apply Runs.mark (Replay.Legal.of_eq hy)
  apply Runs.eval
  apply Runs.mark (Replay.Legal.of_eq hz)
  rw [← hy]
  exact .pure _

end AuditProgs
