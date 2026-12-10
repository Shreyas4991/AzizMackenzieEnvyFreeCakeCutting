/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Residue.Basic
import all Envyfreecakecutting.Residue.Basic

/-!
# Interpreting a second cut in the original piece

Suppose one agent cuts a piece and another cuts the portion to the left of the first cut. The
cake to the right of the second cut consists of the remainder of that left portion together with
the original right portion. `withinPrefix` expresses the second cut on the original piece. The
two parts of its remainder are disjoint, so their values add.
-/

namespace EnvyFreeCake.Residue.PrefixCut

open Set MeasureTheory Algolean.Algorithms

/-- A second mark to the left of the first is a cut of its prefix. Express it as a
cut of the original piece so SubCore can return a labelled share. -/
public def withinPrefix {cs : List Component} (outer : PrefixCut cs)
    (inner : PrefixCut outer.prefix) : PrefixCut cs :=
  match outer with
  | .start => .start
  | .skip c k =>
    match (show PrefixCut (c :: k.prefix) from prefix_skip c k ▸ inner) with
    | .start => .start
    | .skip _ t => .skip c (k.withinPrefix t)
    | .split _ _ p => .split c _ p
  | .split c cs p =>
    match (show PrefixCut [c.take p] from prefix_split c cs p ▸ inner) with
    | .start => .start
    | .skip _ _ => .split c cs p
    | .split _ _ q => .split c cs ⟨q, q.property.1, q.property.2.trans p.property.2⟩

public theorem carrier_suffix_withinPrefix {cs : List Component} (outer : PrefixCut cs)
    (inner : PrefixCut outer.prefix) :
    carrier (outer.withinPrefix inner).suffix = carrier inner.suffix ∪ carrier outer.suffix := by
  induction outer with
  | start => cases inner; simp [withinPrefix, suffix, «prefix»]
  | skip c k ih =>
    cases inner with
    | start => simp [withinPrefix, suffix, «prefix», union_assoc]
    | skip _ t => simpa [withinPrefix, suffix, «prefix»] using ih t
    | split _ _ p => simp [withinPrefix, suffix, union_assoc]
  | split c cs p =>
    cases inner with
    | start => simp [withinPrefix, suffix, «prefix», ← union_assoc]
    | skip _ t => cases t; simp [withinPrefix, suffix]
    | split _ _ q =>
      simp only [withinPrefix, suffix, carrier_cons, carrier_nil, union_empty, ← union_assoc]
      congr 1
      change Ioc (q : UnitI) c.right = Ioc (q : UnitI) (p : UnitI) ∪ Ioc (p : UnitI) c.right
      exact (Ioc_union_Ioc_eq_Ioc q.property.2 p.property.2).symm

public theorem measureReal_suffix_withinPrefix {cs : List Component} (outer : PrefixCut cs)
    (inner : PrefixCut outer.prefix) (hs : Ordered cs) (v : ValFunction UnitI) :
    (v.val : Measure UnitI).real (carrier (outer.withinPrefix inner).suffix) =
      (v.val : Measure UnitI).real (carrier inner.suffix) +
      (v.val : Measure UnitI).real (carrier outer.suffix) := by
  rw [carrier_suffix_withinPrefix, measureReal_union _ (measurableSet_carrier _)]
  exact (outer.disjoint_prefix_suffix hs).mono_left inner.carrier_suffix_subset

end EnvyFreeCake.Residue.PrefixCut
