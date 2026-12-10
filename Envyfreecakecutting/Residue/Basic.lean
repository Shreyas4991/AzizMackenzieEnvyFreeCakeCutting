/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Basic

/-!
# Representing leftover cake and cutting it from the left

The cake left after an allocation can consist of several separate intervals. A residue lists
these intervals from left to right and records which endpoints each one owns. A cut takes a
prefix of that list, possibly splitting one interval. The two parts of an ordered residue are
disjoint and together contain exactly the original cake.
-/

namespace EnvyFreeCake.Residue

open Algolean.Algorithms MeasureTheory Set

/-- A physical interval. The flag distinguishes a closed interval from a left-open one. -/
public structure Component where
  left : UnitI
  right : UnitI
  le : left ≤ right
  closedLeft : Bool

/-- The points owned by a component. -/
public def Component.carrier (c : Component) : Set UnitI :=
  if c.closedLeft then Icc c.left c.right else Ioc c.left c.right

@[simp] public theorem Component.mem_carrier {c : Component} {p : UnitI} :
    p ∈ c.carrier ↔ (if c.closedLeft then c.left ≤ p else c.left < p) ∧ p ≤ c.right := by
  cases h : c.closedLeft <;> simp [Component.carrier, h, mem_Icc, mem_Ioc]

/-- The single closed component used when a protocol starts with the whole cake. -/
public def Component.whole : Component :=
  ⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, zero_le_one (α := ℝ), true⟩

@[simp] public theorem Component.carrier_whole : Component.whole.carrier = univ := by
  ext x
  exact iff_of_true ⟨x.property.1, x.property.2⟩ (Set.mem_univ _)

/-- The points of all components of a residue. -/
public def carrier (cs : List Component) : Set UnitI :=
  match cs with
  | [] => ∅
  | c :: cs => c.carrier ∪ carrier cs

@[simp] public theorem carrier_nil : carrier [] = ∅ := by rfl
@[simp] public theorem carrier_cons (c : Component) (cs : List Component) :
    carrier (c :: cs) = c.carrier ∪ carrier cs := by rfl

public theorem carrier_append (cs ds : List Component) :
    carrier (cs ++ ds) = carrier cs ∪ carrier ds := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih, union_assoc]

public theorem Component.measurableSet_carrier (c : Component) : MeasurableSet c.carrier := by
  unfold Component.carrier
  split <;> measurability

public theorem measurableSet_carrier (cs : List Component) : MeasurableSet (carrier cs) := by
  induction cs with
  | nil => simp
  | cons c cs ih => exact c.measurableSet_carrier.union ih

/-- The physical value agrees with an interval query for valuations that vanish at endpoints. -/
public theorem Component.measureReal_carrier (c : Component) (v : ValFunction UnitI)
    [NullSingletonClass (v.val : Measure UnitI)] :
    (v.val : Measure UnitI).real c.carrier = intervalValue v c.left c.right := by
  unfold Component.carrier
  split
  · exact (intervalValue_eq _ _ _).symm
  · exact coe_val_Ioc v _ _

/-- Every point of the first set is strictly to the left of every point of the second. -/
public def Before (s t : Set UnitI) : Prop := ∀ x ∈ s, ∀ y ∈ t, x < y

public theorem before_iff {s t : Set UnitI} : Before s t ↔ ∀ x ∈ s, ∀ y ∈ t, x < y := by rfl

@[simp] public theorem before_empty (s : Set UnitI) : Before s ∅ := by simp [Before]

public theorem Before.disjoint {s t : Set UnitI} (h : Before s t) : Disjoint s t :=
  Set.disjoint_left.mpr fun x hx hy ↦ (h x hx x hy).false

/-- Components occur in physical order and have disjoint ownership of endpoints. -/
public def Ordered (cs : List Component) : Prop :=
  match cs with
  | [] => True
  | c :: cs => Before c.carrier (carrier cs) ∧ Ordered cs

@[simp] public theorem ordered_nil : Ordered [] := trivial
@[simp] public theorem ordered_cons {c : Component} {cs : List Component} :
    Ordered (c :: cs) ↔ Before c.carrier (carrier cs) ∧ Ordered cs := by rfl

public theorem mem_carrier_iff {x : UnitI} {cs : List Component} :
    x ∈ carrier cs ↔ ∃ c ∈ cs, x ∈ c.carrier := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih]

public theorem ordered_iff_pairwise {cs : List Component} :
    Ordered cs ↔ cs.Pairwise fun c d ↦ Before c.carrier d.carrier := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [ordered_cons,List.pairwise_cons,← ih]
    apply and_congr_left
    intro _
    constructor
    · exact fun h d hd x hx y hy ↦ h x hx y (mem_carrier_iff.mpr ⟨d,hd,hy⟩)
    · intro h x hx y hy
      obtain ⟨d,hd,hy⟩ := mem_carrier_iff.mp hy
      exact h d hd x hx y hy

/-- Sorting disjoint intervals by their right endpoints orders all points they contain. -/
public theorem ordered_mergeSort {cs : List Component}
    (h : cs.Pairwise fun c d ↦ Disjoint c.carrier d.carrier) :
    Ordered (cs.mergeSort fun c d ↦ decide (c.right ≤ d.right)) := by
  have sort := List.pairwise_mergeSort (le := fun c d : Component ↦ decide (c.right ≤ d.right))
    (fun _ _ _ h₁ h₂ ↦ decide_eq_true ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂)))
    (fun a b ↦ by simpa using le_total a.right b.right) cs
  have dis :=
      ((List.mergeSort_perm cs (fun c d ↦ decide (c.right ≤ d.right))).pairwise_iff (fun h ↦
      Disjoint.symm h)).mpr h
  apply ordered_iff_pairwise.mpr
  apply (List.pairwise_and_iff.mpr ⟨sort,dis⟩).imp
  intro c d ⟨le,sep⟩ x hx y hy
  by_contra! hxy
  have dx := Component.mem_carrier.mp hy
  have hx' := (Component.mem_carrier.mp hx).2.trans (of_decide_eq_true le)
  apply Set.disjoint_left.mp sep hx
  apply Component.mem_carrier.mpr
  exact ⟨by cases h : d.closedLeft <;> simp [h] at dx ⊢ <;> grind,hx'⟩

private theorem ordered_parts {xs ys : List Component} (h : Ordered (xs ++ ys)) :
    Ordered xs ∧ Ordered ys ∧ Before (carrier xs) (carrier ys) := by
  induction xs with
  | nil => exact ⟨trivial, h, fun _ hx ↦ hx.elim⟩
  | cons c cs ih =>
    obtain ⟨hl, hr, hb⟩ := ih h.2
    have hc : Before c.carrier (carrier (cs ++ ys)) := h.1
    rw [carrier_append] at hc
    exact ⟨⟨fun x hx y hy ↦ hc x hx y (Or.inl hy), hl⟩, hr,
      fun x hx y hy ↦ hx.elim (fun h ↦ hc x h y (Or.inr hy)) (fun h ↦ hb x h y hy)⟩

/-- Concatenating two cell lists preserves order exactly when every point in the first
precedes every point in the second. -/
public theorem ordered_append_iff {xs ys : List Component} :
    Ordered (xs ++ ys) ↔ Ordered xs ∧ Ordered ys ∧ Before (carrier xs) (carrier ys) := by
  refine ⟨ordered_parts, ?_⟩
  induction xs with
  | nil => exact fun h ↦ h.2.1
  | cons c xs ih =>
    rintro ⟨⟨hc, hx⟩, hy, hb⟩
    refine ⟨?_, ih ⟨hx, hy, fun z hz ↦ hb z (Or.inr hz)⟩⟩
    intro z hz t ht
    change t ∈ carrier (xs ++ ys) at ht
    rw [carrier_append] at ht
    exact ht.elim (hc z hz t) (hb z (Or.inl hz) t)

/-- A cut before the residue, after a whole component and part of its tail, or inside a component.
-/
public inductive PrefixCut : List Component → Type where
  | start {cs} : PrefixCut cs
  | skip (c : Component) {cs} (tail : PrefixCut cs) : PrefixCut (c :: cs)
  | split (c : Component) (cs : List Component) (point : Icc c.left c.right) : PrefixCut (c :: cs)

namespace Component

/-- Left child, inheriting ownership of the original left endpoint. -/
public def take (c : Component) (z : Icc c.left c.right) : Component :=
  ⟨c.left, z, z.property.1, c.closedLeft⟩

/-- Right child, open at the cut. -/
public def drop (c : Component) (z : Icc c.left c.right) : Component :=
  ⟨z, c.right, z.property.2, false⟩

@[simp] public theorem take_left (c : Component) (z : Icc c.left c.right) :
    (c.take z).left = c.left := by rfl
@[simp] public theorem take_right (c : Component) (z : Icc c.left c.right) :
    (c.take z).right = z := by rfl
@[simp] public theorem drop_left (c : Component) (z : Icc c.left c.right) :
    (c.drop z).left = z := by rfl
@[simp] public theorem drop_right (c : Component) (z : Icc c.left c.right) :
    (c.drop z).right = c.right := by rfl

@[simp] public theorem take_union_drop (c : Component) (z : Icc c.left c.right) :
    (c.take z).carrier ∪ (c.drop z).carrier = c.carrier := by
  cases h : c.closedLeft <;>
    simp [Component.carrier, take, drop, h, Icc_union_Ioc_eq_Icc z.property.1 z.property.2,
      Ioc_union_Ioc_eq_Ioc z.property.1 z.property.2]

public theorem before_take_drop (c : Component) (z : Icc c.left c.right) :
    Before (c.take z).carrier (c.drop z).carrier := by
  intro x hx y hy
  exact (Component.mem_carrier.mp hx).2.trans_lt hy.1

end Component

namespace PrefixCut

/-- Components assigned to the prefix. -/
public def «prefix» {cs} (cut : PrefixCut cs) : List Component :=
  match cut with
  | .start => []
  | .skip c k => c :: k.prefix
  | .split c _ z => [c.take z]

/-- Components left in the residue. -/
public def suffix {cs} (cut : PrefixCut cs) : List Component :=
  match cut with
  | .start => cs
  | .skip _ k => k.suffix
  | .split c tail z => c.drop z :: tail

@[simp] public theorem prefix_start (cs) : (start (cs := cs)).prefix = [] := by rfl
@[simp] public theorem prefix_skip (c) {cs} (k : PrefixCut cs) :
    (skip c k).prefix = c :: k.prefix := by rfl
@[simp] public theorem prefix_split (c cs z) : (split c cs z).prefix = [c.take z] := by rfl
@[simp] public theorem suffix_start (cs) : (start (cs := cs)).suffix = cs := by rfl
@[simp] public theorem suffix_skip (c) {cs} (k : PrefixCut cs) :
    (skip c k).suffix = k.suffix := by rfl
@[simp] public theorem suffix_split (c cs z) : (split c cs z).suffix = c.drop z :: cs := by rfl

@[simp] public theorem prefix_nil (k : PrefixCut []) : k.prefix = [] := by cases k; rfl
@[simp] public theorem suffix_nil (k : PrefixCut []) : k.suffix = [] := by cases k; rfl

@[simp] public theorem carrier_prefix_union_suffix {cs} (k : PrefixCut cs) :
    carrier k.prefix ∪ carrier k.suffix = carrier cs := by
  induction k with
  | start => simp [PrefixCut.prefix, suffix]
  | skip c k ih => simpa [PrefixCut.prefix, suffix, union_assoc] using congrArg (c.carrier ∪ ·) ih
  | split c cs z => simp [PrefixCut.prefix, suffix, ← union_assoc]

public theorem carrier_prefix_subset {cs} (k : PrefixCut cs) : carrier k.prefix ⊆ carrier cs :=
  k.carrier_prefix_union_suffix ▸ subset_union_left

public theorem carrier_suffix_subset {cs} (k : PrefixCut cs) : carrier k.suffix ⊆ carrier cs :=
  k.carrier_prefix_union_suffix ▸ subset_union_right

/-- Subdivision preserves order, including across the boundary between the two outputs. -/
public theorem ordered_append {cs} (k : PrefixCut cs) (hs : Ordered cs) :
    Ordered (k.prefix ++ k.suffix) := by
  induction k with
  | start => exact hs
  | skip c k ih =>
    refine ⟨?_, ih hs.2⟩
    change Before c.carrier (carrier (k.prefix ++ k.suffix))
    simpa [carrier_append] using hs.1
  | split c cs z =>
    have hu := c.take_union_drop z
    refine ⟨?_, ?_, hs.2⟩
    · intro x hx y hy
      rcases hy with hy | hy
      · exact c.before_take_drop z x hx y hy
      · exact hs.1 x (hu ▸ Or.inl hx) y hy
    · intro x hx
      exact hs.1 x (hu ▸ Or.inr hx)

public theorem ordered_prefix {cs} (k : PrefixCut cs) (hs : Ordered cs) : Ordered k.prefix :=
  (ordered_parts (k.ordered_append hs)).1

public theorem ordered_suffix {cs} (k : PrefixCut cs) (hs : Ordered cs) : Ordered k.suffix :=
  (ordered_parts (k.ordered_append hs)).2.1

public theorem before_prefix_suffix {cs} (k : PrefixCut cs) (hs : Ordered cs) :
    Before (carrier k.prefix) (carrier k.suffix) := (ordered_parts (k.ordered_append hs)).2.2

public theorem disjoint_prefix_suffix {cs} (k : PrefixCut cs) (hs : Ordered cs) :
    Disjoint (carrier k.prefix) (carrier k.suffix) := (k.before_prefix_suffix hs).disjoint

/-- The two sides of an ordered cut conserve each agent's physical value. -/
public theorem measureReal_prefix_add_suffix {cs} (k : PrefixCut cs) (hs : Ordered cs)
    (μ : Measure UnitI) [IsFiniteMeasure μ] :
    μ.real (carrier k.prefix) + μ.real (carrier k.suffix) = μ.real (carrier cs) := by
  rw [← measureReal_union (k.disjoint_prefix_suffix hs) (measurableSet_carrier _),
    k.carrier_prefix_union_suffix]

end PrefixCut
end EnvyFreeCake.Residue
