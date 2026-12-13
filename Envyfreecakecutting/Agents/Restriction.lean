/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Basic

/-!
# Local names for a group of agents

A subgroup numbers its participants locally. The embedding gives each participant's
original name. Restriction lets a proof use the original valuation under the local name.
-/

namespace EnvyFreeCake

open Algolean.Algorithms MeasureTheory

variable {α β γ : Type}

/-- Read the original allocation and valuations at the participants' indices. -/
public def restrict (a : AllocInstance β UnitI) (embed : α ↪ β) : AllocInstance α UnitI where
  allocInst := ⟨fun i ↦ a.allocInst.alloc (embed i), fun i ↦ a.allocInst.allocMeasurable (embed i)⟩
  valFuns i := a.valFuns (embed i)

@[simp] public theorem restrict_valFuns (a : AllocInstance β UnitI) (embed : α ↪ β) (i : α) :
    (restrict a embed).valFuns i = a.valFuns (embed i) := by rfl

@[simp] public theorem restrict_refl (a : AllocInstance α UnitI) :
    restrict a (Function.Embedding.refl α) = a := by rfl

@[simp] public theorem restrict_restrict (a : AllocInstance γ UnitI) (e : β ↪ γ) (f : α ↪ β) :
    restrict (restrict a e) f = restrict a (f.trans e) := by rfl

public instance (a : AllocInstance β UnitI) (embed : α ↪ β) (i : α)
    [∀ j, NullSingletonClass ((a.valFuns j).val : Measure UnitI)] :
    NullSingletonClass (((restrict a embed).valFuns i).val : Measure UnitI) :=
  inferInstanceAs (NullSingletonClass ((a.valFuns (embed i)).val : Measure UnitI))

end EnvyFreeCake
