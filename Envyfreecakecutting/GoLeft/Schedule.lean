/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.GoLeft.Exchange
import all Envyfreecakecutting.GoLeft.Exchange
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Scheduling exchanges and attachments

All selected snapshots have the same extractors in the same order on each family. Those
orders alone determine which exchanges and attachments to make. Each continuing step offers
one previously unoffered strip. At the final exchange, a family with fewer than n − 1
extractors has no strips left to offer.
-/

namespace EnvyFreeCake.GoLeft

variable {n : ℕ}

/-- Position in the list of the owner and extractors. A nonextractor has rank one past the end. -/
public def rank (order : Fin n → List (Fin n)) (k agent : Fin n) : ℕ :=
  (k :: order k).idxOf agent

/-- The current holder and number of offered strips for each original owner. -/
public structure Families (n : ℕ) where
  holder : Equiv.Perm (Fin n)
  offered : Fin n → ℕ

/-- A scheduled exchange, the selected original owner, and the number of strips already
offered on that family. The permutation gives each family's holder after this exchange. -/
public structure Move (n : ℕ) where
  holder : Equiv.Perm (Fin n)
  owner : Fin n
  offered : ℕ

/-- The order on each family starts with its original owner, before the first extractor. -/
private def latest (order : Fin n → List (Fin n)) (s : Families n) (i : Fin n) : Fin n :=
  (i :: order i)[s.offered i]?.getD i

/-- Select an exchange. If a family on the cycle is exhausted, select it for separation. -/
private def selectMove (order : Fin n → List (Fin n)) (s : Families n) :
    Option (Move n) := do
  let e ← exchange (fun h ↦ decide (s.offered (s.holder.symm h) < n - 1))
    (fun h ↦ latest order s (s.holder.symm h))
  let owner := ((List.finRange n).find? fun i ↦ decide
    ((s.holder i = e.focus ∨ e.giveTo (s.holder i) ≠ s.holder i) ∧
      s.offered i < n - 1 ∧ (order i).length ≤ s.offered i)).getD (s.holder.symm e.focus)
  return ⟨s.holder.trans e.giveTo, owner, s.offered owner⟩

private def offerNext (s : Families n) (m : Move n) : Families n :=
  ⟨m.holder, Function.update s.offered m.owner (s.offered m.owner + 1)⟩

/-- The last move separates a family. Each preceding move is followed by an attachment. -/
public structure Schedule (n : ℕ) where
  attachments : List (Move n)
  separation : Move n

private def scheduleFrom (order : Fin n → List (Fin n)) (fuel : ℕ) (s : Families n) :
    Option (Schedule n) := do
  let m ← selectMove order s
  if (order m.owner).length ≤ m.offered then return ⟨[], m⟩
  match fuel with
  | 0 => none
  | k + 1 =>
    let tail ← scheduleFrom order k (offerNext s m)
    return { tail with attachments := m :: tail.attachments }

/-- Schedule the GoLeft exchanges from the original holdings and bare awards. -/
public def schedule (order : Fin n → List (Fin n)) : Option (Schedule n) :=
  scheduleFrom order (∑ i, (order i).length) ⟨Equiv.refl _, fun _ ↦ 0⟩

/-- The agents who can finish the division after domination is established. -/
public def Schedule.group (plan : Schedule n) (order : Fin n → List (Fin n)) : Finset (Fin n) :=
  insert plan.separation.owner (order plan.separation.owner).toFinset

private theorem selectMove_spec (order : Fin n → List (Fin n)) (s : Families n)
    (live : ∃ i, s.offered i < n - 1) :
    ∃ m, selectMove order s = some m ∧ m.offered = s.offered m.owner ∧ m.offered < n - 1 ∧
      m.holder m.owner = latest order s m.owner ∧
      ∀ k, s.offered k < n - 1 → m.holder k = s.holder k ∨ m.holder k = latest order s k := by
  obtain ⟨i, hi⟩ := live
  obtain ⟨e, he, hf, give, moves⟩ := exchange_spec
    (unfinished := fun h ↦ decide (s.offered (s.holder.symm h) < n - 1))
    ⟨s.holder i, by simpa using hi⟩ (fun h ↦ latest order s (s.holder.symm h))
  simp only [decide_eq_true_eq] at hf moves
  unfold selectMove
  rw [he]
  let test i := decide ((s.holder i = e.focus ∨ e.giveTo (s.holder i) ≠ s.holder i) ∧
    s.offered i < n - 1 ∧ (order i).length ≤ s.offered i)
  let pick := ((List.finRange n).find? test).getD (s.holder.symm e.focus)
  have other k (live : s.offered k < n - 1) :
      e.giveTo (s.holder k) = s.holder k ∨ e.giveTo (s.holder k) = latest order s k := by
    simpa using moves (s.holder k) (by simpa using live)
  refine ⟨⟨s.holder.trans e.giveTo, pick, s.offered pick⟩, rfl, rfl, ?_, ?_, other⟩ <;>
    dsimp only [pick]
  · cases h : (List.finRange n).find? test with
    | none => exact hf
    | some j =>
      have ht := List.find?_some h
      simp only [test, decide_eq_true_eq] at ht
      exact ht.2.1
  · cases h : (List.finRange n).find? test with
    | none => simpa using give
    | some j =>
      have ht := List.find?_some h
      simp only [test, decide_eq_true_eq] at ht
      obtain ⟨onCycle, hlive, _⟩ := ht
      change e.giveTo (s.holder j) = latest order s j
      rcases onCycle with heq | hm
      · simpa [← heq] using give
      · exact (other j hlive).resolve_left hm

private theorem remaining_offerNext (limit : Fin n → ℕ) (s : Families n) (m : Move n)
    (pos : 0 < limit m.owner - s.offered m.owner) :
    (∑ i, (limit i - (offerNext s m).offered i)) + 1 = ∑ i, (limit i - s.offered i) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m.owner),
    ← Finset.sum_erase_add _ (fun i ↦ limit i - s.offered i) (Finset.mem_univ m.owner)]
  have same i (hi : i ∈ Finset.univ.erase m.owner) : (offerNext s m).offered i = s.offered i :=
    Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  rw [Finset.sum_congr rfl (fun i hi ↦ congrArg (limit i - ·) (same i hi))]
  simp only [offerNext, Function.update_self]
  omega

private theorem scheduleFrom_bound (order : Fin n → List (Fin n)) (fuel : ℕ) (s : Families n)
    {plan : Schedule n} (exec : scheduleFrom order fuel s = some plan) :
    plan.attachments.length ≤ ∑ i, (n - 1 - s.offered i) ∧
      ∀ m ∈ plan.attachments, m.offered < n - 1 := by
  induction fuel generalizing plan s with
  | _ =>
    have live : ∃ i, s.offered i < n - 1 := by
      by_contra! dead
      have empty : (List.finRange n).find?
          (fun h ↦ decide (s.offered (s.holder.symm h) < n - 1)) = none :=
        List.find?_eq_none.mpr fun i _ ↦ by simp [dead]
      rw [scheduleFrom, selectMove, exchange, empty] at exec
      contradiction
    obtain ⟨m, hm, eq, lt, _⟩ := selectMove_spec order s live
    rw [scheduleFrom, hm] at exec
    simp only [bind, Option.bind_some] at exec
    split at exec
    · obtain rfl := Option.some.inj exec
      simp
    · first
      | contradiction
      | rename_i k ih _ _
        cases tail : scheduleFrom order k (offerNext s m) with
        | none => simp [tail] at exec
        | some next =>
          simp only [tail, Option.bind_some, pure, Option.some.injEq] at exec
          subst plan
          obtain ⟨len, steps⟩ := ih _ tail
          rw [← remaining_offerNext (fun _ ↦ n - 1) s m (by omega)]
          exact ⟨Nat.succ_le_succ len, by simpa [lt] using steps⟩

/-- Each family can offer at most one strip per nonowner. This bound holds whenever
the schedule succeeds, independently of how the extraction orders were obtained. -/
public theorem schedule_bound {order : Fin n → List (Fin n)} {plan : Schedule n}
    (exec : schedule order = some plan) :
    plan.attachments.length ≤ n * (n - 1) ∧ ∀ m ∈ plan.attachments, m.offered < n - 1 := by
  unfold schedule at exec
  simpa using scheduleFrom_bound _ _ _ exec

private theorem scheduleFrom_spec (order : Fin n → List (Fin n)) (fuel : ℕ) (s : Families n)
    (bounds : ∀ i, s.offered i ≤ (order i).length)
    (short : ∃ i, (order i).length < n - 1)
    (budget : (∑ i, ((order i).length - s.offered i)) ≤ fuel) :
    ∃ plan, scheduleFrom order fuel s = some plan ∧ plan.attachments.length ≤ fuel ∧
      (order plan.separation.owner).length = plan.separation.offered ∧
      plan.separation.offered < n - 1 ∧
      ∀ m ∈ plan.attachments, m.offered < n - 1 := by
  induction fuel generalizing s
  case' succ k ih => revert budget; intro budget
  all_goals
    obtain ⟨i, hi⟩ := short
    obtain ⟨m, hm, eq, lt, _⟩ := selectMove_spec order s ⟨i, (bounds i).trans_lt hi⟩
    rw [scheduleFrom, hm]
    simp only [bind, Option.bind_some]
    by_cases done : (order m.owner).length ≤ m.offered
    · simp [le_antisymm done (eq ▸ bounds m.owner), lt]
    · have hpos : 0 < (order m.owner).length - s.offered m.owner := by omega
      have total := remaining_offerNext (fun i ↦ (order i).length) s m hpos
      rw [ite_eq_right done]
      first
      | omega
      | have bounds' i : (offerNext s m).offered i ≤ (order i).length := by
          by_cases h : i = m.owner
          · subst i; simp [offerNext]; omega
          · simpa [offerNext, h] using bounds i
        obtain ⟨tail, ht, len, endEq, endLt, steps⟩ := ih (offerNext s m) bounds' (by omega)
        exact ⟨⟨m :: tail.attachments, tail.separation⟩, by simp [ht],
          Nat.succ_le_succ len, endEq, endLt, by simpa [lt] using steps⟩

/-- A family missing even one nonowner extractor guarantees separation. The group is
nonempty and proper, and every continuing move uses one of the recorded strips. -/
public theorem schedule_spec (order : Fin n → List (Fin n))
    (short : ∃ i, (order i).length < n - 1) :
    ∃ plan, schedule order = some plan ∧ plan.attachments.length ≤ ∑ i, (order i).length ∧
      (plan.group order).Nonempty ∧ plan.group order ≠ Finset.univ ∧
      ∀ m ∈ plan.attachments, m.offered < n - 1 := by
  obtain ⟨plan, hp, len, eq, lt, steps⟩ := scheduleFrom_spec order (∑ i, (order i).length)
    ⟨Equiv.refl _, fun _ ↦ 0⟩
    (fun _ ↦ Nat.zero_le _) short (by simp)
  refine ⟨plan, hp, len, Finset.insert_nonempty .., ?_, steps⟩
  intro full
  have hc := Finset.card_insert_le plan.separation.owner (order plan.separation.owner).toFinset
  have hl := List.toFinset_card_le (order plan.separation.owner)
  change (plan.group order).card ≤ _ at hc
  rw [full, Finset.card_univ, Fintype.card_fin] at hc
  omega

end EnvyFreeCake.GoLeft
