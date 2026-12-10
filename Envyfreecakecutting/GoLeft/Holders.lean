/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.GoLeft.Schedule
import all Envyfreecakecutting.GoLeft.Schedule

/-!
# Who holds a family after an exchange

The original owner has rank zero. Extractors follow in mark order. On an unfinished family,
a new holder gets the strips through their own mark. A fully offered family can pass to any
agent because everyone appears in its order.
-/

namespace EnvyFreeCake.GoLeft

variable {n : ℕ} {order : Fin n → List (Fin n)}

/-- Everyone listed for a family occurs once, including its original owner. -/
public def DistinctOrders (order : Fin n → List (Fin n)) : Prop :=
  ∀ i, (i :: order i).Nodup

public theorem DistinctOrders.length_le (h : DistinctOrders order) (owner : Fin n) :
    (order owner).length ≤ n - 1 := by
  have bound := (h owner).length_le_card
  simp only [List.length_cons, Fintype.card_fin] at bound
  omega

@[simp] public theorem rank_self (k : Fin n) : rank order k k = 0 := by simp [rank]

private theorem rank_latest (s : Families n) (distinct : DistinctOrders order) (k : Fin n)
    (bound : s.offered k ≤ (order k).length) :
    rank order k (latest order s k) = s.offered k := by
  have lt : s.offered k < (k :: order k).length := Nat.lt_succ_of_le bound
  simp only [latest, List.getElem?_eq_getElem lt, Option.getD_some, rank]
  exact (distinct k).idxOf_getElem ..

private theorem rank_le_full (distinct : DistinctOrders order) {k : Fin n}
    (full : n - 1 ≤ (order k).length) (agent : Fin n) :
    rank order k agent ≤ (order k).length := by
  have all : (k :: order k).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup (distinct k), Fintype.card_fin, List.length_cons]
    have := (distinct k).length_le_card
    simp only [List.length_cons, Fintype.card_fin] at this
    omega
  have mem : agent ∈ k :: order k := List.mem_toFinset.mp (all ▸ Finset.mem_univ _)
  exact Nat.le_of_lt_succ (List.idxOf_lt_length_of_mem mem)

/-- The selected holder has the offered rank. Every other holder has already been offered
all the strips through their own mark on the family they now hold. -/
public structure LegalMove (order : Fin n → List (Fin n)) (s : Families n) (m : Move n) : Prop where
  offered_eq : m.offered = s.offered m.owner
  unfinished : m.offered < n - 1
  focus_rank : rank order m.owner (m.holder m.owner) = m.offered
  holder_rank : ∀ k, rank order k (m.holder k) ≤ s.offered k

/-- The holder of every award is its original owner or one of its extractors. -/
public theorem LegalMove.holder_mem {s : Families n} {m : Move n} (h : LegalMove order s m)
    (bounds : ∀ k, s.offered k ≤ (order k).length) (k : Fin n) : m.holder k ∈ k :: order k :=
  List.idxOf_lt_length_iff.mp (Nat.lt_succ_of_le ((h.holder_rank k).trans (bounds k)))

/-- On the selected award, the agent at the current rank is exactly its holder. -/
public theorem LegalMove.holder_eq_of_rank_eq {s : Families n} {m : Move n}
    (h : LegalMove order s m) {agent : Fin n} (bound : m.offered ≤ (order m.owner).length)
    (eq : rank order m.owner agent = m.offered) : m.holder m.owner = agent := by
  have mem : agent ∈ m.owner :: order m.owner :=
    List.idxOf_lt_length_iff.mp (Nat.lt_succ_of_le (eq.le.trans bound))
  exact ((List.idxOf_inj mem).mp (eq.trans h.focus_rank.symm)).symm

private theorem legalMove_of_select (distinct : DistinctOrders order) (s : Families n)
    (bounds : ∀ k, s.offered k ≤ (order k).length)
    (holders : ∀ k, rank order k (s.holder k) ≤ s.offered k) (short : ∃ k, (order k).length < n - 1)
    {m : Move n} (select : selectMove order s = some m) : LegalMove order s m := by
  obtain ⟨i, hi⟩ := short
  obtain ⟨_, he, eq, lt, current, other⟩ := selectMove_spec order s ⟨i, (bounds i).trans_lt hi⟩
  obtain rfl := Option.some.inj (select.symm.trans he)
  refine ⟨eq, lt, current ▸ (rank_latest s distinct _ (bounds _)).trans eq.symm, ?_⟩
  intro k
  by_cases live : s.offered k < n - 1
  · rcases other k live with e | e
    · exact e ▸ holders k
    · exact e ▸ (rank_latest s distinct _ (bounds _)).le
  · have full := (le_of_not_gt live).trans (bounds k)
    have len := distinct.length_le k
    exact (rank_le_full distinct full _).trans (by omega)

/-- A legal schedule lists one genuine pending strip per attachment. Its last move selects
a family that has offered every strip on it and still lacks an extractor. -/
public inductive LegalSchedule (order : Fin n → List (Fin n)) :
    Families n → List (Move n) → Move n → Prop where
  | stop {s m} : LegalMove order s m → (order m.owner).length = m.offered →
      LegalSchedule order s [] m
  | attach {s m moves last} : LegalMove order s m → m.offered < (order m.owner).length →
      LegalSchedule order ⟨m.holder, Function.update s.offered m.owner (m.offered + 1)⟩
        moves last → LegalSchedule order s (m :: moves) last

private theorem legalSchedule_from (distinct : DistinctOrders order)
    (short : ∃ k, (order k).length < n - 1) (fuel : ℕ) (s : Families n)
    (bounds : ∀ k, s.offered k ≤ (order k).length)
    (holders : ∀ k, rank order k (s.holder k) ≤ s.offered k) {plan : Schedule n}
    (done : scheduleFrom order fuel s = some plan) :
    LegalSchedule order s plan.attachments plan.separation := by
  induction fuel generalizing s plan with
  | _ =>
    rw [scheduleFrom] at done
    cases hm : selectMove order s with
    | none => simp [hm] at done
    | some m =>
      have legal := legalMove_of_select distinct s bounds holders short hm
      simp only [hm, bind, Option.bind_some] at done
      split at done
      · obtain rfl := Option.some.inj done
        exact .stop legal (le_antisymm ‹_› (legal.offered_eq ▸ bounds _))
      · first
        | contradiction
        | rename_i fuel ih h
          cases hh : scheduleFrom order fuel (offerNext s m) with
          | none => simp [hh] at done
          | some tail =>
            simp only [hh, Option.bind_some, pure, Option.some.injEq] at done
            obtain rfl := done
            refine .attach legal (by omega) ?_
            rw [legal.offered_eq]
            apply ih (offerNext s m) _ _ hh
            · intro k
              by_cases e : k = m.owner
              · subst k; simp [offerNext, ← legal.offered_eq]; omega
              · simpa [offerNext, e] using bounds k
            · intro k
              change rank order k (m.holder k) ≤ Function.update s.offered _ _ k
              by_cases e : k = m.owner
              · subst k; simp [legal.focus_rank, legal.offered_eq]
              · simpa [e] using legal.holder_rank k

public theorem legalSchedule (distinct : DistinctOrders order)
    (short : ∃ k, (order k).length < n - 1) {plan : Schedule n}
    (done : schedule order = some plan) :
    LegalSchedule order ⟨Equiv.refl _, fun _ ↦ 0⟩ plan.attachments plan.separation :=
  legalSchedule_from distinct short _ _ (by simp) (by simp) done

end EnvyFreeCake.GoLeft
