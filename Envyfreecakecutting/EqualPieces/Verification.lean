/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.EqualPieces.Program
import all Envyfreecakecutting.Residue.Basic
import all Envyfreecakecutting.EqualPieces.Program
public import Envyfreecakecutting.Residue.Cache
import Mathlib.Data.Fintype.Pi

/-!
# Why equal division gives a partition

The shares cover the original cake without overlap, and the designated agent values each share
equally. When the total value is zero, the shares also have equal length. With the interval
values already stored, making `n` shares needs at most `n - 1` marks and as many evaluations.
-/

namespace EnvyFreeCake.Residue

@[simp] public theorem physicalLength_nil : physicalLength [] = 0 := by rfl

@[simp] public theorem physicalLength_cons (c : Component) (cs : List Component) :
    physicalLength (c :: cs) = ((c.right : ℝ) - c.left) + physicalLength cs := by
  simp [physicalLength]

public theorem physicalLength_whole : physicalLength [Component.whole] = 1 := by
  simp [Component.whole]

@[simp] public theorem physicalLength_nonneg (cs : List Component) : 0 ≤ physicalLength cs := by
  apply List.sum_nonneg
  exact List.forall_mem_map.mpr fun c _ ↦ sub_nonneg.mpr c.le

grind_pattern physicalLength_nonneg => physicalLength cs

public theorem physicalLength_eq_zero_of_carrier_eq_empty {cs : List Component}
    (he : carrier cs = ∅) :
    physicalLength cs = 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hc, ht⟩ : c.carrier = ∅ ∧ carrier cs = ∅ := by simpa using he
    have eq : c.left = c.right := by
      apply c.le.eq_of_not_lt
      intro lt
      have hr : c.right ∈ c.carrier := Component.mem_carrier.mpr
        ⟨by split <;> first | exact lt.le | exact lt, le_rfl⟩
      simp [hc] at hr
    simp [eq, ih ht]

public theorem PrefixCut.physicalLength_prefix_add_suffix {cs} (cut : PrefixCut cs) :
    physicalLength cut.prefix + physicalLength cut.suffix = physicalLength cs := by
  induction cut with
  | start => simp
  | skip c k ih => simp [add_assoc, ih]
  | split c cs z => simp; ring

end EnvyFreeCake.Residue

namespace EnvyFreeCake.EqualPieces

open Algolean.Algorithms Residue MeasureTheory Set

variable {tape : List UnitI}

/-- The output labels carry ordered residues whose physical sets partition the input. -/
public structure IsPartition {n : ℕ} (cs : List Component)
    (pieces : Fin n → List Component) : Prop where
  ordered : ∀ i, Ordered (pieces i)
  disjoint : Pairwise fun i j ↦ Disjoint (carrier (pieces i)) (carrier (pieces j))
  covers : ⋃ i, carrier (pieces i) = carrier cs

public theorem IsPartition.subset {n cs} {pieces : Fin n → List Component}
    (h : IsPartition cs pieces) (i : Fin n) : carrier (pieces i) ⊆ carrier cs :=
  h.covers ▸ subset_iUnion (fun j ↦ carrier (pieces j)) i

private theorem partition_cons {cs} (hc : Ordered cs) (cut : PrefixCut cs)
    {n} {tail : Fin n → List Component} (h : IsPartition cut.suffix tail) :
    IsPartition cs (Fin.cons cut.prefix tail) := by
  have hd (i : Fin n) := (cut.disjoint_prefix_suffix hc).mono_right (h.subset i)
  constructor
  · simpa [Fin.forall_fin_succ] using And.intro (cut.ordered_prefix hc) h.ordered
  · simpa [pairwise_fin_succ_iff] using And.intro (fun i ↦ (hd i).symm) (And.intro hd h.disjoint)
  · rw [iUnion_fin_add_one_eq_iUnion_succ]
    simp [Function.comp_def, h.covers]

private theorem lengthCut_prefix {cs : List Component} {t : ℝ} (ht : 0 ≤ t)
    (hmax : t ≤ physicalLength cs) : physicalLength (lengthCut cs t).prefix = t := by
  induction cs generalizing t with
  | nil => simpa [lengthCut, physicalLength_nil] using le_antisymm ht (physicalLength_nil ▸ hmax)
  | cons c cs ih =>
    rw [physicalLength_cons] at hmax
    by_cases hz : t ≤ 0
    · simp [lengthCut, le_antisymm hz ht, physicalLength_nil]
    by_cases hl : t < (c.right : ℝ) - c.left
    · simp [lengthCut, hz, hl, pointAt, physicalLength_cons, physicalLength_nil]
    by_cases he : t = (c.right : ℝ) - c.left
    · simp only [lengthCut, dite_eq_right hz, dite_eq_right hl, ite_eq_left he,
        PrefixCut.prefix_skip, PrefixCut.prefix_start, physicalLength_cons,
          physicalLength_nil, add_zero]
      exact he.symm
    simp only [lengthCut, dite_eq_right hz, dite_eq_right hl, ite_eq_right he,
      PrefixCut.prefix_skip, physicalLength_cons]
    rw [ih (by linarith) (by linarith)]
    ring

variable {α : Type} (a : AllocInstance α UnitI)

private theorem eval_divide_succ (step : Step α) (k : ℕ) (cs : List Component)
    (cache : Component → ℝ) :
    Value[a, tape, divide step (k + 1) cs cache] =
      match Value[a, tape, step cs cache] with
      | (cut, row) => Fin.cons cut.prefix Value[a, tape.drop
          Complexity[a, tape, step cs cache].marks,
          divide step k cut.suffix row] := by
  simp [divide, Replay.eval_bind]

private theorem partition_divide (step : Step α) (k : ℕ) {cs : List Component}
    (cache : Component → ℝ) (hs : Ordered cs) :
    IsPartition cs Value[a, tape, divide step k cs cache] := by
  induction k generalizing tape cs cache with
  | zero =>
    change IsPartition (n := 1) cs (fun _ ↦ cs)
    exact ⟨fun _ ↦ hs, fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim, iUnion_const _⟩
  | succ k ih =>
    rw [eval_divide_succ]
    exact partition_cons hs _ (ih _ (PrefixCut.ordered_suffix _ hs))

/-- The induction invariant is expressed using the mass being divided and the valid cache rows. -/
private theorem mass_divide (step : Step α) (mass : List Component → ℝ)
    (valid : List Component → (Component → ℝ) → Prop) (share : ℝ) (hn : 0 ≤ share)
    (hstep : ∀ tape cs row, valid cs row → share ≤ mass cs →
      match Value[a, tape, step cs row] with
      | (cut, updated) =>
        mass cut.prefix = share ∧ mass cut.suffix = mass cs - share ∧ valid cut.suffix updated)
    (k : ℕ) (cs : List Component) (row : Component → ℝ) (hv : valid cs row)
    (ht : mass cs = (k + 1 : ℕ) * share) :
    ∀ i, mass (Value[a, tape, divide step k cs row] i) = share := by
  induction k generalizing tape cs row with
  | zero => simpa [divide] using fun _ : Fin 1 ↦ ht
  | succ k ih =>
    have hpos : 0 ≤ (k : ℝ) * share := mul_nonneg k.cast_nonneg hn
    obtain ⟨hp, hs, hv'⟩ := hstep tape cs row hv (by push_cast at ht; linarith)
    rw [eval_divide_succ, Fin.forall_fin_succ]
    refine ⟨hp, ?_⟩
    intro i
    apply ih _ _ hv' _ i
    push_cast at ht ⊢
    linarith

variable (agent : α) (cache : Component → ℝ) (cs : List Component) (n : ℕ) (hn : 0 < n)

@[simp] public theorem equalPieces_one :
    equalPieces agent cache cs 1 Nat.zero_lt_one = pure (fun _ ↦ cs) := by
  simp [equalPieces, divide]

/-- Every label is an ordered, measurable piece, and the pieces partition the original cake. -/
public theorem partition_equalPieces (hs : Ordered cs) :
    IsPartition cs Value[a, tape, equalPieces agent cache cs n hn] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [equalPieces]
  split <;> exact partition_divide a _ k cache hs

/-- When the cached total is zero, every label gets the same physical length. -/
public theorem physicalLength_equalPieces_of_zero (hz : (cs.map cache).sum = 0) (i : Fin n) :
    physicalLength (Value[a, tape, equalPieces agent cache cs n hn] i) =
      physicalLength cs / n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [equalPieces, ite_eq_left hz, Nat.cast_succ]
  let share := physicalLength cs / ((k : ℝ) + 1)
  have hshare : 0 ≤ share := div_nonneg (physicalLength_nonneg cs) (by positivity)
  apply mass_divide a (lengthStep share) physicalLength (fun _ _ ↦ True) share hshare
    _ k cs cache trivial _ i
  · intro tape ds row _ hmax
    have hp := lengthCut_prefix hshare hmax
    refine ⟨hp, ?_, trivial⟩
    have hadd := (lengthCut ds share).physicalLength_prefix_add_suffix
    change physicalLength (lengthCut ds share).suffix = _
    linarith
  · dsimp [share]
    push_cast
    field_simp

/-- Each label has exactly one `n`th of the cutter's value of the input residue. -/
public theorem measureReal_equalPieces [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (hs : Ordered cs) (hc : CacheCorrect (a.valFuns agent) cache cs) (i : Fin n) :
    ((a.valFuns agent).val : Measure UnitI).real
      (carrier (Value[a, tape, equalPieces agent cache cs n hn] i)) =
      ((a.valFuns agent).val : Measure UnitI).real (carrier cs) / n := by
  let v := a.valFuns agent
  let μ : Measure UnitI := v.val
  have htotal := sum_cache_eq_measureReal v hs hc
  by_cases hz : (cs.map cache).sum = 0
  · have hm : μ.real (carrier cs) = 0 := htotal.symm.trans hz
    change μ.real _ = μ.real _ / _
    rw [hm, zero_div]
    exact measureReal_mono_null ((partition_equalPieces a agent cache cs n hn hs).subset i) hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [equalPieces, ite_eq_right hz, Nat.cast_succ]
  rw [← htotal]
  let share := (cs.map cache).sum / ((k : ℝ) + 1)
  have hshare : 0 ≤ share := div_nonneg (htotal ▸ measureReal_nonneg) (by positivity)
  apply mass_divide a (valueStep agent share) (fun ds ↦ μ.real (carrier ds))
      (fun ds row ↦ Ordered ds ∧ CacheCorrect v row ds) share hshare _ k cs cache ⟨hs, hc⟩ _ i
  · intro tape ds row ⟨hds, hrow⟩ hmax
    let cut := Value[a, tape, splitPrefix agent row ds share]
    simp only [valueStep, Replay.eval_bind, Replay.eval_pure, PrefixCut.replay_eval_refreshCache]
    exact ⟨measureReal_prefix_splitPrefix a agent row hds hrow hshare hmax,
      measureReal_suffix_splitPrefix a agent row hds hrow hshare hmax,
      cut.ordered_suffix hds, (cacheCorrect_append.mp
        (cut.cacheCorrect_refreshCache a agent row hrow)).2⟩
  · dsimp [share]
    rw [← htotal]
    push_cast
    field_simp

private theorem eval_length_division_nil (share : ℝ) (k : ℕ) :
    Value[a, tape, divide (lengthStep share) k [] cache] = fun _ ↦ [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [eval_divide_succ, lengthStep, lengthCut, Replay.eval_pure, Replay.time_pure,
      RWCosts.zero_marks, List.drop_zero, PrefixCut.prefix_start,
      PrefixCut.suffix_start]
    rw [ih]
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i

/-- An empty input gives an empty component list to every label. -/
@[simp] public theorem eval_equalPieces_nil :
    Value[a, tape, equalPieces agent cache [] n hn] = fun _ ↦ [] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [equalPieces, List.map_nil, List.sum_nil, ite_true] using
    eval_length_division_nil a cache (physicalLength [] / ((k : ℝ) + 1)) k

private theorem time_divide_succ (step : Step α) (k : ℕ) (cs : List Component)
    (row : Component → ℝ) :
    Complexity[a, tape, divide step (k + 1) cs row] =
      let result := Value[a, tape, step cs row]
      Complexity[a, tape, step cs row] +
        Complexity[a, tape.drop Complexity[a, tape, step cs row].marks,
          divide step k result.1.suffix result.2] := by
  simp [divide]

private theorem time_divide_length (share : ℝ) (k : ℕ) :
    Complexity[a, tape, divide (lengthStep share) k cs cache] = 0 := by
  induction k generalizing tape cs cache with
  | zero => simp [divide]
  | succ k ih => simp [time_divide_succ, lengthStep, ih]

private theorem time_valueStep (share : ℝ) :
    ∃ m ≤ 1, Complexity[a, tape, valueStep agent share cs cache] = ⟨m, m⟩ := by
  simp only [valueStep, Replay.time_bind, Replay.time_pure, add_zero, time_splitPrefix,
    PrefixCut.replay_time_refreshCache, PrefixCut.time_refreshCache]
  split
  · exact ⟨1, le_rfl, rfl⟩
  · exact ⟨0, Nat.zero_le _, rfl⟩

private theorem time_divide_value (share : ℝ) (k : ℕ) :
    ∃ m ≤ k, Complexity[a, tape, divide (valueStep agent share) k cs cache] =
      ⟨m, m⟩ := by
  induction k generalizing tape cs cache with
  | zero => exact ⟨0, le_rfl, by simp [divide]; rfl⟩
  | succ k ih =>
    rw [time_divide_succ]
    obtain ⟨i, hi, hstep⟩ := time_valueStep (tape := tape) a agent cache cs share
    let result := Value[a, tape, valueStep agent share cs cache]
    obtain ⟨j, hj, htail⟩ := ih (tape := tape.drop i) result.2 result.1.suffix
    dsimp only [result] at htail
    refine ⟨i + j, by omega, ?_⟩
    simp only [hstep, htail]
    rfl

/-- Once the cutter's row is available, length-based subdivision uses no RW queries. -/
public theorem time_equalPieces_of_zero (hz : (cs.map cache).sum = 0) :
    Complexity[a, tape, equalPieces agent cache cs n hn] = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [equalPieces, ite_eq_left hz] using
    time_divide_length a cache cs (physicalLength cs / ((k : ℝ) + 1)) k

/-- At most `n - 1` marks, with exactly one cutter-row refresh evaluation per mark. -/
public theorem time_equalPieces :
    ∃ m ≤ n - 1, Complexity[a, tape, equalPieces agent cache cs n hn] = ⟨m, m⟩ := by
  by_cases hz : (cs.map cache).sum = 0
  · exact ⟨0, Nat.zero_le _, time_equalPieces_of_zero a agent cache cs n hn hz⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [equalPieces, ite_eq_right hz, Nat.add_one_sub_one] using
    time_divide_value a agent cache cs ((cs.map cache).sum / ((k : ℝ) + 1)) k

/-- Running without a cache yields the same pieces as supplying the initialized cutter row. -/
public theorem eval_equalPiecesFromScratch :
    Value[a, tape, equalPiecesFromScratch agent cs n hn] =
      Value[a, tape, equalPieces agent Value[a, initCache agent cs] cs n hn] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases k <;> simp [equalPiecesFromScratch]

/-- The standalone protocol produces a partition with the specified value for every label. -/
public theorem equalPiecesFromScratch_spec
    [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)] (hs : Ordered cs) :
    let pieces := Value[a, tape, equalPiecesFromScratch agent cs n hn]
    IsPartition cs pieces ∧ ∀ i, ((a.valFuns agent).val : Measure UnitI).real (carrier (pieces i)) =
      ((a.valFuns agent).val : Measure UnitI).real (carrier cs) / n := by
  rw [eval_equalPiecesFromScratch]
  exact ⟨partition_equalPieces a agent _ cs n hn hs,
    measureReal_equalPieces a agent _ cs n hn hs (cacheCorrect_initCache a agent cs)⟩

/-- From scratch, the extra cost is one evaluation per input component when `n > 1`. -/
public theorem time_equalPiecesFromScratch :
    ∃ m ≤ n - 1, Complexity[a, tape, equalPiecesFromScratch agent cs n hn] =
      ⟨(if n = 1 then 0 else cs.length) + m, m⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k =>
    obtain ⟨m, hm, h⟩ := time_equalPieces (tape := tape) a agent
      Value[a, initCache agent cs] cs (k + 2) hn
    refine ⟨m, hm, ?_⟩
    ext <;> simp [equalPiecesFromScratch, h]

end EnvyFreeCake.EqualPieces
