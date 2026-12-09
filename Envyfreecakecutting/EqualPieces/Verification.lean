module

public import Envyfreecakecutting.EqualPieces.Program
import all Envyfreecakecutting.EqualPieces.Program
public import Envyfreecakecutting.Residue.Cache
import Mathlib.Data.Fintype.Pi

/-!
# Correctness and cost of equal division

After taking one share, the remaining mass equals the number of remaining labels times
the original share. The same induction applies to physical length and to the cutter's value.
-/

namespace EnvyFreeCake.Residue

@[simp] public theorem physicalLength_nil : physicalLength [] = 0 := by rfl

@[simp] public theorem physicalLength_cons (c : Component) (cs : List Component) :
    physicalLength (c :: cs) = ((c.right : ℝ) - c.left) + physicalLength cs := by
  simp [physicalLength]

public theorem physicalLength_nonneg (cs : List Component) : 0 ≤ physicalLength cs := by
  induction cs with
  | nil => simp
  | cons c cs ih => exact physicalLength_cons c cs ▸ add_nonneg (sub_nonneg.mpr c.le) ih

end EnvyFreeCake.Residue

namespace EnvyFreeCake.EqualPieces

open Algolean.Algorithms Residue MeasureTheory Set

/-- The output labels carry ordered residues whose physical sets partition the input. -/
public structure IsPartition {n : ℕ} (cs : List Component) (pieces : Fin n → List Component) : Prop where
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

private theorem length_conservation {cs} (cut : PrefixCut cs) :
    physicalLength cut.prefix + physicalLength cut.suffix = physicalLength cs := by
  induction cut with
  | start => simp [physicalLength_nil]
  | skip c k ih => simp [physicalLength_cons, add_assoc, ih]
  | split c cs z => simp [physicalLength_cons, physicalLength_nil]; ring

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
        PrefixCut.prefix_skip, PrefixCut.prefix_start, physicalLength_cons, physicalLength_nil, add_zero]
      exact he.symm
    simp only [lengthCut, dite_eq_right hz, dite_eq_right hl, ite_eq_right he,
      PrefixCut.prefix_skip, physicalLength_cons]
    rw [ih (by linarith) (by linarith)]
    ring

variable {α : Type} (a : AllocInstance α UnitI)

private theorem eval_divide_succ (step : Step α) (k : ℕ) (cs : List Component)
    (cache : Component → ℝ) :
    (divide step (k + 1) cs cache).eval (RobertsonWebbModel a) =
      match (step cs cache).eval (RobertsonWebbModel a) with
      | (cut, row) => Fin.cons cut.prefix ((divide step k cut.suffix row).eval (RobertsonWebbModel a)) := by
  simp [divide, Prog.eval_bind]

private theorem partition_divide (step : Step α) (k : ℕ) {cs : List Component}
    (cache : Component → ℝ) (hs : Ordered cs) :
    IsPartition cs ((divide step k cs cache).eval (RobertsonWebbModel a)) := by
  induction k generalizing cs cache with
  | zero =>
    change IsPartition (n := 1) cs (fun _ ↦ cs)
    exact ⟨fun _ ↦ hs, fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim, iUnion_const _⟩
  | succ k ih =>
    rw [eval_divide_succ]
    exact partition_cons hs _ (ih _ (PrefixCut.ordered_suffix _ hs))

/-- The induction invariant is expressed using the mass being divided and the valid cache rows. -/
private theorem mass_divide (step : Step α) (mass : List Component → ℝ)
    (valid : List Component → (Component → ℝ) → Prop) (share : ℝ) (hn : 0 ≤ share)
    (hstep : ∀ cs row, valid cs row → share ≤ mass cs →
      match (step cs row).eval (RobertsonWebbModel a) with
      | (cut, updated) =>
        mass cut.prefix = share ∧ mass cut.suffix = mass cs - share ∧ valid cut.suffix updated)
    (k : ℕ) (cs : List Component) (row : Component → ℝ) (hv : valid cs row)
    (ht : mass cs = (k + 1 : ℕ) * share) :
    ∀ i, mass (((divide step k cs row).eval (RobertsonWebbModel a)) i) = share := by
  induction k generalizing cs row with
  | zero => simpa [divide] using fun _ : Fin 1 ↦ ht
  | succ k ih =>
    have hpos : 0 ≤ (k : ℝ) * share := mul_nonneg k.cast_nonneg hn
    obtain ⟨hp, hs, hv'⟩ := hstep cs row hv (by push_cast at ht; linarith)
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
    IsPartition cs ((equalPieces agent cache cs n hn).eval (RobertsonWebbModel a)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [equalPieces]
  split <;> exact partition_divide a _ k cache hs

/-- When the cached total is zero, every label gets the same physical length. -/
public theorem physicalLength_equalPieces_of_zero (hz : (cs.map cache).sum = 0) (i : Fin n) :
    physicalLength (((equalPieces agent cache cs n hn).eval (RobertsonWebbModel a)) i) =
      physicalLength cs / n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [equalPieces, ite_eq_left hz, Nat.cast_succ]
  let share := physicalLength cs / ((k : ℝ) + 1)
  apply mass_divide a (lengthStep share) physicalLength (fun _ _ ↦ True) share
      (div_nonneg (physicalLength_nonneg cs) (by positivity)) _ k cs cache trivial _ i
  · intro ds row _ hmax
    have hn : 0 ≤ share := div_nonneg (physicalLength_nonneg cs) (by positivity)
    have hp := lengthCut_prefix hn hmax
    refine ⟨hp, ?_, trivial⟩
    have hadd := length_conservation (lengthCut ds share)
    change physicalLength (lengthCut ds share).suffix = _
    linarith
  · dsimp [share]
    push_cast
    field_simp

/-- Each label has exactly one `n`th of the cutter's value of the input residue. -/
public theorem measureReal_equalPieces [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (hs : Ordered cs) (hc : CacheCorrect (a.valFuns agent) cache cs) (i : Fin n) :
    ((a.valFuns agent).val : Measure UnitI).real
      (carrier (((equalPieces agent cache cs n hn).eval (RobertsonWebbModel a)) i)) =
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
  · intro ds row ⟨hds, hrow⟩ hmax
    let cut := (splitPrefix agent row ds share).eval (RobertsonWebbModel a)
    simp only [valueStep, Prog.eval_bind, Prog.eval_pure]
    exact ⟨measureReal_prefix_splitPrefix a agent row hds hrow hshare hmax,
      measureReal_suffix_splitPrefix a agent row hds hrow hshare hmax,
      cut.ordered_suffix hds, (cacheCorrect_append.mp
        (cut.cacheCorrect_refreshCache a agent row hrow)).2⟩
  · dsimp [share]
    rw [← htotal]
    push_cast
    field_simp

private theorem eval_length_division_nil (share : ℝ) (k : ℕ) :
    (divide (lengthStep share) k [] cache).eval (RobertsonWebbModel a) = fun _ ↦ [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [eval_divide_succ, lengthStep, lengthCut, Prog.eval_pure, PrefixCut.prefix_start,
      PrefixCut.suffix_start]
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · exact congrFun ih j

/-- An empty input gives an empty component list to every label. -/
@[simp] public theorem eval_equalPieces_nil :
    (equalPieces agent cache [] n hn).eval (RobertsonWebbModel a) = fun _ ↦ [] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [equalPieces, List.map_nil, List.sum_nil, ite_true] using
    eval_length_division_nil a cache (physicalLength [] / ((k : ℝ) + 1)) k

private theorem time_divide_succ (step : Step α) (k : ℕ) (cs : List Component)
    (row : Component → ℝ) :
    (divide step (k + 1) cs row).time (RobertsonWebbModel a) =
      let result := (step cs row).eval (RobertsonWebbModel a)
      (step cs row).time (RobertsonWebbModel a) +
        (divide step k result.1.suffix result.2).time (RobertsonWebbModel a) := by
  simp [divide]

private theorem time_divide_length (share : ℝ) (k : ℕ) :
    (divide (lengthStep share) k cs cache).time (RobertsonWebbModel a) = 0 := by
  induction k generalizing cs cache with
  | zero => simp [divide]
  | succ k ih => simp [time_divide_succ, lengthStep, ih]

private theorem time_valueStep (share : ℝ) :
    ∃ m ≤ 1, (valueStep agent share cs cache).time (RobertsonWebbModel a) = ⟨m, m⟩ := by
  simp only [valueStep, Prog.time_bind, Prog.time_pure, add_zero, time_splitPrefix,
    PrefixCut.time_refreshCache]
  split
  · exact ⟨1, le_rfl, rfl⟩
  · exact ⟨0, Nat.zero_le _, rfl⟩

private theorem time_divide_value (share : ℝ) (k : ℕ) :
    ∃ m ≤ k, (divide (valueStep agent share) k cs cache).time (RobertsonWebbModel a) =
      ⟨m, m⟩ := by
  induction k generalizing cs cache with
  | zero => exact ⟨0, le_rfl, by simp [divide]; rfl⟩
  | succ k ih =>
    rw [time_divide_succ]
    obtain ⟨i, hi, hstep⟩ := time_valueStep a agent cache cs share
    let result := (valueStep agent share cs cache).eval (RobertsonWebbModel a)
    obtain ⟨j, hj, htail⟩ := ih result.2 result.1.suffix
    dsimp only [result] at htail
    refine ⟨i + j, by omega, ?_⟩
    simp only [hstep, htail]
    rfl

/-- Once the cutter's row is available, length-based subdivision uses no RW queries. -/
public theorem time_equalPieces_of_zero (hz : (cs.map cache).sum = 0) :
    (equalPieces agent cache cs n hn).time (RobertsonWebbModel a) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [equalPieces, ite_eq_left hz] using
    time_divide_length a cache cs (physicalLength cs / ((k : ℝ) + 1)) k

/-- At most `n - 1` marks, with exactly one cutter-row refresh evaluation per mark. -/
public theorem time_equalPieces :
    ∃ m ≤ n - 1, (equalPieces agent cache cs n hn).time (RobertsonWebbModel a) = ⟨m, m⟩ := by
  by_cases hz : (cs.map cache).sum = 0
  · exact ⟨0, Nat.zero_le _, time_equalPieces_of_zero a agent cache cs n hn hz⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [equalPieces, ite_eq_right hz, Nat.add_one_sub_one] using
    time_divide_value a agent cache cs ((cs.map cache).sum / ((k : ℝ) + 1)) k

/-- Running without a cache yields the same pieces as supplying the initialized cutter row. -/
public theorem eval_equalPiecesFromScratch :
    (equalPiecesFromScratch agent cs n hn).eval (RobertsonWebbModel a) =
      (equalPieces agent ((initCache agent cs).eval (RobertsonWebbModel a)) cs n hn).eval
        (RobertsonWebbModel a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases k <;> simp [equalPiecesFromScratch]

/-- The standalone protocol produces a partition with the specified value for every label. -/
public theorem equalPiecesFromScratch_spec
    [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)] (hs : Ordered cs) :
    let pieces := (equalPiecesFromScratch agent cs n hn).eval (RobertsonWebbModel a)
    IsPartition cs pieces ∧ ∀ i, ((a.valFuns agent).val : Measure UnitI).real (carrier (pieces i)) =
      ((a.valFuns agent).val : Measure UnitI).real (carrier cs) / n := by
  rw [eval_equalPiecesFromScratch]
  exact ⟨partition_equalPieces a agent _ cs n hn hs,
    measureReal_equalPieces a agent _ cs n hn hs (cacheCorrect_initCache a agent cs)⟩

/-- From scratch, the extra cost is one evaluation per input component when `n > 1`. -/
public theorem time_equalPiecesFromScratch :
    ∃ m ≤ n - 1, (equalPiecesFromScratch agent cs n hn).time (RobertsonWebbModel a) =
      ⟨(if n = 1 then 0 else cs.length) + m, m⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k =>
    obtain ⟨m, hm, h⟩ := time_equalPieces a agent
      ((initCache agent cs).eval (RobertsonWebbModel a)) cs (k + 2) hn
    refine ⟨m, hm, ?_⟩
    simp [equalPiecesFromScratch, h]
    ext <;> simp

end EnvyFreeCake.EqualPieces
