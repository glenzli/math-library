import MathLibrary.Probability.BranchingProcesses.MultitypeThreshold
import Mathlib.Probability.Independence.Integration
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Matrix
open scoped BigOperators ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- Each actual typed generation count is measurable. The finitely many
children depend on the root count vector and are handled by its countable
partition into exact values of the entire joint offspring vector. -/
theorem measurable_typed_generation_count {d : ℕ} (n : ℕ) (i j : Fin d) :
    Measurable (fun x : TypedLabel d → TypeCounts d => typed_generation_count n i x j) := by
  induction n generalizing i j with
  | zero => exact measurable_const
  | succ n ih =>
    let f := fun k : TypeCounts d => fun x : TypedLabel d → TypeCounts d =>
      ∑ c ∈ typed_children k, typed_generation_count n c.1 (typed_child_family x c) j
    have hf : ∀ k, Measurable (f k) := fun k =>
      Finset.measurable_sum _ fun c _ => (ih c.1 j).comp
        (measurable_pi_lambda _ fun v => measurable_pi_apply (c::v))
    apply measurable_to_nat
    intro y
    have he : (fun x : TypedLabel d → TypeCounts d => typed_generation_count (n+1) i x j) ⁻¹'
        {typed_generation_count (n+1) i y j} =
        ⋃ k : TypeCounts d, ({x : TypedLabel d → TypeCounts d | x [] = k} ∩
          (f k) ⁻¹' {typed_generation_count (n+1) i y j}) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
      constructor
      · intro h
        exact ⟨x [],rfl,h⟩
      · rintro ⟨k,hk,h⟩
        change f (x []) x = _
        rw [hk]
        exact h
    rw [he]
    refine MeasurableSet.iUnion fun k : TypeCounts d => ?_
    exact ((MeasurableSet.singleton k).preimage (measurable_pi_apply ([] : TypedLabel d))).inter
      ((MeasurableSet.singleton _).preimage (hf k))

/-- Extended actual first-moment matrix: row i starts from type i, column
j counts the actual type-j individuals in generation n. -/
noncomputable def typed_generation_mean_extended {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)] (n : ℕ) :
    Matrix (Fin d) (Fin d) ℝ≥0∞ := fun i j =>
  ∫⁻ x, (typed_generation_count n i x j:ℝ≥0∞) ∂typed_tree_measure ν i

theorem typed_generation_mean_extended_zero {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)] :
    typed_generation_mean_extended ν 0 = 1 := by
  ext i j
  by_cases h : i=j <;> simp [typed_generation_mean_extended,typed_generation_count,Matrix.one_apply,h]

/-- The root-vector event and any one child subtree observable factor
in expectation; both refer to the genuine type-rooted model. -/
theorem typed_child_restricted_lintegral {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)] (i : Fin d)
    (k : TypeCounts d) (c : TypedChild d)
    (F : (TypedLabel d → TypeCounts d) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x in {x : TypedLabel d → TypeCounts d | x [] = k},
      F (typed_child_family x c) ∂typed_tree_measure ν i) =
    ν i {k} * ∫⁻ y, F y ∂typed_tree_measure ν c.1 := by
  let μ := typed_tree_measure ν i
  let E : Set (TypedLabel d → TypeCounts d) := {x | x [] = k}
  let R : (Unit → TypeCounts d) → ℝ≥0∞ :=
    ({x | x () = k} : Set (Unit → TypeCounts d)).indicator 1
  have hR : Measurable R :=
    measurable_const.indicator ((MeasurableSet.singleton k).preimage (measurable_pi_apply ()))
  have hE : MeasurableSet E :=
    (MeasurableSet.singleton k).preimage (measurable_pi_apply ([] : TypedLabel d))
  have hblock := independent_typed_offspring_blocks μ ν i
    (fun v x => x v) (fun v => measurable_pi_apply v) (typed_tree_independent_coordinates ν i)
    (typed_tree_coordinate_law ν i)
  have hind := (hblock.indepFun (i := none) (j := some c) (by simp)).comp hR hF
  have hG : Measurable (fun x : TypedLabel d → TypeCounts d => F (typed_child_family x c)) :=
    hF.comp (measurable_pi_lambda _ fun v => measurable_pi_apply (c::v))
  have hind' : (E.indicator 1) ⟂ᵢ[μ] (fun x => F (typed_child_family x c)) := hind
  change (∫⁻ x in E,F (typed_child_family x c) ∂μ) = _
  rw [← lintegral_indicator hE]
  have hEq : E.indicator (fun x => F (typed_child_family x c)) =
      (E.indicator 1) * (fun x => F (typed_child_family x c)) := by
    funext x
    by_cases hx : x ∈ E <;> simp [Set.indicator,Pi.mul_apply,hx]
  have hflag : Measurable (E.indicator (1 : (TypedLabel d → TypeCounts d) → ℝ≥0∞)) :=
    measurable_const.indicator hE
  rw [hEq,lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hflag hG hind',
    lintegral_indicator_one hE]
  have hmass : μ E = ν i {k} := by
    change μ ((fun x => x ([] : TypedLabel d)) ⁻¹' {k}) = _
    rw [← map_apply (measurable_pi_apply ([] : TypedLabel d)) (MeasurableSet.singleton k)]
    exact congrArg (fun M : Measure (TypeCounts d) => M {k}) (typed_tree_coordinate_law ν i [])
  rw [hmass]
  have hChild := typed_child_block_law μ ν i (fun v x => x v)
    (fun v => measurable_pi_apply v) (typed_tree_independent_coordinates ν i)
    (typed_tree_coordinate_law ν i) c
  change μ.map (fun x => typed_child_family x c) = typed_tree_measure ν c.1 at hChild
  rw [← lintegral_map hF (measurable_pi_lambda _ fun v => measurable_pi_apply (c::v)),hChild]

private theorem typed_root_partition_generation_mean {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (n : ℕ) (i j : Fin d) (k : TypeCounts d) :
    (∫⁻ x in {x : TypedLabel d → TypeCounts d | x [] = k},
        (typed_generation_count (n+1) i x j:ℝ≥0∞) ∂typed_tree_measure ν i) =
      ν i {k} * ∑ l : Fin d, (k l:ℝ≥0∞)*typed_generation_mean_extended ν n l j := by
  have hE : MeasurableSet {x : TypedLabel d → TypeCounts d | x [] = k} :=
    (MeasurableSet.singleton k).preimage (measurable_pi_apply ([] : TypedLabel d))
  rw [setLIntegral_congr_fun hE (g := fun x => ∑ c ∈ typed_children k,
      (typed_generation_count n c.1 (typed_child_family x c) j:ℝ≥0∞)) (fun x hx => by
        change x [] = k at hx
        rw [typed_generation_count,hx,Nat.cast_sum])]
  rw [lintegral_finset_sum (typed_children k) (f := fun c x =>
      (typed_generation_count n c.1 (typed_child_family x c) j:ℝ≥0∞)) (fun c _ =>
    ((measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp
      (measurable_typed_generation_count n c.1 j)).comp
      (measurable_pi_lambda _ fun v => measurable_pi_apply (c::v)))]
  have he (c : TypedChild d) :
      (∫⁻ x in {x : TypedLabel d → TypeCounts d | x [] = k},
        (typed_generation_count n c.1 (typed_child_family x c) j:ℝ≥0∞) ∂typed_tree_measure ν i) =
        ν i {k} * typed_generation_mean_extended ν n c.1 j :=
    typed_child_restricted_lintegral ν i k c (fun y => (typed_generation_count n c.1 y j:ℝ≥0∞))
      ((measurable_of_countable fun k : ℕ => (k:ℝ≥0∞)).comp (measurable_typed_generation_count n c.1 j))
  simp_rw [he]
  rw [← Finset.mul_sum,typed_children,Finset.sum_sigma]
  simp [nsmul_eq_mul]

noncomputable def typed_mean_matrix_extended {d : ℕ} (ν : Fin d → Measure (TypeCounts d)) :
    Matrix (Fin d) (Fin d) ℝ≥0∞ := fun i j => typed_mean_extended ν i j

/-- The actual expectation recurrence comes from the independent genuine
child-subtree observables on each possible joint root vector. -/
theorem typed_generation_mean_extended_succ {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)] (n : ℕ) :
    typed_generation_mean_extended ν (n+1) =
      typed_mean_matrix_extended ν *
        typed_generation_mean_extended ν n := by
  ext i j
  let E : TypeCounts d → Set (TypedLabel d → TypeCounts d) := fun k => {x | x [] = k}
  have hU : (⋃ k, E k) = univ := by
    ext x
    simp [E]
  have hE : ∀ k, MeasurableSet (E k) :=
    fun k => (MeasurableSet.singleton k).preimage (measurable_pi_apply ([] : TypedLabel d))
  have hd : Pairwise (fun k l => Disjoint (E k) (E l)) :=
    fun k l hkl => Set.disjoint_left.mpr fun x hk hl => hkl (hk.symm.trans hl)
  unfold typed_generation_mean_extended
  rw [← setLIntegral_univ,← hU,lintegral_iUnion hE hd]
  have he : ∀ k, (∫⁻ x in E k, (typed_generation_count (n+1) i x j:ℝ≥0∞) ∂typed_tree_measure ν i) =
      ν i {k}*∑ l : Fin d,(k l:ℝ≥0∞)*typed_generation_mean_extended ν n l j :=
    fun k => typed_root_partition_generation_mean ν n i j k
  simp_rw [he]
  change (∑' k : TypeCounts d, ν i {k}*∑ l : Fin d,(k l:ℝ≥0∞)*typed_generation_mean_extended ν n l j) =
    ∑ l : Fin d, typed_mean_extended ν i l * typed_generation_mean_extended ν n l j
  have hsplit : (fun k : TypeCounts d => ν i {k}*∑ l : Fin d,(k l:ℝ≥0∞)*typed_generation_mean_extended ν n l j) =
      fun k => ∑ l : Fin d, ((k l:ℝ≥0∞)*ν i {k})*typed_generation_mean_extended ν n l j := by
    funext k
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hsplit]
  have hs := hasSum_sum (s := (Finset.univ : Finset (Fin d))) (fun l _ =>
    (ENNReal.summable (f := fun k : TypeCounts d => ((k l:ℝ≥0∞)*ν i {k})*
      typed_generation_mean_extended ν n l j)).hasSum)
  rw [hs.tsum_eq]
  simp_rw [ENNReal.tsum_mul_right,← lintegral_countable']
  rfl

/-- Actual extended generation expectation is the nth mean matrix power,
even without a finite-mean assumption. -/
theorem typed_generation_mean_extended_eq_pow {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)] (n : ℕ) :
    typed_generation_mean_extended ν n =
      (typed_mean_matrix_extended ν)^n := by
  induction n with
  | zero => rw [typed_generation_mean_extended_zero,pow_zero]
  | succ n ih => rw [typed_generation_mean_extended_succ,ih,pow_succ']

theorem typed_generation_mean_extended_ne_top {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (n : ℕ) (i j : Fin d) :
    typed_generation_mean_extended ν n i j ≠ ∞ := by
  induction n generalizing i j with
  | zero => rw [typed_generation_mean_extended_zero,Matrix.one_apply]; split <;> simp
  | succ n ih =>
    rw [typed_generation_mean_extended_succ,Matrix.mul_apply]
    exact ENNReal.sum_ne_top.mpr fun l _ => ENNReal.mul_ne_top (hfin i l) (ih l j)

/-- Ordinary real first-moment matrix, after establishing finiteness
under the finite-offspring-mean hypothesis. -/
noncomputable def typed_generation_mean {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)] (n : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (typed_generation_mean_extended ν n i j).toReal

theorem typed_generation_mean_eq_integral {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (n : ℕ) (i j : Fin d) :
    typed_generation_mean ν n i j =
      ∫ x, (typed_generation_count n i x j:ℝ) ∂typed_tree_measure ν i := by
  symm
  simpa [typed_generation_mean,typed_generation_mean_extended] using
    (integral_toReal (μ := typed_tree_measure ν i)
      (((measurable_of_countable fun k : ℕ => (k:ℝ≥0∞))).comp
        (measurable_typed_generation_count n i j)).aemeasurable
      (ae_of_all _ fun x => ENNReal.natCast_lt_top (typed_generation_count n i x j)))

/-- The actual real expectation matrix of generation n equals M^n.
In particular, its i-th row is the mean type-count vector from one
ancestor of type i. No mean recursion is assumed. -/
theorem typed_generation_mean_eq_pow {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (n : ℕ) :
    typed_generation_mean ν n = (typed_mean_matrix ν)^n := by
  induction n with
  | zero =>
    ext i j
    by_cases h : i=j <;> simp [typed_generation_mean,typed_generation_mean_extended_zero,h]
  | succ n ih =>
    ext i j
    rw [pow_succ',← ih]
    change (typed_generation_mean_extended ν (n+1) i j).toReal =
      (typed_mean_matrix ν * typed_generation_mean ν n) i j
    rw [typed_generation_mean_extended_succ,Matrix.mul_apply,Matrix.mul_apply]
    simp only [typed_mean_matrix_extended]
    rw [ENNReal.toReal_sum (fun l _ => ENNReal.mul_ne_top (hfin i l)
        (typed_generation_mean_extended_ne_top ν hfin n l j))]
    simp [typed_mean_matrix,typed_generation_mean,ENNReal.toReal_mul]

/-- The genuine total of type j over all generations (including the
ancestor when its type equals j). Infinite values are permitted. -/
noncomputable def typed_total_count {d : ℕ} (i j : Fin d)
    (x : TypedLabel d → TypeCounts d) : ℝ≥0∞ :=
  ∑' n : ℕ, (typed_generation_count n i x j:ℝ≥0∞)

theorem measurable_typed_total_count {d : ℕ} (i j : Fin d) :
    Measurable (typed_total_count i j) := by
  unfold typed_total_count
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  apply Measurable.iSup
  intro n
  exact Finset.measurable_sum _ fun k _ =>
    (measurable_of_countable fun k : ℕ => (k:ℝ≥0∞)).comp (measurable_typed_generation_count k i j)

noncomputable def typed_total_mean_extended {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)] :
    Matrix (Fin d) (Fin d) ℝ≥0∞ := fun i j =>
  ∫⁻ x, typed_total_count i j x ∂typed_tree_measure ν i

/-- Tonelli for the real realized typed generation counts, before
assuming any convergence of the total-mean sum. -/
theorem typed_total_mean_extended_eq_tsum {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)] (i j : Fin d) :
    typed_total_mean_extended ν i j = ∑' n : ℕ, typed_generation_mean_extended ν n i j := by
  unfold typed_total_mean_extended typed_total_count typed_generation_mean_extended
  exact lintegral_tsum (fun n =>
    ((measurable_of_countable fun k : ℕ => (k:ℝ≥0∞)).comp
      (measurable_typed_generation_count n i j)).aemeasurable)

/-- Uniform entrywise Perron bound for every power of the finite
nonnegative mean matrix. In the subcritical case this gives a
summable geometric upper bound for each typed generation expectation. -/
theorem typed_mean_pow_perron_bound {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) (v : Fin d → ℝ) (r : ℝ)
    (hv : ∀ i, 0 < v i) (hMv : typed_mean_matrix ν *ᵥ v = r • v)
    (n : ℕ) (i j : Fin d) :
    0 ≤ ((typed_mean_matrix ν)^n) i j ∧
    ((typed_mean_matrix ν)^n) i j ≤ r^n*(v i/v j) := by
  let M := typed_mean_matrix ν
  have hnonneg : ∀ i j, 0 ≤ M i j := typed_mean_matrix_nonneg ν
  have hn : ∀ n, M^n *ᵥ v = r^n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' M,← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,hMv,smul_smul,pow_succ]
  have hs : (M^n) i j * v j ≤ (M^n *ᵥ v) i :=
    Finset.single_le_sum (f := fun l => (M^n) i l * v l)
      (fun l _ => mul_nonneg (Matrix.pow_apply_nonneg hnonneg n i l) (hv l).le)
      (Finset.mem_univ j)
  rw [hn] at hs
  refine ⟨Matrix.pow_apply_nonneg hnonneg n i j,?_⟩
  change (M^n) i j ≤ r^n*(v i/v j)
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (hv j)).mpr hs

theorem typed_subcritical_mean_powers_summable {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d))
    (hc : typed_mean_connected ν) (hr : typed_spectral_radius ν < 1) :
    Summable (fun n : ℕ => (typed_mean_matrix ν)^n) := by
  obtain ⟨v,w,hv,hw,hr0,hMv,hwM⟩ := typed_mean_perron ν hc
  apply Pi.summable.mpr
  intro i
  apply Pi.summable.mpr
  intro j
  exact Summable.of_nonneg_of_le (fun n => (typed_mean_pow_perron_bound ν v _ hv hMv n i j).1)
    (fun n => (typed_mean_pow_perron_bound ν v _ hv hMv n i j).2)
    ((summable_geometric_of_lt_one hr0 hr).mul_right (v i/v j))

/-- Convergent matrix geometric series is the actual inverse of I−M.
The proof establishes the inverse identity, not merely existence or
a symbolic scalar approximation. -/
theorem typed_mean_geometric_resolvent {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d))
    (hc : typed_mean_connected ν) (hr : typed_spectral_radius ν < 1) :
    (∑' n : ℕ, (typed_mean_matrix ν)^n) = (1-typed_mean_matrix ν)⁻¹ := by
  let M := typed_mean_matrix ν
  let S := ∑' n : ℕ,M^n
  have hs : Summable (M ^ ·) := typed_subcritical_mean_powers_summable ν hc hr
  have hR : (1-M)*S = 1 := hs.one_sub_mul_tsum_pow
  have hL : S*(1-M) = 1 := hs.tsum_pow_mul_one_sub
  have hdet : IsUnit (1-M).det := Matrix.isUnit_det_of_right_inverse hR
  change S = (1-M)⁻¹
  calc
    S = S*((1-M)*(1-M)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet,mul_one]
    _ = (1-M)⁻¹ := by rw [← mul_assoc,hL,one_mul]

/-- The actual extended expected total type count is finite under the
subcritical spectral hypothesis, justified by the Perron geometric bound. -/
theorem typed_subcritical_total_mean_finite {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (hc : typed_mean_connected ν)
    (hr : typed_spectral_radius ν < 1) (i j : Fin d) :
    typed_total_mean_extended ν i j ≠ ∞ := by
  obtain ⟨v,w,hv,hw,hr0,hMv,hwM⟩ := typed_mean_perron ν hc
  let r := typed_spectral_radius ν
  have hR : ENNReal.ofReal r < 1 := ENNReal.ofReal_lt_one.mpr hr
  have hle : ∀ n, typed_generation_mean_extended ν n i j ≤
      (ENNReal.ofReal r)^n * ENNReal.ofReal (v i/v j) := by
    intro n
    have h := (typed_mean_pow_perron_bound ν v r hv hMv n i j).2
    have he : (ENNReal.ofReal (((typed_mean_matrix ν)^n) i j)) =
        typed_generation_mean_extended ν n i j := by
      rw [← typed_generation_mean_eq_pow ν hfin n]
      exact ENNReal.ofReal_toReal (typed_generation_mean_extended_ne_top ν hfin n i j)
    rw [← he,← ENNReal.ofReal_pow hr0,← ENNReal.ofReal_mul (pow_nonneg hr0 _)]
    exact ENNReal.ofReal_le_ofReal h
  rw [typed_total_mean_extended_eq_tsum]
  have hb := ENNReal.tsum_le_tsum hle
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric] at hb
  have hneq : (1-ENNReal.ofReal r) ≠ 0 := ne_of_gt (tsub_pos_iff_lt.mpr hR)
  have hfinite : (1-ENNReal.ofReal r)⁻¹*ENNReal.ofReal (v i/v j) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hneq) ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hfinite hb

/-- Corollary 5.4: expected actual total counts of each type, in the
subcritical irreducible model, equal the corresponding row of the
actual real matrix inverse (I−M)⁻¹. Each total is first shown finite
almost surely and has finite expectation, so the toReal conversion
does not identify an infinite count with zero. -/
theorem typed_subcritical_total_mean_resolvent {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (hc : typed_mean_connected ν)
    (hr : typed_spectral_radius ν < 1) (i j : Fin d) :
    (∀ᵐ x ∂typed_tree_measure ν i, typed_total_count i j x ≠ ∞) ∧
      (∫ x, (typed_total_count i j x).toReal ∂typed_tree_measure ν i) =
        ((1-typed_mean_matrix ν)⁻¹) i j := by
  have hfinite := typed_subcritical_total_mean_finite ν hfin hc hr i j
  have hF := measurable_typed_total_count i j
  have hae : ∀ᵐ x ∂typed_tree_measure ν i, typed_total_count i j x < ∞ :=
    ae_lt_top' hF.aemeasurable hfinite
  refine ⟨hae.mono fun x hx => hx.ne,?_⟩
  rw [integral_toReal hF.aemeasurable hae]
  change (typed_total_mean_extended ν i j).toReal = _
  rw [typed_total_mean_extended_eq_tsum,
    ENNReal.tsum_toReal_eq (fun n => typed_generation_mean_extended_ne_top ν hfin n i j)]
  have he (n : ℕ) : (typed_generation_mean_extended ν n i j).toReal =
      ((typed_mean_matrix ν)^n) i j := congrFun (congrFun (typed_generation_mean_eq_pow ν hfin n) i) j
  simp_rw [he]
  rw [← typed_mean_geometric_resolvent ν hc hr]
  have hs := typed_subcritical_mean_powers_summable ν hc hr
  exact ((Pi.hasSum.mp ((Pi.hasSum.mp hs.hasSum) i)) j).tsum_eq

end MathLibrary.Probability.BranchingProcesses
