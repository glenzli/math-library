import MathLibrary.Probability.TailInequalityBoundaries
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology ProbabilityTheory

namespace MathLibrary.Probability.WeakLaw

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The sum on a finite set of sample indices. -/
def finiteSampleSum (s : Finset ι) (X : ι → Ω → ℝ) (w : Ω) : ℝ :=
  ∑ i ∈ s, X i w

/-- The arithmetic average on a nonempty set of sample indices. -/
noncomputable def finiteSampleMean (s : Finset ι) (X : ι → Ω → ℝ) (w : Ω) : ℝ :=
  finiteSampleSum s X w / (s.card : ℝ)

/-- The first n observations in zero-based indexing. At n = 0 the totalized value is zero. -/
noncomputable def prefixSampleMean (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  finiteSampleMean (Finset.range n) X

/-- The sum and average keep finite second moments. Pairwise independence removes the
off-diagonal covariances without imposing any relation among the marginal laws. -/
theorem finiteSample_moments (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (X : ι → Ω → ℝ)
    (hPair : (s : Set ι).Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    MemLp (finiteSampleSum s X) 2 μ ∧ MemLp (finiteSampleMean s X) 2 μ ∧
      (∫ w, finiteSampleSum s X w ∂μ) = ∑ i ∈ s, ∫ w, X i w ∂μ ∧
      Var[finiteSampleSum s X; μ] = (∑ i ∈ s, Var[X i; μ]) ∧
      (∫ w, finiteSampleMean s X w ∂μ) = (∑ i ∈ s, ∫ w, X i w ∂μ) / (s.card : ℝ) ∧
      Var[finiteSampleMean s X; μ] = (∑ i ∈ s, Var[X i; μ]) / (s.card : ℝ) ^ 2 := by
  classical
  have hSumLp : MemLp (finiteSampleSum s X) 2 μ := memLp_finset_sum s hX
  have hScale : finiteSampleMean s X = fun w ↦ (s.card : ℝ)⁻¹ * finiteSampleSum s X w := by
    funext w
    exact div_eq_inv_mul _ _
  have hMeanLp : MemLp (finiteSampleMean s X) 2 μ := by
    rw [hScale]
    exact hSumLp.const_mul _
  have hMean : (∫ w, finiteSampleSum s X w ∂μ) = ∑ i ∈ s, ∫ w, X i w ∂μ := by
    unfold finiteSampleSum
    exact integral_finset_sum s (fun i hi ↦ (hX i hi).integrable (by norm_num))
  have hVar : Var[finiteSampleSum s X; μ] = (∑ i ∈ s, Var[X i; μ]) := by
    unfold finiteSampleSum
    rw [variance_fun_sum' hX]
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rw [Finset.sum_eq_single_of_mem i hi, covariance_self (hX i hi).aemeasurable]
    intro j hj hji
    exact (hPair hi hj hji.symm).covariance_eq_zero (hX i hi) (hX j hj)
  refine ⟨hSumLp,hMeanLp,hMean,hVar,?_,?_⟩
  · rw [hScale, integral_const_mul,hMean,div_eq_inv_mul]
  · rw [hScale, variance_const_mul,hVar, inv_pow,div_eq_inv_mul]

/-- For real random variables over a finite measure, inclusive and strict deviation tails
define the same convergence. The reverse direction uses the strictly smaller threshold. -/
theorem tendstoInMeasure_iff_real_strict_tail (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} :
    TendstoInMeasure μ Y atTop Z ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ.real {w | ε < |Y n w - Z w|}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  simp only [Real.norm_eq_abs]
  constructor
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_mono ?_)
    exact fun _ hw ↦ (show ε < |Y _ _ - Z _| from hw).le
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε/2) (by positivity))
      (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
    intro w hw
    change ε / 2 < |Y n w - Z w|
    exact ((half_lt_self hε).trans_le (show ε ≤ |Y n w - Z w| from hw))

/-- Identical marginal distributions make the average unbiased, with variance divided by n. -/
theorem prefixSampleMean_moments_identDistrib (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hPair : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h0 : MemLp (X 0) 2 μ)
    {n : ℕ} (hn : 0 < n) :
    MemLp (prefixSampleMean X n) 2 μ ∧
      (∫ w, prefixSampleMean X n w ∂μ) = ∫ w, X 0 w ∂μ ∧
      Var[prefixSampleMean X n; μ] = Var[X 0; μ] / (n : ℝ) := by
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hL (i : ℕ) : MemLp (X i) 2 μ := (hIdent i).memLp_iff.mpr h0
  have hPairRange : ((Finset.range n : Finset ℕ) : Set ℕ).Pairwise (fun i j ↦ IndepFun (X i) (X j) μ) :=
    fun _ _ _ _ hij ↦ hPair hij
  obtain ⟨_,hMem,_,_,hMean,hVar⟩ := finiteSample_moments μ (Finset.range n) X hPairRange (fun i _ ↦ hL i)
  refine ⟨hMem,?_,?_⟩
  · rw [prefixSampleMean,hMean]
    simp [IdentDistrib.integral_eq (hIdent _), hN]
  · rw [prefixSampleMean,hVar]
    simp only [IdentDistrib.variance_eq (hIdent _), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp

/-- An inclusive quantitative tail bound on the actual common probability space. -/
theorem prefixSampleMean_chebyshev_identDistrib (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hPair : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h0 : MemLp (X 0) 2 μ)
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    let m := ∫ w, X 0 w ∂μ
    μ.real {w | ε ≤ |prefixSampleMean X n w - m|} ≤
      Var[X 0; μ] / ((n : ℝ) * ε ^ 2) := by
  obtain ⟨hMem,hMean,hVar⟩ := prefixSampleMean_moments_identDistrib μ X hPair hIdent h0 hn
  have h := chebyshev_real_tail_le hMem hε
  dsimp only at h
  rw [hMean,hVar] at h
  simpa [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc] using h

/-- The finite-variance weak law needs only pairwise independence and a common marginal law. -/
theorem weak_law_pairwise_identDistrib (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hPair : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h0 : MemLp (X 0) 2 μ) :
    TendstoInMeasure μ (prefixSampleMean X) atTop (fun _ ↦ ∫ w, X 0 w ∂μ) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  simp only [Real.norm_eq_abs]
  intro ε hε
  have hUpper : Tendsto (fun n : ℕ ↦ Var[X 0; μ] / ((n : ℝ) * ε ^ 2)) atTop (𝓝 0) := by
    convert tendsto_const_div_atTop_nhds_zero_nat (Var[X 0; μ] / ε ^ 2) using 1
    ext n
    simp [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_assoc]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall (fun _ ↦ measureReal_nonneg)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact prefixSampleMean_chebyshev_identDistrib μ X hPair hIdent h0 (by omega) hε

/-- Independent and identically distributed square-integrable observations satisfy both the
quantitative Chebyshev tail bound and convergence in probability. -/
theorem weak_law_iid (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hIndep : iIndepFun X μ) (hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h0 : MemLp (X 0) 2 μ) :
    let m := ∫ w, X 0 w ∂μ
    (∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      μ.real {w | ε ≤ |prefixSampleMean X n w - m|} ≤ Var[X 0; μ] / ((n : ℝ) * ε ^ 2)) ∧
    TendstoInMeasure μ (prefixSampleMean X) atTop (fun _ ↦ m) := by
  have hPair : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ) := fun _ _ h ↦ hIndep.indepFun h
  exact ⟨fun _ hn _ hε ↦ prefixSampleMean_chebyshev_identDistrib μ X hPair hIdent h0 hn hε,
    weak_law_pairwise_identDistrib μ X hPair hIdent h0⟩

/-- The squared error of the sample mean at the common mean is exactly the variance divided by n. -/
theorem prefixSampleMean_squared_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hPair : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h0 : MemLp (X 0) 2 μ)
    {n : ℕ} (hn : 0 < n) :
    (∫ w, (prefixSampleMean X n w - ∫ z, X 0 z ∂μ) ^ 2 ∂μ) =
      Var[X 0; μ] / (n : ℝ) := by
  obtain ⟨hMem,hMean,hVar⟩ := prefixSampleMean_moments_identDistrib μ X hPair hIdent h0 hn
  rw [variance_eq_integral hMem.aemeasurable,hMean] at hVar
  exact hVar

end MathLibrary.Probability.WeakLaw
