import MathLibrary.GeometricMeasureTheory.BVDirectionalTranslation.BVL1TestDuality
import MathLibrary.GeometricMeasureTheory.FractionalIntervalPerimeter.FractionalIntervalLocal
import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.BVSignedTestIntegral
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal

/-- A smooth compactly supported coefficient on the real line. As a test
one-form this is the coefficient of dx. As a test zero-form it is a function. -/
abbrev RealLineCurrentTest := 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)

/-- The continuous linear functionals on the LF test space,
using the coefficient identification for real one-forms. -/
abbrev RealLineCurrent := RealLineCurrentTest →L[ℝ] ℝ

/-- Exterior differentiation of a test zero-form, expressed by its real coefficient. -/
def realLineTestDeriv : RealLineCurrentTest →L[ℝ] RealLineCurrentTest :=
  (TestFunction.postcompCLM (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).comp
    (TestFunction.fderivCLM ℝ ⊤ ⊤)

theorem realLineTestDeriv_apply (φ : RealLineCurrentTest) (x : ℝ) :
    realLineTestDeriv φ x = deriv (φ : ℝ → ℝ) x := by
  rw [realLineTestDeriv, ContinuousLinearMap.comp_apply, TestFunction.postcompCLM_apply]
  rw [TestFunction.fderivCLM_apply_of_le _ le_top]
  exact fderiv_apply_one_eq_deriv

/-- The boundary of a degree-one current acts on the actual derivative of the test. -/
def realLineCurrentBoundary (T : RealLineCurrent) : RealLineCurrent :=
  T.comp realLineTestDeriv

/-- The mass is the supremum of absolute pairings with tests of comass at most one. -/
def realLineCurrentMass (T : RealLineCurrent) : ℝ≥0∞ :=
  ⨆ φ : {φ : RealLineCurrentTest // ∀ x, |φ x| ≤ 1}, ENNReal.ofReal |T φ.val|

/-- The current annihilates every test whose support is disjoint from the specified set. -/
def RealLineCurrentSupportedIn (T : RealLineCurrent) (K : Set ℝ) : Prop :=
  ∀ φ : RealLineCurrentTest, Disjoint (tsupport (φ : ℝ → ℝ)) K → T φ = 0

/-- A finite mass current on the line whose support is contained in a compact set. -/
def IsCompactFiniteRealLineCurrent (T : RealLineCurrent) : Prop :=
  (∃ K : Set ℝ, IsCompact K ∧ RealLineCurrentSupportedIn T K) ∧ realLineCurrentMass T ≠ ⊤

/-- A compactly supported normal degree-one current has finite mass and finite boundary mass. -/
def IsCompactNormalRealLineCurrent (T : RealLineCurrent) : Prop :=
  IsCompactFiniteRealLineCurrent T ∧ realLineCurrentMass (realLineCurrentBoundary T) ≠ ⊤

theorem realLineCurrent_test_le_mass (T : RealLineCurrent) (φ : RealLineCurrentTest)
    (hφ : ∀ x, |φ x| ≤ 1) :
    ENNReal.ofReal |T φ| ≤ realLineCurrentMass T :=
  le_iSup (fun φ : {φ : RealLineCurrentTest // ∀ x, |φ x| ≤ 1} =>
    ENNReal.ofReal |T φ.val|) ⟨φ, hφ⟩

private def realBoundedContinuousIntegral (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (ℝ →ᵇ ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun f => ∫ x, f x ∂μ
     map_add' := fun f g => integral_add (f.integrable μ) (g.integrable μ)
     map_smul' := fun c f => integral_smul c (fun x => f x) } :
     (ℝ →ᵇ ℝ) →ₗ[ℝ] ℝ).mkContinuous (μ.real univ) (fun f => f.norm_integral_le_mul_norm μ)

/-- A genuine finite signed measure defines a continuous current by integration. -/
def realSignedMeasureCurrent (s : SignedMeasure ℝ) : RealLineCurrent :=
  ((realBoundedContinuousIntegral s.toJordanDecomposition.posPart) -
    (realBoundedContinuousIntegral s.toJordanDecomposition.negPart)).comp
      (TestFunction.toBoundedContinuousFunctionCLM ℝ)

theorem real_signed_measure_current_apply (s : SignedMeasure ℝ) (φ : RealLineCurrentTest) :
    realSignedMeasureCurrent s φ = bvSignedTestIntegral s φ := rfl

private theorem real_test_bound (φ : RealLineCurrentTest) (x : ℝ) :
    |φ x| ≤ ‖(φ : ℝ →ᵇ ℝ)‖ := by
  simpa only [Real.norm_eq_abs, TestFunction.coe_toBoundedContinuousFunction] using
    (φ : ℝ →ᵇ ℝ).norm_coe_le_norm x

theorem real_signed_density_current_apply {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg : Integrable g μ) (φ : RealLineCurrentTest) :
    realSignedMeasureCurrent (μ.withDensityᵥ g) φ = ∫ x, φ x * g x ∂μ := by
  rw [real_signed_measure_current_apply]
  exact bv_signed_test_integral_withDensity hg φ.contDiff.continuous.aestronglyMeasurable
    (Eventually.of_forall (real_test_bound φ))

theorem real_signed_totalVariation_isFinite (s : SignedMeasure ℝ) : IsFiniteMeasure s.totalVariation := by
  rw [SignedMeasure.totalVariation]
  infer_instance

private theorem real_signed_withDensity_rnDeriv_of_le (s : SignedMeasure ℝ)
    {μ : Measure ℝ} [SigmaFinite μ] (hDom : s.totalVariation ≤ μ) :
    μ.withDensityᵥ (s.rnDeriv μ) = s := by
  apply SignedMeasure.withDensityᵥ_rnDeriv_eq
  refine VectorMeasure.AbsolutelyContinuous.mk fun A hA hZero => ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hZero
  exact s.null_of_totalVariation_zero (le_antisymm ((hDom A).trans_eq hZero) (zero_le _))

/-- The current mass is the mass of the signed measure's actual total variation. -/
theorem real_signed_measure_current_mass (s : SignedMeasure ℝ) :
    realLineCurrentMass (realSignedMeasureCurrent s) = s.totalVariation univ := by
  let μ := s.totalVariation
  letI : IsFiniteMeasure μ := real_signed_totalVariation_isFinite s
  let g := s.rnDeriv μ
  have hg : Integrable g μ := SignedMeasure.integrable_rnDeriv _ _
  have hRep : μ.withDensityᵥ g = s := real_signed_withDensity_rnDeriv_of_le s le_rfl
  have hMass : s.totalVariation univ = ENNReal.ofReal (∫ x, |g x| ∂μ) := by
    rw [← bv_signed_totalVariation_withDensity_univ hg, hRep]
  rw [hMass]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun φ => ENNReal.ofReal_le_ofReal ?_
    rw [← hRep, real_signed_density_current_apply hg]
    have hMeas := φ.val.contDiff.continuous.aestronglyMeasurable (μ := μ)
    have hInt : Integrable (fun x => φ.val x * g x) μ := hg.bdd_mul hMeas
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using φ.property x)
    refine abs_integral_le_integral_abs.trans (integral_mono hInt.abs hg.abs ?_)
    intro x
    change |φ.val x * g x| ≤ |g x|
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (φ.property x)
  · rw [← bv_l1_norm_eq_test_sup hg]
    refine iSup_le fun φ => ?_
    let ψ : RealLineCurrentTest := ⟨φ.val, φ.property.1, φ.property.2.1, subset_univ _⟩
    have hTest : ∀ x, |ψ x| ≤ 1 := φ.property.2.2
    have hPair :
        (∫ x, g x * φ.val x ∂μ) ≤ |realSignedMeasureCurrent s ψ| := by
      rw [← hRep, real_signed_density_current_apply hg]
      calc
        _ = ∫ x, ψ x * g x ∂μ := integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
        _ ≤ _ := le_abs_self _
    exact (ENNReal.ofReal_le_ofReal hPair).trans (realLineCurrent_test_le_mass _ ψ hTest)

/-- Subtraction of finite signed measures agrees with subtraction of their current actions. -/
theorem real_signed_measure_current_sub (s t : SignedMeasure ℝ) :
    realSignedMeasureCurrent (s - t) = realSignedMeasureCurrent s - realSignedMeasureCurrent t := by
  letI := real_signed_totalVariation_isFinite s
  letI := real_signed_totalVariation_isFinite t
  let μ := s.totalVariation + t.totalVariation
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let f := s.rnDeriv μ
  let g := t.rnDeriv μ
  have hf : Integrable f μ := SignedMeasure.integrable_rnDeriv _ _
  have hg : Integrable g μ := SignedMeasure.integrable_rnDeriv _ _
  have hs : μ.withDensityᵥ f = s := real_signed_withDensity_rnDeriv_of_le s (Measure.le_add_right le_rfl)
  have ht : μ.withDensityᵥ g = t := real_signed_withDensity_rnDeriv_of_le t fun A => by
    rw [show μ = s.totalVariation + t.totalVariation from rfl, Measure.add_apply]
    exact le_add_of_nonneg_left (zero_le _)
  have hDiff : μ.withDensityᵥ (f - g) = s - t := by rw [withDensityᵥ_sub hf hg, hs, ht]
  ext φ
  rw [ContinuousLinearMap.sub_apply, ← hDiff, ← hs, ← ht, real_signed_density_current_apply (hf.sub hg),
    real_signed_density_current_apply hf, real_signed_density_current_apply hg]
  have hBound : ∀ᵐ x ∂μ, ‖φ x‖ ≤ ‖(φ : ℝ →ᵇ ℝ)‖ :=
    Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using real_test_bound φ x
  have hMeas : AEStronglyMeasurable (φ : ℝ → ℝ) μ := φ.contDiff.continuous.aestronglyMeasurable
  simp_rw [Pi.sub_apply, mul_sub]
  exact integral_sub (hf.bdd_mul hMeas hBound) (hg.bdd_mul hMeas hBound)

/-- Multiplying a signed measure by a real coefficient multiplies its current action. -/
theorem real_signed_measure_current_smul (a : ℝ) (s : SignedMeasure ℝ) :
    realSignedMeasureCurrent (a • s) = a • realSignedMeasureCurrent s := by
  let μ := s.totalVariation
  letI : IsFiniteMeasure μ := real_signed_totalVariation_isFinite s
  let g := s.rnDeriv μ
  have hg : Integrable g μ := SignedMeasure.integrable_rnDeriv _ _
  have hs : μ.withDensityᵥ g = s := real_signed_withDensity_rnDeriv_of_le s le_rfl
  have hScaled : μ.withDensityᵥ (a • g) = a • s := by rw [withDensityᵥ_smul, hs]
  ext φ
  rw [ContinuousLinearMap.smul_apply, ← hScaled, real_signed_density_current_apply (hg.smul a),
    ← hs, real_signed_density_current_apply hg]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (φ _) a, integral_const_mul]

/-- Smooth current actions distinguish finite signed measures on the real line. -/
theorem real_signed_measure_current_injective : Function.Injective realSignedMeasureCurrent := by
  intro s t h
  have hCurrent : realSignedMeasureCurrent (s - t) = 0 := by rw [real_signed_measure_current_sub, h, sub_self]
  have hNull : (s - t).totalVariation univ = 0 := by
    rw [← real_signed_measure_current_mass, hCurrent, realLineCurrentMass]
    simp
  apply sub_eq_zero.mp
  refine VectorMeasure.ext fun A _ => ?_
  have hNullA := measure_mono_null (subset_univ A) hNull
  simpa only [VectorMeasure.zero_apply] using (s - t).null_of_totalVariation_zero hNullA

theorem real_test_eq_zero_of_support_disjoint {K : Set ℝ} {φ : RealLineCurrentTest}
    (hφ : Disjoint (tsupport (φ : ℝ → ℝ)) K) {x : ℝ} (hx : x ∈ K) : φ x = 0 := by
  by_contra hNonzero
  exact Set.disjoint_left.mp hφ (subset_tsupport (φ : ℝ → ℝ) hNonzero) hx

/-- A measure concentrated on a set gives a current supported there. -/
theorem real_signed_measure_current_supportedIn {s : SignedMeasure ℝ} {K : Set ℝ}
    (hNull : s.totalVariation Kᶜ = 0) : RealLineCurrentSupportedIn (realSignedMeasureCurrent s) K := by
  intro φ hφ
  rw [real_signed_measure_current_apply, bvSignedTestIntegral]
  rw [SignedMeasure.totalVariation, Measure.add_apply, add_eq_zero] at hNull
  have hPos : ∀ᵐ x ∂s.toJordanDecomposition.posPart, x ∈ K := by rw [ae_iff]; exact hNull.1
  have hNeg : ∀ᵐ x ∂s.toJordanDecomposition.negPart, x ∈ K := by rw [ae_iff]; exact hNull.2
  have hPosIntegral := integral_congr_ae (hPos.mono (fun _ hx => real_test_eq_zero_of_support_disjoint hφ hx))
  have hNegIntegral := integral_congr_ae (hNeg.mono (fun _ hx => real_test_eq_zero_of_support_disjoint hφ hx))
  simp [hPosIntegral, hNegIntegral]

/-- An actual compact carrier of the variation is a compact carrier of the current. -/
theorem real_signed_measure_current_isCompactFinite {s : SignedMeasure ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hNull : s.totalVariation Kᶜ = 0) :
    IsCompactFiniteRealLineCurrent (realSignedMeasureCurrent s) := by
  refine ⟨⟨K, hK, real_signed_measure_current_supportedIn hNull⟩, ?_⟩
  rw [real_signed_measure_current_mass]
  exact (real_signed_totalVariation_isFinite s).measure_univ_lt_top.ne

end MathLibrary.GeometricMeasureTheory
