import MathLibrary.GeometricMeasureTheory.CompactPartialTransportAttainment.CompactPartialTransportTestExtension
import MathLibrary.GeometricMeasureTheory.CompactPartialTransportAttainment.CompactPartialTransportTestMaximum
import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.BVSignedTestIntegral
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli

/-! # Uniform convergence of signed pairings on the bounded Lipschitz tests -/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

section SignedTestBound

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The total variation bounds the change of a signed pairing in the
uniform norm on actual bounded continuous functions. -/
theorem norm_bv_signed_test_integral_sub_le_totalVariation_mul_norm
    (R : SignedMeasure X) (f g : X →ᵇ ℝ) :
    ‖bvSignedTestIntegral R f - bvSignedTestIntegral R g‖ ≤
      R.totalVariation.real univ * ‖f - g‖ := by
  let P := R.toJordanDecomposition.posPart
  let N := R.toJordanDecomposition.negPart
  let integral (μ : Measure X) (a : X →ᵇ ℝ) := ∫ x, a x ∂μ
  have hBound (μ : Measure X) [IsFiniteMeasure μ] :
      ‖integral μ f - integral μ g‖ ≤ μ.real univ * ‖f - g‖ := by
    change ‖(∫ x, f x ∂μ) - (∫ x, g x ∂μ)‖ ≤ _
    rw [← integral_sub (f.integrable μ) (g.integrable μ)]
    exact (f - g).norm_integral_le_mul_norm μ
  have hMass : P.real univ + N.real univ = R.totalVariation.real univ := by
    change (P univ).toReal + (N univ).toReal = ((P + N) univ).toReal
    rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top P univ) (measure_ne_top N univ)]
  change ‖(integral P f - integral N f) - (integral P g - integral N g)‖ ≤ _
  rw [show (integral P f - integral N f) - (integral P g - integral N g) =
    (integral P f - integral P g) - (integral N f - integral N g) by ring]
  calc
    _ ≤ ‖integral P f - integral P g‖ + ‖integral N f - integral N g‖ := norm_sub_le _ _
    _ ≤ P.real univ * ‖f - g‖ + N.real univ * ‖f - g‖ := add_le_add (hBound P) (hBound N)
    _ = R.totalVariation.real univ * ‖f - g‖ := by rw [← add_mul, hMass]

/-- In the difference between two signed pairings, the variation bound
is the sum of the two genuine total variations. -/
theorem norm_bv_signed_test_integral_difference_sub_le (S T : SignedMeasure X) (f g : X →ᵇ ℝ) :
    ‖(bvSignedTestIntegral S f - bvSignedTestIntegral T f) -
      (bvSignedTestIntegral S g - bvSignedTestIntegral T g)‖ ≤
      (S.totalVariation.real univ + T.totalVariation.real univ) * ‖f - g‖ := by
  rw [show (bvSignedTestIntegral S f - bvSignedTestIntegral T f) -
    (bvSignedTestIntegral S g - bvSignedTestIntegral T g) =
    (bvSignedTestIntegral S f - bvSignedTestIntegral S g) -
    (bvSignedTestIntegral T f - bvSignedTestIntegral T g) by ring, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (norm_bv_signed_test_integral_sub_le_totalVariation_mul_norm S f g)
    (norm_bv_signed_test_integral_sub_le_totalVariation_mul_norm T f g))

end SignedTestBound

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- Pointwise weak convergence on ambient continuous tests and a uniform
variation bound give uniform convergence on the carrier's actual bounded
Lipschitz tests. -/
theorem tendstoUniformlyOn_compact_transport_signed_tests (hs : IsCompact s)
    (S : ℕ → SignedMeasure s) (T : SignedMeasure s) (L M : ℝ≥0)
    (hMass : ∀ n, (S n).totalVariation.real univ ≤ (M : ℝ))
    (hWeak : ∀ f : C(E, ℝ), Tendsto (fun n => bvSignedTestIntegral (S n) (fun x : s => f (x : E)))
      atTop (𝓝 (bvSignedTestIntegral T (fun x : s => f (x : E))))) :
    TendstoUniformlyOn
      (fun n (f : s →ᵇ ℝ) => bvSignedTestIntegral (S n) f)
      (fun f : s →ᵇ ℝ => bvSignedTestIntegral T f) atTop (partialTransportTests s L) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let A := partialTransportTests s L
  letI : CompactSpace A := isCompact_iff_compactSpace.mp (isCompact_partialTransportTests (K := s) L)
  let evaluate (n : ℕ) (f : A) := bvSignedTestIntegral (S n) (f : s →ᵇ ℝ)
  let limit (f : A) := bvSignedTestIntegral T (f : s →ᵇ ℝ)
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  change TendstoUniformly evaluate limit atTop
  have hLipschitz (n : ℕ) : LipschitzWith M (evaluate n) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    change dist (evaluate n f) (evaluate n g) ≤ (M : ℝ) * dist (f : s →ᵇ ℝ) (g : s →ᵇ ℝ)
    rw [Real.dist_eq, ← Real.norm_eq_abs, dist_eq_norm]
    exact (norm_bv_signed_test_integral_sub_le_totalVariation_mul_norm (S n) f.val g.val).trans
      (mul_le_mul_of_nonneg_right (hMass n) (norm_nonneg _))
  have hEq : Equicontinuous evaluate :=
    (LipschitzWith.uniformEquicontinuous evaluate M hLipschitz).equicontinuous
  have hPointwise (f : A) : Tendsto (fun n => evaluate n f) atTop (𝓝 (limit f)) := by
    have hTest : (∀ x, |(f : s →ᵇ ℝ) x| ≤ 1) ∧ LipschitzWith L (f : s →ᵇ ℝ) := f.property
    obtain ⟨g, hg, _, hAgree⟩ := exists_bounded_lipschitz_extension hTest.2 hTest.1
    let ambient : C(E, ℝ) := ⟨g, hg.continuous⟩
    have hRestriction : (fun x : s => ambient (x : E)) = ((f : s →ᵇ ℝ) : s → ℝ) :=
      funext hAgree
    simpa only [hRestriction, evaluate, limit] using hWeak ambient
  exact UniformFun.tendsto_iff_tendstoUniformly.mp
    ((hEq.tendsto_uniformFun_iff_pi atTop limit).mpr (tendsto_pi_nhds.mpr hPointwise))

end MathLibrary.GeometricMeasureTheory
