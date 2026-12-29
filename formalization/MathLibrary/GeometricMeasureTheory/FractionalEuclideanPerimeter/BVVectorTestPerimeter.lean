import MathLibrary.GeometricMeasureTheory.FractionalEuclideanPerimeter.BVVectorTestDuality
import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.FractionalWeightedBVLimit
import Mathlib.LinearAlgebra.Trace

/-! # Ordinary perimeter from divergence tests -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The Euclidean divergence is the trace of the derivative of the vector field. -/
def bvEuclideanDivergence {n : ℕ} (φ : 𝔼[n] → 𝔼[n]) (x : 𝔼[n]) : ℝ :=
  LinearMap.trace ℝ 𝔼[n] (fderiv ℝ φ x).toLinearMap

theorem bv_euclidean_divergence_eq_sum {n : ℕ} (φ : 𝔼[n] → 𝔼[n]) (x : 𝔼[n]) :
    bvEuclideanDivergence φ x =
      ∑ i : Fin n,
        ⟪EuclideanSpace.basisFun (Fin n) ℝ i, fderiv ℝ φ x (EuclideanSpace.basisFun (Fin n) ℝ i)⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  simp [bvEuclideanDivergence, LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
    Matrix.trace, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply, b]
  rfl

/-- Ordinary perimeter defined by the actual divergence supremum over all
compactly supported C¹ vector fields with Euclidean norm bounded by one. -/
def bvEuclideanPerimeter {n : ℕ} (E : Set 𝔼[n]) : ℝ≥0∞ :=
  ⨆ φ : {φ : 𝔼[n] → 𝔼[n] // BVVectorTestAdmissible φ},
    ENNReal.ofReal (∫ x in E, bvEuclideanDivergence φ.val x)

/-- For a true distributional gradient with a Bochner density, integration
against the divergence of a vector field pairs that field with the negative density. -/
theorem bv_integral_divergence_eq_density_pairing {m : ℕ} {E : Set 𝔼[m + 1]}
    (hE : MeasurableSet E) {μ : Measure 𝔼[m + 1]}
    {G : 𝔼[m + 1] → 𝔼[m + 1]} (hG : Integrable G μ)
    (hDerivative : HasBVDistributionalGradient (E.indicator (fun _ => (1 : ℝ))) (μ.withDensityᵥ G))
    {φ : 𝔼[m + 1] → 𝔼[m + 1]} (hφ : BVVectorTestAdmissible φ) :
    (∫ x in E, bvEuclideanDivergence φ x) = -(∫ x, ⟪φ x, G x⟫_ℝ ∂μ) := by
  classical
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let component (i : Fin (m + 1)) (x : 𝔼[m + 1]) := ⟪b i, φ x⟫_ℝ
  let normalComponent (i : Fin (m + 1)) (x : 𝔼[m + 1]) := ⟪b i, G x⟫_ℝ
  have hSmoothComponent (i : Fin (m + 1)) : ContDiff ℝ 1 (component i) :=
    (innerSL ℝ (b i)).contDiff.comp hφ.1
  have hSupport (i : Fin (m + 1)) : HasCompactSupport (component i) :=
    hφ.2.1.comp_left (map_zero (innerSL ℝ (b i)))
  have hBound (i : Fin (m + 1)) (x : 𝔼[m + 1]) : |component i x| ≤ 1 := by
    exact (abs_real_inner_le_norm (b i) (φ x)).trans (by simpa only [b.norm_eq_one, one_mul] using hφ.2.2 x)
  have hCoord (i : Fin (m + 1)) (x : 𝔼[m + 1]) :
      fderiv ℝ (component i) x (b i) = ⟪b i, fderiv ℝ φ x (b i)⟫_ℝ := by
    let L := innerSL ℝ (b i)
    have heq : HasFDerivAt (component i) (L.comp (fderiv ℝ φ x)) x :=
      L.hasFDerivAt.comp x (hφ.1.differentiable_one x).hasFDerivAt
    rw [heq.fderiv]
    rfl
  have hDInt (i : Fin (m + 1)) : IntegrableOn (fun x => fderiv ℝ (component i) x (b i)) E := by
    have hc : Continuous (fun x => fderiv ℝ (component i) x (b i)) :=
      ((hSmoothComponent i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hc.integrable_of_hasCompactSupport ((hSupport i).fderiv_apply ℝ (b i))).integrableOn
  have hNG (i : Fin (m + 1)) : Integrable (normalComponent i) μ :=
    (innerSL ℝ (b i)).integrable_comp hG
  have hPairInt (i : Fin (m + 1)) : Integrable (fun x => component i x * normalComponent i x) μ := by
    have hB : ∀ᵐ x ∂μ, ‖component i x‖ ≤ (1 : ℝ) :=
      Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hBound i x
    simpa only [mul_comm] using (hNG i).mul_bdd (hSmoothComponent i).continuous.aestronglyMeasurable hB
  have hEach (i : Fin (m + 1)) :
      (∫ x in E, fderiv ℝ (component i) x (b i)) =
        -(∫ x, component i x * normalComponent i x ∂μ) := by
    have h := hDerivative (b i) (component i) (hSmoothComponent i) (hSupport i)
    have hPoint (x : 𝔼[m + 1]) :
        E.indicator (fun _ => (1 : ℝ)) x * fderiv ℝ (component i) x (b i) =
          E.indicator (fun y => fderiv ℝ (component i) y (b i)) x := by
      by_cases hx : x ∈ E <;> simp [hx]
    simp_rw [hPoint] at h
    rw [integral_indicator hE, bvDirectionalSignedMeasure,
      bv_mapRange_withDensity hG (innerSL ℝ (b i))] at h
    change (∫ x in E, fderiv ℝ (component i) x (b i)) =
      -bvSignedTestIntegral (μ.withDensityᵥ (normalComponent i)) (component i) at h
    rw [bv_signed_test_integral_withDensity (hNG i) (hSmoothComponent i).continuous.aestronglyMeasurable
      (Eventually.of_forall (hBound i))] at h
    exact h
  calc
    _ = ∫ x in E, ∑ i : Fin (m + 1), fderiv ℝ (component i) x (b i) := by
      apply setIntegral_congr_fun hE
      intro x _
      simp only [hCoord, bv_euclidean_divergence_eq_sum, b]
    _ = ∑ i : Fin (m + 1), ∫ x in E, fderiv ℝ (component i) x (b i) :=
      integral_finset_sum _ fun i _ => hDInt i
    _ = ∑ i : Fin (m + 1), -(∫ x, component i x * normalComponent i x ∂μ) := by
      simp only [hEach]
    _ = -(∫ x, ∑ i : Fin (m + 1), component i x * normalComponent i x ∂μ) := by
      rw [integral_finset_sum _ (fun i _ => hPairInt i), Finset.sum_neg_distrib]
    _ = _ := by
      congr 1
      apply integral_congr_ae (Eventually.of_forall fun x => ?_)
      simpa only [component, normalComponent, real_inner_comm (φ x)] using b.sum_inner_mul_inner (φ x) (G x)

private theorem neg_bvVectorTestAdmissible {n : ℕ} {φ : 𝔼[n] → 𝔼[n]}
    (hφ : BVVectorTestAdmissible φ) : BVVectorTestAdmissible (-φ) :=
  ⟨hφ.1.neg, hφ.2.1.neg, fun x => by simpa only [Pi.neg_apply, norm_neg] using hφ.2.2 x⟩

/-- The ordinary perimeter of the set equals the total variation of the
actual finite distributional gradient of its indicator. -/
theorem bv_euclidean_perimeter_eq_gradient_variation {m : ℕ} {E : Set 𝔼[m + 1]}
    (hE : MeasurableSet E) (D : VectorMeasure 𝔼[m + 1] 𝔼[m + 1]) (hFinite : D.variation univ ≠ ∞)
    (hDerivative : HasBVDistributionalGradient (E.indicator (fun _ => (1 : ℝ))) D) :
    bvEuclideanPerimeter E = D.variation univ := by
  obtain ⟨G, _, hG, hDensity, hUnit⟩ := exists_euclidean_vector_measure_polar_density D hFinite
  let μ := D.variation
  letI : IsFiniteMeasure μ := ⟨hFinite.lt_top⟩
  have hData : HasBVDistributionalGradient (E.indicator (fun _ => (1 : ℝ))) (μ.withDensityᵥ G) :=
    hDensity.symm ▸ hDerivative
  let T := {φ : 𝔼[m + 1] → 𝔼[m + 1] // BVVectorTestAdmissible φ}
  let negTest (φ : T) : T := ⟨-φ.val, neg_bvVectorTestAdmissible φ.property⟩
  let divIntegral (φ : T) := ∫ x in E, bvEuclideanDivergence φ.val x
  let pairing (φ : T) := ∫ x, ⟪φ.val x, G x⟫_ℝ ∂μ
  have hPair (φ : T) : divIntegral φ = pairing (negTest φ) := by
    change (∫ x in E, bvEuclideanDivergence φ.val x) = ∫ x, ⟪-φ.val x, G x⟫_ℝ ∂μ
    rw [bv_integral_divergence_eq_density_pairing hE hG hData φ.property]
    simp only [inner_neg_left, integral_neg, μ]
  have hInvol (φ : T) : negTest (negTest φ) = φ := by
    apply Subtype.ext
    change -(-φ.val) = φ.val
    exact neg_neg _
  have hSup : bvEuclideanPerimeter E = ⨆ φ : T, ENNReal.ofReal (pairing φ) := by
    change (⨆ φ : T, ENNReal.ofReal (divIntegral φ)) = _
    refine le_antisymm (iSup_le fun φ => ?_) (iSup_le fun φ => ?_)
    · rw [hPair]
      exact le_iSup (fun ψ : T => ENNReal.ofReal (pairing ψ)) (negTest φ)
    · rw [← hInvol φ, ← hPair]
      exact le_iSup (fun ψ : T => ENNReal.ofReal (divIntegral ψ)) (negTest φ)
  calc
    _ = ENNReal.ofReal (∫ x, ‖G x‖ ∂μ) := hSup.trans (bv_vector_l1_norm_eq_test_sup hG)
    _ = _ := by
      rw [integral_congr_ae hUnit, integral_const, smul_eq_mul, mul_one, Measure.real,
        ENNReal.ofReal_toReal hFinite]

end MathLibrary.GeometricMeasureTheory
