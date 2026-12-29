import MathLibrary.InformationTheory.GaussianHeatFlow.Normal.ScalarGaussian
import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.SpectralOptimum.SpectralGaussian
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Actual Euclidean densities of nondegenerate multivariate Gaussians
-/

open scoped BigOperators ENNReal NNReal MeasureTheory RealInnerProductSpace
open Classical MeasureTheory ProbabilityTheory Set WithLp Matrix
open MathLibrary.InformationTheory.RateDistortion.VectorGaussian

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

def gaussianCoordinates {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n)) :
    GaussianSpace n ≃ᵐ RealVector n :=
  b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (RealVector n)).symm

theorem gaussianCoordinates_apply {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n))
    (x : GaussianSpace n) (i : Fin n) : gaussianCoordinates b x i = ⟪b i, x⟫ :=
  b.repr_apply_apply x i

theorem gaussianCoordinates_measurePreserving {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n)) :
    MeasurePreserving (gaussianCoordinates b) volume volume :=
  (PiLp.volume_preserving_ofLp (Fin n)).comp b.measurePreserving_repr

theorem gaussianCoordinates_gaussianLaw {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n)) (v : Fin n → ℝ≥0)
    (hEigen : ∀ i, A *ᵥ ⇑(b i) = (v i : ℝ) • ⇑(b i)) :
    (multivariateGaussian 0 A).map (gaussianCoordinates b) = independentGaussian v := by
  have h := gaussianVectorLaw_diagonalize_of_basis hA b v hEigen
  rw [gaussianVectorLaw, Measure.map_map (orthogonalCoordinates b).measurable
    (MeasurableEquiv.toLp 2 (RealVector n)).symm.measurable] at h
  exact h

theorem multivariateGaussian_translate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : GaussianSpace n) :
    (multivariateGaussian 0 A).map (fun x => m+x) = multivariateGaussian m A := by
  have hm : Measurable (fun x : GaussianSpace n => m + x) := measurable_const.add measurable_id
  rw [multivariateGaussian, Measure.map_map hm (by fun_prop), multivariateGaussian]
  simp only [Function.comp_def, zero_add]

theorem gaussianCoordinates_gaussianLaw_shifted {n : ℕ} (m : GaussianSpace n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n)) (v : Fin n → ℝ≥0)
    (hEigen : ∀ i, A *ᵥ ⇑(b i) = (v i : ℝ) • ⇑(b i)) :
    (multivariateGaussian m A).map (gaussianCoordinates b) =
      Measure.pi (fun i => gaussianReal (gaussianCoordinates b m i) (v i)) := by
  let T (i : Fin n) (z : ℝ) := gaussianCoordinates b m i + z
  let F (z : RealVector n) i := T i (z i)
  have hT (i : Fin n) : Measurable (T i) := measurable_const.add measurable_id
  have hF : Measurable F := measurable_pi_lambda _ fun i => (hT i).comp (measurable_pi_apply i)
  have he : gaussianCoordinates b ∘ (fun x => m+x) = F ∘ gaussianCoordinates b := by
    funext x i
    simp only [Function.comp_apply, F, T, gaussianCoordinates_apply, inner_add_right]
  have hm : Measurable (fun x : GaussianSpace n => m + x) := measurable_const.add measurable_id
  rw [← multivariateGaussian_translate A m, Measure.map_map (gaussianCoordinates b).measurable
    hm, he, ← Measure.map_map hF (gaussianCoordinates b).measurable,
    gaussianCoordinates_gaussianLaw A hA b v hEigen]
  change (Measure.pi (fun i : Fin n => gaussianReal 0 (v i))).map (fun z i => T i (z i)) = _
  rw [Measure.pi_map_pi (fun i => (hT i).aemeasurable)]
  congr 1
  funext i
  exact (gaussianReal_map_const_add (μ := 0) (v := v i) (gaussianCoordinates b m i)).trans (by rw [zero_add])

theorem gaussianCoordinates_positiveVariances {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (i : Fin n) : 0 < eigenVariances hA.posSemidef i :=
  NNReal.coe_pos.mp (hA.eigenvalues_pos i)

def diagonalNormalDensity {n : ℕ} (m : RealVector n) (v : Fin n → ℝ≥0) (x : RealVector n) : ℝ :=
  ∏ i, normalDensity (m i) (v i) (x i)

theorem diagonalNormalDensity_pos {n : ℕ} (m : RealVector n) (v : Fin n → ℝ≥0)
    (hv : ∀ i, 0 < v i) (x : RealVector n) : 0 < diagonalNormalDensity m v x :=
  Finset.prod_pos fun i _ => normalDensity_pos _ (NNReal.coe_pos.mpr (hv i)) _

theorem continuous_diagonalNormalDensity {n : ℕ} (m : RealVector n) (v : Fin n → ℝ≥0) :
    Continuous (diagonalNormalDensity m v) := by
  unfold diagonalNormalDensity
  exact continuous_finset_prod _ fun i _ => (continuous_normalDensity _ _).comp (continuous_apply i)

theorem diagonalNormal_withDensity {n : ℕ} (m : RealVector n) (v : Fin n → ℝ≥0)
    (hv : ∀ i, 0 < v i) :
    Measure.pi (fun i => gaussianReal (m i) (v i)) =
      (volume : Measure (RealVector n)).withDensity (fun x => ENNReal.ofReal (diagonalNormalDensity m v x)) := by
  refine Measure.pi_eq fun s hs => ?_
  let f (i : Fin n) := (s i).indicator (normalDensity (m i) (v i))
  have hf (i : Fin n) : Integrable (f i) (volume : Measure ℝ) :=
    (integrable_gaussianPDFReal (m i) (v i)).indicator (hs i)
  have hfn (i : Fin n) (y : ℝ) : 0 ≤ f i y := by
    unfold f
    exact Set.indicator_nonneg (f := normalDensity (m i) (v i))
      (fun z _ => (normalDensity_pos (m i) (NNReal.coe_pos.mpr (hv i)) z).le) y
  have hProd : (univ.pi s).indicator (diagonalNormalDensity m v) = fun x => ∏ i, f i (x i) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · rw [Set.indicator_of_mem hx, diagonalNormalDensity]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Set.indicator_of_mem (Set.mem_univ_pi.mp hx i) _).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i,hi⟩ : ∃ i, x i ∉ s i := by simpa only [Set.mem_univ_pi, not_forall] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hInt : Integrable (fun x : RealVector n => ∏ i, f i (x i)) (volume : Measure (RealVector n)) :=
    Integrable.fintype_prod (fun i => hf i)
  have hNonneg (x : RealVector n) : 0 ≤ ∏ i, f i (x i) := Finset.prod_nonneg fun i _ => hfn i _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hLift :
      (univ.pi s).indicator (fun x => ENNReal.ofReal (diagonalNormalDensity m v x)) =
        fun x => ENNReal.ofReal (∏ i, f i (x i)) := by
    funext x
    rw [← congrFun hProd x]
    by_cases hx : x ∈ univ.pi s <;> simp [hx]
  rw [hLift, ← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall hNonneg),
    integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun j _ => integral_nonneg (hfn j))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hLaw : gaussianReal (m i) (v i) =
      (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (normalDensity (m i) (v i) x)) :=
    normalDensity_gaussianLaw (m i) (NNReal.coe_pos.mpr (hv i))
  rw [hLaw, withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hf i) (.of_forall (hfn i))]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ s i <;> simp [f,hy]

private theorem map_withDensity_comp_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) (f : Y → ℝ≥0∞) :
    (μ.withDensity (f ∘ e)).map e = (μ.map e).withDensity f := by
  refine Measure.ext fun s hs => ?_
  rw [e.map_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs, lintegral_map_equiv _ e]
  refine lintegral_congr fun x => ?_
  by_cases hx : e x ∈ s
  · rw [Set.indicator_of_mem (show x ∈ e ⁻¹' s from hx), Set.indicator_of_mem hx]
    rfl
  · rw [Set.indicator_of_notMem (show x ∉ e ⁻¹' s from hx), Set.indicator_of_notMem hx]

def vectorNormalDensity {n : ℕ} (m : GaussianSpace n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (x : GaussianSpace n) : ℝ :=
  diagonalNormalDensity (gaussianCoordinates hA.1.eigenvectorBasis m) (eigenVariances hA.posSemidef)
    (gaussianCoordinates hA.1.eigenvectorBasis x)

theorem vectorNormalDensity_pos {n : ℕ} (m : GaussianSpace n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (x : GaussianSpace n) : 0 < vectorNormalDensity m A hA x :=
  diagonalNormalDensity_pos _ _ (gaussianCoordinates_positiveVariances hA) _

theorem vectorNormalLaw_withDensity {n : ℕ} (m : GaussianSpace n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) :
    multivariateGaussian m A = (volume : Measure (GaussianSpace n)).withDensity
      (fun x => ENNReal.ofReal (vectorNormalDensity m A hA x)) := by
  let b := hA.1.eigenvectorBasis
  let e := gaussianCoordinates b
  let f (x : RealVector n) := ENNReal.ofReal
    (diagonalNormalDensity (e m) (eigenVariances hA.posSemidef) x)
  have hE : (multivariateGaussian m A).map e = (volume : Measure (RealVector n)).withDensity f :=
    (gaussianCoordinates_gaussianLaw_shifted m A hA.posSemidef b (eigenVariances hA.posSemidef)
      hA.1.mulVec_eigenvectorBasis).trans
      (diagonalNormal_withDensity (e m) _ (gaussianCoordinates_positiveVariances hA))
  have hMap := map_withDensity_comp_equiv e (volume : Measure (GaussianSpace n)) f
  rw [(gaussianCoordinates_measurePreserving b).map_eq] at hMap
  have h := congrArg (fun μ : Measure (RealVector n) => μ.map e.symm) (hE.trans hMap.symm)
  change ((multivariateGaussian m A).map e).map e.symm =
    ((volume : Measure (GaussianSpace n)).withDensity (f ∘ e) |>.map e).map e.symm at h
  rw [e.map_symm_map, e.map_symm_map] at h
  exact h

end

end MathLibrary.InformationTheory.GaussianHeatFlow
