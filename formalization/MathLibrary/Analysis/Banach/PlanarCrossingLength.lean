import MathLibrary.Analysis.Banach.BanachWeightedSubstitution
import MathLibrary.Analysis.Banach.ParameterizedLevelMultiplicity
import MathLibrary.Analysis.Banach.PlanarAbsoluteContinuity
import MathLibrary.Analysis.Banach.PlanarAngularIntegral
import MathLibrary.Analysis.Banach.PlanarCurveDerivatives
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.NormNum

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

private def planar_projection_value (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v 0 * Real.cos θ + v 1 * Real.sin θ

private theorem continuous_planar_projection_value :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planar_projection_value p.1 p.2) := by
  have coordinate (i : Fin 2) : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
  exact ((coordinate 0).mul (Real.continuous_cos.comp continuous_fst)).add
    ((coordinate 1).mul (Real.continuous_sin.comp continuous_fst))

private theorem continuousOn_planar_projection_family
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ => planar_projection_value p.1 (γ p.2))
      (univ ×ˢ Icc a b) := by
  have curveCoordinate : ContinuousOn (fun p : ℝ × ℝ => γ p.2) (univ ×ˢ Icc a b) :=
    hγ.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  exact continuous_planar_projection_value.comp_continuousOn
    (continuous_fst.continuousOn.prodMk curveCoordinate)

/-- Integrating the projected speed in angle and dividing by two recovers the
Euclidean speed integral. The order of integration is justified by Tonelli. -/
private theorem planar_projection_speed_tonelli
    {v : ℝ → EuclideanSpace ℝ (Fin 2)} (hv : Measurable v) (a b : ℝ) :
    (1 / 2 : ℝ≥0∞) * (∫⁻ θ in Icc (0 : ℝ) Real.pi,
      ∫⁻ t in Icc a b, ENNReal.ofReal |planar_projection_value θ (v t)|) =
      ∫⁻ t in Icc a b, ENNReal.ofReal ‖v t‖ := by
  have coordinates : Measurable (fun p : ℝ × ℝ => (p.1, v p.2)) :=
    measurable_fst.prodMk (hv.comp measurable_snd)
  have speedMeasurable : Measurable
      (fun p : ℝ × ℝ => ENNReal.ofReal |planar_projection_value p.1 (v p.2)|) :=
    (continuous_planar_projection_value.abs.measurable.comp coordinates).ennreal_ofReal
  have swap :
      (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ t in Icc a b,
        ENNReal.ofReal |planar_projection_value θ (v t)|) =
      ∫⁻ t in Icc a b, ∫⁻ θ in Icc (0 : ℝ) Real.pi,
        ENNReal.ofReal |planar_projection_value θ (v t)| :=
    lintegral_lintegral_swap speedMeasurable.aemeasurable
  have angleIntegral (t : ℝ) :
      (∫⁻ θ in Icc (0 : ℝ) Real.pi, ENNReal.ofReal |planar_projection_value θ (v t)|) =
        2 * ENNReal.ofReal ‖v t‖ :=
    lintegral_abs_planar_projection_on_Icc (v t)
  have speedNormMeasurable : Measurable (fun t : ℝ => ENNReal.ofReal ‖v t‖) :=
    hv.norm.ennreal_ofReal
  have normalize : (1 / 2 : ℝ≥0∞) * 2 = 1 :=
    ENNReal.div_mul_cancel (by norm_num) (by simp)
  rw [swap, funext angleIntegral, lintegral_const_mul 2 speedNormMeasurable, ← mul_assoc,
    normalize, one_mul]

private theorem lintegral_level_multiplicity_eq_lintegral_abs_deriv
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b) :
    (∫⁻ y : ℝ, (({t ∈ Icc a b | f t = y}).encard).toENNReal) =
      ∫⁻ t in Icc a b, ENNReal.ofReal |deriv f t| := by
  simpa only [one_mul] using
    (banach_weighted_substitution hab hf (w := fun _ => 1) measurable_const).symm

private theorem lintegral_planar_projection_multiplicity_eq_speed
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hγ : HasIntervalIntegralControlOn γ a b g) (θ : ℝ) :
    (∫⁻ y : ℝ, (({t ∈ Icc a b | planar_projection_value θ (γ t) = y}).encard).toENNReal) =
      ∫⁻ t in Icc a b, ENNReal.ofReal |planar_projection_value θ (deriv γ t)| := by
  let projection (t : ℝ) := planar_projection_value θ (γ t)
  have acProjection : AbsolutelyContinuousOnInterval projection a b :=
    planar_projection_absolutelyContinuous hab hγ (Real.cos θ) (Real.sin θ)
  have derivativeAE : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt projection (planar_projection_value θ (deriv γ t)) t := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact (ae_planar_deriv_and_projections hγ).mono fun _ ht =>
      ht.2.2 (Real.cos θ) (Real.sin θ)
  calc
    _ = ∫⁻ t in Icc a b, ENNReal.ofReal |deriv projection t| :=
      lintegral_level_multiplicity_eq_lintegral_abs_deriv hab acProjection
    _ = _ := lintegral_congr_ae (derivativeAE.mono fun t ht => by
      change ENNReal.ofReal |deriv projection t| =
        ENNReal.ofReal |planar_projection_value θ (deriv γ t)|
      rw [ht.deriv])

/-- The Euclidean length of an integrably controlled planar curve is half the
angle-height integral of its parameter-point multiplicity. The multiplicity
is jointly measurable, including at heights with infinitely many hits. -/
theorem planar_crossing_length_of_interval_control
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hγ : HasIntervalIntegralControlOn γ a b g) :
    Measurable (fun p : ℝ × ℝ =>
      (({t ∈ Icc a b | γ t 0 * Real.cos p.1 + γ t 1 * Real.sin p.1 = p.2}).encard).toENNReal) ∧
    eVariationOn γ (Icc a b) =
      (1 / 2 : ℝ≥0∞) * (∫⁻ θ in Icc (0 : ℝ) Real.pi,
        ∫⁻ y : ℝ, (({t ∈ Icc a b | γ t 0 * Real.cos θ + γ t 1 * Real.sin θ = y}).encard).toENNReal) := by
  have continuousCurve : ContinuousOn γ (Icc a b) := by
    simpa only [uIcc_of_le hab] using (hγ.absolutelyContinuousOnInterval hab).continuousOn
  refine ⟨measurable_parameterized_level_multiplicity
    (continuousOn_planar_projection_family continuousCurve), ?_⟩
  have integralMultiplicity (θ : ℝ) :
      (∫⁻ y : ℝ, (({t ∈ Icc a b | planar_projection_value θ (γ t) = y}).encard).toENNReal) =
        ∫⁻ t in Icc a b, ENNReal.ofReal |planar_projection_value θ (deriv γ t)| :=
    lintegral_planar_projection_multiplicity_eq_speed hab hγ θ
  change eVariationOn γ (Icc a b) =
    (1 / 2 : ℝ≥0∞) * (∫⁻ θ in Icc (0 : ℝ) Real.pi,
      ∫⁻ y : ℝ, (({t ∈ Icc a b | planar_projection_value θ (γ t) = y}).encard).toENNReal)
  calc
    _ = ∫⁻ t in Icc a b, ENNReal.ofReal ‖deriv γ t‖ :=
      planar_eVariationOn_eq_lintegral_norm_deriv hab hγ
    _ = (1 / 2 : ℝ≥0∞) * (∫⁻ θ in Icc (0 : ℝ) Real.pi,
          ∫⁻ t in Icc a b, ENNReal.ofReal |planar_projection_value θ (deriv γ t)|) :=
      (planar_projection_speed_tonelli (measurable_deriv γ) a b).symm
    _ = _ := by rw [funext fun θ => (integralMultiplicity θ).symm]

/-- The parameter-point crossing formula for every absolutely continuous planar curve.
Math Workspace anchor: h-b02fc82cf92acb70
-/
theorem planar_crossing_length
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    Measurable (fun p : ℝ × ℝ =>
      (({t ∈ Icc a b | γ t 0 * Real.cos p.1 + γ t 1 * Real.sin p.1 = p.2}).encard).toENNReal) ∧
    eVariationOn γ (Icc a b) =
      (1 / 2 : ℝ≥0∞) * (∫⁻ θ in Icc (0 : ℝ) Real.pi,
        ∫⁻ y : ℝ, (({t ∈ Icc a b | γ t 0 * Real.cos θ + γ t 1 * Real.sin θ = y}).encard).toENNReal) := by
  obtain ⟨g, hg⟩ := exists_intervalIntegralControl_of_absolutelyContinuous_planar hab hγ
  exact planar_crossing_length_of_interval_control hab hg

end
end MathLibrary.Analysis
