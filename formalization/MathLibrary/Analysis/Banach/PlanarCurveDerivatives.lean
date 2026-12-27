import MathLibrary.Analysis.MetricDerivative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem planar_coordinate_lipschitz (i : Fin 2) :
    LipschitzWith 1 (fun x : Plane => x i) :=
  LipschitzWith.mk_one fun x y => PiLp.dist_apply_le x y i

private theorem planar_coordinate_intervalControl {γ : ℝ → Plane} {a b : ℝ} {g : ℝ → ℝ}
    (h : HasIntervalIntegralControlOn γ a b g) (i : Fin 2) :
    HasIntervalIntegralControlOn (fun t => γ t i) a b g := by
  simpa only [Function.comp_apply, NNReal.coe_one, one_mul] using
    h.comp_lipschitzWith (planar_coordinate_lipschitz i)

/-- Every scalar linear projection of a Euclidean planar curve with integrable
control is absolutely continuous on the original interval. -/
theorem planar_projection_absolutelyContinuous {γ : ℝ → Plane} {a b : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (h : HasIntervalIntegralControlOn γ a b g) (c d : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => γ t 0 * c + γ t 1 * d) a b := by
  have h₀ := (planar_coordinate_intervalControl h 0).absolutelyContinuousOnInterval hab
  have h₁ := (planar_coordinate_intervalControl h 1).absolutelyContinuousOnInterval hab
  simpa only [Pi.add_apply, mul_comm] using (h₀.const_mul c).add (h₁.const_mul d)

/-- An integrably controlled Euclidean planar curve has a vector derivative,
coordinate derivatives, and the expected derivative of every scalar projection
on the same full-measure set of interior times. -/
theorem ae_planar_deriv_and_projections {γ : ℝ → Plane} {a b : ℝ} {g : ℝ → ℝ}
    (h : HasIntervalIntegralControlOn γ a b g) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt γ (deriv γ t) t ∧
      (∀ i : Fin 2, HasDerivAt (fun s => γ s i) ((deriv γ t) i) t) ∧
      ∀ c d : ℝ, HasDerivAt (fun s => γ s 0 * c + γ s 1 * d)
        ((deriv γ t) 0 * c + (deriv γ t) 1 * d) t := by
  have hEach (i : Fin 2) : ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt (fun s => γ s i) (deriv (fun s => γ s i) t) t := by
    exact (h.ae_deriv_comp_lipschitzWith_le (planar_coordinate_lipschitz i)).mono fun _ ht => ht.1
  filter_upwards [ae_all_iff.mpr hEach] with t ht
  let coordinateDeriv (i : Fin 2) := deriv (fun s => γ s i) t
  have hCoordinates : HasDerivAt (fun s (i : Fin 2) => γ s i) coordinateDeriv t :=
    hasDerivAt_pi.mpr ht
  let toPlane : (Fin 2 → ℝ) →L[ℝ] Plane :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  have hVector : HasDerivAt γ (toPlane coordinateDeriv) t :=
    HasFDerivAt.comp_hasDerivAt t toPlane.hasFDerivAt hCoordinates
  have hComponent (i : Fin 2) : HasDerivAt (fun s => γ s i) ((deriv γ t) i) t := by
    rw [hVector.deriv]
    exact ht i
  exact ⟨by simpa only [hVector.deriv] using hVector, hComponent,
    fun c d => ((hComponent 0).mul_const c).add ((hComponent 1).mul_const d)⟩

private theorem metric_quotient_tendsto_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ : ℝ → X} {t : ℝ} {v : X} (h : HasDerivAt γ v t) :
    Tendsto (fun r : ℝ => dist (γ (t + r)) (γ t) / |r|) (𝓝[≠] 0) (𝓝 ‖v‖) := by
  simpa only [norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul, dist_eq_norm] using
    h.tendsto_slope_zero.norm

private theorem ae_planar_norm_deriv_eq_metric_speed {γ : ℝ → Plane} {a b : ℝ} {g m : ℝ → ℝ}
    (h : HasIntervalIntegralControlOn γ a b g)
    (hSpeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      Tendsto (fun r : ℝ => dist (γ (t + r)) (γ t) / |r|)
        (𝓝[{r : ℝ | r ≠ 0 ∧ t + r ∈ Icc a b}] 0) (𝓝 (m t))) :
    (fun t => ‖deriv γ t‖) =ᵐ[volume.restrict (Icc a b)] m := by
  rw [← restrict_Ioo_eq_restrict_Icc, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  rw [ae_restrict_iff' measurableSet_Ioo] at hSpeed
  have hDeriv := ae_planar_deriv_and_projections h
  rw [ae_restrict_iff' measurableSet_Ioo] at hDeriv
  filter_upwards [hDeriv, hSpeed] with t htDeriv htSpeed
  intro ht
  have hTranslate : Tendsto (fun r : ℝ => t + r) (𝓝[≠] (0 : ℝ)) (𝓝 t) := by
    have hContinuous : Continuous (fun r : ℝ => t + r) := continuous_const.add continuous_id'
    simpa only [add_zero] using
      (hContinuous.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hRestrict : 𝓝[≠] (0 : ℝ) ≤ 𝓝[{r : ℝ | r ≠ 0 ∧ t + r ∈ Icc a b}] 0 := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ),
      hTranslate.eventually (Icc_mem_nhds ht.1 ht.2)] with r hr hMem
    exact ⟨by simpa only [mem_compl_iff, mem_singleton_iff] using hr, hMem⟩
  exact tendsto_nhds_unique (metric_quotient_tendsto_norm (htDeriv ht).1)
    ((htSpeed ht).mono_left hRestrict)

/-- The extended length of an integrably controlled planar curve equals the
nonnegative integral of the Euclidean norm of its vector derivative. -/
theorem planar_eVariationOn_eq_lintegral_norm_deriv {γ : ℝ → Plane} {a b : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (h : HasIntervalIntegralControlOn γ a b g) :
    eVariationOn γ (Icc a b) = ∫⁻ t in Icc a b, ENNReal.ofReal ‖deriv γ t‖ := by
  obtain ⟨m, _, hControl, hSpeed, _, hIntegral⟩ := exists_measurable_metric_speed hab h
  have hNorm := ae_planar_norm_deriv_eq_metric_speed h hSpeed
  have hInt : Integrable m (volume.restrict (Icc a b)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hControl.integrable
  calc
    eVariationOn γ (Icc a b) = ENNReal.ofReal (∫ t in a..b, m t) :=
      hIntegral (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    _ = ∫⁻ t in Icc a b, ENNReal.ofReal (m t) := by
      rw [intervalIntegral.integral_of_le hab]
      change ENNReal.ofReal (∫ t, m t ∂volume.restrict (Ioc a b)) = _
      rw [restrict_Ioc_eq_restrict_Icc]
      exact ofReal_integral_eq_lintegral_ofReal hInt hControl.nonneg
    _ = _ := lintegral_congr_ae (hNorm.symm.fun_comp ENNReal.ofReal)


end
end MathLibrary.Analysis
