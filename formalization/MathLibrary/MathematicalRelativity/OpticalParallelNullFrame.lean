import MathLibrary.MathematicalRelativity.OpticalMetricVariation
import MathLibrary.MathematicalRelativity.OpticalNullScreen

/-! Differentiating a vector field's actual readout in a parallel Lorentz null frame. -/

open Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The true covariant derivative of a field along a parametrized chart curve.
Math Workspace anchor: h-99d1e8b89684238c -/
noncomputable def opticalAlongCovariant (Γ : OpticalChartConnection E) (γ U : ℝ → E) (t : ℝ) : E :=
  deriv U t + Γ (γ t) (deriv γ t) (U t)

/-- A normalized parallel null frame, with its ray tangent and genuine parallel transport equation.
Math Workspace anchor: h-99d1e8b89684238c -/
structure OpticalParallelNullFrame (g : OpticalChartMetric E) (Γ : OpticalChartConnection E)
    (γ : ℝ → E) (I : Set ℝ) where
  coordinates : ℝ → E ≃ₗ[ℝ] OpticalNullCoordinates
  metric : ∀ t ∈ I, ∀ x y, g (γ t) x y = opticalNullFrameMetric (coordinates t x) (coordinates t y)
  tangent : ∀ t ∈ I, coordinates t (deriv γ t) = opticalNullRay
  parallel : ∀ t ∈ I, ∀ i : Fin 4,
    HasDerivAt (fun u => (coordinates u).symm (Pi.single i 1))
      (-(Γ (γ t) (deriv γ t) ((coordinates t).symm (Pi.single i 1)))) t

/-- The restriction of the true pulled-back covariant derivative to the central curve.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_restrict_covariant_time {Γ : OpticalChartConnection E} {F U : (ℝ × ℝ) → E} {t : ℝ}
    (hF : DifferentiableAt ℝ F (opticalVariationCentralLine t))
    (hU : DifferentiableAt ℝ U (opticalVariationCentralLine t)) :
    opticalAlongCovariant Γ (fun q => F (opticalVariationCentralLine q))
      (fun q => U (opticalVariationCentralLine q)) t =
      opticalChartCovariant Γ F opticalVariationTime U (opticalVariationCentralLine t) := by
  unfold opticalAlongCovariant opticalChartCovariant
  rw [(optical_restrict_time_derivative hF).deriv, (optical_restrict_time_derivative hU).deriv]

/-- Metric compatibility gives an actual scalar derivative for the paired readouts along a curve.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_along_metric_derivative {g : OpticalChartMetric E} {Γ : OpticalChartConnection E}
    {S : Set E} {γ U V : ℝ → E} {t : ℝ} (ht : γ t ∈ S) (hcompat : IsOpticalMetricCompatible g Γ S)
    (hg : DifferentiableAt ℝ g (γ t)) (hγ : DifferentiableAt ℝ γ t)
    (hU : DifferentiableAt ℝ U t) (hV : DifferentiableAt ℝ V t) :
    HasDerivAt (fun u => g (γ u) (U u) (V u))
      (g (γ t) (opticalAlongCovariant Γ γ U t) (V t) +
        g (γ t) (U t) (opticalAlongCovariant Γ γ V t)) t := by
  have hG : DifferentiableAt ℝ (fun u => g (γ u)) t :=
    DifferentiableAt.fun_comp' (g := g) (f := γ) t hg hγ
  have hGU : DifferentiableAt ℝ (fun u => g (γ u) (U u)) t := hG.clm_apply hU
  have hd : DifferentiableAt ℝ (fun u => g (γ u) (U u) (V u)) t := hGU.clm_apply hV
  have heq := optical_covariant_metric_product ht hcompat hg hγ hU hV (1 : ℝ)
  have heq' : deriv (fun u => g (γ u) (U u) (V u)) t =
      g (γ t) (opticalAlongCovariant Γ γ U t) (V t) +
        g (γ t) (U t) (opticalAlongCovariant Γ γ V t) := heq
  exact heq' ▸ hd.hasDerivAt

private def opticalNullDualCoordinate : Fin 4 → Fin 4 := ![1, 0, 2, 3]

private def opticalNullDualSign : Fin 4 → ℝ := ![-1, -1, 1, 1]

private theorem optical_parallel_frame_pairing {g : OpticalChartMetric E} {Γ : OpticalChartConnection E}
    {γ : ℝ → E} {I : Set ℝ} (frame : OpticalParallelNullFrame g Γ γ I)
    {t : ℝ} (ht : t ∈ I) (i : Fin 4) (z : E) :
    frame.coordinates t z i = opticalNullDualSign i *
      g (γ t) z ((frame.coordinates t).symm (Pi.single (opticalNullDualCoordinate i) 1)) := by
  rw [frame.metric t ht, LinearEquiv.apply_symm_apply]
  fin_cases i <;> simp [opticalNullDualSign, opticalNullDualCoordinate, opticalNullFrameMetric]

/-- In the actual parallel frame, ordinary differentiation of the coordinate readout is
readout of covariant differentiation of the physical vector.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_parallel_frame_derivative {g : OpticalChartMetric E} {Γ : OpticalChartConnection E}
    {S : Set E} {γ U : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (frame : OpticalParallelNullFrame g Γ γ I)
    {t : ℝ} (ht : t ∈ I) (htS : γ t ∈ S) (hcompat : IsOpticalMetricCompatible g Γ S)
    (hg : DifferentiableAt ℝ g (γ t)) (hγ : DifferentiableAt ℝ γ t) (hU : DifferentiableAt ℝ U t) :
    HasDerivAt (fun u => frame.coordinates u (U u))
      (frame.coordinates t (opticalAlongCovariant Γ γ U t)) t := by
  refine hasDerivAt_pi.mpr (fun i => ?_)
  let V : ℝ → E := fun u => (frame.coordinates u).symm (Pi.single (opticalNullDualCoordinate i) 1)
  have hp : HasDerivAt V (-(Γ (γ t) (deriv γ t) (V t))) t := frame.parallel t ht (opticalNullDualCoordinate i)
  have hzero : opticalAlongCovariant Γ γ V t = 0 := by
    simp [opticalAlongCovariant, hp.deriv]
  have hd := optical_along_metric_derivative htS hcompat hg hγ hU hp.differentiableAt
  rw [hzero, map_zero, add_zero] at hd
  have hnear : (fun u => frame.coordinates u (U u) i) =ᶠ[𝓝 t]
       (fun u => opticalNullDualSign i * g (γ u) (U u) (V u)) := by
    filter_upwards [hI.mem_nhds ht] with u hu
    exact optical_parallel_frame_pairing frame hu i (U u)
  rw [optical_parallel_frame_pairing frame ht i (opticalAlongCovariant Γ γ U t)]
  exact (hd.const_mul (opticalNullDualSign i)).congr_of_eventuallyEq hnear

end MathLibrary.MathematicalRelativity
