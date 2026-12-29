import MathLibrary.MathematicalRelativity.OpticalMetricVariation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The algebraic symmetries of the actual torsion-free, metric-compatible chart curvature. -/

open Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

variable {E B C : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]

private theorem optical_evaluate_fderivative {F : E → B →L[ℝ] C} {F' : E →L[ℝ] B →L[ℝ] C}
    {p : E} (hF : HasFDerivAt F F' p) (b : B) :
    HasFDerivAt (fun q => F q b) (F'.flip b) p := by
  simpa only [ContinuousLinearMap.comp_zero, zero_add] using hF.clm_apply (hasFDerivAt_const b p)

private theorem optical_connection_coeff_derivative {Γ : OpticalChartConnection E} {p : E}
    (hΓ : DifferentiableAt ℝ Γ p) (a b : E) :
    HasFDerivAt (fun q => Γ q a b) (((fderiv ℝ Γ p).flip a).flip b) p :=
  optical_evaluate_fderivative (optical_evaluate_fderivative hΓ.hasFDerivAt a) b

private theorem optical_connection_derivative_symmetric {Γ : OpticalChartConnection E} {S : Set E}
    (hS : IsOpen S) {p : E} (hp : p ∈ S) (hΓ : DifferentiableAt ℝ Γ p)
    (htorsion : ∀ q ∈ S, ∀ a b, Γ q a b = Γ q b a) (w a b : E) :
    fderiv ℝ Γ p w a b = fderiv ℝ Γ p w b a := by
  have heq : (fun q => Γ q a b) =ᶠ[𝓝 p] (fun q => Γ q b a) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact htorsion q hq a b
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  rw [(optical_connection_coeff_derivative hΓ a b).fderiv,
    (optical_connection_coeff_derivative hΓ b a).fderiv] at hd
  exact congrArg (fun L : E →L[ℝ] E => L w) hd

/-- The first Bianchi identity, derived from the symmetric Christoffel coefficients on the chart.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_chart_first_bianchi {Γ : OpticalChartConnection E} {S : Set E}
    (hS : IsOpen S) {p : E} (hp : p ∈ S) (hΓ : DifferentiableAt ℝ Γ p)
    (htorsion : ∀ q ∈ S, ∀ a b, Γ q a b = Γ q b a) (a b c : E) :
    opticalChartCurvature Γ p a b c + opticalChartCurvature Γ p b c a +
      opticalChartCurvature Γ p c a b = 0 := by
  have hd := optical_connection_derivative_symmetric hS hp hΓ htorsion
  unfold opticalChartCurvature
  rw [hd b c a, hd c b a, hd a c b]
  rw [htorsion p hp c a, htorsion p hp b a, htorsion p hp c b]
  abel

private theorem optical_metric_mixed_pairs {g : OpticalChartMetric E} {p a b u v : E}
    (hg : ContDiffAt ℝ 2 g p) :
    fderiv ℝ (fun q => fderiv ℝ g q b u v) p a =
      fderiv ℝ (fun q => fderiv ℝ g q a u v) p b := by
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hb := optical_evaluate_fderivative (optical_evaluate_fderivative
    (optical_evaluate_fderivative hd.hasFDerivAt b) u) v
  have ha := optical_evaluate_fderivative (optical_evaluate_fderivative
    (optical_evaluate_fderivative hd.hasFDerivAt a) u) v
  rw [hb.fderiv, ha.fderiv]
  exact congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L u v) (hg.isSymmSndFDerivAt (by simp) a b)

private theorem optical_metric_compatibility_derivative {g : OpticalChartMetric E}
    {Γ : OpticalChartConnection E} {S : Set E} {p : E} (hS : IsOpen S) (hp : p ∈ S)
    (hg : DifferentiableAt ℝ g p) (hΓ : DifferentiableAt ℝ Γ p)
    (hcompat : IsOpticalMetricCompatible g Γ S) (a b u v : E) :
    fderiv ℝ (fun q => fderiv ℝ g q b u v) p a =
      g p (Γ p a (Γ p b u)) v + g p (Γ p b u) (Γ p a v) + g p (fderiv ℝ Γ p a b u) v +
        (g p (Γ p a u) (Γ p b v) + g p u (Γ p a (Γ p b v)) + g p u (fderiv ℝ Γ p a b v)) := by
  have hEq : (fun q => fderiv ℝ g q b u v) =ᶠ[𝓝 p]
      ((fun q => g q (Γ q b u) v) + fun q => g q u (Γ q b v)) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact hcompat q hq b u v
  have hΓu := optical_connection_coeff_derivative hΓ b u
  have hΓv := optical_connection_coeff_derivative hΓ b v
  have hcU : HasFDerivAt (fun _ : E => u) (0 : E →L[ℝ] E) p := hasFDerivAt_const u p
  have hcV : HasFDerivAt (fun _ : E => v) (0 : E →L[ℝ] E) p := hasFDerivAt_const v p
  have hL : DifferentiableAt ℝ (fun q => g q (Γ q b u) v) p :=
    (hg.clm_apply hΓu.differentiableAt).clm_apply hcV.differentiableAt
  have hR : DifferentiableAt ℝ (fun q => g q u (Γ q b v)) p :=
    (hg.clm_apply hcU.differentiableAt).clm_apply hΓv.differentiableAt
  rw [hEq.fderiv_eq (𝕜 := ℝ), fderiv_add hL hR, ContinuousLinearMap.add_apply,
    optical_metric_pair_derivative hg hΓu.differentiableAt hcV.differentiableAt a,
    optical_metric_pair_derivative hg hcU.differentiableAt hΓv.differentiableAt a,
    hΓu.fderiv, hΓv.fderiv, hcU.fderiv, hcV.fderiv]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, add_zero]
  rw [hcompat p hp a (Γ p b u) v, hcompat p hp a u (Γ p b v)]

/-- Metric compatibility makes actual chart curvature skew-adjoint in its last two slots.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_chart_metric_curvature_skew {g : OpticalChartMetric E}
    {Γ : OpticalChartConnection E} {S : Set E} {p : E} (hS : IsOpen S) (hp : p ∈ S)
    (hg : ContDiffAt ℝ 2 g p) (hΓ : DifferentiableAt ℝ Γ p)
    (hcompat : IsOpticalMetricCompatible g Γ S) (a b u v : E) :
    g p (opticalChartCurvature Γ p a b u) v + g p u (opticalChartCurvature Γ p a b v) = 0 := by
  have hM := optical_metric_mixed_pairs (p := p) (a := a) (b := b) (u := u) (v := v) hg
  have hg' := hg.differentiableAt (by norm_num)
  rw [optical_metric_compatibility_derivative hS hp hg' hΓ hcompat a b u v,
    optical_metric_compatibility_derivative hS hp hg' hΓ hcompat b a u v] at hM
  simp only [opticalChartCurvature, map_sub, map_add, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply]
  linear_combination hM

/-- Slot one of the genuine curvature is linear after holding the geodesic tangent in both
other slots.
Math Workspace anchor: h-99d1e8b89684238c -/
noncomputable def opticalChartTidal (Γ : OpticalChartConnection E) (p k : E) : E →ₗ[ℝ] E where
  toFun a := opticalChartCurvature Γ p a k k
  map_add' a b := by
    simp only [opticalChartCurvature, map_add, ContinuousLinearMap.add_apply]
    abel
  map_smul' r a := by
    simp only [opticalChartCurvature, map_smul, ContinuousLinearMap.smul_apply, RingHom.id_apply,
      smul_add, smul_sub]

/-- The geodesic tidal operator kills the geodesic tangent and is self-adjoint for the
underlying symmetric metric, by Bianchi and the metric curvature identity.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_chart_tidal_properties {g : OpticalChartMetric E} {Γ : OpticalChartConnection E}
    {S : Set E} {p : E} (hS : IsOpen S) (hp : p ∈ S) (hg : ContDiffAt ℝ 2 g p)
    (hΓ : DifferentiableAt ℝ Γ p)
    (hcompat : IsOpticalMetricCompatible g Γ S)
    (htorsion : ∀ q ∈ S, ∀ a b, Γ q a b = Γ q b a)
    (hsym : ∀ a b, g p a b = g p b a) (k : E) :
    opticalChartTidal Γ p k k = 0 ∧
    ∀ x y, g p (opticalChartTidal Γ p k x) y = g p x (opticalChartTidal Γ p k y) := by
  constructor
  · simp [opticalChartTidal, opticalChartCurvature]
  · intro x y
    change g p (opticalChartCurvature Γ p x k k) y = g p x (opticalChartCurvature Γ p y k k)
    have hB := congrArg (fun z : E => g p z k) (optical_chart_first_bianchi hS hp hΓ htorsion x k y)
    simp only [map_add, map_zero, ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply] at hB
    have hskew := optical_chart_metric_curvature_skew hS hp hg hΓ hcompat
    have h1 := hskew x k y k
    rw [hsym y (opticalChartCurvature Γ p x k k)] at h1
    have h2 := hskew k y x k
    have hint : opticalChartCurvature Γ p k y k = -opticalChartCurvature Γ p y k k := by
      unfold opticalChartCurvature
      abel
    rw [hint, map_neg] at h2
    have h3 := hskew y x k k
    rw [hsym k (opticalChartCurvature Γ p y x k)] at h3
    linarith only [hB, h1, h2, h3]

end MathLibrary.MathematicalRelativity
