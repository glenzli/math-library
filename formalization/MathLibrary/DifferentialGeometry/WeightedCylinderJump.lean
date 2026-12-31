import MathLibrary.DifferentialGeometry.CylinderVolume
import MathLibrary.DifferentialGeometry.GeodesicPolar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Support

namespace MathLibrary.DifferentialGeometry.WeightedCylinderJump
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
open MathLibrary.DifferentialGeometry.CylinderVolume (cutTime cutTime_formula)
open MathLibrary.DifferentialGeometry.GeodesicPolar (polarJac polarJac_det)
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
noncomputable section

/-- The actual cut time on the previously verified flat quotient with
physical circumference L, not the endpoint of an arbitrary lift.
The angular coordinate of a unit direction is a, its axial coordinate b. -/
def cylinderCut (L h x₀ a b : ℝ) : ℝ≥0∞ := cutTime (L/2) h x₀ b a

theorem cut_formula (L h x₀ a b : ℝ) (hL : 0<L) (hu : a^2+b^2=1) :
    cylinderCut L h x₀ a b =
      if a=0 then ⊤ else ENNReal.ofReal (L/(2*|a|)) := by
  unfold cylinderCut
  rw [cutTime_formula (L/2) (by positivity) h x₀ b a (by linarith)]
  split_ifs
  · rfl
  · congr 1
    ring

/-- Actual local flat polar determinant; the source cylinder's physical
cover is locally isometric to the plane (CylinderVolume.physicalCover_metric).
A constant weight multiplies the same genuine volume Jacobian by exp(-f). -/
def radialDensity (f t θ : ℝ) : ℝ :=
  Real.exp (-f)*|(polarJac (planePoint t θ)).det|

theorem radial_density_read (f θ : ℝ) {t : ℝ} (ht : 0≤t) :
    radialDensity f t θ=Real.exp (-f)*t := by
  unfold radialDensity
  rw [polarJac_det]
  have H : planePoint t θ 0=t := by
    simp [planePoint,MathLibrary.DifferentialGeometry.CotangentOneForms.planeSingle]
  rw [H,abs_of_nonneg ht]

def window (c : ℝ≥0∞) : Set ℝ := {t|0<t ∧ ENNReal.ofReal t<c}

theorem window_top : window ⊤=Ioi (0:ℝ) := by
  ext t
  simp [window]

theorem window_finite {c : ℝ} (hc : 0<c) :
    window (ENNReal.ofReal c)=Ioo 0 c := by
  ext t
  constructor
  · intro H
    have H' : 0<t ∧ ENNReal.ofReal t<ENNReal.ofReal c := H
    exact ⟨H'.1,(ENNReal.ofReal_lt_ofReal_iff hc).mp H'.2⟩
  · intro H
    exact ⟨H.1,(ENNReal.ofReal_lt_ofReal_iff hc).mpr H.2⟩

/-- Actual cut-off Jacobian on the real radial coordinate, zero outside
the minimal positive radial segment. Endpoint conventions do not
affect its Lebesgue distribution derivative. -/
def truncated (c : ℝ≥0∞) (f θ : ℝ) : ℝ→ℝ :=
  (window c).indicator (fun t=>radialDensity f t θ)

def distributionDerivative (c : ℝ≥0∞) (f θ : ℝ) (φ : ℝ→ℝ) : ℝ :=
  -(∫ t,truncated c f θ t*deriv φ t)

/-- Exact distribution pairing with the zero-truncated true Jacobian.
No smoothness of the truncation at the cut is assumed. -/
theorem pairing_integral (c : ℝ≥0∞) (f θ : ℝ) (φ : ℝ→ℝ) :
    distributionDerivative c f θ φ =
      -(∫ t in window c,Real.exp (-f)*(t*deriv φ t)) := by
  have hm : MeasurableSet (window c) := by
    exact measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have H : (fun t=>truncated c f θ t*deriv φ t)=
      (window c).indicator (fun t=>Real.exp (-f)*(t*deriv φ t)) := by
    funext t
    by_cases ht : t∈window c
    · have ht0 : 0<t := ht.1
      rw [truncated,indicator_of_mem ht,indicator_of_mem ht,radial_density_read _ _ ht0.le]
      ring
    · simp [truncated,indicator_of_notMem ht]
  rw [distributionDerivative,H,integral_indicator hm]

theorem finite_parts (φ : ℝ→ℝ) (hφ : ContDiff ℝ 1 φ) (c : ℝ) :
    (∫ t in 0..c,t*deriv φ t)=c*φ c-(∫ t in 0..c,φ t) := by
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=fun t : ℝ=>t) (v:=φ) (u':=fun _ : ℝ=>1) (v':=deriv φ) (a:=0) (b:=c)
    (fun t _=>hasDerivAt_id t)
    (fun t _=>(hφ.differentiable one_ne_zero t).hasDerivAt)
    (continuous_const.intervalIntegrable _ _)
    ((hφ.continuous_deriv le_rfl).intervalIntegrable _ _)
  simpa using H

/-- For all actual smooth radial test functions, the regular piece is
weight times Lebesgue integral and the singular measure is
-minus weight times c times delta_c (the evaluation φ(c)). -/
theorem finite_pairing {c : ℝ} (hc : 0<c) (f θ : ℝ) (φ : ℝ→ℝ)
    (hφ : ContDiff ℝ 1 φ) :
    distributionDerivative (ENNReal.ofReal c) f θ φ =
      Real.exp (-f)*(∫ t in Ioo 0 c,φ t)-Real.exp (-f)*c*φ c := by
  rw [pairing_integral,window_finite hc,integral_const_mul,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le hc.le,finite_parts φ hφ c]
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hc.le]
  ring

theorem finite_jump_negative {c : ℝ} (hc : 0<c) (f θ : ℝ) (φ : ℝ→ℝ)
    (hφ : ContDiff ℝ 1 φ) (hn : 0≤φ c) :
    distributionDerivative (ENNReal.ofReal c) f θ φ≤
      Real.exp (-f)*(∫ t in Ioo 0 c,φ t) := by
  rw [finite_pairing hc f θ φ hφ]
  exact sub_le_self _ (mul_nonneg (mul_nonneg (Real.exp_pos _).le hc.le) hn)

theorem finite_jump_strict {c : ℝ} (hc : 0<c) (f θ : ℝ) (φ : ℝ→ℝ)
    (hφ : ContDiff ℝ 1 φ) (hn : 0<φ c) :
    distributionDerivative (ENNReal.ofReal c) f θ φ<
      Real.exp (-f)*(∫ t in Ioo 0 c,φ t) := by
  rw [finite_pairing hc f θ φ hφ]
  exact sub_lt_self _ (mul_pos (mul_pos (Real.exp_pos _) hc) hn)

/-- On the infinite ray there is no endpoint delta: compact support of
the test function forces the boundary term at infinity to vanish. -/
theorem infinite_parts (φ : ℝ→ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    -(∫ t in Ioi 0,t*deriv φ t)=(∫ t in Ioi 0,φ t) := by
  let F : ℝ→ℝ := fun t=>t*φ t
  have hF : ContDiff ℝ 1 F := contDiff_id.mul hφ
  have hFs : HasCompactSupport F := hs.mul_left
  have HF := HasCompactSupport.integral_Ioi_deriv_eq hF hFs 0
  have HD : deriv F=(fun t=>φ t+t*deriv φ t) := by
    funext t
    have H := (hasDerivAt_id t).mul (hφ.differentiable one_ne_zero t).hasDerivAt
    simpa [F] using H.deriv
  have hi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hs
  have hj : Integrable (fun t=>t*deriv φ t) volume :=
    (continuous_id.mul (hφ.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hs.deriv.mul_left
  rw [HD,integral_add hi.integrableOn hj.integrableOn] at HF
  simp [F] at HF
  linarith

theorem infinite_pairing (f θ : ℝ) (φ : ℝ→ℝ) (hφ : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) :
    distributionDerivative ⊤ f θ φ =
      Real.exp (-f)*(∫ t in Ioi 0,φ t) := by
  rw [pairing_integral,window_top,integral_const_mul,←mul_neg,infinite_parts φ hφ hs]

/-- Math Workspace anchor: h-18afa9b19bb2faed
Full original exercise 50.4, using the already verified actual quotient
distance/cut theorem and true polar Jacobian. The new content computes
the distribution derivative of the cut-off density by its action on
every compactly supported C¹ test function, including infinite cuts. -/
theorem original_exercise (L h x₀ a b f θ : ℝ) (hL : 0<L) (hu : a^2+b^2=1) :
    cylinderCut L h x₀ a b=(if a=0 then ⊤ else ENNReal.ofReal (L/(2*|a|))) ∧
    (∀ t≥0,radialDensity f t θ=Real.exp (-f)*t) ∧
    (a=0→∀ (φ : ℝ→ℝ),ContDiff ℝ 1 φ→HasCompactSupport φ→
      distributionDerivative (cylinderCut L h x₀ a b) f θ φ =
      Real.exp (-f)*(∫ t in Ioi 0,φ t)) ∧
    (a≠0→∀ (φ : ℝ→ℝ),ContDiff ℝ 1 φ→
      distributionDerivative (cylinderCut L h x₀ a b) f θ φ =
      Real.exp (-f)*(∫ t in Ioo 0 (L/(2*|a|)),φ t)-
        Real.exp (-f)*(L/(2*|a|))*φ (L/(2*|a|))) ∧
    (a≠0→∀ (φ : ℝ→ℝ),ContDiff ℝ 1 φ→(∀ t,0≤φ t)→
      distributionDerivative (cylinderCut L h x₀ a b) f θ φ≤
      Real.exp (-f)*(∫ t in Ioo 0 (L/(2*|a|)),φ t)) := by
  have HC := cut_formula L h x₀ a b hL hu
  refine ⟨HC,fun t ht=>radial_density_read f θ ht,?_,?_,?_⟩
  · intro ha φ hφ hs
    rw [HC,if_pos ha]
    exact infinite_pairing f θ φ hφ hs
  · intro ha φ hφ
    rw [HC,if_neg ha]
    exact finite_pairing (by positivity) f θ φ hφ
  · intro ha φ hφ hn
    rw [HC,if_neg ha]
    exact finite_jump_negative (by positivity) f θ φ hφ (hn _)

end
end MathLibrary.DifferentialGeometry.WeightedCylinderJump
