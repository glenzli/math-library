import MathLibrary.ComplexAnalysis.HarnackUnitDisk
import MathLibrary.ComplexAnalysis.PoissonIntegralHarmonicity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set Filter Function InnerProductSpace MeasureTheory
open scoped Topology

noncomputable section

/-- Math Workspace anchor: h-f641a114e682dcde -/
def pointPoissonKernel (ξ z : ℂ) : ℝ := (1-‖z‖^2)/‖ξ-z‖^2

private theorem pointPoisson_den {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖<1) : ξ-z ≠ 0 := by
  intro he
  have hh := congrArg norm (sub_eq_zero.mp he)
  rw [hξ] at hh
  linarith

/-- Math Workspace anchor: h-f641a114e682dcde -/
theorem pointPoissonKernel_re {ξ : ℂ} (hξ : ‖ξ‖=1) (z : ℂ) :
    pointPoissonKernel ξ z=((ξ+z)/(ξ-z)).re := by
  have hh := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := z)) ξ
  simpa [pointPoissonKernel,poissonKernel,herglotzRieszKernel,hξ] using hh

/-- Math Workspace anchor: h-f641a114e682dcde -/
theorem pointPoissonKernel_harmonic {ξ : ℂ} (hξ : ‖ξ‖=1) :
    HarmonicOnNhd (pointPoissonKernel ξ) (ball 0 1) := by
  let F : ℂ → ℂ := fun z => (ξ+z)/(ξ-z)
  have hFd : DifferentiableOn ℂ F (ball 0 1) := by
    exact ((differentiable_const ξ).add differentiable_id).differentiableOn.div
      ((differentiable_const ξ).sub differentiable_id).differentiableOn
      (fun z hz => pointPoisson_den hξ (mem_ball_zero_iff.mp hz))
  intro z hz
  have hA := hFd.analyticOnNhd isOpen_ball z hz
  have he : (fun z => (F z).re) = pointPoissonKernel ξ := by
    funext w
    exact (pointPoissonKernel_re hξ w).symm
  rw [← he]
  exact hA.harmonicAt_re

/-- Math Workspace anchor: h-f641a114e682dcde -/
theorem pointPoissonKernel_positive {ξ : ℂ} (hξ : ‖ξ‖=1) {z : ℂ} (hz : z ∈ ball 0 1) :
    0 < pointPoissonKernel ξ z := by
  have hn := mem_ball_zero_iff.mp hz
  have h := (sq_lt_sq₀ (norm_nonneg _) (zero_le_one : (0:ℝ)≤1)).mpr hn
  unfold pointPoissonKernel
  exact div_pos (sub_pos.mpr (by simpa only [one_pow] using h))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (pointPoisson_den hξ hn)))

/-- Math Workspace anchor: h-f641a114e682dcde -/
theorem pointPoissonKernel_center {ξ : ℂ} (hξ : ‖ξ‖=1) : pointPoissonKernel ξ 0=1 := by
  simp [pointPoissonKernel,hξ]

/-- Math Workspace anchor: h-f641a114e682dcde -/
theorem pointPoissonKernel_angle (z : ℂ) (t : ℝ) :
    pointPoissonKernel (Complex.exp ((t:ℂ)*I)) z=poissonAngleKernel z t := rfl

/-- Math Workspace anchor: h-f641a114e682dcde -/
theorem pointPoissonKernel_radial_extremes {ξ : ℂ} (hξ : ‖ξ‖=1)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r<1) :
    pointPoissonKernel ξ ((r:ℂ)*ξ)=(1+r)/(1-r) ∧
      pointPoissonKernel ξ ((-(r:ℂ))*ξ)=(1-r)/(1+r) := by
  have hp : 0 < 1-r := sub_pos.mpr hr1
  have hp' : 0 < 1+r := by linarith
  have hnorm : ‖(r:ℂ)*ξ‖=r := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,hξ,mul_one]
  have hnorm' : ‖(-(r:ℂ))*ξ‖=r := by rw [neg_mul,norm_neg,hnorm]
  have he : ξ-(r:ℂ)*ξ = ((1-r:ℝ):ℂ)*ξ := by push_cast; ring
  have he' : ξ-(-(r:ℂ))*ξ = ((1+r:ℝ):ℂ)*ξ := by push_cast; ring
  constructor
  · unfold pointPoissonKernel
    rw [hnorm,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,hξ,mul_one]
    field_simp [hp.ne']
    ring
  · unfold pointPoissonKernel
    rw [hnorm',he',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp',hξ,mul_one]
    field_simp [hp'.ne']
    ring

/-- Math Workspace anchor: h-f641a114e682dcde -/
theorem harnack_coefficients_optimal {r A B : ℝ} (hr : 0 ≤ r) (hr1 : r<1)
    (hA : ∀ u : ℂ → ℝ, HarmonicOnNhd u (ball 0 1) →
      (∀ w ∈ ball (0:ℂ) 1, 0 ≤ u w) → ∀ z ∈ ball (0:ℂ) 1, ‖z‖=r → A*u 0 ≤ u z)
    (hB : ∀ u : ℂ → ℝ, HarmonicOnNhd u (ball 0 1) →
      (∀ w ∈ ball (0:ℂ) 1, 0 ≤ u w) → ∀ z ∈ ball (0:ℂ) 1, ‖z‖=r → u z ≤ B*u 0) :
    A ≤ (1-r)/(1+r) ∧ (1+r)/(1-r) ≤ B := by
  have hξ : ‖(1:ℂ)‖=1 := norm_one
  have hh := pointPoissonKernel_harmonic hξ
  have hpos : ∀ w ∈ ball (0:ℂ) 1, 0 ≤ pointPoissonKernel 1 w :=
    fun _ hw => (pointPoissonKernel_positive hξ hw).le
  have hcenter := pointPoissonKernel_center hξ
  have ⟨hup,hlo⟩ := pointPoissonKernel_radial_extremes hξ hr hr1
  have hnorm : ‖(r:ℂ)*1‖=r := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  have hnorm' : ‖(-(r:ℂ))*1‖=r := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  have hma : (-(r:ℂ))*1 ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by rwa [hnorm'])
  have hmb : (r:ℂ)*1 ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by rwa [hnorm])
  have ha := hA _ hh hpos _ hma hnorm'
  have hb := hB _ hh hpos _ hmb hnorm
  rw [hcenter,mul_one,hlo] at ha
  change pointPoissonKernel 1 ((r:ℂ)*1) ≤ B*pointPoissonKernel 1 0 at hb
  rw [hup,hcenter,mul_one] at hb
  exact ⟨ha,hb⟩

/-- Math Workspace anchor: h-f641a114e682dcde -/
theorem harnack_rotated_kernel_boundary_zero {ζ : ℂ} (hζ : ‖ζ‖=1) (hne : ζ ≠ 1) :
    Tendsto (fun r : ℝ => pointPoissonKernel 1 ((r:ℂ)*ζ)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hden : ‖(1:ℂ)-((1:ℝ):ℂ)*ζ‖^2 ≠ 0 := by
    simp only [Complex.ofReal_one,one_mul]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hc : ContinuousAt (fun r : ℝ => pointPoissonKernel 1 ((r:ℂ)*ζ)) 1 := by
    unfold pointPoissonKernel
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hden
  have hval : pointPoissonKernel 1 (((1:ℝ):ℂ)*ζ)=0 := by simp [pointPoissonKernel,hζ]
  rw [← hval]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Math Workspace anchor: h-f641a114e682dcde -/
theorem harnack_kernel_boundary_infinite :
    Tendsto (fun r : ℝ => pointPoissonKernel 1 (r:ℂ)) (𝓝[<] (1:ℝ)) atTop := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[<] (1:ℝ)) (𝓝 (1:ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun r : ℝ => 1-r) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr (show r < 1 from hr)
  have hi := tendsto_inv_nhdsGT_zero.comp hsub
  have hplus : Tendsto (fun r : ℝ => 1+r) (𝓝[<] (1:ℝ)) (𝓝 (2:ℝ)) := by
    convert (tendsto_const_nhds (x := (1:ℝ))).add ht using 1
    norm_num
  have h := hplus.pos_mul_atTop (by norm_num : 0<(2:ℝ)) hi
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with r hr
  change (1+r)*(1-r)⁻¹=pointPoissonKernel 1 (r:ℂ)
  have hh := (pointPoissonKernel_radial_extremes (ξ := 1) norm_one hr.1.le hr.2).1
  simpa only [mul_one,div_eq_mul_inv] using hh.symm

private theorem harnack_bad_angles_countable :
    {t : ℝ | Complex.exp ((t:ℂ)*I)=1}.Countable := by
  apply (Set.countable_range (fun n : ℤ => (n:ℝ)*(2*Real.pi))).mono
  intro t ht
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp ht
  refine ⟨n,?_⟩
  have he := congrArg Complex.im hn
  simpa [Complex.mul_im,Complex.mul_re] using he.symm

/-- Math Workspace anchor: h-f641a114e682dcde -/
theorem harnack_kernel_radial_zero_ae :
    ∀ᵐ t : ℝ ∂volume,
      Tendsto (fun r : ℝ => pointPoissonKernel 1 ((r:ℂ)*Complex.exp ((t:ℂ)*I)))
        (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hne : ∀ᵐ t : ℝ ∂volume, Complex.exp ((t:ℂ)*I) ≠ 1 := by
    simpa only [ae_iff,not_not] using harnack_bad_angles_countable.measure_zero (volume : Measure ℝ)
  filter_upwards [hne] with t ht
  exact harnack_rotated_kernel_boundary_zero (Complex.norm_exp_ofReal_mul_I t) ht

/-- Math Workspace anchor: h-f641a114e682dcde -/
theorem harnack_radial_ae_nonunique :
    ∃ u v : ℂ → ℝ, HarmonicOnNhd u (ball 0 1) ∧ HarmonicOnNhd v (ball 0 1) ∧
      u 0 ≠ v 0 ∧
      (∀ᵐ t : ℝ ∂volume,
        Tendsto (fun r : ℝ => u ((r:ℂ)*Complex.exp ((t:ℂ)*I))) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
        Tendsto (fun r : ℝ => v ((r:ℂ)*Complex.exp ((t:ℂ)*I))) (𝓝[<] (1:ℝ)) (𝓝 0)) := by
  refine ⟨pointPoissonKernel 1,fun _ => 0,pointPoissonKernel_harmonic norm_one,harmonicOnNhd_const 0,?_,?_⟩
  · rw [pointPoissonKernel_center norm_one]; norm_num
  · filter_upwards [harnack_kernel_radial_zero_ae] with t ht
    exact ⟨ht,tendsto_const_nhds⟩

end
end MathLibrary.ComplexAnalysis
