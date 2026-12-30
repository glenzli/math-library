import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Topology.Order.DenselyOrdered

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set Filter Function InnerProductSpace Real
open scoped Topology

noncomputable section

private theorem harnack_kernel_continuous {z : ℂ} {R : ℝ} (hz : z ∈ ball 0 R) :
    ContinuousOn (poissonKernel 0 z) (sphere 0 R) := by
  unfold poissonKernel
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro w hw
  apply pow_ne_zero
  apply norm_ne_zero_iff.mpr
  intro he
  have h : w=z := by linear_combination he
  rw [h] at hw
  have hn : ‖z‖=R := by simpa [mem_sphere_iff_norm] using hw
  have hn' := mem_ball_zero_iff.mp hz
  linarith

/-- Math Workspace anchor: h-5d3663e041b4855a -/
theorem harmonic_harnack_subdisk {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hpos : ∀ w ∈ ball (0:ℂ) 1, 0 ≤ u w)
    {z : ℂ} {R : ℝ} (hzR : ‖z‖<R) (hR1 : R<1) :
    (R-‖z‖)/(R+‖z‖)*u 0 ≤ u z ∧ u z ≤ (R+‖z‖)/(R-‖z‖)*u 0 := by
  have hR : 0 < R := (norm_nonneg _).trans_lt hzR
  have hz : z ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr hzR
  have hsub : closedBall (0:ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hR1
  have hH : HarmonicOnNhd u (closedBall 0 R) := hu.mono hsub
  have hmean : Real.circleAverage u 0 R=u 0 :=
    HarmonicOnNhd.circleAverage_eq (by simpa only [abs_of_pos hR] using hH)
  have hp : Real.circleAverage (poissonKernel 0 z • u) 0 R=u z :=
    hH.circleAverage_poissonKernel_smul hz
  have huc : ContinuousOn u (sphere 0 R) := hH.continuousOn.mono sphere_subset_closedBall
  have hui := huc.circleIntegrable hR.le
  have hk := harnack_kernel_continuous hz
  have hi : CircleIntegrable (poissonKernel 0 z • u) 0 R :=
    (hk.smul huc).circleIntegrable hR.le
  let Lo : ℝ := (R-‖z‖)/(R+‖z‖)
  let Hi : ℝ := (R+‖z‖)/(R-‖z‖)
  have hlo : ∀ w ∈ sphere (0:ℂ) |R|, (Lo • u) w ≤ (poissonKernel 0 z • u) w := by
    intro w hw
    have hw' : w ∈ sphere (0:ℂ) R := by simpa only [abs_of_pos hR] using hw
    have hker : Lo ≤ poissonKernel 0 z w := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      simpa [Lo,herglotzRieszKernel] using le_re_herglotzRieszKernel hw' hz
    change Lo*u w ≤ poissonKernel 0 z w*u w
    exact mul_le_mul_of_nonneg_right hker (hpos w (hsub (sphere_subset_closedBall hw')))
  have hhi : ∀ w ∈ sphere (0:ℂ) |R|, (poissonKernel 0 z • u) w ≤ (Hi • u) w := by
    intro w hw
    have hw' : w ∈ sphere (0:ℂ) R := by simpa only [abs_of_pos hR] using hw
    have hker : poissonKernel 0 z w ≤ Hi := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      simpa [Hi,herglotzRieszKernel] using re_herglotzRieszKernel_le hw' hz
    change poissonKernel 0 z w*u w ≤ Hi*u w
    exact mul_le_mul_of_nonneg_right hker (hpos w (hsub (sphere_subset_closedBall hw')))
  have hl := Real.circleAverage_mono (hui.const_smul (a := Lo)) hi hlo
  have hh := Real.circleAverage_mono hi (hui.const_smul (a := Hi)) hhi
  rw [Real.circleAverage_smul,hmean,hp] at hl
  rw [Real.circleAverage_smul,hmean,hp] at hh
  exact ⟨hl,hh⟩

/-- Math Workspace anchor: h-5d3663e041b4855a -/
theorem harmonic_harnack_unit_disk {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hpos : ∀ w ∈ ball (0:ℂ) 1, 0 ≤ u w)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    (1-‖z‖)/(1+‖z‖)*u 0 ≤ u z ∧ u z ≤ (1+‖z‖)/(1-‖z‖)*u 0 := by
  have hn := mem_ball_zero_iff.mp hz
  have hplus : 1+‖z‖ ≠ 0 := by positivity
  have hminus : 1-‖z‖ ≠ 0 := (sub_pos.mpr hn).ne'
  let L : ℝ → ℝ := fun R => (R-‖z‖)/(R+‖z‖)*u 0
  let H : ℝ → ℝ := fun R => (R+‖z‖)/(R-‖z‖)*u 0
  have hL : ContinuousAt L (1:ℝ) := by
    unfold L
    exact ((continuousAt_id.sub continuousAt_const).div
      (continuousAt_id.add continuousAt_const) hplus).mul continuousAt_const
  have hH : ContinuousAt H (1:ℝ) := by
    unfold H
    exact ((continuousAt_id.add continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) hminus).mul continuousAt_const
  have hLe : ∀ᶠ R : ℝ in 𝓝[<] (1:ℝ), L R ≤ u z := by
    filter_upwards [Ioo_mem_nhdsLT hn] with R hR
    exact (harmonic_harnack_subdisk hu hpos hR.1 hR.2).1
  have hGe : ∀ᶠ R : ℝ in 𝓝[<] (1:ℝ), u z ≤ H R := by
    filter_upwards [Ioo_mem_nhdsLT hn] with R hR
    exact (harmonic_harnack_subdisk hu hpos hR.1 hR.2).2
  exact ⟨le_of_tendsto (hL.tendsto.mono_left nhdsWithin_le_nhds) hLe,
    ge_of_tendsto (hH.tendsto.mono_left nhdsWithin_le_nhds) hGe⟩

end
end MathLibrary.ComplexAnalysis
