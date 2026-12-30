import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set Filter Function
open scoped Topology

/-- Math Workspace anchor: h-a1ba290c3ea1aac6
The standard local maximum theorem, followed by analytic uniqueness along the same domain.
The two standard theorems are used directly; this adapter supplies the source's exact local-to-domain conclusion. -/
theorem holomorphic_const_of_local_maximum {f : ℂ → ℂ} {U : Set ℂ} {a : ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (ha : a ∈ U)
    (hf : DifferentiableOn ℂ f U) (hmax : IsLocalMax (norm ∘ f) a) :
    EqOn f (fun _ => f a) U := by
  have hlocal : f =ᶠ[𝓝 a] fun _ => f a :=
    Complex.eventually_eq_of_isLocalMax_norm (hf.eventually_differentiableAt (hU.mem_nhds ha)) hmax
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    hc.isPreconnected ha hlocal

/-- Math Workspace anchor: h-1c034e51ecf8d409
Both standard Schwarz estimates, on the exact open unit disk of the source. -/
theorem schwarz_unit_bounds {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (h0 : f 0 = 0) :
    (∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ ‖z‖) ∧ ‖deriv f 0‖ ≤ 1 := by
  have hm' : MapsTo f (ball 0 1) (closedBall 0 1) := hm.mono_right ball_subset_closedBall
  exact ⟨fun _ hz => Complex.norm_le_norm_of_mapsTo_ball hf hm' h0 (mem_ball_zero_iff.mp hz),
    Complex.norm_deriv_le_one_of_mapsTo_ball hf (by simpa [h0] using hm') zero_lt_one⟩

private theorem dslope_unit_norm_eq {f : ℂ → ℂ} (h0 : f 0 = 0) {z : ℂ}
    (hz : z ≠ 0) (hn : ‖f z‖ = ‖z‖) : ‖dslope f 0 z‖ = 1 := by
  rw [dslope_of_ne _ hz, slope_def_module, h0, sub_zero, sub_zero, norm_smul, norm_inv, hn]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)

/-- Math Workspace anchor: h-1c034e51ecf8d409
Either noncentral equality or equality in the derivative estimate forces a unit rotation. -/
theorem schwarz_unit_rigidity {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (h0 : f 0 = 0)
    (he : (∃ z ∈ ball (0:ℂ) 1, z ≠ 0 ∧ ‖f z‖ = ‖z‖) ∨ ‖deriv f 0‖ = 1) :
    ∃ l : ℂ, ‖l‖ = 1 ∧ EqOn f (fun z => l*z) (ball 0 1) := by
  have hm' : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
    rw [h0]
    exact hm.mono_right ball_subset_closedBall
  have hds : ∃ z ∈ ball (0:ℂ) 1, ‖dslope f 0 z‖ = (1:ℝ)/1 := by
    rcases he with ⟨z,hz,hne,heq⟩ | h
    · exact ⟨z,hz,by simpa using dslope_unit_norm_eq h0 hne heq⟩
    · refine ⟨0,mem_ball_self zero_lt_one,?_⟩
      simpa [dslope_same] using h
  obtain ⟨l,hl,heq⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hf hm' hds
  refine ⟨l,by simpa using hl,?_⟩
  simpa only [h0, zero_add, sub_zero, smul_eq_mul, mul_comm] using heq

/-- Math Workspace anchor: h-1c034e51ecf8d409
Conversely the equality class takes equality at every point and in the derivative estimate;
no assumption about a continuous extension to the unit circumference is imposed. -/
theorem schwarz_unit_rotation_equalities {f : ℂ → ℂ} {l : ℂ} (hl : ‖l‖ = 1)
    (hrot : EqOn f (fun z => l*z) (ball 0 1)) :
    (∀ z ∈ ball (0:ℂ) 1, ‖f z‖ = ‖z‖) ∧ ‖deriv f 0‖ = 1 := by
  refine ⟨fun z hz => by rw [hrot hz, norm_mul, hl, one_mul], ?_⟩
  have he : f =ᶠ[𝓝 (0:ℂ)] fun z => l*z := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    exact hrot hz
  have hd : HasDerivAt (fun z : ℂ => l*z) l 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).const_mul l
  rw [he.deriv_eq, hd.deriv, hl]

end MathLibrary.ComplexAnalysis
