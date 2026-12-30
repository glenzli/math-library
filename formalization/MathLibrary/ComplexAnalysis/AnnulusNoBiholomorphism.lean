import MathLibrary.ComplexAnalysis.SimplyConnectedAndBiholomorphic
import MathLibrary.ComplexAnalysis.ConvexLinePrimitives

namespace MathLibrary.ComplexAnalysis
open Set Complex Filter Metric
open scoped Topology

/-- Math Workspace anchor: h-97e6720fece5b158 -/
def complexRoundAnnulus (r R : ℝ) : Set ℂ := {z | r<‖z‖ ∧ ‖z‖<R}

private theorem roundAnnulus_open (r R : ℝ) : IsOpen (complexRoundAnnulus r R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Math Workspace anchor: h-97e6720fece5b158 -/
theorem round_annulus_no_inverse_primitive {r R : ℝ} (hr : 0<r) (hR : r<R) :
    ¬∃ P : ℂ→ℂ, ∀ z∈complexRoundAnnulus r R, HasDerivAt P z⁻¹ z := by
  rintro ⟨P,hP⟩
  let s := (r+R)/2
  have hs₁ : r<s := by dsimp [s]; linarith
  have hs₂ : s<R := by dsimp [s]; linarith
  have hs : 0<s := hr.trans hs₁
  have hγ := isPiecewiseC1CurveOn_of_contDiffOn (show 0<2*Real.pi by positivity)
    (contDiff_circleMap 0 s).contDiffOn
  have hγA : MapsTo (circleMap 0 s) (Icc 0 (2*Real.pi)) (complexRoundAnnulus r R) := by
    intro t _
    change r<‖circleMap 0 s t‖ ∧ ‖circleMap 0 s t‖<R
    rw [norm_circleMap_zero,abs_of_pos hs]
    exact ⟨hs₁,hs₂⟩
  have hclosed : IsClosedComplexCurveOn (circleMap 0 s) 0 (2*Real.pi) := by
    simpa only [zero_add] using ((periodic_circleMap 0 s) 0).symm
  have hsub : complexRoundAnnulus r R⊆({0}ᶜ : Set ℂ) := by
    intro z hz
    change z≠0
    intro h
    subst z
    have hh := hz.1
    simp at hh
    linarith
  have hzero := complexLineIntegral_eq_zero_of_closed_primitive hγ hclosed hγA
    (differentiableOn_inv_punctured.continuousOn.mono hsub) hP
  rw [complexLineIntegral_inv_fullCircle hs] at hzero
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero hzero

/-- Math Workspace anchor: h-97e6720fece5b158 -/
theorem round_annulus_no_biholomorphic_disk {r R : ℝ} (hr : 0<r) (hR : r<R) :
    ¬∃ F G : ℂ→ℂ, BiholomorphicBetween F G (complexRoundAnnulus r R) (ball 0 1) := by
  rintro ⟨F,G,hFG⟩
  rcases hFG with ⟨hbij,hGmap,hInv,hFd,hGd⟩
  let A := complexRoundAnnulus r R
  let D := ball (0:ℂ) 1
  have ha : IsOpen A := roundAnnulus_open r R
  have hd : IsOpen D := isOpen_ball
  have hne (z : ℂ) (hz : z∈A) : z≠0 := by
    intro h
    subst z
    have hh := hz.1
    simp at hh
    linarith
  have hg0 : ∀ w∈D, G w≠0 := fun w hw=>hne _ (hGmap hw)
  have hf : DifferentiableOn ℂ (fun w=>deriv G w/G w) D :=
    (hGd.deriv hd).div hGd hg0
  obtain ⟨hq,_⟩ := complexSegmentIntegral_hasDerivAt_on_convex hd (convex_ball (0:ℂ) 1) hf
    (mem_ball_self zero_lt_one)
  let Q := complexSegmentIntegral (fun w=>deriv G w/G w) 0
  apply round_annulus_no_inverse_primitive hr hR
  refine ⟨Q ∘ F,?_⟩
  intro z hz
  have hdz := (hFd.differentiableAt (ha.mem_nhds hz)).hasDerivAt
  have hGder := (hGd.differentiableAt (hd.mem_nhds (hbij.mapsTo hz))).hasDerivAt
  have hcomp := hGder.comp z hdz
  have heq : (fun x : ℂ=>x) =ᶠ[𝓝 z] G ∘ F := by
    filter_upwards [ha.mem_nhds hz] with x hx
    exact (hInv.1 hx).symm
  have hone := (hcomp.congr_of_eventuallyEq heq).unique (hasDerivAt_id z)
  have hqF := (hq (F z) (hbij.mapsTo hz)).comp z hdz
  have he : (deriv G (F z)/G (F z))*deriv F z=z⁻¹ := by
    rw [hInv.1 hz,div_mul_eq_mul_div,hone,one_div]
  simpa only [he] using hqF

end MathLibrary.ComplexAnalysis
