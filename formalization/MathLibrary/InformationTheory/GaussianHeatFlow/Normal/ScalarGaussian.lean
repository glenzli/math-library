import MathLibrary.InformationTheory.RateDistortion.ScalarGaussian.GaussianComparison.ScalarComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Density, score and entropy of a nondegenerate real Gaussian
-/

open scoped ENNReal NNReal MeasureTheory Topology
open MeasureTheory ProbabilityTheory Set Filter
open MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

def densityEntropy {Ω : Type*} [MeasureSpace Ω] (f : Ω → ℝ) : ℝ :=
  -(∫ x, f x * Real.log (f x))

def scalarScore (f : ℝ → ℝ) (x : ℝ) : ℝ := deriv (fun y => Real.log (f y)) x

def scalarFisher (f : ℝ → ℝ) : ℝ := ∫ x, f x * (scalarScore f x)^2

def normalDensity (m v x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - m)^2 / (2 * v))

theorem normalDensity_eq_pdf (m : ℝ) (v : ℝ≥0) : normalDensity m v = gaussianPDFReal m v := rfl

theorem normalDensity_pos (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) : 0 < normalDensity m v x := by
  unfold normalDensity
  positivity

theorem continuous_normalDensity (m v : ℝ) : Continuous (normalDensity m v) := by
  unfold normalDensity
  fun_prop

theorem normalDensity_gaussianLaw (m : ℝ) {v : ℝ} (hv : 0 < v) :
    gaussianReal m ⟨v, hv.le⟩ =
      (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (normalDensity m v x)) :=
  gaussianReal_of_var_ne_zero m (NNReal.coe_ne_zero.mp hv.ne')

theorem integral_normalLaw_eq_density (m : ℝ) {v : ℝ} (hv : 0 < v) (g : ℝ → ℝ) :
    (∫ x, g x ∂gaussianReal m ⟨v, hv.le⟩) = ∫ x, normalDensity m v x * g x := by
  have hf : Measurable (fun x => ENNReal.ofReal (normalDensity m v x)) :=
    ENNReal.measurable_ofReal.comp (continuous_normalDensity m v).measurable
  rw [normalDensity_gaussianLaw m hv, integral_withDensity_eq_integral_toReal_smul hf
    (.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  simp only [ENNReal.toReal_ofReal (normalDensity_pos m hv _).le, smul_eq_mul]

theorem normalDensity_log (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    Real.log (normalDensity m v x) = -Real.log (2 * Real.pi * v)/2 - (x-m)^2/(2*v) := by
  have h := gaussian_logPDF (D := ⟨v, hv.le⟩) (NNReal.coe_ne_zero.mp hv.ne') m x
  rwa [toReal_gaussianPDF] at h

theorem normalDensity_log_hasDerivAt (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (fun y => Real.log (normalDensity m v y)) (-(x-m)/v) x := by
  simp_rw [normalDensity_log m hv]
  have h := (((hasDerivAt_id x).sub_const m).pow 2).div_const (2*v)
  convert (hasDerivAt_const x (-Real.log (2 * Real.pi * v)/2)).sub h using 1
  simp only [id_eq, Nat.cast_ofNat, zero_sub]
  ring

theorem normalDensity_score (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    scalarScore (normalDensity m v) x = -(x-m)/v :=
  (normalDensity_log_hasDerivAt m hv x).deriv

theorem normalDensity_hasDerivAt_space (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (normalDensity m v) (normalDensity m v x * (-(x-m)/v)) x := by
  have h := (normalDensity_log_hasDerivAt m hv x).exp
  simpa only [Real.exp_log (normalDensity_pos m hv _)] using h

theorem normalDensity_second_space (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (deriv (normalDensity m v))
      (normalDensity m v x * ((x-m)^2/v^2 - 1/v)) x := by
  have h : deriv (normalDensity m v) = fun y => normalDensity m v y * (-(y-m)/v) :=
    funext fun y => (normalDensity_hasDerivAt_space m hv y).deriv
  rw [h]
  have hS := (((hasDerivAt_id x).sub_const m).neg).div_const v
  convert (normalDensity_hasDerivAt_space m hv x).mul hS using 1
  change normalDensity m v x * ((x-m)^2/v^2 - 1/v) =
    (normalDensity m v x * (-(x-m)/v)) * (-(x-m)/v) + normalDensity m v x * (-1/v)
  ring

theorem normalDensity_hasDerivAt_variance (m x : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun s => normalDensity m s x)
      (normalDensity m v x * ((x-m)^2/(2*v^2) - 1/(2*v))) v := by
  let c := 2 * Real.pi
  have hc : 0 < c := by unfold c; positivity
  have hPos : 0 < c * v := mul_pos hc hv
  have hLog := (((hasDerivAt_id v).const_mul c).log hPos.ne').neg.div_const 2
  have hQuad := (hasDerivAt_const v ((x-m)^2)).div ((hasDerivAt_id v).const_mul 2)
    (mul_pos (by norm_num) hv).ne'
  have h := (hLog.sub hQuad).exp
  have h' : HasDerivAt
      (fun s => Real.exp (-Real.log (c * s)/2 - (x-m)^2/(2*s)))
      (normalDensity m v x * ((x-m)^2/(2*v^2) - 1/(2*v))) v := by
    convert h using 1
    change _ = Real.exp (-Real.log (c*v)/2 - (x-m)^2/(2*v)) *
      (-(c*1/(c*v))/2 - (0*(2*v) - (x-m)^2*(2*1))/(2*v)^2)
    rw [← normalDensity_log m hv x, Real.exp_log (normalDensity_pos m hv x)]
    field_simp [hc.ne', hv.ne']
    ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hv] with s hs
  rw [← normalDensity_log m hs x, Real.exp_log (normalDensity_pos m hs x)]

theorem normalDensity_heat_equation (m x : ℝ) {v : ℝ} (hv : 0 < v) :
    deriv (fun s => normalDensity m s x) v = deriv (deriv (normalDensity m v)) x / 2 := by
  rw [(normalDensity_hasDerivAt_variance m x hv).deriv, (normalDensity_second_space m hv x).deriv]
  ring

theorem normalDensity_entropy (m : ℝ) {v : ℝ} (hv : 0 < v) :
    densityEntropy (normalDensity m v) = Real.log (2 * Real.pi * Real.exp 1 * v) / 2 := by
  have hl : logSourceDensity (gaussianReal m ⟨v, hv.le⟩) =ᵐ[gaussianReal m ⟨v, hv.le⟩]
      fun x => Real.log (normalDensity m v x) := by
    filter_upwards [gaussian_logSourceDensity_ae m ⟨v, hv.le⟩ (NNReal.coe_ne_zero.mp hv.ne')]
      with x hx
    rw [hx, normalDensity_log m hv]
    rfl
  have ha : densityEntropy (normalDensity m v) = differentialEntropy (gaussianReal m ⟨v, hv.le⟩) := by
    rw [densityEntropy, differentialEntropy, integral_congr_ae hl, integral_normalLaw_eq_density m hv]
  have hv' : (⟨v, hv.le⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  rw [ha, gaussian_differentialEntropy m _ hv']
  change (Real.log (2 * Real.pi * v) / 2 + 1/2) = _
  have he : 2 * Real.pi * Real.exp 1 * v = (2 * Real.pi * v) * Real.exp 1 := by ring
  rw [he, Real.log_mul (by positivity : 2 * Real.pi * v ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
  ring

theorem normalDensity_fisher (m : ℝ) {v : ℝ} (hv : 0 < v) :
    scalarFisher (normalDensity m v) = 1/v := by
  rw [scalarFisher, ← integral_normalLaw_eq_density m hv]
  simp_rw [normalDensity_score m hv, div_pow, neg_sq]
  rw [integral_div, gaussian_square_about_constant]
  change (v + (m-m)^2)/v^2 = 1/v
  rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  field_simp

def scalarHeatLaw (μ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  μ ∗ (gaussianReal 0 1).map (fun z => Real.sqrt t * z)

theorem gaussian_scalarHeatLaw (m : ℝ) (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    scalarHeatLaw (gaussianReal m v) t = gaussianReal m (v + t.toNNReal) := by
  have h : (⟨(Real.sqrt t)^2, sq_nonneg _⟩ : ℝ≥0) = t.toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ ht]
    exact Real.sq_sqrt ht
  rw [scalarHeatLaw, gaussianReal_map_const_mul, mul_zero, mul_one, h, gaussianReal_conv_gaussianReal, add_zero]

theorem scalarGaussian_heat_entropy_derivative (m : ℝ) (v t : ℝ) (h : 0 < v+t) :
    HasDerivAt (fun s => densityEntropy (normalDensity m (v+s)))
      (scalarFisher (normalDensity m (v+t))/2) t := by
  let c := 2 * Real.pi * Real.exp 1
  have hc : 0 < c := by unfold c; positivity
  have hD := ((((hasDerivAt_id t).const_add v).const_mul c).log (mul_pos hc h).ne').div_const 2
  have hD' : HasDerivAt (fun s => Real.log (c*(v+s))/2) (1/(v+t)/2) t := by
    convert hD using 1
    change 1/(v+t)/2 = (c*1 / (c*(v+t)))/2
    field_simp [hc.ne', h.ne']
  rw [normalDensity_fisher m h]
  apply hD'.congr_of_eventuallyEq
  have hc' : ContinuousAt (fun s : ℝ => v+s) t := by fun_prop
  have hp : ∀ᶠ s in 𝓝 t, 0 < v+s := hc'.tendsto.eventually (Ioi_mem_nhds h)
  filter_upwards [hp] with s hs
  exact normalDensity_entropy m hs

/-- Math Workspace anchor: #h-125e6e0122bf3528

Gaussian noise of variance t adds t to the variance. The density gives
both the entropy and the Fisher information directly, including the
right entropy derivative at t = 0. -/
theorem gaussian_heat_exercise_19_1 (m : ℝ) (v : ℝ≥0) (hv : 0 < v) (t : ℝ) (ht : 0 ≤ t) :
    let f := normalDensity m ((v : ℝ) + t)
    scalarHeatLaw (gaussianReal m v) t =
      (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x)) ∧
    densityEntropy f = Real.log (2 * Real.pi * Real.exp 1 * ((v : ℝ)+t))/2 ∧
    scalarFisher f = 1/((v : ℝ)+t) ∧
    HasDerivWithinAt (fun s => densityEntropy (normalDensity m ((v : ℝ)+s)))
      (scalarFisher f/2) (Ici 0) t := by
  have hvT := add_pos_of_pos_of_nonneg (NNReal.coe_pos.mpr hv) ht
  refine ⟨?_, normalDensity_entropy m hvT, normalDensity_fisher m hvT,
    (scalarGaussian_heat_entropy_derivative m v t hvT).hasDerivWithinAt⟩
  dsimp only
  rw [gaussian_scalarHeatLaw m v ht, ← normalDensity_gaussianLaw m hvT]
  congr 1
  exact NNReal.eq (by simp [Real.coe_toNNReal _ ht])

end

end MathLibrary.InformationTheory.GaussianHeatFlow
