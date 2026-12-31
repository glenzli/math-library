import MathLibrary.FourierAndHarmonicAnalysis.FejerKernel
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MathLibrary.FourierAndHarmonicAnalysis

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "circleHaar" => (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)

/-- The mass of the kernel on the closed complement of the open arc of radius `δ`. -/
def circle_tail_mass (K : PeriodicCircle → ℝ) (δ : ℝ) : ℝ :=
  ∫ t in {t : PeriodicCircle | δ ≤ ‖t‖}, K t ∂circleHaar

private theorem measurableSet_far_arc (δ : ℝ) :
    MeasurableSet {t : PeriodicCircle | δ ≤ ‖t‖} :=
  measurableSet_le measurable_const continuous_norm.measurable

private theorem exists_real_representative (t : PeriodicCircle) :
    ∃ x : ℝ, (x : PeriodicCircle) = t ∧ ‖t‖ = |x| := by
  let q := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) t
  have hq : ((q : ℝ) : PeriodicCircle) = t :=
    (AddCircle.equivIoc (2 * Real.pi) (-Real.pi)).symm_apply_apply t
  have hbound : |(q : ℝ)| ≤ Real.pi :=
    abs_le.mpr ⟨q.property.1.le, by linarith [q.property.2]⟩
  refine ⟨q, hq, ?_⟩
  rw [← hq]
  apply (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).2
  rw [abs_of_pos (show 0 < 2 * Real.pi by positivity)]
  linarith

private theorem neg_first_mode_on_real (x : ℝ) :
    fourier (-1) (x : PeriodicCircle) = Complex.exp ((-x : ℝ) * Complex.I) := by
  rw [fourier_real]
  push_cast
  norm_num

private theorem neg_first_mode_re (t : PeriodicCircle) :
    (fourier (-1) t).re = Real.cos ‖t‖ := by
  obtain ⟨x, hx, habs⟩ := exists_real_representative t
  calc
    (fourier (-1) t).re = Real.cos (-x) := by
      rw [← hx, neg_first_mode_on_real, Complex.exp_ofReal_mul_I_re]
    _ = Real.cos ‖t‖ := by rw [habs, Real.cos_abs, Real.cos_neg]

private theorem norm_neg_first_mode_sub_one_le (t : PeriodicCircle) :
    ‖fourier (-1) t - 1‖ ≤ ‖t‖ := by
  obtain ⟨x, hx, habs⟩ := exists_real_representative t
  have harg : ((-x : ℝ) : ℂ) * Complex.I = Complex.I * ((-x : ℝ) : ℂ) := mul_comm _ _
  calc
    ‖fourier (-1) t - 1‖ = 2 * |Real.sin (-x / 2)| := by
      rw [← hx, neg_first_mode_on_real, harg, Complex.norm_exp_I_mul_ofReal_sub_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * |(-x) / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = ‖t‖ := by rw [habs, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private theorem norm_neg_first_mode_sub_one_le_two (t : PeriodicCircle) :
    ‖fourier (-1) t - 1‖ ≤ 2 := by
  calc
    _ ≤ ‖fourier (-1) t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [fourier_apply, Circle.norm_coe]

private theorem first_mode_sub (x t : PeriodicCircle) :
    fourier 1 (x - t) = fourier 1 x * fourier (-1) t := by
  simp only [fourier_apply, one_zsmul, neg_one_zsmul, sub_eq_add_neg, AddCircle.toCircle_add,
    Circle.coe_mul]

/-- The convolution integral of the first character with an integrable real kernel exists
at every point. -/
theorem integrable_first_mode_convolution (K : PeriodicCircle → ℝ)
    (hK : Integrable K circleHaar) (x : PeriodicCircle) :
    Integrable (fun t => fourier 1 (x - t) * (K t : ℂ)) circleHaar := by
  apply (hK.ofReal : Integrable (fun t => (K t : ℂ)) circleHaar).bdd_mul (c := 1)
  · exact ((fourier 1).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ (fun t => by simp [fourier_apply])

/-- Math Workspace anchor: h-af2814c26cdf9dd7

Convolution with the first character at every point is multiplication by the first coefficient. -/
theorem periodic_convolution_first_mode (K : PeriodicCircle → ℝ) (x : PeriodicCircle) :
    periodic_convolution (fourier 1) (fun t => (K t : ℂ)) x =
      fourierCoeff (fun t => (K t : ℂ)) 1 * fourier 1 x := by
  calc
    _ = ∫ t, fourier 1 x * (fourier (-1) t * (K t : ℂ)) ∂circleHaar := by
      apply integral_congr_ae
      refine ae_of_all _ (fun t => ?_)
      change fourier 1 (x - t) * (K t : ℂ) = fourier 1 x * (fourier (-1) t * (K t : ℂ))
      rw [first_mode_sub, mul_assoc]
    _ = fourier 1 x * (∫ t, fourier (-1) t * (K t : ℂ) ∂circleHaar) :=
      integral_const_mul _ (fun t : PeriodicCircle => fourier (-1) t * (K t : ℂ))
    _ = _ := by
      simp only [fourierCoeff, smul_eq_mul]
      exact mul_comm _ _

/-- The first-character convolution as an element of the normalized circle's `L²`. -/
def first_mode_convolution (K : PeriodicCircle → ℝ) : Lp ℂ 2 circleHaar :=
  fourierCoeff (fun t => (K t : ℂ)) 1 • fourierLp 2 1

/-- The `L²` class is represented by the original convolution integral. -/
theorem first_mode_convolution_ae (K : PeriodicCircle → ℝ) :
    ⇑(first_mode_convolution K) =ᵐ[circleHaar]
      periodic_convolution (fourier 1) (fun t => (K t : ℂ)) := by
  unfold first_mode_convolution
  filter_upwards [Lp.coeFn_smul (fourierCoeff (fun t => (K t : ℂ)) 1)
    (fourierLp 2 1 : Lp ℂ 2 circleHaar), coeFn_fourierLp (T := 2 * Real.pi) 2 1]
    with t hsmul hmode
  rw [hsmul, Pi.smul_apply, hmode, smul_eq_mul, periodic_convolution_first_mode]

/-- Math Workspace anchor: h-af2814c26cdf9dd7

The actual `L²` error is the modulus of the first coefficient minus one. -/
theorem norm_first_mode_convolution_sub (K : PeriodicCircle → ℝ) :
    ‖first_mode_convolution K - fourierLp 2 1‖ =
      ‖fourierCoeff (fun t => (K t : ℂ)) 1 - 1‖ := by
  calc
    _ = ‖(fourierCoeff (fun t => (K t : ℂ)) 1 - 1) • (fourierLp 2 1 : Lp ℂ 2 circleHaar)‖ := by
      rw [sub_smul, one_smul, first_mode_convolution]
    _ = _ := by rw [norm_smul, orthonormal_fourier.norm_eq_one, mul_one]

private theorem integrable_cos_norm_mul (K : PeriodicCircle → ℝ) (hK : Integrable K circleHaar) :
    Integrable (fun t => Real.cos ‖t‖ * K t) circleHaar := by
  apply hK.bdd_mul (Real.continuous_cos.comp continuous_norm).aestronglyMeasurable
  exact ae_of_all _ (fun t => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one ‖t‖)

/-- Math Workspace anchor: h-af2814c26cdf9dd7

The real first-coefficient deficit equals the integrated nonnegative cosine deficit. -/
theorem integral_cos_deficit_eq (K : PeriodicCircle → ℝ) (hK : Integrable K circleHaar)
    (hmass : (∫ t, K t ∂circleHaar) = 1) :
    (∫ t, (1 - Real.cos ‖t‖) * K t ∂circleHaar) =
      1 - (fourierCoeff (fun t => (K t : ℂ)) 1).re := by
  have hCoeff : Integrable (fun t => fourier (-1) t * (K t : ℂ)) circleHaar := by
    simpa only [smul_eq_mul] using
      (hK.ofReal : Integrable (fun t => (K t : ℂ)) circleHaar).fourier_smul (-1)
  have hRe : (∫ t, Real.cos ‖t‖ * K t ∂circleHaar) =
      (fourierCoeff (fun t => (K t : ℂ)) 1).re := by
    have hre := integral_re hCoeff
    change (∫ t, (fourier (-1) t * (K t : ℂ)).re ∂circleHaar) =
      (∫ t, fourier (-1) t * (K t : ℂ) ∂circleHaar).re at hre
    simpa only [fourierCoeff, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, neg_first_mode_re] using hre
  simp only [sub_mul, one_mul]
  rw [integral_sub hK (integrable_cos_norm_mul K hK), hmass, hRe]

/-- Math Workspace anchor: h-af2814c26cdf9dd7

The mass on a far arc is controlled by the real first-coefficient deficit. -/
theorem first_mode_tail_mass_bound (K : PeriodicCircle → ℝ) (hK : Integrable K circleHaar)
    (hnonneg : 0 ≤ᵐ[circleHaar] K) (hmass : (∫ t, K t ∂circleHaar) = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ circle_tail_mass K δ ∧
      (1 - Real.cos δ) * circle_tail_mass K δ ≤
        1 - (fourierCoeff (fun t => (K t : ℂ)) 1).re := by
  let s := {t : PeriodicCircle | δ ≤ ‖t‖}
  have hs : MeasurableSet s := measurableSet_far_arc δ
  refine ⟨setIntegral_nonneg_of_ae hnonneg, ?_⟩
  rw [← integral_cos_deficit_eq K hK hmass]
  have hgap : Integrable (fun t => (1 - Real.cos ‖t‖) * K t) circleHaar := by
    simpa only [sub_mul, one_mul] using hK.sub (integrable_cos_norm_mul K hK)
  calc
    _ = ∫ t, (1 - Real.cos δ) * s.indicator K t ∂circleHaar := by
      rw [integral_const_mul, integral_indicator hs, circle_tail_mass]
    _ ≤ _ := by
      apply integral_mono_ae ((hK.indicator hs).const_mul _) hgap
      filter_upwards [hnonneg] with t ht
      change 0 ≤ K t at ht
      change (1 - Real.cos δ) * s.indicator K t ≤ (1 - Real.cos ‖t‖) * K t
      by_cases hfar : t ∈ s
      · rw [Set.indicator_of_mem hfar]
        have hdiam : ‖t‖ ≤ Real.pi := by
          have h := AddCircle.norm_le_half_period (2 * Real.pi) (x := t) (by positivity)
          rwa [abs_of_pos (show 0 < 2 * Real.pi by positivity), mul_div_cancel_left₀ _ two_ne_zero] at h
        exact mul_le_mul_of_nonneg_right
          (sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi hδ.le hdiam hfar) _) ht
      · rw [Set.indicator_of_notMem hfar, mul_zero]
        exact mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) ht

/-- Math Workspace anchor: h-af2814c26cdf9dd7

The `L²` error is at most the near-arc radius plus twice the far-arc mass. -/
theorem norm_first_mode_convolution_sub_le (K : PeriodicCircle → ℝ)
    (hK : Integrable K circleHaar) (hnonneg : 0 ≤ᵐ[circleHaar] K)
    (hmass : (∫ t, K t ∂circleHaar) = 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    ‖first_mode_convolution K - fourierLp 2 1‖ ≤ δ + 2 * circle_tail_mass K δ := by
  let s := {t : PeriodicCircle | δ ≤ ‖t‖}
  have hs : MeasurableSet s := measurableSet_far_arc δ
  have hKc : Integrable (fun t => (K t : ℂ)) circleHaar := hK.ofReal
  have hbase : Integrable (fun t => fourier (-1) t * (K t : ℂ)) circleHaar := by
    simpa only [smul_eq_mul] using hKc.fourier_smul (-1)
  have hdiff : Integrable (fun t => (fourier (-1) t - 1) * (K t : ℂ)) circleHaar := by
    simpa only [sub_mul, one_mul] using hbase.sub hKc
  rw [norm_first_mode_convolution_sub]
  calc
    _ = ‖∫ t, (fourier (-1) t - 1) * (K t : ℂ) ∂circleHaar‖ := by
      simp only [fourierCoeff, smul_eq_mul, sub_mul, one_mul]
      rw [integral_sub hbase hKc, integral_complex_ofReal, hmass, Complex.ofReal_one]
    _ ≤ ∫ t, ‖(fourier (-1) t - 1) * (K t : ℂ)‖ ∂circleHaar :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t, δ * K t + 2 * s.indicator K t ∂circleHaar := by
      apply integral_mono_ae hdiff.norm ((hK.const_mul δ).add ((hK.indicator hs).const_mul 2))
      filter_upwards [hnonneg] with t ht
      change 0 ≤ K t at ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
      change ‖fourier (-1) t - 1‖ * K t ≤ δ * K t + 2 * s.indicator K t
      by_cases hfar : t ∈ s
      · rw [Set.indicator_of_mem hfar]
        exact (mul_le_mul_of_nonneg_right (norm_neg_first_mode_sub_one_le_two t) ht).trans
          (le_add_of_nonneg_left (mul_nonneg hδ ht))
      · rw [Set.indicator_of_notMem hfar, mul_zero, add_zero]
        have hnear : ‖t‖ < δ := lt_of_not_ge hfar
        exact mul_le_mul_of_nonneg_right ((norm_neg_first_mode_sub_one_le t).trans hnear.le) ht
    _ = _ := by
      rw [integral_add (hK.const_mul δ) ((hK.indicator hs).const_mul 2), integral_const_mul,
        integral_const_mul, integral_indicator hs, hmass, mul_one, circle_tail_mass]

/-- Math Workspace anchor: h-af2814c26cdf9dd7

For nonnegative kernels of unit mass, convergence on the first mode in `L²` is equivalent
to concentration on each open arc about zero. The sequence is indexed from one. -/
theorem circle_tail_mass_tendsto_iff_first_mode (K : ℕ → PeriodicCircle → ℝ)
    (hK : ∀ n : ℕ, Integrable (K (n + 1)) circleHaar)
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[circleHaar] K (n + 1))
    (hmass : ∀ n : ℕ, (∫ t, K (n + 1) t ∂circleHaar) = 1) :
    (∀ δ : ℝ, 0 < δ → δ < Real.pi →
      Tendsto (fun n : ℕ => circle_tail_mass (K (n + 1)) δ) atTop (𝓝 0)) ↔
    Tendsto (fun n : ℕ => ‖first_mode_convolution (K (n + 1)) - fourierLp 2 1‖) atTop
      (𝓝 0) := by
  constructor
  · intro hcon
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (norm_nonneg _), ?_⟩
    intro ε hε
    let δ := min (Real.pi / 2) (ε / 4)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hδπ : δ < Real.pi := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
    have hδε : δ ≤ ε / 4 := min_le_right _ _
    filter_upwards [(tendsto_order.1 (hcon δ hδ hδπ)).2 (ε / 4) (by positivity)] with n hn
    have hbound := norm_first_mode_convolution_sub_le (K (n + 1)) (hK n) (hnonneg n) (hmass n) δ hδ.le
    linarith
  · intro hconv δ hδ hδπ
    have hgap : 0 < 1 - Real.cos δ := by
      apply sub_pos.mpr
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl hδπ.le hδ
    have hbound (n : ℕ) := first_mode_tail_mass_bound (K (n + 1)) (hK n) (hnonneg n)
      (hmass n) δ hδ
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hbound n).1, ?_⟩
    intro ε hε
    filter_upwards [(tendsto_order.1 hconv).2 ((1 - Real.cos δ) * ε) (mul_pos hgap hε)] with n hn
    apply (mul_lt_mul_iff_right₀ hgap).mp
    calc
      _ ≤ 1 - (fourierCoeff (fun t => (K (n + 1) t : ℂ)) 1).re := (hbound n).2
      _ ≤ ‖first_mode_convolution (K (n + 1)) - fourierLp 2 1‖ := by
        rw [norm_first_mode_convolution_sub, norm_sub_rev]
        simpa only [Complex.sub_re, Complex.one_re] using
          Complex.re_le_norm (1 - fourierCoeff (fun t => (K (n + 1) t : ℂ)) 1)
      _ < _ := hn

end

end MathLibrary.FourierAndHarmonicAnalysis
