import MathLibrary.FourierAndHarmonicAnalysis.PeriodicConvolutionCoefficients
import MathLibrary.FourierAndHarmonicAnalysis.SingleModeConcentration
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Ring

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MathLibrary.FourierAndHarmonicAnalysis

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "circleHaar" => (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)

private theorem norm_circle_phase_sub_one_le_two (k : ℤ) (t : PeriodicCircle) :
    ‖fourier (-k) t - 1‖ ≤ 2 := by
  calc
    _ ≤ ‖fourier (-k) t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [fourier_apply]

private theorem character_close_to_one (k : ℤ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧
      ∀ t : PeriodicCircle, ‖t‖ < δ → ‖fourier (-k) t - 1‖ ≤ η := by
  have hc : ContinuousAt (fun t : PeriodicCircle => fourier (-k) t) 0 :=
    (fourier (-k)).continuous.continuousAt
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp hc η hη
  let δ := min r (Real.pi / 2)
  refine ⟨δ, lt_min hr (by positivity), (min_le_right _ _).trans_lt (by linarith [Real.pi_pos]), ?_⟩
  intro t ht
  have hdist : dist t 0 < r := by
    rw [dist_eq_norm, sub_zero]
    exact ht.trans_le (min_le_left _ _)
  have hclose : ‖fourier (-k) t - 1‖ < η := by
    simpa only [dist_eq_norm, fourier_eval_zero] using h hdist
  exact hclose.le

private theorem norm_signed_fourierCoeff_sub_one_le_phase (K : PeriodicCircle → ℝ)
    (hK : Integrable K circleHaar) (hmass : (∫ t, K t ∂circleHaar) = 1) (k : ℤ) :
    ‖fourierCoeff (fun t => (K t : ℂ)) k - 1‖ ≤
      ∫ t, ‖fourier (-k) t - 1‖ * ‖K t‖ ∂circleHaar := by
  have hKc : Integrable (fun t => (K t : ℂ)) circleHaar := hK.ofReal
  have hPhase : Integrable (fun t => fourier (-k) t * (K t : ℂ)) circleHaar := by
    simpa only [smul_eq_mul] using hKc.fourier_smul (-k)
  calc
    _ = ‖∫ t, (fourier (-k) t - 1) * (K t : ℂ) ∂circleHaar‖ := by
      simp only [fourierCoeff, smul_eq_mul, sub_mul, one_mul]
      rw [integral_sub hPhase hKc, integral_complex_ofReal, hmass, Complex.ofReal_one]
    _ ≤ ∫ t, ‖(fourier (-k) t - 1) * (K t : ℂ)‖ ∂circleHaar :=
      norm_integral_le_integral_norm _
    _ = _ := by simp only [norm_mul, Complex.norm_real]

/-- Math Workspace anchor: h-e86671a597f274c8

For signed unit-mass kernels, a Fourier coefficient error is controlled uniformly by twice
its `L¹` mass. -/
theorem norm_signed_fourierCoeff_sub_one_le (K : PeriodicCircle → ℝ)
    (hK : Integrable K circleHaar) (hmass : (∫ t, K t ∂circleHaar) = 1) (k : ℤ) :
    ‖fourierCoeff (fun t => (K t : ℂ)) k - 1‖ ≤ 2 * (∫ t, ‖K t‖ ∂circleHaar) := by
  calc
    _ ≤ ∫ t, ‖fourier (-k) t - 1‖ * ‖K t‖ ∂circleHaar :=
      norm_signed_fourierCoeff_sub_one_le_phase K hK hmass k
    _ ≤ ∫ t, 2 * ‖K t‖ ∂circleHaar := by
      refine integral_mono_of_nonneg (ae_of_all _ fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (hK.norm.const_mul 2) (ae_of_all _ fun t => ?_)
      exact mul_le_mul_of_nonneg_right (norm_circle_phase_sub_one_le_two k t) (norm_nonneg _)
    _ = _ := integral_const_mul _ (fun t : PeriodicCircle => ‖K t‖)

/-- Math Workspace anchor: h-e86671a597f274c8

The same coefficient error admits an estimate using the local character oscillation and the
absolute mass of a closed far arc. -/
theorem signed_fourierCoeff_tail_bound (K : PeriodicCircle → ℝ)
    (hK : Integrable K circleHaar) (hmass : (∫ t, K t ∂circleHaar) = 1)
    (k : ℤ) (δ η : ℝ) (hη : 0 ≤ η) (hnear : ∀ t : PeriodicCircle, ‖t‖ < δ → ‖fourier (-k) t - 1‖ ≤ η) :
    ‖fourierCoeff (fun t => (K t : ℂ)) k - 1‖ ≤
      η * (∫ t, ‖K t‖ ∂circleHaar) + 2 * circle_tail_mass (fun t => ‖K t‖) δ := by
  let s := {t : PeriodicCircle | δ ≤ ‖t‖}
  have hs : MeasurableSet s := measurableSet_le measurable_const continuous_norm.measurable
  have htail : Integrable (s.indicator (fun t => ‖K t‖)) circleHaar := hK.norm.indicator hs
  calc
    _ ≤ ∫ t, ‖fourier (-k) t - 1‖ * ‖K t‖ ∂circleHaar :=
      norm_signed_fourierCoeff_sub_one_le_phase K hK hmass k
    _ ≤ ∫ t, η * ‖K t‖ + 2 * s.indicator (fun u => ‖K u‖) t ∂circleHaar := by
      refine integral_mono_of_nonneg (ae_of_all _ fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        ((hK.norm.const_mul η).add (htail.const_mul 2)) (ae_of_all _ fun t => ?_)
      change ‖fourier (-k) t - 1‖ * ‖K t‖ ≤ η * ‖K t‖ + 2 * s.indicator (fun u => ‖K u‖) t
      by_cases ht : t ∈ s
      · rw [Set.indicator_of_mem ht]
        exact (mul_le_mul_of_nonneg_right (norm_circle_phase_sub_one_le_two k t) (norm_nonneg _)).trans
          (le_add_of_nonneg_left (mul_nonneg hη (norm_nonneg _)))
      · rw [Set.indicator_of_notMem ht, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (hnear t (lt_of_not_ge ht)) (norm_nonneg _)
    _ = _ := by
      rw [integral_add (hK.norm.const_mul η) (htail.const_mul 2), integral_const_mul,
        integral_const_mul, integral_indicator hs, circle_tail_mass]

/-- The actual `L²` class of convolution with an integrable signed real kernel. -/
def signed_convolution_l2 (K : PeriodicCircle → ℝ) (hK : Integrable K circleHaar)
    (f : Lp ℂ 2 circleHaar) : Lp ℂ 2 circleHaar :=
  (memLp_periodic_convolution (Lp.memLp f) hK.ofReal).toLp _

/-- The class is represented by the original convolution integral. -/
theorem coe_signed_convolution_l2 (K : PeriodicCircle → ℝ) (hK : Integrable K circleHaar)
    (f : Lp ℂ 2 circleHaar) :
    ⇑(signed_convolution_l2 K hK f) =ᵐ[circleHaar] periodic_convolution f (fun t => (K t : ℂ)) :=
  (memLp_periodic_convolution (Lp.memLp f) hK.ofReal).coeFn_toLp

private theorem signed_convolution_error_coeff (K : PeriodicCircle → ℝ) (hK : Integrable K circleHaar)
    (f : Lp ℂ 2 circleHaar) (k : ℤ) :
    fourierCoeff (⇑(signed_convolution_l2 K hK f - f)) k =
      (fourierCoeff (fun t => (K t : ℂ)) k - 1) * fourierCoeff f k := by
  have hg := (Lp.memLp (signed_convolution_l2 K hK f)).integrable (by norm_num)
  have hf := (Lp.memLp f).integrable (by norm_num)
  calc
    _ = fourierCoeff (⇑(signed_convolution_l2 K hK f) - ⇑f) k :=
      congrFun (fourierCoeff_congr_ae (Lp.coeFn_sub (signed_convolution_l2 K hK f) f)) k
    _ = fourierCoeff (signed_convolution_l2 K hK f) k - fourierCoeff f k := by
      simp only [fourierCoeff, Pi.sub_apply, smul_sub,
        integral_sub (hg.fourier_smul (-k)) (hf.fourier_smul (-k))]
    _ = _ := by
      have hKc : Integrable (fun t => (K t : ℂ)) circleHaar := hK.ofReal
      have hprod := fourierCoeff_periodic_convolution (Lp.memLp f) hKc k
      rw [fourierCoeff_congr_ae (coe_signed_convolution_l2 K hK f), hprod]
      ring

/-- Math Workspace anchor: h-e86671a597f274c8

Signed circle kernels of unit mass with uniformly bounded `L¹` norms and concentrating
absolute mass approximate every fixed `L²` function. The kernel sequence starts at one. -/
theorem tendsto_norm_signed_convolution_l2_sub (K : ℕ → PeriodicCircle → ℝ)
    (hK : ∀ n : ℕ, Integrable (K (n + 1)) circleHaar)
    (hmass : ∀ n : ℕ, (∫ t, K (n + 1) t ∂circleHaar) = 1)
    (hB : BddAbove (Set.range fun n : ℕ => ∫ t, ‖K (n + 1) t‖ ∂circleHaar))
    (htail : ∀ δ : ℝ, 0 < δ → δ < Real.pi →
      Tendsto (fun n : ℕ => circle_tail_mass (fun t => ‖K (n + 1) t‖) δ) atTop (𝓝 0))
    (f : Lp ℂ 2 circleHaar) :
    Tendsto (fun n : ℕ => ‖signed_convolution_l2 (K (n + 1)) (hK n) f - f‖) atTop (𝓝 0) := by
  let M := sSup (Set.range fun n : ℕ => ∫ t, ‖K (n + 1) t‖ ∂circleHaar)
  have hM (n : ℕ) : (∫ t, ‖K (n + 1) t‖ ∂circleHaar) ≤ M := le_csSup hB ⟨n, rfl⟩
  have hM0 : 0 ≤ M := (integral_nonneg fun _ => norm_nonneg _).trans (hM 0)
  have hplus : 0 < M + 1 := by linarith
  let c (n : ℕ) (k : ℤ) := fourierCoeff (fun t => (K (n + 1) t : ℂ)) k
  have hsmall (k : ℤ) : Tendsto (fun n : ℕ => ‖c n k - 1‖) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (norm_nonneg _), ?_⟩
    intro ε hε
    let η := ε / (4 * (M + 1))
    have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hplus)
    have hηM : η * M ≤ ε / 4 := by
      calc
        _ ≤ η * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
        _ = _ := by
          dsimp only [η]
          rw [← div_div, div_mul_cancel₀ _ hplus.ne']
    obtain ⟨δ, hδ, hδπ, hnear⟩ := character_close_to_one k hη
    filter_upwards [(tendsto_order.1 (htail δ hδ hδπ)).2 (ε / 4) (by positivity)] with n hn
    have hbound := signed_fourierCoeff_tail_bound (K (n + 1)) (hK n) (hmass n) k δ η hη.le hnear
    have hnearBound := (mul_le_mul_of_nonneg_left (hM n) hη.le).trans hηM
    change ‖fourierCoeff (fun t => (K (n + 1) t : ℂ)) k - 1‖ < ε
    linarith
  have hunif (n : ℕ) (k : ℤ) : ‖c n k - 1‖ ≤ 2 * M :=
    (norm_signed_fourierCoeff_sub_one_le (K (n + 1)) (hK n) (hmass n) k).trans
      (mul_le_mul_of_nonneg_left (hM n) (by norm_num))
  have parseval (g : Lp ℂ 2 circleHaar) : HasSum (fun k => ‖fourierCoeff g k‖ ^ 2) (‖g‖ ^ 2) := by
    have h : HasSum (fun k => ‖fourierBasis.repr g k‖ ^ 2) (‖fourierBasis.repr g‖ ^ 2) := by
      apply_mod_cast lp.hasSum_norm ?_ (fourierBasis.repr g)
      simp
    simpa only [fourierBasis_repr, LinearIsometryEquiv.norm_map] using h
  have hseries (n : ℕ) : ‖signed_convolution_l2 (K (n + 1)) (hK n) f - f‖ ^ 2 =
      ∑' k : ℤ, ‖c n k - 1‖ ^ 2 * ‖fourierCoeff f k‖ ^ 2 := by
    rw [← (parseval (signed_convolution_l2 (K (n + 1)) (hK n) f - f)).tsum_eq]
    simp only [signed_convolution_error_coeff, c, norm_mul, mul_pow]
  have hterm (k : ℤ) : Tendsto (fun n : ℕ => ‖c n k - 1‖ ^ 2 * ‖fourierCoeff f k‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using ((hsmall k).pow 2).mul (tendsto_const_nhds (x := ‖fourierCoeff f k‖ ^ 2))
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      ‖‖c n k - 1‖ ^ 2 * ‖fourierCoeff f k‖ ^ 2‖ ≤ (2 * M) ^ 2 * ‖fourierCoeff f k‖ ^ 2 := by
    refine Eventually.of_forall fun n k => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hunif n k) 2) (sq_nonneg _)
  have hsq : Tendsto (fun n : ℕ => ‖signed_convolution_l2 (K (n + 1)) (hK n) f - f‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [hseries]
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence ((parseval f).summable.mul_left ((2 * M) ^ 2)) hterm hdom
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  change Tendsto (fun n : ℕ => Real.sqrt (‖signed_convolution_l2 (K (n + 1)) (hK n) f - f‖ ^ 2))
    atTop (𝓝 (Real.sqrt 0)) at h
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using h

/-- Math Workspace anchor: h-e86671a597f274c8

Positivity and mass normalization give a common `L¹` norm of one, and make the absolute
far-arc condition coincide with the far-arc mass condition. -/
theorem positive_kernel_l1_and_tail (K : PeriodicCircle → ℝ)
    (hpos : 0 ≤ᵐ[circleHaar] K) (hmass : (∫ t, K t ∂circleHaar) = 1) :
    (∫ t, ‖K t‖ ∂circleHaar) = 1 ∧
      ∀ δ : ℝ, circle_tail_mass (fun t => ‖K t‖) δ = circle_tail_mass K δ := by
  have h : (fun t => ‖K t‖) =ᵐ[circleHaar] K := by
    filter_upwards [hpos] with t ht
    exact Real.norm_of_nonneg ht
  refine ⟨(integral_congr_ae h).trans hmass, fun δ => ?_⟩
  unfold circle_tail_mass
  exact integral_congr_ae (ae_restrict_of_ae h)

end

end MathLibrary.FourierAndHarmonicAnalysis
