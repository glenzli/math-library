import MathLibrary.GeometricMeasureTheory.FractionalCutoffTail.FractionalCutoffTail
import Mathlib.MeasureTheory.Integral.PeakFunction

/-! # The true radial average of the directional translation difference -/

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

/-- The actual (L^1) difference per unit translation length on a positive ray. -/
noncomputable def fractionalDirectionalQuotient {m : ℕ}
    (u : 𝔼[m + 1] → ℝ) (θ : 𝕊[m]) (r : ℝ) : ℝ :=
  fractionalTranslationL1 u (r • (θ : 𝔼[m + 1])) / r

/-- The normalized radial integrand in real variables. -/
noncomputable def fractionalDirectionRadialIntegrand {m : ℕ}
    (u : 𝔼[m + 1] → ℝ) (s : ℝ) (θ : 𝕊[m]) (r : ℝ) : ℝ :=
  (1 - s) * (fractionalTranslationL1 u (r • (θ : 𝔼[m + 1])) * r ^ (-1 - s))

/-- The normalized radial integral on the given range of scales in one direction. -/
noncomputable def fractionalDirectionRadialIntegral {m : ℕ}
    (u : 𝔼[m + 1] → ℝ) (A : Set ℝ) (s : ℝ) (θ : 𝕊[m]) : ℝ :=
  ∫ r in A, fractionalDirectionRadialIntegrand u s θ r

private theorem measurable_real_power (a : ℝ) : Measurable (fun r : ℝ => r ^ a) :=
  measurable_of_continuousOn_compl_singleton 0
    (continuousOn_id.rpow_const (fun _ hr => Or.inl hr))

private theorem measurable_directional_shift (m : ℕ) :
    Measurable (fun p : 𝕊[m] × ℝ => p.2 • (p.1 : 𝔼[m + 1])) :=
  measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)

theorem measurable_fractional_directional_quotient {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) (θ : 𝕊[m]) : Measurable (fractionalDirectionalQuotient u θ) :=
  ((measurable_fractional_translation_l1 hu).comp (measurable_id.smul measurable_const)).div measurable_id

theorem measurable_fractional_direction_radial_integrand {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) (s : ℝ) :
    Measurable (fun p : 𝕊[m] × ℝ => fractionalDirectionRadialIntegrand u s p.1 p.2) :=
  measurable_const.mul (((measurable_fractional_translation_l1 hu).comp
    (measurable_directional_shift m)).mul ((measurable_real_power _).comp measurable_snd))

theorem measurable_fractional_direction_radial_section {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) (s : ℝ) (θ : 𝕊[m]) :
    Measurable (fractionalDirectionRadialIntegrand u s θ) :=
  Measurable.of_uncurry_left (f := fractionalDirectionRadialIntegrand u s) (x := θ)
    (measurable_fractional_direction_radial_integrand hu s)

theorem measurable_fractional_direction_radial_integral {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) (A : Set ℝ) (s : ℝ) :
    Measurable (fractionalDirectionRadialIntegral u A s) :=
  ((measurable_fractional_direction_radial_integrand hu s).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict A)).measurable

theorem fractional_direction_radial_eq_quotient {m : ℕ}
    (u : 𝔼[m + 1] → ℝ) (s : ℝ) (θ : 𝕊[m]) {r : ℝ} (hr : 0 < r) :
    fractionalDirectionRadialIntegrand u s θ r =
      ((1 - s) * r ^ (-s)) * fractionalDirectionalQuotient u θ r := by
  rw [fractionalDirectionRadialIntegrand, fractionalDirectionalQuotient,
    show (-1 - s : ℝ) = -1 + (-s) by ring, Real.rpow_add hr, Real.rpow_neg_one, div_eq_mul_inv]
  ring

private theorem directional_quotient_nonneg {m : ℕ}
    (u : 𝔼[m + 1] → ℝ) (θ : 𝕊[m]) {r : ℝ} (hr : 0 < r) :
    0 ≤ fractionalDirectionalQuotient u θ r :=
  div_nonneg (fractional_translation_l1_nonneg _ _) hr.le

private theorem directional_quotient_integrable_near {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) (θ : 𝕊[m]) {C : ℝ}
    (hBound : ∀ r ∈ Ioo (0 : ℝ) 1, fractionalDirectionalQuotient u θ r ≤ C) :
    IntegrableOn (fractionalDirectionalQuotient u θ) (Ioo 0 1) :=
  (integrableOn_const (C := C) measure_Ioo_lt_top.ne).mono'
    (measurable_fractional_directional_quotient hu θ).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun _ hr => by
      rw [Real.norm_of_nonneg (directional_quotient_nonneg u θ hr.1)]
      exact hBound _ hr))

/-- Uniform control of the actual quotient bounds the whole normalized
short-scale direction integral, which is integrable for exponents below one. -/
theorem fractional_direction_radial_near_control {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) (θ : 𝕊[m]) {C s : ℝ} (hs : s < 1)
    (hBound : ∀ r ∈ Ioo (0 : ℝ) 1, fractionalDirectionalQuotient u θ r ≤ C) :
    IntegrableOn (fractionalDirectionRadialIntegrand u s θ) (Ioo 0 1) ∧
      0 ≤ fractionalDirectionRadialIntegral u (Ioo 0 1) s θ ∧
      fractionalDirectionRadialIntegral u (Ioo 0 1) s θ ≤ C := by
  let φ (r : ℝ) := (1 - s) * r ^ (-s)
  have hφBase : IntegrableOn (fun r : ℝ => r ^ (-s)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -s) (zero_lt_one' ℝ)).mpr (by linarith only [hs])
  have hφ : IntegrableOn φ (Ioo 0 1) := hφBase.const_mul (1 - s)
  have hφnn (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ φ r :=
    mul_nonneg (sub_nonneg.mpr hs.le) (Real.rpow_nonneg hr.1.le _)
  have hFactor (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      fractionalDirectionRadialIntegrand u s θ r = φ r * fractionalDirectionalQuotient u θ r :=
    fractional_direction_radial_eq_quotient u s θ hr.1
  have hFnn (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ fractionalDirectionRadialIntegrand u s θ r := by
    rw [hFactor r hr]
    exact mul_nonneg (hφnn r hr) (directional_quotient_nonneg u θ hr.1)
  have hFle (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      fractionalDirectionRadialIntegrand u s θ r ≤ C * φ r :=
    calc
      _ = φ r * fractionalDirectionalQuotient u θ r := hFactor r hr
      _ ≤ φ r * C := mul_le_mul_of_nonneg_left (hBound r hr) (hφnn r hr)
      _ = _ := mul_comm _ _
  have hFD := measurable_fractional_direction_radial_section hu s θ
  have hDom : IntegrableOn (fun r => C * φ r) (Ioo 0 1) := hφ.const_mul C
  have hNorm : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioo 0 1),
      ‖fractionalDirectionRadialIntegrand u s θ r‖ ≤ C * φ r :=
    ae_restrict_of_forall_mem measurableSet_Ioo (fun r hr => by
      rw [Real.norm_of_nonneg (hFnn r hr)]
      exact hFle r hr)
  have hInt : IntegrableOn (fractionalDirectionRadialIntegrand u s θ) (Ioo 0 1) :=
    Integrable.mono' hDom hFD.aestronglyMeasurable hNorm
  have hMass : (∫ r in Ioo 0 1, φ r) = 1 := by
    simpa only [φ, integral_const_mul, Real.one_rpow] using fractional_small_scale_mass_eq (R := 1) zero_lt_one hs
  refine ⟨hInt, ?_, ?_⟩
  · unfold fractionalDirectionRadialIntegral
    exact setIntegral_nonneg measurableSet_Ioo hFnn
  · unfold fractionalDirectionRadialIntegral
    calc
      _ ≤ ∫ r in Ioo 0 1, C * φ r :=
        setIntegral_mono_on hInt hDom measurableSet_Ioo hFle
      _ = _ := by rw [integral_const_mul, hMass, mul_one]

private theorem fractional_near_kernel_uniform_vanish {U : Set ℝ} (hU : IsOpen U) (h0 : 0 ∈ U) :
    TendstoUniformlyOn (fun s r : ℝ => (1 - s) * r ^ (-s)) 0 (𝓝[<] (1 : ℝ)) ((Ioo 0 1) \ U) := by
  obtain ⟨η, hη, hBall⟩ := Metric.isOpen_iff.mp hU 0 h0
  have hCont : ContinuousAt (fun s : ℝ => (1 - s) * η⁻¹) 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).continuousAt
  have hMajorant : Tendsto (fun s : ℝ => (1 - s) * η⁻¹) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [sub_self, zero_mul] using hCont.tendsto.mono_left nhdsWithin_le_nhds
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ), (tendsto_order.1 hMajorant).2 ε hε] with s hs hClose
  intro r hr
  have hrη : η ≤ r := by
    by_contra! hlt
    apply hr.2
    apply hBall
    simpa only [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hr.1.1] using hlt
  have hOne : r ^ (-s) ≤ η⁻¹ := by
    calc
      _ ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr.1.1 hr.1.2.le (by linarith only [hs.2])
      _ ≤ _ := by rw [Real.rpow_neg_one]; exact (inv_le_inv₀ hr.1.1 hη).mpr hrη
  rw [Pi.zero_apply, dist_zero_left,
    Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.2.le) (Real.rpow_nonneg hr.1.1.le _))]
  exact (mul_le_mul_of_nonneg_left hOne (sub_nonneg.mpr hs.2.le)).trans_lt hClose

/-- The fixed-direction radial average tends to the actual right limit of
the difference quotient. The peak kernel uses the true small-scale mass. -/
theorem tendsto_fractional_direction_radial_near {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) (θ : 𝕊[m]) {C V : ℝ}
    (hBound : ∀ r ∈ Ioo (0 : ℝ) 1, fractionalDirectionalQuotient u θ r ≤ C)
    (hLimit : Tendsto (fractionalDirectionalQuotient u θ) (𝓝[>] (0 : ℝ)) (𝓝 V)) :
    Tendsto (fun s => fractionalDirectionRadialIntegral u (Ioo 0 1) s θ) (𝓝[<] (1 : ℝ)) (𝓝 V) := by
  have hMass : Tendsto (fun s : ℝ => ∫ r in Ioo 0 1, (1 - s) * r ^ (-s))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa only [integral_const_mul] using tendsto_fractional_small_scale_mass zero_lt_one
  have hPeak := tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto
    (μ := volume) (φ := fun s r : ℝ => (1 - s) * r ^ (-s)) (s := Ioo 0 1) (t := Ioo 0 1) (x₀ := 0)
    measurableSet_Ioo measurableSet_Ioo (Subset.rfl) self_mem_nhdsWithin measure_Ioo_lt_top.ne
    (by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs r hr
      exact mul_nonneg (sub_nonneg.mpr hs.2.le) (Real.rpow_nonneg hr.1.le _))
    (fun _ hU h0 => fractional_near_kernel_uniform_vanish hU h0)
    hMass
    (Eventually.of_forall (fun _ => (measurable_const.mul (measurable_real_power _)).aestronglyMeasurable))
    (directional_quotient_integrable_near hu θ hBound)
    (hLimit.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self))
  apply hPeak.congr'
  exact Eventually.of_forall (fun s => by
    unfold fractionalDirectionRadialIntegral
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    change ((1 - s) * r ^ (-s)) • fractionalDirectionalQuotient u θ r = _
    rw [smul_eq_mul, fractional_direction_radial_eq_quotient u s θ hr.1])

end MathLibrary.GeometricMeasureTheory
