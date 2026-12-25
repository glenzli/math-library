import MathLibrary.Analysis.Darboux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Definite and improper Darboux integral examples -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace MathLibrary.Analysis

open Darboux (orientedIntegral orientedIntegral_eq_intervalIntegral_of_continuousOn)

/-- A finite improper value for a left endpoint requires Darboux integrability
on every proper positive-length truncation. -/
def HasLeftImproperIntegral (f : ℝ → ℝ) (a b L : ℝ) : Prop :=
  a < b ∧ (∀ r ∈ Ioo a b, Darboux.IntegrableOn f r b) ∧
    Tendsto (fun r ↦ orientedIntegral f r b) (𝓝[>] a) (𝓝 L)

/-- The corresponding finite improper value at a right endpoint. -/
def HasRightImproperIntegral (f : ℝ → ℝ) (a b L : ℝ) : Prop :=
  a < b ∧ (∀ r ∈ Ioo a b, Darboux.IntegrableOn f a r) ∧
    Tendsto (fun r ↦ orientedIntegral f a r) (𝓝[<] b) (𝓝 L)

/-- The improper value towards positive infinity uses every finite truncation. -/
def HasTailImproperIntegral (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  (∀ r > a, Darboux.IntegrableOn f a r) ∧
    Tendsto (fun r ↦ orientedIntegral f a r) atTop (𝓝 L)

/-- An interior singularity requires two separately finite improper values. -/
def HasInteriorImproperIntegral (f : ℝ → ℝ) (a c b L : ℝ) : Prop :=
  ∃ L₁ L₂, HasRightImproperIntegral f a c L₁ ∧ HasLeftImproperIntegral f c b L₂ ∧ L = L₁ + L₂

/-- The Gaussian integral with endpoints moving in opposite directions. -/
noncomputable def movingGaussianIntegral (x : ℝ) : ℝ :=
  orientedIntegral (fun t ↦ Real.exp (-(t ^ 2))) x (1 - x)

/-- The derivative, midpoint data, and strict decrease of the moving Gaussian integral. -/
theorem movingGaussianIntegral_properties :
    (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt movingGaussianIntegral
      (-Real.exp (-((1 - x) ^ 2)) - Real.exp (-(x ^ 2))) x) ∧
    movingGaussianIntegral (1 / 2) = 0 ∧
    deriv movingGaussianIntegral (1 / 2) = -2 * Real.exp (-1 / 4) ∧
    StrictAntiOn movingGaussianIntegral (Icc 0 1) := by
  let g (t : ℝ) := Real.exp (-(t ^ 2))
  let G (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
  have hg : Continuous g := by fun_prop
  have hG (x : ℝ) : HasDerivAt G (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hm : movingGaussianIntegral = fun x ↦ G (1 - x) - G x := by
    funext x
    dsimp only [movingGaussianIntegral, G]
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hg.continuousOn]
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable 0 x) (hg.intervalIntegrable x (1 - x))]
  have hder (x : ℝ) : HasDerivAt movingGaussianIntegral (-g (1 - x) - g x) x := by
    rw [hm]
    simpa using ((hG (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)).sub (hG x)
  refine ⟨fun x _ ↦ hder x, ?_, ?_, ?_⟩
  · rw [movingGaussianIntegral, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      Darboux.orientedIntegral_same]
  · rw [(hder (1 / 2)).deriv]
    norm_num [g]
    ring
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x _ ↦ (hder x).continuousAt.continuousWithinAt)
    intro x _
    rw [(hder x).deriv]
    linarith [Real.exp_pos (-(x ^ 2)), Real.exp_pos (-((1 - x) ^ 2))]

/-- The substitution `s = 2 - t²` reverses the endpoints and introduces a
minus sign in the transformed integrand. -/
theorem darboux_reversed_reciprocal_substitution :
    let f := fun t : ℝ ↦ (2 * t) / (2 - t ^ 2)
    orientedIntegral f 0 1 = -orientedIntegral (fun s ↦ s⁻¹) 2 1 ∧
      orientedIntegral f 0 1 = Real.log 2 := by
  intro f
  let φ (t : ℝ) := 2 - t ^ 2
  have hd (t : ℝ) : HasDerivAt φ (-(2 * t)) t := by
    simpa [φ] using (hasDerivAt_pow 2 t).const_sub (2 : ℝ)
  have hpos (t : ℝ) (ht : t ∈ uIcc 0 1) : 0 < φ t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hp : t ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht.1 ht.2 2
    dsimp [φ]
    linarith
  have hφ : Continuous φ := by fun_prop
  have hf : ContinuousOn f (uIcc 0 1) :=
    (show ContinuousOn (fun t : ℝ ↦ 2 * t) (uIcc 0 1) by fun_prop).div hφ.continuousOn
      (fun t ht ↦ (hpos t ht).ne')
  have hInv : ContinuousOn (fun s : ℝ ↦ s⁻¹) (uIcc 2 1) := by
    apply continuousOn_id.inv₀
    intro s hs
    rw [uIcc_of_ge (by norm_num : (1 : ℝ) ≤ 2)] at hs
    exact (zero_lt_one.trans_le hs.1).ne'
  have himage : ContinuousOn (fun s : ℝ ↦ s⁻¹) (φ '' uIcc 0 1) := by
    apply continuousOn_id.inv₀
    rintro s ⟨t, ht, rfl⟩
    exact (hpos t ht).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' (fun t _ ↦ hd t)
    (by fun_prop) himage
  have hpoint (t : ℝ) : (φ t)⁻¹ * -(2 * t) = -(f t) := by dsimp [f]; rw [div_eq_mul_inv]; ring
  have hraw : (∫ t in (0 : ℝ)..1, -(f t)) = ∫ s : ℝ in 2..1, s⁻¹ := by
    have hφ0 : φ 0 = 2 := by norm_num [φ]
    have hφ1 : φ 1 = 1 := by norm_num [φ]
    simpa only [Function.comp_apply, hpoint, hφ0, hφ1] using hsub
  have hfirst : orientedIntegral f 0 1 = -orientedIntegral (fun s ↦ s⁻¹) 2 1 := by
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hf,
      orientedIntegral_eq_intervalIntegral_of_continuousOn hInv]
    simpa only [intervalIntegral.integral_neg, neg_neg] using congrArg Neg.neg hraw
  refine ⟨hfirst, ?_⟩
  rw [hfirst, Darboux.orientedIntegral_symm, neg_neg,
    orientedIntegral_eq_intervalIntegral_of_continuousOn (by simpa only [uIcc_comm] using hInv),
    integral_inv_of_pos zero_lt_one (by norm_num : (0 : ℝ) < 2), div_one]

/-- Integration by parts with the logarithm as the differentiated factor. -/
theorem darboux_integral_mul_log_one_exp :
    orientedIntegral (fun t ↦ t * Real.log t) 1 (Real.exp 1) = (Real.exp 1 ^ 2 + 1) / 4 := by
  let e := Real.exp 1
  have he : (1 : ℝ) ≤ e := Real.one_le_exp_iff.mpr zero_le_one
  have hpos (t : ℝ) (ht : t ∈ uIcc 1 e) : 0 < t := by
    rw [uIcc_of_le he] at ht
    exact zero_lt_one.trans_le ht.1
  have hlog : ContinuousOn Real.log (uIcc 1 e) :=
    continuousOn_id.log (fun x hx ↦ (hpos x hx).ne')
  have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc 1 e) :=
    continuousOn_id.inv₀ (fun x hx ↦ (hpos x hx).ne')
  have hquad : Continuous (fun t : ℝ ↦ t ^ 2 / 2) := by fun_prop
  have hlog' (x : ℝ) (hx : x ∈ Ioo (min 1 e) (max 1 e)) : HasDerivAt Real.log x⁻¹ x :=
    Real.hasDerivAt_log (hpos x (uIoo_subset_uIcc_self hx)).ne'
  have hquad' (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1
    norm_num
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hlog hquad.continuousOn
    hlog' (fun x _ ↦ hquad' x) hinv.intervalIntegrable (continuous_id.intervalIntegrable 1 e)
  have hcancel :
      (∫ t in (1 : ℝ)..e, t⁻¹ * (t ^ 2 / 2)) = ∫ t in 1..e, t / 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    field_simp [(hpos t ht).ne']
  have hhalf : (∫ t in (1 : ℝ)..e, t / 2) = (e ^ 2 - 1) / 4 := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  have hw : ContinuousOn (fun t ↦ t * Real.log t) (uIcc 1 e) := continuousOn_id.mul hlog
  change orientedIntegral (fun t ↦ t * Real.log t) 1 e = (e ^ 2 + 1) / 4
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hw,
    show (fun t : ℝ ↦ t * Real.log t) = (fun t ↦ Real.log t * t) by funext t; ring,
    h, hcancel, hhalf, Real.log_one, show Real.log e = 1 from Real.log_exp 1]
  ring

private theorem int_exp_square_derivative (a b : ℝ) :
    (∫ t in a..b, 2 * t * Real.exp (t ^ 2)) = Real.exp (b ^ 2) - Real.exp (a ^ 2) := by
  have hder (t : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b) (g := Real.exp)
    (fun t _ ↦ hder t) (by fun_prop) Real.continuous_exp.continuousOn
  rw [integral_exp] at h
  simpa only [Function.comp_apply, mul_comm (Real.exp _)] using h

/-- Substitution by the square for the signed derivative, and separate
substitutions on either side of zero for its absolute value. -/
theorem darboux_integrals_exp_square_signed_and_abs :
    orientedIntegral (fun t ↦ 2 * t * Real.exp (t ^ 2)) (-1) 2 = Real.exp 4 - Real.exp 1 ∧
    orientedIntegral (fun t ↦ 2 * |t| * Real.exp (t ^ 2)) (-1) 2 =
      Real.exp 1 + Real.exp 4 - 2 := by
  have hg : Continuous (fun t : ℝ ↦ 2 * |t| * Real.exp (t ^ 2)) := by fun_prop
  constructor
  · rw [orientedIntegral_eq_intervalIntegral_of_continuousOn (by fun_prop),
      int_exp_square_derivative]
    norm_num
  · rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hg.continuousOn,
      ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-1) 0)
        (hg.intervalIntegrable 0 2)]
    have hleft : (∫ t : ℝ in (-1)..0, 2 * |t| * Real.exp (t ^ 2)) =
        -(∫ t : ℝ in (-1)..0, 2 * t * Real.exp (t ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
      change 2 * |t| * Real.exp (t ^ 2) = -(2 * t * Real.exp (t ^ 2))
      rw [abs_of_nonpos ht.2]
      ring
    have hright : (∫ t : ℝ in 0..2, 2 * |t| * Real.exp (t ^ 2)) =
        ∫ t : ℝ in 0..2, 2 * t * Real.exp (t ^ 2) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at ht
      change 2 * |t| * Real.exp (t ^ 2) = 2 * t * Real.exp (t ^ 2)
      rw [abs_of_nonneg ht.1]
    rw [hleft, hright, int_exp_square_derivative, int_exp_square_derivative]
    norm_num
    ring

private theorem eventually_positive_truncation :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with r h0 h1
  exact ⟨h0, h1⟩

private theorem positive_truncation_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ uIcc r 1) : 0 < t := by
  rw [uIcc_of_le hr.2.le] at ht
  exact hr.1.trans_le ht.1

private theorem integral_inv_positive_truncation {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    orientedIntegral (fun t ↦ t⁻¹) r 1 = -Real.log r := by
  have hc : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc r 1) :=
    continuousOn_id.inv₀ (fun _ ht ↦ (positive_truncation_pos hr ht).ne')
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hc,
    integral_inv_of_pos hr.1 zero_lt_one, Real.log_div one_ne_zero hr.1.ne', Real.log_one, zero_sub]

private theorem inv_positive_truncations_tendsto :
    Tendsto (fun r ↦ orientedIntegral (fun t ↦ t⁻¹) r 1) (𝓝[>] 0) atTop := by
  refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_positive_truncation] with r hr
  exact (integral_inv_positive_truncation hr).symm

/-- At the singular endpoint, the inverse square root has improper integral
`2`, while the reciprocal diverges to `+∞`. -/
theorem improper_reciprocal_sqrt_and_inv :
    HasLeftImproperIntegral (fun t ↦ (Real.sqrt t)⁻¹) 0 1 2 ∧
    (∀ r ∈ Ioo (0 : ℝ) 1, Darboux.IntegrableOn (fun t ↦ t⁻¹) r 1) ∧
    Tendsto (fun r ↦ orientedIntegral (fun t ↦ t⁻¹) r 1) (𝓝[>] 0) atTop := by
  have hsqrtC (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ContinuousOn (fun t ↦ (Real.sqrt t)⁻¹) (uIcc r 1) :=
    Real.continuous_sqrt.continuousOn.inv₀
      (fun _ ht ↦ (Real.sqrt_pos.mpr (positive_truncation_pos hr ht)).ne')
  have hformula (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      orientedIntegral (fun t ↦ (Real.sqrt t)⁻¹) r 1 = 2 - 2 * Real.sqrt r := by
    have hder (t : ℝ) (ht : t ∈ uIoo r 1) :
        HasDerivAt (fun x ↦ (2 : ℝ) * Real.sqrt x) (Real.sqrt t)⁻¹ t := by
      have htpos := positive_truncation_pos hr (uIoo_subset_uIcc_self ht)
      convert (Real.hasDerivAt_sqrt htpos.ne').const_mul 2 using 1
      field_simp [(Real.sqrt_pos.mpr htpos).ne']
    have h := (Darboux.orientedIntegral_eq_sub_of_continuousOn (hsqrtC r hr)
      (by fun_prop) hder).2
    simpa using h
  refine ⟨⟨zero_lt_one, ?_, ?_⟩, ?_, inv_positive_truncations_tendsto⟩
  · intro r hr
    exact Darboux.integrableOn_of_continuousOn hr.2.le
      (uIcc_of_le hr.2.le ▸ hsqrtC r hr)
  · have hh : Tendsto (fun r : ℝ ↦ 2 - 2 * Real.sqrt r) (𝓝[>] 0) (𝓝 2) := by
      simpa using (show ContinuousAt (fun r : ℝ ↦ 2 - 2 * Real.sqrt r) 0 by fun_prop).tendsto.mono_left
        nhdsWithin_le_nhds
    refine hh.congr' ?_
    filter_upwards [eventually_positive_truncation] with r hr
    exact (hformula r hr).symm
  · intro r hr
    have hc : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc r 1) :=
      continuousOn_id.inv₀ (fun _ ht ↦ (positive_truncation_pos hr ht).ne')
    exact Darboux.integrableOn_of_continuousOn hr.2.le (uIcc_of_le hr.2.le ▸ hc)

/-- The logarithm's improper integral at the left endpoint is finite. -/
theorem improper_log_zero_one : HasLeftImproperIntegral Real.log 0 1 (-1) := by
  have hcont (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : ContinuousOn Real.log (uIcc r 1) :=
    continuousOn_id.log (fun _ ht ↦ (positive_truncation_pos hr ht).ne')
  refine ⟨zero_lt_one, ?_, ?_⟩
  · intro r hr
    exact Darboux.integrableOn_of_continuousOn hr.2.le (uIcc_of_le hr.2.le ▸ hcont r hr)
  · have h : Tendsto (fun r : ℝ ↦ -(r * Real.log r) - 1 + r) (𝓝[>] 0) (𝓝 (-1)) := by
      have hc : Continuous (fun r : ℝ ↦ -(r * Real.log r) - 1 + r) :=
        (Real.continuous_mul_log.neg.sub continuous_const).add continuous_id
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    refine h.congr' ?_
    filter_upwards [eventually_positive_truncation] with r hr
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn (hcont r hr), integral_log]
    simp

/-- The reciprocal's symmetric truncations cancel, but its two improper
integrals diverge in opposite directions. -/
theorem reciprocal_symmetric_truncation_diverges :
    (∀ r ∈ Ioo (0 : ℝ) 1, orientedIntegral (fun t ↦ t⁻¹) (-1) (-r) +
      orientedIntegral (fun t ↦ t⁻¹) r 1 = 0) ∧
    Tendsto (fun r ↦ orientedIntegral (fun t ↦ t⁻¹) (-1) (-r)) (𝓝[>] 0) atBot ∧
    Tendsto (fun r ↦ orientedIntegral (fun t ↦ t⁻¹) r 1) (𝓝[>] 0) atTop ∧
    ¬ ∃ L, HasInteriorImproperIntegral (fun t ↦ t⁻¹) (-1) 0 1 L := by
  have hleft (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      orientedIntegral (fun t ↦ t⁻¹) (-1) (-r) = Real.log r := by
    have hle : (-1 : ℝ) ≤ -r := neg_le_neg hr.2.le
    have hc : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc (-1) (-r)) := by
      apply continuousOn_id.inv₀
      intro t ht
      rw [uIcc_of_le hle] at ht
      exact (ht.2.trans_lt (neg_lt_zero.mpr hr.1)).ne
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hc,
      integral_inv_of_neg (by norm_num) (neg_lt_zero.mpr hr.1)]
    simp
  refine ⟨fun r hr ↦ ?_, ?_, inv_positive_truncations_tendsto, ?_⟩
  · rw [hleft r hr, integral_inv_positive_truncation hr, add_neg_cancel]
  · refine Real.tendsto_log_nhdsGT_zero.congr' ?_
    filter_upwards [eventually_positive_truncation] with r hr
    exact (hleft r hr).symm
  · rintro ⟨L, L₁, L₂, _, hright, _⟩
    exact not_tendsto_atTop_of_tendsto_nhds hright.2.2 inv_positive_truncations_tendsto

end MathLibrary.Analysis
