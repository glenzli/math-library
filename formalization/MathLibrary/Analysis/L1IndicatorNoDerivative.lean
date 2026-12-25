import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# A Lipschitz curve in `L¹(0,1)` with no derivative

The forward quotient of `t ↦ 𝟙_(0,t)` is the class of `h⁻¹ 𝟙_(t,t+h)`.
Its distance from the quotient of half that step is always one.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathLibrary.Analysis.L1Indicator

/-- Lebesgue measure on the open unit interval, represented on `ℝ`. -/
noncomputable abbrev intervalMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

/-- The actual space of integrable scalar functions on `(0,1)` modulo a.e. equality. -/
noncomputable abbrev Space := Lp ℝ 1 intervalMeasure

private theorem intervalMeasure_univ : intervalMeasure univ = 1 := by
  simp [intervalMeasure, Real.volume_Ioo]

private theorem intervalMeasure_ne_top (s : Set ℝ) : intervalMeasure s ≠ ∞ :=
  ne_top_of_le_ne_top (by simp) (measure_mono (subset_univ s))

/-- The `L¹(0,1)` class of the function equal to `c` on `(a,b)` and zero elsewhere. -/
noncomputable def intervalStep (a b c : ℝ) : Space :=
  indicatorConstLp 1 measurableSet_Ioo (intervalMeasure_ne_top (Ioo a b)) c

/-- The textbook curve on the open unit interval. -/
noncomputable def curve (t : ℝ) : Space := intervalStep 0 t 1

theorem intervalStep_ae (a b c : ℝ) :
    (intervalStep a b c : ℝ → ℝ) =ᵐ[intervalMeasure] (Ioo a b).indicator (fun _ => c) :=
  indicatorConstLp_coeFn

private theorem intervalStep_norm {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (c : ℝ) :
    ‖intervalStep a b c‖ = ‖c‖ * (b - a) := by
  rw [intervalStep, norm_indicatorConstLp (by simp : (1 : ℝ≥0∞) ≠ 0) (by simp : (1 : ℝ≥0∞) ≠ ∞)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, measureReal_def]
  have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha hb
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub,
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Subtraction of the nested interval indicators gives the open intervening interval.
The common endpoint is a null set for the restricted Lebesgue measure. -/
theorem curve_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    curve b - curve a = intervalStep a b 1 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (curve b) (curve a), intervalStep_ae 0 b 1,
    intervalStep_ae 0 a 1, intervalStep_ae a b 1, intervalMeasure.ae_ne a]
    with x hSub hB hA hI hNe
  change curve b x = _ at hB
  change curve a x = _ at hA
  rw [hSub, Pi.sub_apply, hB, hA, hI]
  rcases lt_or_gt_of_ne hNe with hxa | hax
  · by_cases h0 : 0 < x
    · simp [mem_Ioo, h0, hxa, hxa.trans_le hab, not_lt_of_ge hxa.le]
    · simp [mem_Ioo, h0, not_lt_of_ge hxa.le]
  · by_cases hxb : x < b
    · simp [mem_Ioo, ha.trans hax, hax, hxb, not_lt_of_ge hax.le]
    · simp [mem_Ioo, hxb, not_lt_of_ge hax.le]

/-- The curve preserves the distance of any two parameters in `(0,1)`. -/
theorem curve_dist {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    dist (curve a) (curve b) = |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm, abs_sub_comm]
    exact this hb ha (le_of_not_ge hab)
  rw [dist_comm, dist_eq_norm, curve_sub ha.1 hab, intervalStep_norm ha.1.le hb.2.le hab]
  simp [abs_of_nonpos (sub_nonpos.mpr hab)]

theorem curve_lipschitz : LipschitzOnWith 1 curve (Ioo 0 1) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun a ha b hb => ?_
  simp [curve_dist ha hb, Real.dist_eq]

/-- Each positive forward quotient is the actual class of the scaled indicator. -/
theorem curve_forward_quotient {t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    h⁻¹ • (curve (t + h) - curve t) = intervalStep t (t + h) h⁻¹ := by
  rw [curve_sub ht (le_add_of_nonneg_right hh.le)]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul h⁻¹ (intervalStep t (t + h) 1),
    intervalStep_ae t (t + h) 1, intervalStep_ae t (t + h) h⁻¹] with x hSmul hOne hInv
  rw [hSmul, Pi.smul_apply, hOne, hInv, smul_eq_mul]
  by_cases hx : x ∈ Ioo t (t + h) <;> simp [hx]

/-- The norm of the difference of the two positive quotients is exactly one. -/
theorem curve_half_step_norm {t h : ℝ} (ht : t ∈ Ioo 0 1) (hh : 0 < h) (hUpper : h < 1 - t) :
    ‖h⁻¹ • (curve (t + h) - curve t) - (h / 2)⁻¹ • (curve (t + h / 2) - curve t)‖ = 1 := by
  rw [curve_forward_quotient ht.1 hh, curve_forward_quotient ht.1 (half_pos hh)]
  let f := intervalStep t (t + h) h⁻¹
  let g := intervalStep t (t + h / 2) (h / 2)⁻¹
  change ‖f - g‖ = 1
  have hNorm : ∀ᵐ x ∂intervalMeasure, ‖(f - g) x‖ = ‖f x‖ := by
    filter_upwards [Lp.coeFn_sub f g, intervalStep_ae t (t + h) h⁻¹,
      intervalStep_ae t (t + h / 2) (h / 2)⁻¹] with x hSub hf hg
    change f x = _ at hf
    change g x = _ at hg
    rw [hSub, Pi.sub_apply, hf, hg]
    by_cases hHalf : x ∈ Ioo t (t + h / 2)
    · have hWhole : x ∈ Ioo t (t + h) := ⟨hHalf.1, hHalf.2.trans (by linarith)⟩
      have hInv : h⁻¹ - (h / 2)⁻¹ = -(h⁻¹) := by
        field_simp [hh.ne']
        ring
      rw [indicator_of_mem hWhole, indicator_of_mem hHalf, hInv, norm_neg]
    · simp [hHalf]
  calc
    ‖f - g‖ = ‖f‖ := by rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae hNorm]
    _ = 1 := by
      change ‖intervalStep t (t + h) h⁻¹‖ = 1
      rw [intervalStep_norm ht.1.le (by linarith) (le_add_of_nonneg_right hh.le),
        add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), inv_mul_cancel₀ hh.ne']

/-- Even the right-hand quotient has no limit in `L¹(0,1)`. -/
theorem curve_no_right_limit {t : ℝ} (ht : t ∈ Ioo 0 1) (v : Space) :
    ¬ Tendsto (fun h : ℝ => h⁻¹ • (curve (t + h) - curve t)) (𝓝[>] 0) (𝓝 v) := by
  intro hV
  have hHalf : Tendsto (fun h : ℝ => h / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hC : ContinuousAt (fun h : ℝ => h / 2) 0 := continuousAt_id.div_const 2
      simpa only [zero_div] using hC.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun h (hh : h ∈ Ioi (0 : ℝ)) =>
        mem_Ioi.mpr (half_pos (mem_Ioi.mp hh))
  have hSmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 - t :=
    (gt_mem_nhds (sub_pos.mpr ht.2)).filter_mono nhdsWithin_le_nhds
  have hDist := hV.dist (hV.comp hHalf)
  have hOne : (fun h : ℝ => dist (h⁻¹ • (curve (t + h) - curve t))
      ((h / 2)⁻¹ • (curve (t + h / 2) - curve t))) =ᶠ[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin, hSmall] with h hh hUpper
    rw [dist_eq_norm, curve_half_step_norm ht hh hUpper]
  have hZero : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [dist_self] using hDist.congr' hOne
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hZero)

theorem curve_not_differentiableWithinAt {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ¬ DifferentiableWithinAt ℝ curve (Ioo 0 1) t := by
  intro h
  have hAt := h.differentiableAt (Ioo_mem_nhds ht.1 ht.2)
  exact curve_no_right_limit ht _ hAt.hasDerivAt.tendsto_slope_zero_right

/-- Even a local real-parameter extension cannot have an `L¹`-valued derivative. -/
theorem curve_no_differentiable_extension {F : ℝ → Space} {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hEq : F =ᶠ[𝓝 t] curve) : ¬ DifferentiableAt ℝ F t := by
  intro hF
  exact curve_not_differentiableWithinAt ht
    (hF.congr_of_eventuallyEq hEq.symm).differentiableWithinAt

/-- The actual codomain is infinite dimensional. Finite dimensionality would
allow Rademacher's theorem on a set of positive measure. -/
theorem space_not_finiteDimensional : ¬ FiniteDimensional ℝ Space := by
  intro hFinite
  letI : FiniteDimensional ℝ Space := hFinite
  have hDiff := curve_lipschitz.ae_differentiableWithinAt (μ := volume) measurableSet_Ioo
  have hMem : ∀ᵐ t ∂intervalMeasure, t ∈ Ioo 0 1 := ae_restrict_mem measurableSet_Ioo
  have hNZ : intervalMeasure ≠ 0 :=
    Measure.measure_univ_ne_zero.mp (by rw [intervalMeasure_univ]; exact one_ne_zero)
  letI : (ae intervalMeasure).NeBot := ae_neBot.mpr hNZ
  obtain ⟨t, ht, hd⟩ := (hMem.and hDiff).exists
  exact curve_not_differentiableWithinAt ht hd

end MathLibrary.Analysis.L1Indicator
