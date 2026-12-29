import MathLibrary.ComplexAnalysis.Chapter7Exercises
import Mathlib.Analysis.PSeries

/-! # Convergence at the boundary and failure of extension at 2 -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Function Metric Real Set
open scoped ENNReal NNReal Topology

/-- The power series used in the solution of Exercise 7.4. -/
noncomputable def laurentBoundaryPowerSeries (w : ℂ) : ℂ :=
  ∑' k : ℕ, w ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ 2

/-- The derivative series inside the unit disk. -/
noncomputable def laurentBoundaryPowerSeriesDerivative (w : ℂ) : ℂ :=
  ∑' k : ℕ, w ^ k / ((k + 1 : ℕ) : ℂ)

/-- The actual sum of the two Laurent halves in Exercise 7.4. -/
noncomputable def laurentBoundarySum (z : ℂ) : ℂ :=
  laurentBoundaryPowerSeries (z / 2) + laurentBoundaryPowerSeries z⁻¹

private theorem laurentBoundary_term_norm (w : ℂ) (n : ℕ) :
    ‖w ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2‖ = ‖w‖ ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]

private theorem laurentBoundary_majorant_summable :
    Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
  (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))

private theorem laurentBoundary_summable {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Summable (fun n : ℕ => w ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2) := by
  refine .of_norm_bounded laurentBoundary_majorant_summable fun n => ?_
  rw [laurentBoundary_term_norm]
  gcongr
  exact pow_le_one₀ (norm_nonneg _) hw

private theorem laurentBoundary_tendsto_norm_atTop {w : ℂ} (hw : 1 < ‖w‖) :
    Tendsto (fun n : ℕ => ‖w ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2‖) atTop atTop := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 hw).comp (tendsto_add_atTop_nat 1)
  have h' : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 / ‖w‖ ^ (n + 1)) atTop
      (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall fun n => ?_⟩
    change 0 < ((n + 1 : ℕ) : ℝ) ^ 2 / ‖w‖ ^ (n + 1)
    positivity
  refine (tendsto_inv_nhdsGT_zero.comp h').congr' (Eventually.of_forall fun n => ?_)
  change (((n + 1 : ℕ) : ℝ) ^ 2 / ‖w‖ ^ (n + 1))⁻¹ =
    ‖w ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2‖
  rw [inv_div, laurentBoundary_term_norm]

/-- Math Workspace anchor: h-9f14c341ccacfe3b
Both ordinary halves converge exactly on the closed annulus `1 ≤ ‖z‖ ≤ 2`. -/
theorem laurentBoundary_convergence_iff {z : ℂ} (hz : z ≠ 0) :
    (∃ u v : ℂ,
      Tendsto (fun N => ∑ k ∈ Finset.range N, (z / 2) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ 2) atTop (𝓝 u) ∧
      Tendsto (fun N => ∑ k ∈ Finset.range N, z⁻¹ ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ 2) atTop (𝓝 v)) ↔
      1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
  have hdiv : ‖z / 2‖ = ‖z‖ / 2 := by norm_num [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hz₀ := norm_pos_iff.mpr hz
  have hbad {w : ℂ} {u : ℂ} (hw : 1 < ‖w‖)
      (hs : Tendsto (fun N => ∑ k ∈ Finset.range N, w ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ 2)
        atTop (𝓝 u)) : False := by
    have hzero := (laurentTerms_tendsto_zero hs).norm
    have hi := (laurentBoundary_tendsto_norm_atTop hw).eventually_ge_atTop 1
    have hj := hzero.eventually (Iio_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))
    obtain ⟨_, hn, hn'⟩ := (hi.and hj).exists
    exact hn'.not_ge hn
  constructor
  · rintro ⟨u, v, hu, hv⟩
    constructor
    · by_contra! h
      exact hbad (by rwa [norm_inv, one_lt_inv₀ hz₀]) hv
    · by_contra! h
      exact hbad (by rw [hdiv, one_lt_div (by norm_num : (0 : ℝ) < 2)]; exact h) hu
  · rintro ⟨h₁, h₂⟩
    refine ⟨_, _, (laurentBoundary_summable (w := z / 2) ?_).hasSum.tendsto_sum_nat,
      (laurentBoundary_summable (w := z⁻¹) ?_).hasSum.tendsto_sum_nat⟩
    · rwa [hdiv, div_le_one (by norm_num : (0 : ℝ) < 2)]
    · rwa [norm_inv, inv_le_one₀ hz₀]

/-- Both halves converge absolutely and uniformly through both boundaries. -/
theorem laurentBoundary_uniformlyOn :
    TendstoUniformlyOn
      (fun N z => ∑ k ∈ Finset.range N, ‖(z / 2) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ 2‖)
      (fun z => ∑' k : ℕ, ‖(z / 2) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ 2‖) atTop
      {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∧
    TendstoUniformlyOn
      (fun N z => ∑ k ∈ Finset.range N, ‖z⁻¹ ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ 2‖)
      (fun z => ∑' k : ℕ, ‖z⁻¹ ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ 2‖) atTop
      {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := by
  have hb (w : ℂ) (hw : ‖w‖ ≤ 1) (k : ℕ) :
      ‖w ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ 2‖ ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [laurentBoundary_term_norm]
    gcongr
    exact pow_le_one₀ (norm_nonneg _) hw
  constructor
  · apply tendstoUniformlyOn_tsum_nat laurentBoundary_majorant_summable
    intro k z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    apply hb
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one (by norm_num : (0 : ℝ) < 2)]
    exact hz.2
  · apply tendstoUniformlyOn_tsum_nat laurentBoundary_majorant_summable
    intro k z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    apply hb
    rw [norm_inv, inv_le_one₀ (zero_lt_one.trans_le hz.1)]
    exact hz.1

private theorem laurentBoundary_derivative_term_le {w : ℂ} {ρ : ℝ}
    (hw : ‖w‖ ≤ ρ) (n : ℕ) :
    ‖w ^ n / ((n + 1 : ℕ) : ℂ)‖ ≤ ρ ^ n := by
  rw [norm_div, norm_pow, Complex.norm_natCast]
  refine (div_le_self (by positivity) ?_).trans (pow_le_pow_left₀ (norm_nonneg _) hw _)
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)

private theorem laurentBoundary_derivative_summable {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ => w ^ n / ((n + 1 : ℕ) : ℂ)) :=
  .of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hw)
    (laurentBoundary_derivative_term_le le_rfl)

theorem laurentBoundaryPowerSeries_hasDerivAt {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt laurentBoundaryPowerSeries (laurentBoundaryPowerSeriesDerivative w) w := by
  obtain ⟨ρ, hwρ, hρ₁⟩ := exists_between hw
  have hr : 0 < ρ := (norm_nonneg _).trans_lt hwρ
  have hmem : w ∈ ball (0 : ℂ) ρ := by simpa [mem_ball, dist_eq_norm] using hwρ
  have hterm (k : ℕ) (z : ℂ) (_ : z ∈ ball (0 : ℂ) ρ) :
      HasDerivAt (fun x : ℂ => x ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ 2)
        (z ^ k / ((k + 1 : ℕ) : ℂ)) z := by
    have hn : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    convert ((hasDerivAt_id z).pow (k + 1)).div_const (((k + 1 : ℕ) : ℂ) ^ 2) using 1
    simp only [Nat.add_sub_cancel, id_eq, mul_one]
    field_simp
  exact hasDerivAt_tsum_of_isPreconnected (summable_geometric_of_lt_one hr.le hρ₁)
    isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected hterm
    (fun k z hz => laurentBoundary_derivative_term_le (by simpa using (mem_ball_iff_norm.mp hz).le) k)
    hmem (laurentBoundary_summable hw.le) hmem

theorem laurentBoundarySum_hasDerivAt {z : ℂ} (h₁ : 1 < ‖z‖) (h₂ : ‖z‖ < 2) :
    HasDerivAt laurentBoundarySum
      (laurentBoundaryPowerSeriesDerivative (z / 2) / 2 -
        laurentBoundaryPowerSeriesDerivative z⁻¹ / z ^ 2) z := by
  have h₁' : ‖z⁻¹‖ < 1 := by rwa [norm_inv, inv_lt_one₀ (zero_lt_one.trans h₁)]
  have h₂' : ‖z / 2‖ < 1 := by
    rwa [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_lt_one (by norm_num : (0 : ℝ) < 2)]
  have hne := norm_pos_iff.mp (zero_lt_one.trans h₁)
  have hd := ((laurentBoundaryPowerSeries_hasDerivAt h₂').comp z ((hasDerivAt_id z).div_const 2)).add
    ((laurentBoundaryPowerSeries_hasDerivAt h₁').comp z ((hasDerivAt_id z).inv hne))
  simpa [laurentBoundarySum, Function.comp_def, div_eq_mul_inv, sub_eq_add_neg, mul_comm] using hd

theorem laurentBoundarySum_holomorphic :
    DifferentiableOn ℂ laurentBoundarySum (centeredAnnulus 0 1 2) := by
  intro z hz
  have hr := mem_centeredAnnulus.mp hz
  have h₁ : 1 < ‖z‖ := by simpa using hr.1
  have h₂ : ‖z‖ < 2 := by
    exact (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp (by simpa using hr.2
      : (‖z‖₊ : ℝ≥0∞) < ((2 : ℝ≥0) : ℝ≥0∞))))
  exact (laurentBoundarySum_hasDerivAt h₁ h₂).differentiableAt.differentiableWithinAt

/-- The derivative on the real radius diverges to positive infinity as the radius approaches 1. -/
theorem laurentBoundaryPowerSeriesDerivative_real_tendsto :
    Tendsto (fun x : ℝ => (laurentBoundaryPowerSeriesDerivative x).re) (𝓝[<] 1) atTop := by
  refine tendsto_atTop.mpr fun A => ?_
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop A).exists
  let P := fun x : ℝ => ∑ k ∈ Finset.range N, x ^ k / ((k + 1 : ℕ) : ℝ)
  have hP : Continuous P := by unfold P; fun_prop
  have hP₁ : A < P 1 := by simpa [P] using hN
  have hPₑ : ∀ᶠ x in 𝓝[<] (1 : ℝ), A < P x :=
    mem_nhdsWithin_of_mem_nhds (hP.continuousAt.tendsto (Ioi_mem_nhds hP₁))
  have h₀ : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hPₑ, h₀, self_mem_nhdsWithin] with x hx hx₀ hx₁
  have hw : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_pos hx₀] using hx₁
  have hre (k : ℕ) : ((x : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)).re = x ^ k / ((k + 1 : ℕ) : ℝ) := by
    have he : (x : ℂ) ^ k / ((k + 1 : ℕ) : ℂ) = (↑(x ^ k / ((k + 1 : ℕ) : ℝ)) : ℂ) := by push_cast; rfl
    exact congrArg Complex.re he
  have hr : (laurentBoundaryPowerSeriesDerivative x).re = ∑' k : ℕ, x ^ k / ((k + 1 : ℕ) : ℝ) := by
    rw [laurentBoundaryPowerSeriesDerivative, Complex.re_tsum (laurentBoundary_derivative_summable hw)]
    exact tsum_congr hre
  have hb : Summable (fun k : ℕ => x ^ k / ((k + 1 : ℕ) : ℝ)) :=
    ((Complex.hasSum_re (laurentBoundary_derivative_summable hw).hasSum).congr_fun
      (fun k => (hre k).symm)).summable
  rw [hr]
  exact hx.le.trans (hb.sum_le_tsum _ fun k _ => by positivity)

/-- The power series admits no holomorphic extension at the positive boundary point 1. -/
private theorem laurentBoundaryPowerSeries_no_extension :
    ¬ ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
      ∀ᶠ w in 𝓝 (1 : ℂ), ‖w‖ < 1 → g w = laurentBoundaryPowerSeries w := by
  rintro ⟨g, hg, he⟩
  obtain ⟨U, hU, hUeq⟩ := Metric.eventually_nhds_iff_ball.mp he
  have hcont : ContinuousAt (deriv g) (1 : ℂ) := hg.deriv.continuousAt
  have hreal : Tendsto (fun x : ℝ => (deriv g x).re) (𝓝[<] 1) (𝓝 (deriv g 1).re) := by
    exact (Complex.continuous_re.continuousAt.tendsto.comp
      (hcont.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto)).mono_left nhdsWithin_le_nhds
  have hof : Tendsto Complex.ofReal (𝓝 (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa only [Complex.ofReal_one] using (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto
  have hrestrict : ∀ᶠ x : ℝ in 𝓝[<] 1, (x : ℂ) ∈ ball (1 : ℂ) U :=
    (hof.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds 1 hU)
  have h₀ : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have hderiv : (fun x : ℝ => (deriv g x).re) =ᶠ[𝓝[<] 1]
      (fun x : ℝ => (laurentBoundaryPowerSeriesDerivative x).re) := by
    filter_upwards [hrestrict, h₀, self_mem_nhdsWithin] with x hx hx₀ hx₁
    have hx' : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_pos hx₀] using hx₁
    have hnear : g =ᶠ[𝓝 (x : ℂ)] laurentBoundaryPowerSeries := by
      have hinside : ball (1 : ℂ) U ∩ ball (0 : ℂ) 1 ∈ 𝓝 (x : ℂ) :=
        inter_mem (isOpen_ball.mem_nhds hx) (isOpen_ball.mem_nhds (by simpa [mem_ball, dist_eq_norm] using hx'))
      filter_upwards [hinside] with w hw
      exact hUeq w hw.1 (by simpa [mem_ball, dist_eq_norm] using hw.2)
    rw [hnear.deriv_eq, (laurentBoundaryPowerSeries_hasDerivAt hx').deriv]
  have hbound := hreal.eventually (Iio_mem_nhds (lt_add_one ((deriv g 1).re)))
  have hlarge := laurentBoundaryPowerSeriesDerivative_real_tendsto.eventually_ge_atTop ((deriv g 1).re + 1)
  obtain ⟨x, hx, hx₁, hx₂⟩ := (hderiv.and (hbound.and hlarge)).exists
  change (deriv g x).re = (laurentBoundaryPowerSeriesDerivative x).re at hx
  rw [hx] at hx₁
  exact hx₁.not_ge hx₂

/-- Math Workspace anchor: h-9f14c341ccacfe3b
The actual Laurent sum cannot extend holomorphically to a neighborhood of 2. -/
theorem laurentBoundarySum_no_extension_at_two :
    ¬ ∃ g : ℂ → ℂ, AnalyticAt ℂ g 2 ∧
      ∀ᶠ z in 𝓝 (2 : ℂ), 1 < ‖z‖ → ‖z‖ < 2 → g z = laurentBoundarySum z := by
  rintro ⟨g, hg, he⟩
  let G := fun w : ℂ => g (2 * w) - laurentBoundaryPowerSeries (2 * w)⁻¹
  have hP : AnalyticAt ℂ laurentBoundaryPowerSeries ((2 : ℂ)⁻¹) := by
    have hd : DifferentiableOn ℂ laurentBoundaryPowerSeries (ball 0 1) := fun z hz =>
      (laurentBoundaryPowerSeries_hasDerivAt
        (show ‖z‖ < 1 by simpa [mem_ball, dist_eq_norm] using hz)).differentiableAt.differentiableWithinAt
    apply hd.analyticAt (isOpen_ball.mem_nhds ?_)
    rw [mem_ball, dist_eq_norm, sub_zero, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num]
    norm_num
  have h₂ : AnalyticAt ℂ (fun w : ℂ => 2 * w) 1 := analyticAt_const.mul analyticAt_id
  have hG : AnalyticAt ℂ G 1 := by
    have hg' : AnalyticAt ℂ g ((fun w : ℂ => 2 * w) 1) := by simpa using hg
    have hP' : AnalyticAt ℂ laurentBoundaryPowerSeries ((fun w : ℂ => (2 * w)⁻¹) 1) := by simpa using hP
    have hinv : AnalyticAt ℂ (fun w : ℂ => (2 * w)⁻¹) 1 := h₂.inv (by norm_num)
    have hleft : AnalyticAt ℂ (fun w : ℂ => g (2 * w)) 1 := hg'.comp h₂
    have hright : AnalyticAt ℂ (fun w : ℂ => laurentBoundaryPowerSeries (2 * w)⁻¹) 1 :=
      AnalyticAt.comp (g := laurentBoundaryPowerSeries) (f := fun w : ℂ => (2 * w)⁻¹) hP' hinv
    exact hleft.sub hright
  apply laurentBoundaryPowerSeries_no_extension
  refine ⟨G, hG, ?_⟩
  have hm : Tendsto (fun w : ℂ => 2 * w) (𝓝 1) (𝓝 2) := by simpa using h₂.continuousAt.tendsto
  have hnear : ∀ᶠ w : ℂ in 𝓝 1, 1 < ‖2 * w‖ := hm ((isOpen_lt continuous_const continuous_norm).mem_nhds
    (show 1 < ‖(2 : ℂ)‖ by norm_num [show ‖(2 : ℂ)‖ = 2 by norm_num]))
  filter_upwards [hm.eventually he, hnear] with w hge hw₁ hw₂
  have h₂' : ‖2 * w‖ < 2 := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    nlinarith
  have hcancel : (2 : ℂ) * w / 2 = w := mul_div_cancel_left₀ _ (by norm_num)
  simp [G, hge hw₁ h₂', laurentBoundarySum, hcancel]

end MathLibrary.ComplexAnalysis
