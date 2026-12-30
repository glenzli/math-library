import MathLibrary.ComplexAnalysis.Chapter6Singularities
import MathLibrary.ComplexAnalysis.Chapter5ZeroExamples
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Explicit removals, an inverse square pole, and a growth criterion -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Set
open scoped ENNReal Topology

/-- Math Workspace anchor: h-159ca77590e45c8f
The entire extension of the sine quotient. -/
noncomputable def sineQuotientExtension : ℂ → ℂ := dslope Complex.sin 0

/-- Math Workspace anchor: h-159ca77590e45c8f -/
theorem sineQuotientExtension_off_zero {z : ℂ} (hz : z ≠ 0) : sineQuotientExtension z = Complex.sin z / z := by
  rw [sineQuotientExtension, dslope_of_ne Complex.sin hz, slope_fun_def_field]
  simp

/-- Math Workspace anchor: h-159ca77590e45c8f -/
theorem sineQuotientExtension_at_zero : sineQuotientExtension 0 = 1 := by
  rw [sineQuotientExtension, dslope_same, Complex.deriv_sin, Complex.cos_zero]

/-- Math Workspace anchor: h-159ca77590e45c8f -/
theorem sineQuotientExtension_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => (-1) ^ n * z ^ (2 * n) / ((2 * n + 1).factorial : ℂ)) (sineQuotientExtension z) := by
  by_cases hz : z = 0
  · subst z
    rw [sineQuotientExtension_at_zero]
    have hsum := hasSum_single (f := fun n : ℕ => (-1) ^ n * (0 : ℂ) ^ (2 * n) /
      ((2 * n + 1).factorial : ℂ)) 0 fun n hn => by
        simp only [zero_pow (show 2 * n ≠ 0 by omega), mul_zero, zero_div]
    simpa using hsum
  · rw [sineQuotientExtension_off_zero hz]
    apply ((Complex.hasSum_sin z).div_const z).congr_fun
    intro n
    rw [pow_succ]
    field_simp

/-- Math Workspace anchor: h-159ca77590e45c8f -/
theorem sineQuotient_removable {R : ℝ} (hR : 0 < R) :
    DifferentiableOn ℂ (fun z : ℂ => Complex.sin z / z) ({0}ᶜ : Set ℂ) ∧
      Differentiable ℂ sineQuotientExtension ∧
      HolomorphicExtensionInDisk (fun z => Complex.sin z / z) sineQuotientExtension 0 R := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => Complex.sin z / z) ({0}ᶜ : Set ℂ) :=
    Complex.differentiable_sin.differentiableOn.div differentiableOn_id fun _ hz => hz
  have hF : Differentiable ℂ sineQuotientExtension := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (univ_mem : (univ : Set ℂ) ∈ 𝓝 0)).mpr
      Complex.differentiable_sin.differentiableOn)
  exact ⟨hdiff, hF, R, ⟨hR, le_rfl⟩, hF.differentiableOn, fun _ hz => sineQuotientExtension_off_zero hz.2⟩

/-- Math Workspace anchor: h-31b8a896920641b0 -/
theorem inverseSquare_poleOrder {R : ℝ} (hR : 0 < R) :
    DifferentiableOn ℂ (fun z : ℂ => 1 / z ^ 2) (puncturedDisk 0 R) ∧
      PoleOrderInDisk (fun z : ℂ => 1 / z ^ 2) 0 R 2 ∧
      (∀ z : ℂ, ‖1 / z ^ 2‖ = 1 / ‖z‖ ^ 2) ∧
      Tendsto (fun z : ℂ => ‖1 / z ^ 2‖) (𝓝[≠] 0) atTop := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => 1 / z ^ 2) (puncturedDisk 0 R) :=
    (differentiableOn_const (1 : ℂ)).div (differentiable_id.pow 2).differentiableOn
    (fun _ hz => pow_ne_zero 2 hz.2)
  have hp : PoleOrderInDisk (fun z : ℂ => 1 / z ^ 2) 0 R 2 := by
    refine ⟨by decide, R, ⟨hR, le_rfl⟩, fun _ => 1, differentiableOn_const 1, one_ne_zero, fun z _ => ?_⟩
    simp only [sub_zero, mul_one, one_div, zpow_neg, zpow_natCast]
  exact ⟨hdiff, hp, fun z => by simp [norm_pow], hp.tendsto_norm_atTop⟩

/-- Math Workspace anchor: h-e9df53db94d1a6e6
The extension from the paired answer is the exponential series shifted by two coefficients. -/
noncomputable def exponentialQuadraticExtension : ℂ → ℂ :=
  centeredSeriesTail 0 (fun n => (n.factorial : ℂ)⁻¹) 2

/-- Math Workspace anchor: h-e9df53db94d1a6e6 -/
theorem exponentialQuadraticExtension_hasSum (z : ℂ) :
    HasSum (fun k : ℕ => z ^ k / ((k + 2).factorial : ℂ)) (exponentialQuadraticExtension z) := by
  simpa [exponentialQuadraticExtension, div_eq_mul_inv, mul_comm] using
    centeredSeriesTail_hasSum complexExp_scalarPowerSeries (show z ∈ eball (0 : ℂ) ∞ by simp) 2

/-- Math Workspace anchor: h-e9df53db94d1a6e6 -/
theorem exponentialQuadraticExtension_spec {R : ℝ} (hR : 0 < R) :
    Differentiable ℂ exponentialQuadraticExtension ∧
      HolomorphicExtensionInDisk (fun z : ℂ => (Complex.exp z - 1 - z) / z ^ 2) exponentialQuadraticExtension 0 R ∧
      exponentialQuadraticExtension 0 = 1 / 2 ∧ deriv exponentialQuadraticExtension 0 = 1 / 6 := by
  have hs := centeredSeriesTail_hasFPowerSeriesOnBall complexExp_scalarPowerSeries 2
  have hd : Differentiable ℂ exponentialQuadraticExtension := fun z =>
    (hs.analyticAt_of_mem (show z ∈ eball (0 : ℂ) ∞ by simp)).differentiableAt
  refine ⟨hd, ⟨R, ⟨hR, le_rfl⟩, hd.differentiableOn, fun z hz => ?_⟩,
    complexExp_sub_linear_zero_order.1, ?_⟩
  · have hn : z ≠ 0 := hz.2
    change exponentialQuadraticExtension z = (Complex.exp z - 1 - z) / z ^ 2
    rw [complexExp_sub_linear_factor, exponentialQuadraticExtension, mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
  · change deriv (centeredSeriesTail 0 (fun n => (n.factorial : ℂ)⁻¹) 2) 0 = 1 / 6
    rw [hs.hasFPowerSeriesAt.deriv]
    change (FormalMultilinearSeries.ofScalars ℂ (fun k => ((k + 2).factorial : ℂ)⁻¹)).coeff 1 = 1 / 6
    rw [FormalMultilinearSeries.coeff_ofScalars]
    norm_num [Nat.factorial]

/-- Math Workspace anchor: h-e9df53db94d1a6e6 -/
theorem exponentialQuadraticQuotient_isolated :
    IsolatedSingularityOn (fun z : ℂ => (Complex.exp z - 1 - z) / z ^ 2) {0}ᶜ 0 := by
  have hdiff : Differentiable ℂ (fun z : ℂ => Complex.exp z - 1 - z) :=
    (Complex.differentiable_exp.sub_const 1).sub differentiable_id
  exact ⟨isClosed_singleton.isOpen_compl, by simp, 1, zero_lt_one, fun _ hz => hz.2,
    hdiff.differentiableOn.div (differentiable_id.pow 2).differentiableOn fun _ hz => pow_ne_zero _ hz.2⟩

/-- Math Workspace anchor: h-d00109a263f7dc72
Multiplication by `z` removes the growth bound. The extension of this product determines
whether the original function extends or has a simple pole. -/
theorem puncturedGrowth_scaled_extension {f : ℂ → ℂ} {R C α : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (puncturedDisk 0 R)) (hC : 0 ≤ C) (hα : α ≤ 1)
    (hbound : ∀ z ∈ puncturedDisk 0 R, ‖f z‖ ≤ C * ‖z‖ ^ (-α)) :
    ∃ H, HolomorphicExtensionInDisk (fun z => z * f z) H 0 R ∧
      (α < 1 → H 0 = 0) ∧
      (H 0 = 0 → HolomorphicExtensionInDisk f (dslope H 0) 0 R) ∧
      (H 0 ≠ 0 → PoleOrderInDisk f 0 R 1) := by
  let h := fun z : ℂ => z * f z
  have hdiff : DifferentiableOn ℂ h (puncturedDisk 0 R) := differentiableOn_id.mul hf
  have hnorm (z : ℂ) (hz : z ∈ puncturedDisk 0 R) : ‖h z‖ ≤ C * ‖z‖ ^ (1 - α) := by
    have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
    rw [show h z = z * f z by rfl, norm_mul]
    calc
      _ ≤ ‖z‖ * (C * ‖z‖ ^ (-α)) := mul_le_mul_of_nonneg_left (hbound z hz) (norm_nonneg _)
      _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hz', Real.rpow_one]; ring
  have hrem : RemovableInDisk h 0 R := by
    apply (removableInDisk_iff_locallyBounded hR hdiff).mpr
    refine ⟨min R 1, ⟨lt_min hR zero_lt_one, min_le_left _ _⟩, C, hC, fun z hz => ?_⟩
    have hzr : ‖z‖ < min R 1 := by simpa only [mem_ball, dist_eq_norm, sub_zero] using hz.1
    have hz' : ‖z‖ ≤ 1 := hzr.le.trans (min_le_right _ _)
    exact (hnorm z (puncturedDisk_subset_puncturedDisk (min_le_left _ _) hz)).trans
      (mul_le_of_le_one_right hC (Real.rpow_le_one (norm_nonneg _) hz' (sub_nonneg.mpr hα)))
  obtain ⟨H, hH⟩ := hrem
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · intro hα'
    have hp : 0 < 1 - α := sub_pos.mpr hα'
    have ht₁ : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    have ht₂ : Tendsto (fun z : ℂ => C * ‖z‖ ^ (1 - α)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [Function.comp_apply, Real.zero_rpow hp.ne', mul_zero] using
        tendsto_const_nhds.mul ((Real.continuousAt_rpow_const 0 (1 - α) (Or.inr hp.le)).tendsto.comp ht₁)
    have hpunc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ puncturedDisk 0 R := puncturedDisk_mem_nhdsNE _ hR
    exact norm_eq_zero.mp (le_antisymm
      (le_of_tendsto_of_tendsto hH.tendsto.norm ht₂ (hpunc.mono hnorm)) (norm_nonneg _))
  · intro hzero
    obtain ⟨r, hr, hHd, he⟩ := hH
    refine ⟨r, hr, (Complex.differentiableOn_dslope (ball_mem_nhds _ hr.1)).mpr hHd, fun z hz => ?_⟩
    rw [dslope_of_ne H hz.2, slope_fun_def_field]
    change (H z - H 0) / (z - 0) = f z
    rw [hzero, sub_zero, sub_zero, he hz]
    exact mul_div_cancel_left₀ _ hz.2
  · intro hne
    obtain ⟨hHa, hHe⟩ := (holomorphicExtensionInDisk_iff_eventuallyEq hR).mp hH
    refine (poleOrderInDisk_iff_eventuallyEq hR).mpr ⟨by decide, H, hHa, hne, ?_⟩
    filter_upwards [hHe, self_mem_nhdsWithin] with z hz hz₀
    rw [sub_zero, hz, zpow_neg, zpow_natCast, pow_one, ← mul_assoc, inv_mul_cancel₀ hz₀, one_mul]

/-- Math Workspace anchor: h-d00109a263f7dc72 -/
theorem puncturedGrowth_singularity_cases {f : ℂ → ℂ} {R C α : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (puncturedDisk 0 R)) (hC : 0 ≤ C) (hα : α ∈ Icc 0 1)
    (hbound : ∀ z ∈ puncturedDisk 0 R, ‖f z‖ ≤ C * ‖z‖ ^ (-α)) :
    (α < 1 → RemovableInDisk f 0 R) ∧ (α = 1 → RemovableInDisk f 0 R ∨ PoleOrderInDisk f 0 R 1) := by
  obtain ⟨H, _, h₀, hrem, hp⟩ := puncturedGrowth_scaled_extension hR hf hC hα.2 hbound
  refine ⟨fun h => ⟨_, hrem (h₀ h)⟩, fun _ => ?_⟩
  by_cases h : H 0 = 0
  · exact Or.inl ⟨_, hrem h⟩
  · exact Or.inr (hp h)

/-- Math Workspace anchor: h-d00109a263f7dc72 -/
theorem inverse_simplePole_growth {R : ℝ} (hR : 0 < R) :
    DifferentiableOn ℂ (fun z : ℂ => z⁻¹) (puncturedDisk 0 R) ∧
      PoleOrderInDisk (fun z : ℂ => z⁻¹) 0 R 1 ∧
      ∀ z ∈ puncturedDisk (0 : ℂ) R, ‖z⁻¹‖ ≤ 1 * ‖z‖ ^ (-(1 : ℝ)) := by
  refine ⟨differentiableOn_id.inv (fun _ hz => hz.2),
    ⟨by decide, R, ⟨hR, le_rfl⟩, fun _ => 1, differentiableOn_const _, one_ne_zero, fun z _ => ?_⟩, ?_⟩
  · simp only [sub_zero, zpow_neg, zpow_natCast, pow_one, mul_one]
  · intro z _
    simp [Real.rpow_neg (norm_nonneg _)]

end MathLibrary.ComplexAnalysis
