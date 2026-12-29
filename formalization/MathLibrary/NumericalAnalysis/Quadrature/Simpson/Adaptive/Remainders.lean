import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Adaptive.Rules
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # The four-derivative certificate for the two-grid diagnostic -/

open Set MeasureTheory intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.Simpson

noncomputable section

/-- On the closed interval, within-derivatives give the precise endpoint extensions. -/
theorem interval_iterated_hasDerivWithinAt {f : ℝ → ℝ} {a b x : ℝ} {k n : ℕ}
    (hab : a < b) (smooth : ContDiffOn ℝ n f (Icc a b)) (hk : k < n) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (iteratedDerivWithin k f (Icc a b))
      (iteratedDerivWithin (k + 1) f (Icc a b) x) (Icc a b) x := by
  rw [iteratedDerivWithin_succ]
  have diff := smooth.differentiableOn_iteratedDerivWithin (m := k)
    (by exact_mod_cast hk) (uniqueDiffOn_Icc hab) x hx
  exact diff.hasDerivWithinAt

/-- Classical C⁴ on the closed interval implies the derivative-chain hypotheses of Simpson's rule. -/
theorem c4_of_contDiffOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (smooth : ContDiffOn ℝ 4 f (Icc a b)) :
    C4OnInterval f (iteratedDerivWithin 1 f (Icc a b)) (iteratedDerivWithin 2 f (Icc a b))
      (iteratedDerivWithin 3 f (Icc a b)) (iteratedDerivWithin 4 f (Icc a b)) a b := by
  have derivatives (k : ℕ) (hk : k < 4) (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (iteratedDerivWithin k f (Icc a b)) (iteratedDerivWithin (k + 1) f (Icc a b) x) x := by
    have hd := interval_iterated_hasDerivWithinAt (n := 4) hab smooth hk (Ioo_subset_Icc_self hx)
    exact hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  exact ⟨smooth.continuousOn,
    smooth.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hab),
    smooth.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hab),
    smooth.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hab),
    smooth.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hab),
    fun x hx => by simpa only [iteratedDerivWithin_zero] using derivatives 0 (by decide) x hx,
    derivatives 1 (by decide), derivatives 2 (by decide), derivatives 3 (by decide)⟩

/-- Math Workspace anchor: h-6296ef853824b0b1
The signed coarse and fine errors evaluate the same fourth derivative at interior points. -/
theorem simpson_coarse_fine_signed {f d₁ d₂ d₃ d₄ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (smooth : C4OnInterval f d₁ d₂ d₃ d₄ a b) :
    (∃ x ∈ Ioo a b, (∫ t in a..b, f t) - simpsonPanel f a b = -(b - a) ^ 5 / 2880 * d₄ x) ∧
    (∃ y ∈ Ioo a b, (∫ t in a..b, f t) - simpsonTwo f a b = -(b - a) ^ 5 / 46080 * d₄ y) := by
  obtain ⟨x, hx, _, coarse⟩ := simpsonPanel_remainder hab smooth
  obtain ⟨y, hy, fine⟩ := simpsonComposite_remainder hab (by decide : 0 < (2 : ℕ)) smooth
  refine ⟨⟨x, hx, coarse⟩, ⟨y, hy, ?_⟩⟩
  change simpsonCompositeError f 2 a b = _
  rw [fine]
  norm_num only [smallStep, Nat.cast_ofNat]
  ring

/-- Math Workspace anchor: h-6296ef853824b0b1
Equation (19.1) for any certified bound on the entire fourth derivative. -/
theorem simpson_coarse_fine_bounds {f d₁ d₂ d₃ d₄ : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (smooth : C4OnInterval f d₁ d₂ d₃ d₄ a b) (bounded : ∀ x ∈ Icc a b, |d₄ x| ≤ M) :
    |(∫ x in a..b, f x) - simpsonPanel f a b| ≤ (b - a) ^ 5 / 2880 * M ∧
      |(∫ x in a..b, f x) - simpsonTwo f a b| ≤ (b - a) ^ 5 / 46080 * M := by
  obtain ⟨⟨x, hx, h₁⟩, ⟨y, hy, h₂⟩⟩ := simpson_coarse_fine_signed hab smooth
  have width : 0 ≤ b - a := sub_nonneg.mpr hab.le
  rw [h₁, h₂, abs_mul, abs_mul, neg_div, neg_div, abs_neg, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (b - a) ^ 5 / 2880),
    abs_of_nonneg (by positivity : 0 ≤ (b - a) ^ 5 / 46080)]
  exact ⟨mul_le_mul_of_nonneg_left (bounded x (Ioo_subset_Icc_self hx)) (by positivity),
    mul_le_mul_of_nonneg_left (bounded y (Ioo_subset_Icc_self hy)) (by positivity)⟩

/-- Math Workspace anchor: h-6296ef853824b0b1
A constant fourth derivative gives an exact signed correction with the factor fifteen. -/
theorem simpson_difference_constant_fourth {f d₁ d₂ d₃ d₄ : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (smooth : C4OnInterval f d₁ d₂ d₃ d₄ a b) (constant : ∀ x ∈ Icc a b, d₄ x = c) :
    (∫ t in a..b, f t) - simpsonTwo f a b = simpsonDifference f a b / 15 := by
  obtain ⟨⟨x, hx, e₁⟩, ⟨y, hy, e₂⟩⟩ := simpson_coarse_fine_signed hab smooth
  rw [constant x (Ioo_subset_Icc_self hx)] at e₁
  rw [constant y (Ioo_subset_Icc_self hy)] at e₂
  unfold simpsonDifference
  linarith

/-- Math Workspace anchor: h-9d45b6dedc5e0905
The corrected Simpson error is bounded by the deviation from any constant fourth derivative. -/
theorem simpson_diagnostic_deviation {f d₁ d₂ d₃ d₄ : ℝ → ℝ} {a b c δ : ℝ} (hab : a < b)
    (smooth : C4OnInterval f d₁ d₂ d₃ d₄ a b)
    (bounded : ∀ x ∈ Icc a b, |d₄ x - c| ≤ δ) :
    |(∫ x in a..b, f x) - simpsonCorrected f a b| ≤ (2 * ((b - a) ^ 5 / 2880) / 15) * δ := by
  obtain ⟨⟨x, hx, e₁⟩, ⟨y, hy, e₂⟩⟩ := simpson_coarse_fine_signed hab smooth
  have he : (∫ t in a..b, f t) - simpsonCorrected f a b =
      ((b - a) ^ 5 / 43200) * ((d₄ x - c) - (d₄ y - c)) := by
    unfold simpsonCorrected simpsonDifference
    linarith
  have width : 0 ≤ b - a := sub_nonneg.mpr hab.le
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b - a) ^ 5 / 43200)]
  have bounded_diff := (abs_sub _ _).trans
    (add_le_add (bounded x (Ioo_subset_Icc_self hx)) (bounded y (Ioo_subset_Icc_self hy)))
  calc
    _ ≤ ((b - a) ^ 5 / 43200) * (δ + δ) :=
      mul_le_mul_of_nonneg_left bounded_diff (by positivity)
    _ = _ := by ring

/-- Math Workspace anchor: h-9d45b6dedc5e0905
Theorem 19.1, with the actual supremum and classical C⁴ on the closed interval. -/
theorem simpson_diagnostic_supremum {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (smooth : ContDiffOn ℝ 4 f (Icc a b)) (c : ℝ) :
    let δ := sSup ((fun x => |iteratedDerivWithin 4 f (Icc a b) x - c|) '' Icc a b)
    |((∫ x in a..b, f x) - simpsonTwo f a b) - simpsonDifference f a b / 15| ≤
      (2 * ((b - a) ^ 5 / 2880) / 15) * δ := by
  let d₄ := iteratedDerivWithin 4 f (Icc a b)
  have chain := c4_of_contDiffOn hab smooth
  obtain ⟨y, hy, max_at⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    ((chain.continuous_fourth.sub continuousOn_const).abs :
      ContinuousOn (fun x => |d₄ x - c|) (Icc a b))
  have major := isMaxOn_iff.mp max_at
  have greatest : IsGreatest ((fun x => |d₄ x - c|) '' Icc a b) |d₄ y - c| := by
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact major x hx
  have base := simpson_diagnostic_deviation (c := c) hab chain major
  change _ ≤ (2 * ((b - a) ^ 5 / 2880) / 15) * sSup ((fun x => |d₄ x - c|) '' Icc a b)
  rw [greatest.csSup_eq]
  convert base using 1
  congr 1
  unfold simpsonCorrected
  ring

end
end MathLibrary.NumericalAnalysis.Quadrature.Simpson
