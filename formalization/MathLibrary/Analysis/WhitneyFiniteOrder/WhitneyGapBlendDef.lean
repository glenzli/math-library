import MathLibrary.Analysis.WhitneyFiniteOrder.WhitneyGapPolynomialComparison

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Filter Set
open scoped ContDiff ENat Topology

/-- The Whitney gap interpolant using the rescaled cutoff. -/
noncomputable def gapSmoothBlend (m : ℕ) (f : ℕ → ℝ → ℝ) (χ : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  jetTaylor m 0 f a x + χ ((x - a) / (b - a)) * (jetTaylor m 0 f b x - jetTaylor m 0 f a x)

theorem jetTaylor_zero_eq_jetPolynomial_eval (m : ℕ) (f : ℕ → ℝ → ℝ) (p : ℝ) :
    jetTaylor m 0 f p = (jetPolynomial m f p).eval := by
  funext x
  simpa only [iteratedDeriv_zero] using
    (iteratedDeriv_jetPolynomial_eq_jetTaylor (Nat.zero_le m) f p x).symm

theorem iteratedDeriv_jetTaylor_zero {m j : ℕ} (hj : j ≤ m) (f : ℕ → ℝ → ℝ) (p : ℝ) :
    iteratedDeriv j (jetTaylor m 0 f p) = jetTaylor m j f p := by
  funext x
  rw [jetTaylor_zero_eq_jetPolynomial_eval m f p, iteratedDeriv_jetPolynomial_eq_jetTaylor hj]

theorem contDiff_jetTaylor_zero (m : ℕ) (f : ℕ → ℝ → ℝ) (p : ℝ) :
    ContDiff ℝ ∞ (jetTaylor m 0 f p) := by
  rw [jetTaylor_zero_eq_jetPolynomial_eval]
  simpa only [Polynomial.coe_aeval_eq_eval] using
    (jetPolynomial m f p).contDiff_aeval (𝕜 := ℝ) ∞

theorem contDiff_gapSmoothBlend (m : ℕ) (f : ℕ → ℝ → ℝ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (a b : ℝ) : ContDiff ℝ ∞ (gapSmoothBlend m f χ a b) := by
  have hCutoff : ContDiff ℝ ∞ (fun t : ℝ => χ ((t - a) / (b - a))) :=
    hχ.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact (contDiff_jetTaylor_zero m f a).add
    (hCutoff.mul ((contDiff_jetTaylor_zero m f b).sub (contDiff_jetTaylor_zero m f a)))

theorem gapSmoothBlend_eq_left_of_le_quarter {m : ℕ} {f : ℕ → ℝ → ℝ} {χ : ℝ → ℝ}
    {a b x : ℝ} (hLeft : ∀ t ≤ (1 / 4 : ℝ), χ t = 0) (hx : (x - a) / (b - a) ≤ 1 / 4) :
    gapSmoothBlend m f χ a b x = jetTaylor m 0 f a x := by
  rw [gapSmoothBlend, hLeft _ hx, zero_mul, add_zero]

theorem gapSmoothBlend_eq_right_of_three_quarters_le {m : ℕ} {f : ℕ → ℝ → ℝ} {χ : ℝ → ℝ}
    {a b x : ℝ} (hRight : ∀ t ≥ (3 / 4 : ℝ), χ t = 1) (hx : 3 / 4 ≤ (x - a) / (b - a)) :
    gapSmoothBlend m f χ a b x = jetTaylor m 0 f b x := by
  rw [gapSmoothBlend, hRight _ hx, one_mul]
  ring

theorem iteratedDeriv_gapSmoothBlend_eq_left_of_lt_quarter {m j : ℕ} (hj : j ≤ m)
    {f : ℕ → ℝ → ℝ} {χ : ℝ → ℝ} {a b x : ℝ}
    (hLeft : ∀ t ≤ (1 / 4 : ℝ), χ t = 0) (hx : (x - a) / (b - a) < 1 / 4) :
    iteratedDeriv j (gapSmoothBlend m f χ a b) x = jetTaylor m j f a x := by
  have hOpen : IsOpen {y : ℝ | (y - a) / (b - a) < 1 / 4} :=
    isOpen_lt ((continuous_id.sub continuous_const).div_const _) continuous_const
  have hEq : gapSmoothBlend m f χ a b =ᶠ[𝓝 x] jetTaylor m 0 f a := by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact gapSmoothBlend_eq_left_of_le_quarter hLeft (le_of_lt hy)
  rw [hEq.iteratedDeriv_eq j, iteratedDeriv_jetTaylor_zero hj]

theorem iteratedDeriv_gapSmoothBlend_eq_right_of_three_quarters_lt {m j : ℕ} (hj : j ≤ m)
    {f : ℕ → ℝ → ℝ} {χ : ℝ → ℝ} {a b x : ℝ}
    (hRight : ∀ t ≥ (3 / 4 : ℝ), χ t = 1) (hx : 3 / 4 < (x - a) / (b - a)) :
    iteratedDeriv j (gapSmoothBlend m f χ a b) x = jetTaylor m j f b x := by
  have hOpen : IsOpen {y : ℝ | 3 / 4 < (y - a) / (b - a)} :=
    isOpen_lt continuous_const ((continuous_id.sub continuous_const).div_const _)
  have hEq : gapSmoothBlend m f χ a b =ᶠ[𝓝 x] jetTaylor m 0 f b := by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact gapSmoothBlend_eq_right_of_three_quarters_le hRight (le_of_lt hy)
  rw [hEq.iteratedDeriv_eq j, iteratedDeriv_jetTaylor_zero hj]

end MathLibrary.Analysis.WhitneyFiniteOrder
