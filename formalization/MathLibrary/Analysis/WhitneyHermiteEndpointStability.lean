import MathLibrary.Analysis.WhitneyHermiteGap

/-!
# Stability of the Hermite derivative at the endpoints of a gap

The normalized coordinate controls the change from either endpoint and
between any two points. Uniform data bounds and a positive lower bound
on gap length then give one Lipschitz constant for all such gaps.
-/

namespace MathLibrary.Analysis.Whitney

open Set

variable {a b f₀ f₁ g₀ g₁ x y : ℝ}

private theorem normalized_coordinate_mem (hab : a < b) (hx : x ∈ Icc a b) :
    hermiteGapCoordinate a b x ∈ Icc (0 : ℝ) 1 := by
  have h := sub_pos.mpr hab
  refine ⟨div_nonneg (sub_nonneg.mpr hx.1) h.le, (div_le_iff₀ h).mpr ?_⟩
  rw [one_mul]
  exact sub_le_sub_right hx.2 a

private theorem abs_weighted_sum_le {p q r s R S : ℝ} (hr : |r| ≤ R) (hs : |s| ≤ S) :
    |p * r + q * s| ≤ R * |p| + S * |q| := by
  calc
    _ ≤ |p * r| + |q * s| := abs_add_le _ _
    _ = |p| * |r| + |q| * |s| := by rw [abs_mul p r, abs_mul q s]
    _ ≤ |p| * R + |q| * S :=
      add_le_add (mul_le_mul_of_nonneg_left hr (abs_nonneg p))
        (mul_le_mul_of_nonneg_left hs (abs_nonneg q))
    _ = _ := by ring

/-- The derivative difference between two points in one gap is bounded by
the normalized distance times the two separate defect contributions. -/
theorem hermiteGap_deriv_sub_bound (hab : a < b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |deriv (hermiteGap a b f₀ f₁ g₀ g₁) x - deriv (hermiteGap a b f₀ f₁ g₀ g₁) y| ≤
      (|x - y| / (b - a)) * (6 * (|hermiteGapA a b f₀ f₁ g₀| / (b - a)) + 4 * |hermiteGapB g₀ g₁|) := by
  have h := sub_pos.mpr hab
  let t := hermiteGapCoordinate a b x
  let s := hermiteGapCoordinate a b y
  let A := hermiteGapA a b f₀ f₁ g₀
  let B := hermiteGapB g₀ g₁
  have ht : t ∈ Icc (0 : ℝ) 1 := normalized_coordinate_mem hab hx
  have hs : s ∈ Icc (0 : ℝ) 1 := normalized_coordinate_mem hab hy
  have hP : |1 - t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2, hs.2], by linarith [ht.1, hs.1]⟩
  have hQ : |3 * (t + s) - 2| ≤ 4 := abs_le.mpr ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hCenter : |6 * (A / (b - a)) * (1 - t - s) + B * (3 * (t + s) - 2)| ≤
      6 * (|A| / (b - a)) + 4 * |B| := by
    simpa only [one_mul, abs_mul (6 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
      abs_div, abs_of_pos h] using abs_weighted_sum_le (p := 6 * (A / (b - a))) (q := B) hP hQ
  have hCoordinate : |t - s| = |x - y| / (b - a) := by
    have hDiff : t - s = (x - y) / (b - a) := by
      dsimp only [t, s, hermiteGapCoordinate]
      rw [← sub_div]
      ring
    rw [hDiff, abs_div, abs_of_pos h]
  rw [(hasDerivAt_hermiteGap (x := x) hab).deriv, (hasDerivAt_hermiteGap (x := y) hab).deriv]
  change |(g₀ + (A / (b - a)) * (6 * t * (1 - t)) + B * (3 * t ^ 2 - 2 * t)) -
    (g₀ + (A / (b - a)) * (6 * s * (1 - s)) + B * (3 * s ^ 2 - 2 * s))| ≤ _
  calc
    _ = |(t - s) * (6 * (A / (b - a)) * (1 - t - s) + B * (3 * (t + s) - 2))| := by
      congr 1
      ring
    _ ≤ _ := by
      rw [abs_mul, hCoordinate]
      exact mul_le_mul_of_nonneg_left hCenter (div_nonneg (abs_nonneg _) h.le)

/-- At the left endpoint the slope defect contributes with coefficient two. -/
theorem hermiteGap_deriv_left_bound (hab : a < b) (hx : x ∈ Icc a b) :
    |deriv (hermiteGap a b f₀ f₁ g₀ g₁) x - g₀| ≤
      (|x - a| / (b - a)) * (6 * (|hermiteGapA a b f₀ f₁ g₀| / (b - a)) + 2 * |hermiteGapB g₀ g₁|) := by
  have h := sub_pos.mpr hab
  let t := hermiteGapCoordinate a b x
  let A := hermiteGapA a b f₀ f₁ g₀
  let B := hermiteGapB g₀ g₁
  have ht : t ∈ Icc (0 : ℝ) 1 := normalized_coordinate_mem hab hx
  have hP : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hQ : |3 * t - 2| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hCenter : |6 * (A / (b - a)) * (1 - t) + B * (3 * t - 2)| ≤
      6 * (|A| / (b - a)) + 2 * |B| := by
    simpa only [one_mul, abs_mul (6 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
      abs_div, abs_of_pos h] using abs_weighted_sum_le (p := 6 * (A / (b - a))) (q := B) hP hQ
  have hCoordinate : |t| = |x - a| / (b - a) := by
    change |(x - a) / (b - a)| = _
    rw [abs_div, abs_of_pos h]
  rw [(hasDerivAt_hermiteGap (x := x) hab).deriv]
  change |g₀ + (A / (b - a)) * (6 * t * (1 - t)) + B * (3 * t ^ 2 - 2 * t) - g₀| ≤ _
  calc
    _ = |t * (6 * (A / (b - a)) * (1 - t) + B * (3 * t - 2))| := by congr 1; ring
    _ ≤ _ := by
      rw [abs_mul, hCoordinate]
      exact mul_le_mul_of_nonneg_left hCenter (div_nonneg (abs_nonneg _) h.le)

/-- At the right endpoint the slope defect contributes with coefficient four. -/
theorem hermiteGap_deriv_right_bound (hab : a < b) (hx : x ∈ Icc a b) :
    |deriv (hermiteGap a b f₀ f₁ g₀ g₁) x - g₁| ≤
      (|x - b| / (b - a)) * (6 * (|hermiteGapA a b f₀ f₁ g₀| / (b - a)) + 4 * |hermiteGapB g₀ g₁|) := by
  have hEnd : deriv (hermiteGap a b f₀ f₁ g₀ g₁) b = g₁ := (hermiteGap_endpoint_data hab).2.2.2.deriv
  simpa only [hEnd] using
    hermiteGap_deriv_sub_bound (f₀ := f₀) (f₁ := f₁) (g₀ := g₀) (g₁ := g₁)
      (y := b) hab hx (right_mem_Icc.mpr hab.le)

/-- Bounded endpoint values and slopes yield one derivative Lipschitz bound
for every gap whose length is at least the same positive number eta. -/
theorem hermiteGap_deriv_sub_bound_of_min_length {η F G : ℝ}
    (hη : 0 < η) (hlen : η ≤ b - a) (hf₀ : |f₀| ≤ F) (hf₁ : |f₁| ≤ F)
    (hg₀ : |g₀| ≤ G) (hg₁ : |g₁| ≤ G) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |deriv (hermiteGap a b f₀ f₁ g₀ g₁) x - deriv (hermiteGap a b f₀ f₁ g₀ g₁) y| ≤
      ((12 * F / η + 14 * G) / η) * |x - y| := by
  have hPos := hη.trans_le hlen
  have hab : a < b := sub_pos.mp hPos
  have hF : 0 ≤ F := (abs_nonneg f₀).trans hf₀
  have hG : 0 ≤ G := (abs_nonneg g₀).trans hg₀
  have hValues : |f₁ - f₀| ≤ 2 * F := by
    calc
      _ ≤ |f₁| + |f₀| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le f₁ (-f₀)
      _ ≤ _ := by linarith
  have hA : |hermiteGapA a b f₀ f₁ g₀| / (b - a) ≤ 2 * F / η + G := by
    have hNumerator : |hermiteGapA a b f₀ f₁ g₀| ≤ 2 * F + (b - a) * G := by
      calc
        _ = |(f₁ - f₀) - (b - a) * g₀| := rfl
        _ ≤ |f₁ - f₀| + |(b - a) * g₀| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f₁ - f₀) (-((b - a) * g₀))
        _ ≤ _ := by
          rw [abs_mul (b - a) g₀, abs_of_pos hPos]
          exact add_le_add hValues (mul_le_mul_of_nonneg_left hg₀ hPos.le)
    calc
      _ ≤ (2 * F + (b - a) * G) / (b - a) := div_le_div_of_nonneg_right hNumerator hPos.le
      _ = 2 * F / (b - a) + G := by field_simp [hPos.ne']
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_left (show 0 ≤ 2 * F by positivity) hη hlen) le_rfl
  have hB : |hermiteGapB g₀ g₁| ≤ 2 * G := by
    calc
      _ ≤ |g₁| + |g₀| := by simpa only [hermiteGapB, sub_eq_add_neg, abs_neg] using abs_add_le g₁ (-g₀)
      _ ≤ _ := by linarith
  have hCoefficient : 6 * (|hermiteGapA a b f₀ f₁ g₀| / (b - a)) + 4 * |hermiteGapB g₀ g₁| ≤
      12 * F / η + 14 * G := by
    calc
      _ ≤ 6 * (2 * F / η + G) + 4 * (2 * G) :=
        add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num)) (mul_le_mul_of_nonneg_left hB (by norm_num))
      _ = _ := by ring
  calc
    _ ≤ (|x - y| / (b - a)) *
        (6 * (|hermiteGapA a b f₀ f₁ g₀| / (b - a)) + 4 * |hermiteGapB g₀ g₁|) :=
      hermiteGap_deriv_sub_bound hab hx hy
    _ ≤ (|x - y| / η) * (12 * F / η + 14 * G) :=
      mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hη hlen) hCoefficient (by positivity) (by positivity)
    _ = _ := by ring

end MathLibrary.Analysis.Whitney
