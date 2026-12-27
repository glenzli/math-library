import MathLibrary.Analysis.WhitneyFiniteOrder.FiniteWhitneyExterior
import MathLibrary.Analysis.WhitneyFiniteOrder.WhitneyGapBlendEstimate
import MathLibrary.Analysis.WhitneyFiniteOrder.FiniteWhitneyJetNecessity

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Filter Set MathLibrary.Analysis.Whitney
open scoped ContDiff Topology ENNReal

/-- The piecewise candidate differs from the jet based at a point of the compact
set by its remainder modulus at four times the distance. -/
theorem exists_abs_gluedJet_sub_jetTaylor_le_modulus (m : ℕ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hLeft : ∀ t ≤ (1 / 4 : ℝ), χ t = 0) (hRight : ∀ t ≥ (3 / 4 : ℝ), χ t = 1) :
    ∃ C > 0, ∀ {E : Set ℝ}, IsCompact E → ∀ {a b : ℝ}, IsLeast E a → IsGreatest E b →
      ∀ (f : ℕ → ℝ → ℝ) {j : ℕ}, j ≤ m → ∀ {p x : ℝ}, p ∈ E →
      jetRemainderModulus m E f (4 * |x - p|) ≠ ⊤ →
      |gluedJet m j E f χ a b x - jetTaylor m j f p x| ≤ C *
        (jetRemainderModulus m E f (4 * |x - p|)).toReal * (4 * |x - p|) ^ (m - j) := by
  obtain ⟨C, hC, hGap⟩ := exists_abs_iteratedDeriv_gapSmoothBlend_sub_jetTaylor_le_modulus m hχ
  refine ⟨C + ((m : ℝ) + 1), by positivity, ?_⟩
  intro E hE a b ha hb f j hj p x hp hFinite
  let R : ℝ := 4 * |x - p|
  let w : ℝ := (jetRemainderModulus m E f R).toReal
  let G := gluedJet m j E f χ a b
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hw : 0 ≤ w := ENNReal.toReal_nonneg
  have hNearJet : ∃ q ∈ E, |x - q| ≤ |x - p| ∧
      |G x - jetTaylor m j f q x| ≤ C * w * R ^ (m - j) := by
    by_cases hx : x ∈ E
    · refine ⟨x, hx, by simp, ?_⟩
      have hValue : G x = f j x := gluedJet_eqOn_set m j f χ a b hx
      rw [hValue, jetTaylor_self hj, sub_self, abs_zero]
      positivity
    rcases compact_complement_gap_cases hE ha hb hx with hWest | hEast | ⟨g, hg⟩
    · refine ⟨a, ha.1, abs_sub_leftmost_le ha hWest hp, ?_⟩
      have hValue : G x = jetTaylor m j f a x := gluedJet_eqOn_left m j f χ ha hWest
      rw [hValue, sub_self, abs_zero]
      positivity
    · refine ⟨b, hb.1, abs_sub_rightmost_le hb hEast hp, ?_⟩
      have hValue : G x = jetTaylor m j f b x := gluedJet_eqOn_right m j f χ ha hb hEast
      rw [hValue, sub_self, abs_zero]
      positivity
    · obtain ⟨q, hq, hEnd, hNearest⟩ := exists_nearest_gap_endpoint g hg
      have hNear := hNearest p hp
      have hℓ : 0 < g.right - g.left := sub_pos.mpr g.left_lt_right
      have hValue : G x = iteratedDeriv j (gapSmoothBlend m f χ g.left g.right) x :=
        gluedJet_eqOn_gap m j f χ a b g hg
      refine ⟨q, hq, hNear, ?_⟩
      by_cases hQuarter : |x - q| < (g.right - g.left) / 4
      · have hFlat : G x = jetTaylor m j f q x := by
          rcases hEnd with rfl | rfl
          · rw [hValue]
            apply iteratedDeriv_gapSmoothBlend_eq_left_of_lt_quarter hj hLeft
            rw [abs_of_nonneg (sub_nonneg.mpr hg.1.le)] at hQuarter
            exact (div_lt_iff₀ hℓ).mpr (by linarith)
          · rw [hValue]
            apply iteratedDeriv_gapSmoothBlend_eq_right_of_three_quarters_lt hj hRight
            rw [abs_of_nonpos (sub_nonpos.mpr hg.2.le)] at hQuarter
            exact (lt_div_iff₀ hℓ).mpr (by linarith)
        rw [hFlat, sub_self, abs_zero]
        positivity
      · have hLength : g.right - g.left ≤ R := by
          dsimp [R]
          have hNotStrict := le_of_not_gt hQuarter
          linarith only [hNotStrict, hNear]
        have hMod := jetRemainderModulus_mono m E f hLength
        have hSmallFinite := ne_top_of_le_ne_top hFinite hMod
        have hModReal : (jetRemainderModulus m E f (g.right - g.left)).toReal ≤ w :=
          ENNReal.toReal_mono hFinite hMod
        have hEndMem : q ∈ ({g.left, g.right} : Set ℝ) := by
          simpa only [mem_insert_iff, mem_singleton_iff] using hEnd
        rw [hValue]
        calc
          _ ≤ C * (jetRemainderModulus m E f (g.right - g.left)).toReal *
                (g.right - g.left) ^ (m - j) :=
            hGap g.left_mem g.right_mem hj g.left_lt_right ⟨hg.1.le, hg.2.le⟩ hEndMem hSmallFinite
          _ ≤ C * w * R ^ (m - j) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hModReal hC.le)
              (pow_le_pow_left₀ hℓ.le hLength _) (pow_nonneg hℓ.le _) (by positivity)
  obtain ⟨q, hq, hNear, hGapBound⟩ := hNearJet
  have hCenterBound : |jetTaylor m j f q x - jetTaylor m j f p x| ≤
      ((m : ℝ) + 1) * w * R ^ (m - j) := by
    by_cases hEq : q = p
    · rw [hEq, sub_self, abs_zero]
      positivity
    · have hRadius : |q - p| ≤ R := (abs_sub_nearest_le_two_mul hNear).trans
        (by dsimp [R]; linarith only [abs_nonneg (x - p)])
      have hPoint : |x - q| ≤ R := hNear.trans
        (by dsimp [R]; linarith only [abs_nonneg (x - p)])
      rw [← iteratedDeriv_jetPolynomial_sub_eq_jetTaylor_sub hj]
      exact abs_iteratedDeriv_jetPolynomial_sub_le_modulus hp hq hj
        (abs_pos.mpr (sub_ne_zero.mpr hEq)) hRadius hPoint hFinite
  change |G x - jetTaylor m j f p x| ≤ (C + ((m : ℝ) + 1)) * w * R ^ (m - j)
  calc
    _ = |(G x - jetTaylor m j f q x) + (jetTaylor m j f q x - jetTaylor m j f p x)| := by
      rw [sub_add_sub_cancel]
    _ ≤ |G x - jetTaylor m j f q x| + |jetTaylor m j f q x - jetTaylor m j f p x| := abs_add_le _ _
    _ ≤ C * w * R ^ (m - j) + ((m : ℝ) + 1) * w * R ^ (m - j) := add_le_add hGapBound hCenterBound
    _ = _ := by ring

end MathLibrary.Analysis.WhitneyFiniteOrder
