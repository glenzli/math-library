import MathLibrary.Analysis.WhitneyFiniteOrder.FiniteWhitneyExtension
import MathLibrary.Analysis.WhitneyFiniteOrder.WhitneyGapHolder
import MathLibrary.Analysis.WhitneyFiniteOrder.WhitneyHolderPasting

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Filter Set MathLibrary.Analysis.Whitney
open scoped ContDiff Topology ENNReal

private theorem jetHolder_power {m j : ℕ} (hj : j ≤ m) {d γ : ℝ} (hd : 0 < d) :
    d ^ ((m : ℝ) + γ - (j : ℝ)) = d ^ γ * d ^ (m - j) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hd, Nat.cast_sub hj]
  congr 1
  ring

/-- The pointwise Hölder compatibility assumption bounds the actual modulus at every scale. -/
theorem jetRemainderModulus_le_of_holder {E : Set ℝ} {m : ℕ}
    {f : ℕ → ℝ → ℝ} {M γ : ℝ} (hM : 0 ≤ M) (hγ : 0 ≤ γ)
    (hData : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → ∀ j ≤ m,
      |f j q - jetTaylor m j f p q| ≤ M * |q - p| ^ ((m : ℝ) + γ - (j : ℝ))) (r : ℝ) :
    jetRemainderModulus m E f r ≤ ENNReal.ofReal (M * r ^ γ) := by
  apply jetRemainderModulus_le_iff.mpr
  intro p hp q hq j hj hDist hRadius
  have hpq : p ≠ q := fun heq => (abs_pos.mp hDist) (sub_eq_zero.mpr heq.symm)
  apply ENNReal.ofReal_le_ofReal
  unfold jetRemainderRatio
  apply (div_le_iff₀ (pow_pos hDist _)).mpr
  calc
    _ ≤ M * |q - p| ^ ((m : ℝ) + γ - (j : ℝ)) := hData p hp q hq hpq j hj
    _ = (M * |q - p| ^ γ) * |q - p| ^ (m - j) := by rw [jetHolder_power hj hDist, mul_assoc]
    _ ≤ (M * r ^ γ) * |q - p| ^ (m - j) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hDist.le hRadius hγ) hM)
        (pow_nonneg hDist.le _)

/-- A positive Hölder exponent gives the right-limit compatibility condition. -/
theorem jetRemainderModulus_tendsto_zero_of_holder {E : Set ℝ} {m : ℕ}
    {f : ℕ → ℝ → ℝ} {M γ : ℝ} (hM : 0 ≤ M) (hγ : 0 < γ)
    (hData : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → ∀ j ≤ m,
      |f j q - jetTaylor m j f p q| ≤ M * |q - p| ^ ((m : ℝ) + γ - (j : ℝ))) :
    Tendsto (jetRemainderModulus m E f) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply jetRemainderModulus_tendsto_zero_iff.mpr
  intro ε hε
  have hOne : 0 < M + 1 := by positivity
  let δ := (ε / (M + 1)) ^ (1 / γ)
  have hBase : 0 < ε / (M + 1) := div_pos hε hOne
  have hδ : 0 < δ := Real.rpow_pos_of_pos hBase _
  have hPower : δ ^ γ = ε / (M + 1) := by
    dsimp [δ]
    rw [← Real.rpow_mul hBase.le, show (1 / γ) * γ = 1 by field_simp, Real.rpow_one]
  have hScale : M * (ε / (M + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hOne]
    nlinarith
  refine ⟨δ, hδ, fun p hp q hq j hj hDist hRadius => ?_⟩
  have hpq : p ≠ q := fun heq => (abs_pos.mp hDist) (sub_eq_zero.mpr heq.symm)
  have hSmall : M * |q - p| ^ γ ≤ ε := by
    have H := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hDist.le hRadius hγ.le) hM
    rw [hPower] at H
    exact H.trans hScale
  calc
    _ ≤ M * |q - p| ^ ((m : ℝ) + γ - (j : ℝ)) := hData p hp q hq hpq j hj
    _ = (M * |q - p| ^ γ) * |q - p| ^ (m - j) := by rw [jetHolder_power hj hDist, mul_assoc]
    _ ≤ ε * |q - p| ^ (m - j) := mul_le_mul_of_nonneg_right hSmall (pow_nonneg hDist.le _)

private theorem jetTaylor_top_apply (m : ℕ) (f : ℕ → ℝ → ℝ) (p x : ℝ) :
    jetTaylor m m f p x = f m p := by
  simp only [jetTaylor, show m + 1 - m = 1 by omega, Finset.sum_range_one,
    add_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]

/-- The highest derivative candidate has the prescribed Hölder comparison
against each point of the compact set. -/
theorem exists_gluedJet_top_holder_at_set (m : ℕ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hLeft : ∀ t ≤ (1 / 4 : ℝ), χ t = 0) (hRight : ∀ t ≥ (3 / 4 : ℝ), χ t = 1)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C > 0, ∀ {E : Set ℝ}, IsCompact E → ∀ {a b : ℝ}, IsLeast E a → IsGreatest E b →
      ∀ (f : ℕ → ℝ → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ p ∈ E, ∀ q ∈ E, p ≠ q → ∀ j ≤ m,
        |f j q - jetTaylor m j f p q| ≤ M * |q - p| ^ ((m : ℝ) + γ - (j : ℝ))) →
      ∀ x p : ℝ, p ∈ E →
        |gluedJet m m E f χ a b x - gluedJet m m E f χ a b p| ≤ C * M * |x - p| ^ γ := by
  obtain ⟨C, hC, hQuant⟩ := exists_abs_gluedJet_sub_jetTaylor_le_modulus m hχ hLeft hRight
  have hFour : 0 < (4 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C * (4 : ℝ) ^ γ, mul_pos hC hFour, ?_⟩
  intro E hE a b ha hb f M hM hData x p hp
  let r := 4 * |x - p|
  have hR : 0 ≤ r := by dsimp [r]; positivity
  have hWeightNonneg : 0 ≤ M * r ^ γ := by positivity
  have hMod := jetRemainderModulus_le_of_holder hM hγ hData r
  have hFinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMod
  have hReal : (jetRemainderModulus m E f r).toReal ≤ M * r ^ γ := by
    simpa only [ENNReal.toReal_ofReal hWeightNonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hMod
  rw [gluedJet_eqOn_set m m f χ a b hp, ← jetTaylor_top_apply m f p x]
  calc
    _ ≤ C * (jetRemainderModulus m E f r).toReal := by
      simpa only [Nat.sub_self, pow_zero, mul_one] using hQuant hE ha hb f (j := m) le_rfl hp hFinite
    _ ≤ C * (M * r ^ γ) := mul_le_mul_of_nonneg_left hReal hC.le
    _ = _ := by
      dsimp [r]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg _)]
      ring

/-- The highest actual derivative of the finite-order extension is globally
Hölder with the exponent and modulus scale specified by the jet data.

Math Workspace anchor: h-dc8073153e067273
-/
theorem exists_iteratedDeriv_gluedJet_holder (m : ℕ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hLeft : ∀ t ≤ (1 / 4 : ℝ), χ t = 0) (hRight : ∀ t ≥ (3 / 4 : ℝ), χ t = 1)
    {γ : ℝ} (hγ : 0 < γ) (hγOne : γ ≤ 1) :
    ∃ C > 0, ∀ {E : Set ℝ}, IsCompact E → ∀ {a b : ℝ}, IsLeast E a → IsGreatest E b →
      ∀ (f : ℕ → ℝ → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ p ∈ E, ∀ q ∈ E, p ≠ q → ∀ j ≤ m,
        |f j q - jetTaylor m j f p q| ≤ M * |q - p| ^ ((m : ℝ) + γ - (j : ℝ))) →
      ∀ x y : ℝ,
        |iteratedDeriv m (gluedJet m 0 E f χ a b) x -
          iteratedDeriv m (gluedJet m 0 E f χ a b) y| ≤ C * M * |x - y| ^ γ := by
  obtain ⟨C, hC, hSet⟩ := exists_gluedJet_top_holder_at_set m hχ hLeft hRight hγ.le
  obtain ⟨D, hD, hGap⟩ := exists_gapSmoothBlend_deriv_succ_and_holder_bound m hχ
  refine ⟨2 * C + D, by positivity, ?_⟩
  intro E hE a b ha hb f M hM hData x y
  let G := gluedJet m m E f χ a b
  have hOnGap (g : Gap E) (x y : ℝ) (hx : x ∈ Ioo g.left g.right)
      (hy : y ∈ Ioo g.left g.right) : |G x - G y| ≤ D * M * |x - y| ^ γ := by
    have hGapData (k : ℕ) (hk : k ≤ m) :
        |f k g.right - jetTaylor m k f g.left g.right| ≤
          M * (g.right - g.left) ^ ((m : ℝ) + γ - (k : ℝ)) := by
      simpa only [abs_of_pos (sub_pos.mpr g.left_lt_right)] using
        hData g.left g.left_mem g.right g.right_mem g.left_lt_right.ne k hk
    change |gluedJet m m E f χ a b x - gluedJet m m E f χ a b y| ≤ _
    rw [gluedJet_eqOn_gap m m f χ a b g hx, gluedJet_eqOn_gap m m f χ a b g hy]
    exact ((hGap g.left_lt_right hM hγ hγOne hGapData).2
      x ⟨hx.1.le,hx.2.le⟩ y ⟨hy.1.le,hy.2.le⟩).2
  have hConstantLeft (x y : ℝ) (hx : x < a) (hy : y < a) : G x = G y := by
    change gluedJet m m E f χ a b x = gluedJet m m E f χ a b y
    rw [gluedJet_eqOn_left m m f χ ha hx, gluedJet_eqOn_left m m f χ ha hy,
      jetTaylor_top_apply, jetTaylor_top_apply]
  have hConstantRight (x y : ℝ) (hx : b < x) (hy : b < y) : G x = G y := by
    change gluedJet m m E f χ a b x = gluedJet m m E f χ a b y
    rw [gluedJet_eqOn_right m m f χ ha hb hx, gluedJet_eqOn_right m m f χ ha hb hy,
      jetTaylor_top_apply, jetTaylor_top_apply]
  have hActual := iteratedDeriv_gluedJet_eq_of_tendsto_zero hE ha hb m f hχ hLeft hRight
    (jetRemainderModulus_tendsto_zero_of_holder hM hγ hData) (j := m) le_rfl
  rw [hActual]
  calc
    _ ≤ max (2 * (C * M)) (D * M) * |x - y| ^ γ :=
      abs_sub_le_rpow_of_whitney_pasting hE ha hb hγ.le (mul_nonneg hC.le hM)
        (hSet hE ha hb f hM hData) hOnGap hConstantLeft hConstantRight x y
    _ ≤ (2 * C + D) * M * |x - y| ^ γ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
      apply max_le
      · nlinarith [mul_nonneg hD.le hM]
      · nlinarith [mul_nonneg hC.le hM]

end MathLibrary.Analysis.WhitneyFiniteOrder
