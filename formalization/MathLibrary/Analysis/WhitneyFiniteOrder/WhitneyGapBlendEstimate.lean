import MathLibrary.Analysis.WhitneyFiniteOrder.WhitneyGapBlendDef
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Nat.Choose.Sum

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set
open scoped ContDiff ENat ENNReal

private theorem iteratedDeriv_rescaled_cutoff {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (i : ℕ) (a ℓ x : ℝ) :
    iteratedDeriv i (fun t : ℝ => χ ((t - a) / ℓ)) x =
      ℓ⁻¹ ^ i * iteratedDeriv i χ ((x - a) / ℓ) := by
  have hOrder : (i : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hShift := congrFun (iteratedDeriv_comp_sub_const i (fun t : ℝ => χ (ℓ⁻¹ * t)) a) x
  change iteratedDeriv i (fun t : ℝ => χ (ℓ⁻¹ * (t - a))) x =
    iteratedDeriv i (fun t : ℝ => χ (ℓ⁻¹ * t)) (x - a) at hShift
  rw [iteratedDeriv_comp_const_mul (hχ.of_le hOrder)] at hShift
  simpa only [div_eq_mul_inv, mul_comm _ ℓ⁻¹] using hShift

private theorem abs_iteratedDeriv_rescaled_cutoff_mul_le {m j : ℕ} {χ G : ℝ → ℝ}
    {a ℓ x B D : ℝ} (hj : j ≤ m) (hℓ : 0 < ℓ) (hParam : (x - a) / ℓ ∈ Icc 0 1)
    (hχ : ContDiff ℝ ∞ χ) (hSmoothG : ContDiff ℝ ∞ G) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hCutoff : ∀ i ≤ m, ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv i χ t| ≤ B)
    (hGap : ∀ i ≤ m, |iteratedDeriv i G x| ≤ D * ℓ ^ (m - i)) :
    |iteratedDeriv j (fun t : ℝ => χ ((t - a) / ℓ) * G t) x| ≤
      (2 : ℝ) ^ m * B * D * ℓ ^ (m - j) := by
  let cut (t : ℝ) := χ ((t - a) / ℓ)
  have hSmoothCut : ContDiff ℝ ∞ cut :=
    hχ.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hOrder : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hInverse : 0 < ℓ⁻¹ := inv_pos.mpr hℓ
  have hCut (i : ℕ) (hi : i ≤ m) :
      |iteratedDeriv i cut x| ≤ ℓ⁻¹ ^ i * B := by
    change |iteratedDeriv i (fun t : ℝ => χ ((t - a) / ℓ)) x| ≤ _
    rw [iteratedDeriv_rescaled_cutoff hχ, abs_mul, abs_pow, abs_of_pos hInverse]
    exact mul_le_mul_of_nonneg_left (hCutoff i hi _ hParam) (pow_nonneg hInverse.le _)
  let term (i : ℕ) := (j.choose i : ℝ) * iteratedDeriv i cut x * iteratedDeriv (j - i) G x
  change |iteratedDeriv j (fun t => cut t * G t) x| ≤ _
  rw [iteratedDeriv_fun_mul ((hSmoothCut.of_le hOrder).contDiffAt)
    ((hSmoothG.of_le hOrder).contDiffAt)]
  change |∑ i ∈ Finset.range (j + 1), term i| ≤ _
  have hTerm (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
      |term i| ≤ (j.choose i : ℝ) * (B * D * ℓ ^ (m - j)) := by
    have hiJ : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hiRest : j - i ≤ m := (Nat.sub_le _ _).trans hj
    have hExponent : m - (j - i) = m - j + i := by omega
    have hScale : ℓ⁻¹ ^ i * ℓ ^ (m - (j - i)) = ℓ ^ (m - j) := by
      calc
        _ = ℓ ^ (m - j) * (ℓ⁻¹ ^ i * ℓ ^ i) := by rw [hExponent, pow_add]; ring
        _ = _ := by rw [← mul_pow, inv_mul_cancel₀ hℓ.ne', one_pow, mul_one]
    have hChoose : 0 ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
    dsimp only [term]
    rw [abs_mul, abs_mul, abs_of_nonneg hChoose]
    calc
      _ = (j.choose i : ℝ) * (|iteratedDeriv i cut x| * |iteratedDeriv (j - i) G x|) := by ring
      _ ≤ (j.choose i : ℝ) * ((ℓ⁻¹ ^ i * B) * (D * ℓ ^ (m - (j - i)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hCut i (hiJ.trans hj)) (hGap (j - i) hiRest)
            (abs_nonneg _) (mul_nonneg (pow_nonneg hInverse.le _) hB)) hChoose
      _ = (j.choose i : ℝ) * (B * D * (ℓ⁻¹ ^ i * ℓ ^ (m - (j - i)))) := by ring
      _ = _ := by rw [hScale]
  have hBinomial : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), |term i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (B * D * ℓ ^ (m - j)) :=
      Finset.sum_le_sum hTerm
    _ = (2 : ℝ) ^ j * (B * D * ℓ ^ (m - j)) := by rw [← Finset.sum_mul, hBinomial]
    _ ≤ (2 : ℝ) ^ m * (B * D * ℓ ^ (m - j)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
        (mul_nonneg (mul_nonneg hB hD) (pow_nonneg hℓ.le _))
    _ = _ := by ring

/-- The estimate (34.4) with an explicit bound for the finitely many cutoff
derivatives on the unit interval. -/
theorem abs_iteratedDeriv_gapSmoothBlend_sub_jetTaylor_le_of_cutoff_bound
    {m j : ℕ} {E : Set ℝ} {f : ℕ → ℝ → ℝ} {χ : ℝ → ℝ} {a b x q B : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hB : 0 ≤ B)
    (hCutoff : ∀ i ≤ m, ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv i χ t| ≤ B)
    (ha : a ∈ E) (hb : b ∈ E) (hj : j ≤ m) (hab : a < b) (hx : x ∈ Icc a b) (hq : q ∈ ({a, b} : Set ℝ))
    (hFinite : jetRemainderModulus m E f (b - a) ≠ ⊤) :
    |iteratedDeriv j (gapSmoothBlend m f χ a b) x - jetTaylor m j f q x| ≤
      (((m : ℝ) + 1) * ((2 : ℝ) ^ m * B + 1)) *
        (jetRemainderModulus m E f (b - a)).toReal * (b - a) ^ (m - j) := by
  let ℓ := b - a
  let D := ((m : ℝ) + 1) * (jetRemainderModulus m E f ℓ).toReal
  let G (t : ℝ) := jetTaylor m 0 f b t - jetTaylor m 0 f a t
  have hLength : 0 < ℓ := sub_pos.mpr hab
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hParam : (x - a) / ℓ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hLength.le,
      (div_le_iff₀ hLength).mpr (by rw [one_mul]; exact sub_le_sub_right hx.2 _)⟩
  have hSmoothG : ContDiff ℝ ∞ G := (contDiff_jetTaylor_zero m f b).sub (contDiff_jetTaylor_zero m f a)
  have hPolynomial : (jetPolynomial m f b - jetPolynomial m f a).eval = G := by
    funext t
    simpa only [iteratedDeriv_zero] using
      iteratedDeriv_jetPolynomial_sub_eq_jetTaylor_sub (Nat.zero_le m) f a b t
  have hGap (i : ℕ) (hi : i ≤ m) : |iteratedDeriv i G x| ≤ D * ℓ ^ (m - i) := by
    rw [← hPolynomial]
    exact abs_iteratedDeriv_jetPolynomial_gap_le_modulus ha hb hi hab hx hFinite
  have hProduct := abs_iteratedDeriv_rescaled_cutoff_mul_le hj hLength hParam hχ hSmoothG hB hD
    hCutoff hGap
  have hSmoothCutoff : ContDiff ℝ ∞ (fun t : ℝ => χ ((t - a) / ℓ)) :=
    hχ.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hOrder : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hBlend :
      iteratedDeriv j (gapSmoothBlend m f χ a b) x = jetTaylor m j f a x +
        iteratedDeriv j (fun t : ℝ => χ ((t - a) / ℓ) * G t) x := by
    change iteratedDeriv j (fun t : ℝ => jetTaylor m 0 f a t + χ ((t - a) / ℓ) * G t) x = _
    rw [iteratedDeriv_fun_add (((contDiff_jetTaylor_zero m f a).of_le hOrder).contDiffAt)
      (((hSmoothCutoff.mul hSmoothG).of_le hOrder).contDiffAt), iteratedDeriv_jetTaylor_zero hj]
  have hLeft : |iteratedDeriv j (gapSmoothBlend m f χ a b) x - jetTaylor m j f a x| ≤
      (2 : ℝ) ^ m * B * D * ℓ ^ (m - j) := by
    rw [hBlend, add_sub_cancel_left]
    exact hProduct
  have hEndpoint : |jetTaylor m j f a x - jetTaylor m j f q x| ≤ D * ℓ ^ (m - j) := by
    simp only [mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · rw [sub_self, abs_zero]
      exact mul_nonneg hD (pow_nonneg hLength.le _)
    · rw [abs_sub_comm, ← iteratedDeriv_jetPolynomial_sub_eq_jetTaylor_sub hj, hPolynomial]
      exact hGap j hj
  calc
    _ ≤ |iteratedDeriv j (gapSmoothBlend m f χ a b) x - jetTaylor m j f a x| +
        |jetTaylor m j f a x - jetTaylor m j f q x| := abs_sub_le _ _ _
    _ ≤ (2 : ℝ) ^ m * B * D * ℓ ^ (m - j) + D * ℓ ^ (m - j) := add_le_add hLeft hEndpoint
    _ = _ := by dsimp only [D, ℓ]; ring

private theorem exists_cutoff_derivative_bound (m : ℕ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ∃ B ≥ 0, ∀ i ≤ m, ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv i χ t| ≤ B := by
  have hForOrder (i : ℕ) : ∃ A : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv i χ t| ≤ A := by
    have hOrder : (i : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    simpa only [Real.norm_eq_abs] using
      isCompact_Icc.exists_bound_of_continuousOn (hχ.continuous_iteratedDeriv i hOrder).continuousOn
  choose A hA using hForOrder
  let B := ∑ i ∈ Finset.range (m + 1), max 0 (A i)
  refine ⟨B, Finset.sum_nonneg (fun i _ => le_max_left 0 (A i)), ?_⟩
  intro i hi t ht
  calc
    _ ≤ A i := hA i t ht
    _ ≤ max 0 (A i) := le_max_right _ _
    _ ≤ B := Finset.single_le_sum (fun k _ => le_max_left 0 (A k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- The constant in (34.4) depends only on the finite order and the
chosen smooth cutoff, uniformly for both endpoints and all gaps.

Math Workspace anchor: h-a4d4d8909dbdfb87
-/
theorem exists_abs_iteratedDeriv_gapSmoothBlend_sub_jetTaylor_le_modulus
    (m : ℕ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ∃ C > 0, ∀ {E : Set ℝ} {f : ℕ → ℝ → ℝ} {j : ℕ} {a b x q : ℝ},
      a ∈ E → b ∈ E → j ≤ m → a < b → x ∈ Icc a b → q ∈ ({a, b} : Set ℝ) →
      jetRemainderModulus m E f (b - a) ≠ ⊤ →
      |iteratedDeriv j (gapSmoothBlend m f χ a b) x - jetTaylor m j f q x| ≤
        C * (jetRemainderModulus m E f (b - a)).toReal * (b - a) ^ (m - j) := by
  obtain ⟨B, hB, hCutoff⟩ := exists_cutoff_derivative_bound m hχ
  refine ⟨((m : ℝ) + 1) * ((2 : ℝ) ^ m * B + 1), by positivity, ?_⟩
  intro E f j a b x q ha hb hj hab hx hq hFinite
  exact abs_iteratedDeriv_gapSmoothBlend_sub_jetTaylor_le_of_cutoff_bound
    hχ hB hCutoff ha hb hj hab hx hq hFinite

/-- The same gap estimate with an extended-real modulus. -/
theorem exists_ofReal_abs_iteratedDeriv_gapSmoothBlend_sub_jetTaylor_le_modulus
    (m : ℕ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ∃ C > 0, ∀ {E : Set ℝ} {f : ℕ → ℝ → ℝ} {j : ℕ} {a b x q : ℝ},
      a ∈ E → b ∈ E → j ≤ m → a < b → x ∈ Icc a b → q ∈ ({a, b} : Set ℝ) →
      ENNReal.ofReal |iteratedDeriv j (gapSmoothBlend m f χ a b) x - jetTaylor m j f q x| ≤
        ENNReal.ofReal (C * (b - a) ^ (m - j)) * jetRemainderModulus m E f (b - a) := by
  obtain ⟨C, hC, hBound⟩ := exists_abs_iteratedDeriv_gapSmoothBlend_sub_jetTaylor_le_modulus m hχ
  refine ⟨C, hC, ?_⟩
  intro E f j a b x q ha hb hj hab hx hq
  let M := jetRemainderModulus m E f (b - a)
  have hLength : 0 < b - a := sub_pos.mpr hab
  have hFactor : 0 < C * (b - a) ^ (m - j) := by positivity
  change _ ≤ ENNReal.ofReal (C * (b - a) ^ (m - j)) * M
  by_cases hTop : M = ⊤
  · rw [hTop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hFactor)]
    exact le_top
  · calc
      _ ≤ ENNReal.ofReal (C * M.toReal * (b - a) ^ (m - j)) :=
        ENNReal.ofReal_le_ofReal (hBound ha hb hj hab hx hq hTop)
      _ = ENNReal.ofReal ((C * (b - a) ^ (m - j)) * M.toReal) := by congr 1; ring
      _ = _ := by rw [ENNReal.ofReal_mul hFactor.le, ENNReal.ofReal_toReal hTop]

end MathLibrary.Analysis.WhitneyFiniteOrder
