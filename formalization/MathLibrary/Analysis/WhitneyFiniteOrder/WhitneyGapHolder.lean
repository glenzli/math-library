import MathLibrary.Analysis.WhitneyFiniteOrder.WhitneyGapBlendDef
import MathLibrary.Analysis.Gevrey.LocalClosure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set
open scoped ContDiff ENat

private theorem iteratedDeriv_succ_jetTaylor_zero (m : ℕ) (f : ℕ → ℝ → ℝ) (p x : ℝ) :
    iteratedDeriv (m + 1) (jetTaylor m 0 f p) x = 0 := by
  have hTop : jetTaylor m m f p = fun _ : ℝ => f m p := by
    funext y
    have hRange : m + 1 - m = 1 := by omega
    simp [jetTaylor, hRange]
  rw [iteratedDeriv_succ, iteratedDeriv_jetTaylor_zero le_rfl, hTop]
  simp

private theorem exists_positive_cutoff_derivative_bound (m : ℕ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) :
    ∃ B > 0, ∀ i ≤ m, ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv i χ t| ≤ B := by
  let S : ℝ → ℝ := fun t => ∑ i ∈ Finset.range (m + 1), |iteratedDeriv i χ t|
  have hS : Continuous S := by
    refine continuous_finset_sum _ (fun i _ => ?_)
    exact (hχ.continuous_iteratedDeriv i (WithTop.coe_le_coe.mpr le_top)).abs
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hS.continuousOn
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro i hi t ht
  have hSNorm : ‖S t‖ ≤ B := hB t ht
  have hNonneg : 0 ≤ S t := Finset.sum_nonneg (fun k _ => abs_nonneg _)
  calc
    _ ≤ S t := Finset.single_le_sum (fun k _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    _ = ‖S t‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hNonneg]
    _ ≤ B := hSNorm
    _ ≤ max 1 B := le_max_right _ _

/-- Differentiating the Whitney blend once beyond the jet order costs one inverse
gap length. The polynomial term with no cutoff derivative vanishes. -/
theorem abs_iteratedDeriv_succ_gapSmoothBlend_le_of_cutoff_bound
    {m : ℕ} {f : ℕ → ℝ → ℝ} {χ : ℝ → ℝ} {a b x M γ B : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hB : 0 ≤ B)
    (hCutoff : ∀ i ≤ m + 1, ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv i χ t| ≤ B)
    (hab : a < b) (hx : x ∈ Icc a b) (hM : 0 ≤ M)
    (hEndpoint : ∀ k ≤ m, |f k b - jetTaylor m k f a b| ≤
      M * (b - a) ^ ((m : ℝ) + γ - (k : ℝ))) :
    |iteratedDeriv (m + 1) (gapSmoothBlend m f χ a b) x| ≤
      ((2 : ℝ) ^ (m + 1) * B * ((m : ℝ) + 1)) * M * (b - a) ^ (γ - 1) := by
  let ℓ := b - a
  let w := M * ℓ ^ γ
  let D := ((m : ℝ) + 1) * w
  let cut : ℝ → ℝ := fun t => χ ((t - a) / ℓ)
  let G : ℝ → ℝ := fun t => jetTaylor m 0 f b t - jetTaylor m 0 f a t
  have hℓ : 0 < ℓ := sub_pos.mpr hab
  have hInverse : 0 < ℓ⁻¹ := inv_pos.mpr hℓ
  have hw : 0 ≤ w := mul_nonneg hM (Real.rpow_nonneg hℓ.le _)
  have hD : 0 ≤ D := mul_nonneg (by positivity) hw
  have hParam : (x - a) / ℓ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hℓ.le,
      (div_le_iff₀ hℓ).mpr (by rw [one_mul]; exact sub_le_sub_right hx.2 _)⟩
  have hSmoothCut : ContDiff ℝ ∞ cut := hχ.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hSmoothG : ContDiff ℝ ∞ G :=
    (contDiff_jetTaylor_zero m f b).sub (contDiff_jetTaylor_zero m f a)
  have hOrder : ((m : WithTop ℕ∞) + 1) ≤ (∞ : WithTop ℕ∞) := by
    rw [← Nat.cast_succ]
    exact WithTop.coe_le_coe.mpr le_top
  have hPolynomial : (jetPolynomial m f b - jetPolynomial m f a).eval = G := by
    funext t
    simpa only [iteratedDeriv_zero] using
      iteratedDeriv_jetPolynomial_sub_eq_jetTaylor_sub (Nat.zero_le m) f a b t
  have hGap (i : ℕ) (hi : i ≤ m) : |iteratedDeriv i G x| ≤ D * ℓ ^ (m - i) := by
    rw [← hPolynomial]
    apply abs_iteratedDeriv_jetPolynomial_sub_le_of_remainders hi hℓ.le hw
      (by rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]; dsimp [ℓ]; linarith [hx.1])
    intro k hk
    have hExponent : (m : ℝ) + γ - (k : ℝ) = γ + ((m - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk]
      ring
    have h := hEndpoint k hk
    rw [← show ℓ = b - a from rfl, hExponent, Real.rpow_add hℓ, Real.rpow_natCast, ← mul_assoc] at h
    exact h
  have hCut (i : ℕ) (hi : i ≤ m + 1) : |iteratedDeriv i cut x| ≤ ℓ⁻¹ ^ i * B := by
    have hAff (y : ℝ) : (y - a) / ℓ = ℓ⁻¹ * y + (-a / ℓ) := by
      simp only [div_eq_mul_inv]
      ring
    have hEval := iteratedDeriv_comp_affine_on_open isOpen_univ hχ.contDiffOn
      ℓ⁻¹ (-a / ℓ) i (show x ∈ (fun t : ℝ => ℓ⁻¹ * t + (-a / ℓ)) ⁻¹' univ from trivial)
    have hDerivative : iteratedDeriv i cut x = ℓ⁻¹ ^ i * iteratedDeriv i χ ((x - a) / ℓ) := by
      simpa only [← hAff, cut] using hEval
    rw [hDerivative, abs_mul, abs_pow, abs_of_pos hInverse]
    exact mul_le_mul_of_nonneg_left (hCutoff i hi _ hParam) (pow_nonneg hInverse.le _)
  have hTop : iteratedDeriv (m + 1) G x = 0 := by
    have haSmooth := ((contDiff_jetTaylor_zero m f a).of_le hOrder).contDiffAt (x := x)
    have hbSmooth := ((contDiff_jetTaylor_zero m f b).of_le hOrder).contDiffAt (x := x)
    change iteratedDeriv (m + 1) (fun t => jetTaylor m 0 f b t - jetTaylor m 0 f a t) x = 0
    rw [iteratedDeriv_fun_sub hbSmooth haSmooth, iteratedDeriv_succ_jetTaylor_zero,
      iteratedDeriv_succ_jetTaylor_zero, sub_zero]
  let term (i : ℕ) := ((m + 1).choose i : ℝ) * iteratedDeriv i cut x *
    iteratedDeriv (m + 1 - i) G x
  have hTermZero : term 0 = 0 := by
    simp only [term, Nat.sub_zero, hTop, mul_zero]
  have hBlend : iteratedDeriv (m + 1) (gapSmoothBlend m f χ a b) x =
      ∑ i ∈ Finset.range (m + 1), term (i + 1) := by
    change iteratedDeriv (m + 1) (fun t => jetTaylor m 0 f a t + cut t * G t) x = _
    rw [iteratedDeriv_fun_add (((contDiff_jetTaylor_zero m f a).of_le hOrder).contDiffAt)
      (((hSmoothCut.mul hSmoothG).of_le hOrder).contDiffAt),
      iteratedDeriv_succ_jetTaylor_zero, zero_add,
      iteratedDeriv_fun_mul ((hSmoothCut.of_le hOrder).contDiffAt)
        ((hSmoothG.of_le hOrder).contDiffAt)]
    change (∑ i ∈ Finset.range (m + 1 + 1), term i) = _
    rw [Finset.sum_range_succ', hTermZero, add_zero]
  have hTerm (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
      |term (i + 1)| ≤ ((m + 1).choose (i + 1) : ℝ) * (B * D * ℓ⁻¹) := by
    have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hRest : |iteratedDeriv (m + 1 - (i + 1)) G x| ≤ D * ℓ ^ i := by
      simpa only [Nat.add_sub_add_right, Nat.sub_sub_self hi'] using
        hGap (m - i) (Nat.sub_le m i)
    have hScale : ℓ⁻¹ ^ (i + 1) * ℓ ^ i = ℓ⁻¹ := by
      calc
        _ = ℓ⁻¹ * (ℓ⁻¹ ^ i * ℓ ^ i) := by rw [pow_succ]; ring
        _ = _ := by rw [← mul_pow, inv_mul_cancel₀ hℓ.ne', one_pow, mul_one]
    have hChoose : 0 ≤ ((m + 1).choose (i + 1) : ℝ) := Nat.cast_nonneg _
    dsimp only [term]
    rw [abs_mul, abs_mul, abs_of_nonneg hChoose]
    calc
      _ = ((m + 1).choose (i + 1) : ℝ) *
            (|iteratedDeriv (i + 1) cut x| * |iteratedDeriv (m + 1 - (i + 1)) G x|) := by ring
      _ ≤ ((m + 1).choose (i + 1) : ℝ) * ((ℓ⁻¹ ^ (i + 1) * B) * (D * ℓ ^ i)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hCut (i + 1) (Nat.succ_le_succ hi')) hRest (abs_nonneg _)
            (mul_nonneg (pow_nonneg hInverse.le _) hB)) hChoose
      _ = ((m + 1).choose (i + 1) : ℝ) * (B * D * (ℓ⁻¹ ^ (i + 1) * ℓ ^ i)) := by ring
      _ = _ := by rw [hScale]
  have hChooseSumFull : (∑ i ∈ Finset.range (m + 1 + 1), ((m + 1).choose i : ℝ)) =
      (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast Nat.sum_range_choose (m + 1)
  have hChooseSum : (∑ i ∈ Finset.range (m + 1), ((m + 1).choose (i + 1) : ℝ)) ≤
      (2 : ℝ) ^ (m + 1) := by
    have hSplit : (∑ i ∈ Finset.range (m + 1 + 1), ((m + 1).choose i : ℝ)) =
        (∑ i ∈ Finset.range (m + 1), ((m + 1).choose (i + 1) : ℝ)) +
          ((m + 1).choose 0 : ℝ) := by
      rw [Finset.sum_range_succ']
    calc
      _ ≤ (∑ i ∈ Finset.range (m + 1), ((m + 1).choose (i + 1) : ℝ)) +
            ((m + 1).choose 0 : ℝ) :=
        le_add_of_nonneg_right (Nat.cast_nonneg _)
      _ = _ := hSplit.symm.trans hChooseSumFull
  have hRealScale : ℓ ^ γ * ℓ⁻¹ = ℓ ^ (γ - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hℓ, Real.rpow_neg_one]
  rw [hBlend]
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), |term (i + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), ((m + 1).choose (i + 1) : ℝ) * (B * D * ℓ⁻¹) :=
      Finset.sum_le_sum hTerm
    _ = (∑ i ∈ Finset.range (m + 1), ((m + 1).choose (i + 1) : ℝ)) * (B * D * ℓ⁻¹) := by
      rw [← Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ (m + 1) * (B * D * ℓ⁻¹) :=
      mul_le_mul_of_nonneg_right hChooseSum (by positivity)
    _ = ((2 : ℝ) ^ (m + 1) * B * ((m : ℝ) + 1)) * M * (ℓ ^ γ * ℓ⁻¹) := by
      dsimp only [D, w]
      ring
    _ = _ := by rw [hRealScale]

/-- On the same gap, the mean-value estimate and the Hölder estimate use a
single constant depending only on the order and the smooth cutoff. -/
theorem exists_gapSmoothBlend_deriv_succ_and_holder_bound (m : ℕ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) :
    ∃ C > 0, ∀ {f : ℕ → ℝ → ℝ} {a b M γ : ℝ}, a < b → 0 ≤ M → 0 < γ → γ ≤ 1 →
      (∀ k ≤ m, |f k b - jetTaylor m k f a b| ≤
        M * (b - a) ^ ((m : ℝ) + γ - (k : ℝ))) →
      (∀ t ∈ Icc a b, |iteratedDeriv (m + 1) (gapSmoothBlend m f χ a b) t| ≤
        C * M * (b - a) ^ (γ - 1)) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        |iteratedDeriv m (gapSmoothBlend m f χ a b) x -
          iteratedDeriv m (gapSmoothBlend m f χ a b) y| ≤
          C * M * (b - a) ^ (γ - 1) * |x - y| ∧
        |iteratedDeriv m (gapSmoothBlend m f χ a b) x -
          iteratedDeriv m (gapSmoothBlend m f χ a b) y| ≤ C * M * |x - y| ^ γ := by
  obtain ⟨B, hB, hCutoff⟩ := exists_positive_cutoff_derivative_bound (m + 1) hχ
  let C := (2 : ℝ) ^ (m + 1) * B * ((m : ℝ) + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro f a b M γ hab hM hγ hγ₁ hEndpoint
  let ℓ := b - a
  let P := gapSmoothBlend m f χ a b
  let H := iteratedDeriv m P
  have hℓ : 0 < ℓ := sub_pos.mpr hab
  have hBound (t : ℝ) (ht : t ∈ Icc a b) : |iteratedDeriv (m + 1) P t| ≤
      C * M * ℓ ^ (γ - 1) :=
    abs_iteratedDeriv_succ_gapSmoothBlend_le_of_cutoff_bound hχ hB.le hCutoff hab ht hM hEndpoint
  refine ⟨hBound, ?_⟩
  have hOrder : ((m : WithTop ℕ∞) + 1) ≤ (∞ : WithTop ℕ∞) := by
    rw [← Nat.cast_succ]
    exact WithTop.coe_le_coe.mpr le_top
  have hSmooth := (contDiff_gapSmoothBlend m f hχ a b).of_le hOrder
  have hAt (t : ℝ) : HasDerivAt H (iteratedDeriv (m + 1) P t) t := by
    rw [iteratedDeriv_succ]
    exact (hSmooth.differentiable_iteratedDeriv' m t).hasDerivAt
  have hOrdered (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      |H x - H y| ≤ C * M * ℓ ^ (γ - 1) * |x - y| := by
    have hSubset : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hMean := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ => (hAt t).hasDerivWithinAt)
      (fun t ht => by simpa only [Real.norm_eq_abs] using hBound t (hSubset (Ico_subset_Icc_self ht)))
      y (right_mem_Icc.mpr hxy)
    calc
      _ = ‖H y - H x‖ := by rw [Real.norm_eq_abs, abs_sub_comm]
      _ ≤ C * M * ℓ ^ (γ - 1) * (y - x) := hMean
      _ = _ := by rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
  intro x hx y hy
  have hMean : |H x - H y| ≤ C * M * ℓ ^ (γ - 1) * |x - y| := by
    rcases le_total x y with hxy | hyx
    · exact hOrdered x y hx hy hxy
    · simpa only [abs_sub_comm] using hOrdered y x hy hx hyx
  refine ⟨hMean, ?_⟩
  change |H x - H y| ≤ C * M * |x - y| ^ γ
  by_cases hxy : x = y
  · subst y
    rw [sub_self, abs_zero]
    positivity
  have hDist : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hDistLe : |x - y| ≤ ℓ := by
    rw [abs_le]
    constructor <;> dsimp [ℓ] <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hAbsorb : ℓ ^ (γ - 1) * |x - y| ≤ |x - y| ^ γ := by
    calc
      _ ≤ |x - y| ^ (γ - 1) * |x - y| :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hDist hDistLe (sub_nonpos.mpr hγ₁))
          hDist.le
      _ = _ := by rw [← Real.rpow_add_one hDist.ne', sub_add_cancel]
  exact hMean.trans (by
    rw [mul_assoc (C * M)]
    exact mul_le_mul_of_nonneg_left hAbsorb (mul_nonneg hC.le hM))

/-- The order-two, exponent-one-half gap estimate, including the intermediate
third-derivative and mean-value bounds.

Math Workspace anchor: h-39134289b3eb7174
-/
theorem exists_quadratic_gapSmoothBlend_second_deriv_sqrt_bound {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) :
    ∃ C > 0, ∀ {f : ℕ → ℝ → ℝ} {a b M : ℝ}, a < b → 0 ≤ M →
      (∀ k ≤ 2, |f k b - jetTaylor 2 k f a b| ≤ M * (b - a) ^ ((2 : ℝ) + 1 / 2 - (k : ℝ))) →
      (∀ t ∈ Icc a b, |iteratedDeriv 3 (gapSmoothBlend 2 f χ a b) t| ≤
        C * M * (b - a) ^ (-(1 / 2 : ℝ))) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        |iteratedDeriv 2 (gapSmoothBlend 2 f χ a b) x -
          iteratedDeriv 2 (gapSmoothBlend 2 f χ a b) y| ≤
          C * M * (b - a) ^ (-(1 / 2 : ℝ)) * |x - y| ∧
        |iteratedDeriv 2 (gapSmoothBlend 2 f χ a b) x -
          iteratedDeriv 2 (gapSmoothBlend 2 f χ a b) y| ≤ C * M * Real.sqrt |x - y| := by
  obtain ⟨C, hC, hBound⟩ := exists_gapSmoothBlend_deriv_succ_and_holder_bound 2 hχ
  refine ⟨C, hC, ?_⟩
  intro f a b M hab hM hEndpoint
  simpa only [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.sqrt_eq_rpow] using
    hBound hab hM (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hEndpoint

end MathLibrary.Analysis.WhitneyFiniteOrder
