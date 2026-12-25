import MathLibrary.Analysis.Darboux
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.MeanValue

/-! # Taylor remainders on closed real intervals -/

open Set Filter MeasureTheory
open scoped ENat ENNReal Interval NNReal Topology

namespace MathLibrary.Analysis

open Darboux (orientedIntegral orientedIntegral_eq_sub_of_continuousOn
  orientedIntegral_eq_intervalIntegral_of_continuousOn)

private theorem affine_unit_mapsTo {a x α β : ℝ} (ha : a ∈ Icc α β) (hx : x ∈ Icc α β) :
    MapsTo (fun s : ℝ ↦ a + (x - a) * s) (uIcc 0 1) (Icc α β) := by
  rw [uIcc_of_le zero_le_one]
  intro s hs
  have hcomb := convex_Icc α β ha hx (sub_nonneg.mpr hs.2) hs.1
    (by ring : 1 - s + s = 1)
  change (1 - s) * a + s * x ∈ Icc α β at hcomb
  rwa [show (1 - s) * a + s * x = a + (x - a) * s by ring] at hcomb

/-- The integral remainder in its signed interval form and its normalized
form on `[0, 1]`. Both use derivatives within the original closed interval. -/
theorem taylor_oriented_integral_remainders {α β a x : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hαβ : α < β) (ha : a ∈ Icc α β) (hx : x ∈ Icc α β)
    (hf : ContDiffOn ℝ (n + 1) f (Icc α β)) :
    let d := iteratedDerivWithin (n + 1) f (Icc α β)
    let R := f x - taylorWithinEval f n (Icc α β) a x
    R = orientedIntegral (fun t ↦ (x - t) ^ n * d t) a x / (n.factorial : ℝ) ∧
      R = (x - a) ^ (n + 1) / (n.factorial : ℝ) *
        orientedIntegral (fun s ↦ (1 - s) ^ n * d (a + s * (x - a))) 0 1 := by
  intro d R
  let g (t : ℝ) := (x - t) ^ n * d t
  let ℓ (s : ℝ) := (1 - s) ^ n * d (a + s * (x - a))
  let P (t : ℝ) := taylorWithinEval f n (Icc α β) t x
  have hbox : uIcc a x ⊆ Icc α β := uIcc_subset_Icc ha hx
  have hu := uniqueDiffOn_Icc hαβ
  have hd : ContinuousOn d (Icc α β) := hf.continuousOn_iteratedDerivWithin (by norm_cast) hu
  have hg : ContinuousOn g (uIcc a x) :=
    (show ContinuousOn (fun t : ℝ ↦ (x - t) ^ n) (uIcc a x) by fun_prop).mul (hd.mono hbox)
  have hP : ContinuousOn P (uIcc a x) := (continuousOn_taylorWithinEval hu hf.of_succ).mono hbox
  have hder : ∀ t ∈ uIoo a x, HasDerivAt P ((n.factorial : ℝ)⁻¹ * g t) t := by
    intro t ht
    have hDiff := hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast n.lt_succ_self) hu
    simpa only [P, g, d, smul_eq_mul, mul_assoc] using
      taylorWithinEval_hasDerivAt_Ioo x hαβ (uIoo_subset_Ioo ha hx ht) hf.of_succ
        (hDiff.mono Ioo_subset_Icc_self)
  have hscaled : ContinuousOn (fun t ↦ (n.factorial : ℝ)⁻¹ * g t) (uIcc a x) :=
    continuousOn_const.mul hg
  have hFTC := (orientedIntegral_eq_sub_of_continuousOn hscaled hP hder).2
  have hraw : R = orientedIntegral g a x / (n.factorial : ℝ) := calc
    R = orientedIntegral (fun t ↦ (n.factorial : ℝ)⁻¹ * g t) a x := by
      simpa only [P, R, taylorWithinEval_self] using hFTC.symm
    _ = _ := by
      rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hscaled,
        orientedIntegral_eq_intervalIntegral_of_continuousOn hg,
        intervalIntegral.integral_const_mul, div_eq_inv_mul]
  have hτ := affine_unit_mapsTo ha hx
  have hℓ : ContinuousOn ℓ (uIcc 0 1) := by
    have hcomp := hd.comp (show ContinuousOn (fun s ↦ a + (x - a) * s) (uIcc 0 1) by fun_prop) hτ
    simpa only [ℓ, Function.comp_apply, mul_comm (x - a)] using
      (show ContinuousOn (fun s : ℝ ↦ (1 - s) ^ n) (uIcc 0 1) by fun_prop).mul hcomp
  have haffine : (x - a) * (∫ s : ℝ in 0..1, g (a + (x - a) * s)) = ∫ t in a..x, g t := by
    have he : a + (x - a) = x := by ring
    simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, he] using
      (intervalIntegral.smul_integral_comp_add_mul (f := g) (a := 0) (b := 1) (x - a) a)
  have hpoint : (fun s : ℝ ↦ g (a + (x - a) * s)) = fun s ↦ (x - a) ^ n * ℓ s := by
    funext s
    dsimp only [g, ℓ]
    rw [show x - (a + (x - a) * s) = (x - a) * (1 - s) by ring,
      mul_pow, mul_comm (x - a) s, mul_assoc]
  have hchange : orientedIntegral g a x = (x - a) ^ (n + 1) * orientedIntegral ℓ 0 1 := by
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hg,
      orientedIntegral_eq_intervalIntegral_of_continuousOn hℓ, ← haffine, hpoint,
      intervalIntegral.integral_const_mul, pow_succ]
    ring
  exact ⟨hraw, by rw [hraw, hchange]; ring⟩

private theorem weighted_unit_interval {g : ℝ → ℝ} (hg : ContinuousOn g (uIcc 0 1)) (n : ℕ) :
    ∃ s ∈ Ioo (0 : ℝ) 1,
      orientedIntegral (fun t ↦ (1 - t) ^ n * g t) 0 1 = g s / ((n : ℝ) + 1) := by
  let w (t : ℝ) := (1 - t) ^ n
  have hw : Continuous w := by fun_prop
  have hgw : ContinuousOn (fun t ↦ g t * w t) (uIcc 0 1) := hg.mul hw.continuousOn
  have hsub : Ioo (0 : ℝ) 1 ⊆ uIcc 0 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self
  have hwI : MeasureTheory.IntegrableOn w (Ioo (0 : ℝ) 1) :=
    (hw.continuousOn.integrableOn_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set
      Ioo_subset_Icc_self
  have hgwI : MeasureTheory.IntegrableOn (fun t ↦ g t * w t) (Ioo (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one] at hgw
    exact (hgw.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨s, hs, hmean⟩ := exists_eq_const_mul_setIntegral_of_nonneg
    (isConnected_Ioo zero_lt_one) measurableSet_Ioo (hg.mono hsub) hwI hgwI
    (fun t ht ↦ pow_nonneg (sub_nonneg.mpr ht.2.le) _)
  have htotal : (∫ t : ℝ in 0..1, w t) = 1 / ((n : ℝ) + 1) := by
    change (∫ t : ℝ in 0..1, (1 - t) ^ n) = _
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ n) 1, sub_self, sub_zero,
      integral_pow]
    simp
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    htotal] at hmean
  refine ⟨s, hs, ?_⟩
  change orientedIntegral (fun t ↦ w t * g t) 0 1 = _
  have hwg : ContinuousOn (fun t ↦ w t * g t) (uIcc 0 1) := hw.continuousOn.mul hg
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hwg]
  have hswap : (fun t ↦ w t * g t) = fun t ↦ g t * w t := funext fun t ↦ mul_comm _ _
  rw [hswap]
  simpa only [div_eq_mul_inv, one_div, one_mul] using hmean

/-- The real Taylor remainder has the sharp factorial bound and, at distinct
endpoints, is represented by a derivative at a strictly intermediate point. -/
theorem taylor_sharp_remainder_on_Icc {α β a x : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hαβ : α < β) (ha : a ∈ Icc α β) (hx : x ∈ Icc α β)
    (hf : ContDiffOn ℝ (n + 1) f (Icc α β)) :
    let d := iteratedDerivWithin (n + 1) f (Icc α β)
    let R := f x - taylorWithinEval f n (Icc α β) a x
    (∃ m ∈ uIcc a x, IsMaxOn (fun t ↦ |d t|) (uIcc a x) m ∧
      |R| ≤ |d m| * |x - a| ^ (n + 1) / ((n + 1).factorial : ℝ)) ∧
    (x ≠ a → ∃ ξ ∈ uIoo a x, R = d ξ * (x - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  intro d R
  have hd : ContinuousOn d (Icc α β) :=
    hf.continuousOn_iteratedDerivWithin (by norm_cast) (uniqueDiffOn_Icc hαβ)
  have hg : ContinuousOn (fun s : ℝ ↦ d (a + s * (x - a))) (uIcc 0 1) := by
    simpa [Function.comp_def, mul_comm (x - a)] using hd.comp
      (show ContinuousOn (fun s ↦ a + (x - a) * s) (uIcc 0 1) by fun_prop)
      (affine_unit_mapsTo ha hx)
  obtain ⟨s, hs, hweighted⟩ := weighted_unit_interval hg n
  let ξ := a + s * (x - a)
  have hξ (hax : x ≠ a) : ξ ∈ uIoo a x := by
    rcases lt_or_gt_of_ne hax with hl | hr
    · rw [uIoo_of_gt hl]
      change x < a + s * (x - a) ∧ a + s * (x - a) < a
      have hp := mul_pos hs.1 (sub_pos.mpr hl)
      have hq := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hl)
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [uIoo_of_lt hr]
      change a < a + s * (x - a) ∧ a + s * (x - a) < x
      have hp := mul_pos hs.1 (sub_pos.mpr hr)
      have hq := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hr)
      exact ⟨by nlinarith, by nlinarith⟩
  have hformula : R = d ξ * (x - a) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    have hnormalized := (taylor_oriented_integral_remainders (n := n) hαβ ha hx hf).2
    change R = (x - a) ^ (n + 1) / (n.factorial : ℝ) *
      orientedIntegral (fun s ↦ (1 - s) ^ n * d (a + s * (x - a))) 0 1 at hnormalized
    rw [hnormalized, hweighted, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      div_mul_div_comm]
    ring
  obtain ⟨m, hm, hmax⟩ := isCompact_uIcc.exists_isMaxOn
    ⟨a, left_mem_uIcc⟩ (hd.mono (uIcc_subset_Icc ha hx)).abs
  refine ⟨⟨m, hm, hmax, ?_⟩, fun hax ↦ ⟨ξ, hξ hax, hformula⟩⟩
  by_cases hax : x = a
  · simp [R, hax]
  · have hbound : |d ξ| ≤ |d m| := hmax (uIoo_subset_uIcc_self (hξ hax))
    have hfact : 0 ≤ ((n + 1).factorial : ℝ) := Nat.cast_nonneg _
    rw [hformula, abs_div, abs_mul, abs_pow, abs_of_nonneg hfact]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbound (pow_nonneg (abs_nonneg _) _)) hfact

private theorem taylor_eval_eq_sum_deriv {a x α β : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hαβ : α < β) (ha : a ∈ Icc α β) (hf : ContDiff ℝ n f) :
    taylorWithinEval f n (Icc α β) a x =
      ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f a / (k.factorial : ℝ) * (x - a) ^ k := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hαβ)
    (hf.of_le (by exact_mod_cast hkn)).contDiffAt ha, smul_eq_mul, div_eq_inv_mul]
  ring

private theorem taylor_error_of_deriv_bound {a x α β M : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hαβ : α < β) (ha : a ∈ Icc α β) (hx : x ∈ Icc α β)
    (hf : ContDiff ℝ (n + 1) f) (hM : ∀ t ∈ uIcc a x, |iteratedDeriv (n + 1) f t| ≤ M) :
    |f x - taylorWithinEval f n (Icc α β) a x| ≤ M * |x - a| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  obtain ⟨m, hm, _, herr⟩ := (taylor_sharp_remainder_on_Icc (n := n) hαβ ha hx hf.contDiffOn).1
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hαβ) hf.contDiffAt
    (uIcc_subset_Icc ha hx hm)] at herr
  exact herr.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hM m hm) (pow_nonneg (abs_nonneg _) _)) (Nat.cast_nonneg _))

private theorem sin_fourth_on_unit {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    taylorWithinEval Real.sin 4 (Icc (-1) 1) 0 x = x - x ^ 3 / 6 ∧
    |Real.sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 120 := by
  have hαβ : (-1 : ℝ) < 1 := by norm_num
  have ha : (0 : ℝ) ∈ Icc (-1) 1 := by norm_num
  have hpoly : taylorWithinEval Real.sin 4 (Icc (-1) 1) 0 x = x - x ^ 3 / 6 := by
    rw [taylor_eval_eq_sum_deriv hαβ ha Real.contDiff_sin]
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    ring
  refine ⟨hpoly, ?_⟩
  have h := taylor_error_of_deriv_bound (n := 4) hαβ ha hx Real.contDiff_sin
    (fun t _ ↦ Real.abs_iteratedDeriv_sin_le_one 5 t)
  rw [hpoly, sub_zero, one_mul] at h
  norm_num [Nat.factorial_succ] at h
  exact h

/-- The fourth-order sine polynomial on `[-1,1]` gives the stated error bound
and certifies the six-decimal rounding at `1/10`. -/
theorem sin_fourth_order_approximation :
    (∀ x ∈ Icc (-1 : ℝ) 1,
      taylorWithinEval Real.sin 4 (Icc (-1) 1) 0 x = x - x ^ 3 / 6 ∧
        |Real.sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 120) ∧
    |Real.sin (1 / 10) - (99833 / 1000000 : ℝ)| < 1 / 2000000 := by
  refine ⟨fun _ ↦ sin_fourth_on_unit, ?_⟩
  have hs := (sin_fourth_on_unit (x := 1 / 10) (by norm_num)).2
  calc
    _ ≤ |Real.sin (1 / 10) - (1 / 10 - (1 / 10 : ℝ) ^ 3 / 6)| +
        |(1 / 10 - (1 / 10 : ℝ) ^ 3 / 6) - 99833 / 1000000| := abs_sub_le _ _ _
    _ < _ := by norm_num at hs ⊢; linarith

private theorem cos_third_error_on_unit {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 4 / 24 := by
  have hαβ : (-1 : ℝ) < 1 := by norm_num
  have ha : (0 : ℝ) ∈ Icc (-1) 1 := by norm_num
  have hpoly : taylorWithinEval Real.cos 3 (Icc (-1) 1) 0 x = 1 - x ^ 2 / 2 := by
    rw [taylor_eval_eq_sum_deriv hαβ ha Real.contDiff_cos]
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    ring
  have h := taylor_error_of_deriv_bound (n := 3) hαβ ha hx Real.contDiff_cos
    (fun t _ ↦ Real.abs_iteratedDeriv_cos_le_one 4 t)
  rw [hpoly, sub_zero, one_mul] at h
  norm_num [Nat.factorial_succ] at h
  exact h

/-- The sine and cosine bounds give an explicit quadratic error for the
punctured quotient and its limit. -/
theorem sin_sub_mul_cos_div_cube :
    let q := fun x : ℝ ↦ (Real.sin x - x * Real.cos x) / x ^ 3
    (∀ x ∈ Icc (-1 : ℝ) 1, x ≠ 0 → |q x - 1 / 3| ≤ |x| ^ 2 / 20) ∧
      Tendsto q (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  intro q
  have hbound (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) (hx0 : x ≠ 0) :
      |q x - 1 / 3| ≤ |x| ^ 2 / 20 := by
    let rs := Real.sin x - (x - x ^ 3 / 6)
    let rc := Real.cos x - (1 - x ^ 2 / 2)
    have hrs : |rs| ≤ |x| ^ 5 / 120 := (sin_fourth_on_unit hx).2
    have hrc : |rc| ≤ |x| ^ 4 / 24 := cos_third_error_on_unit hx
    have heq : q x - 1 / 3 = (rs - x * rc) / x ^ 3 := by
      dsimp [q, rs, rc]
      field_simp
      ring
    rw [heq, abs_div, abs_pow]
    apply (div_le_iff₀ (pow_pos (abs_pos.mpr hx0) 3)).mpr
    calc
      |rs - x * rc| ≤ |rs| + |x * rc| := abs_sub _ _
      _ ≤ |x| ^ 5 / 120 + |x| * (|x| ^ 4 / 24) := by
        rw [abs_mul]
        exact add_le_add hrs (mul_le_mul_of_nonneg_left hrc (abs_nonneg _))
      _ = _ := by ring
  refine ⟨hbound, Metric.tendsto_nhdsWithin_nhds.mpr ?_⟩
  intro ε hε
  refine ⟨min 1 (Real.sqrt (20 * ε)), lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity)), ?_⟩
  intro x hx hdist
  have hδ : |x| < min 1 (Real.sqrt (20 * ε)) := by simpa [Real.dist_eq] using hdist
  have hmem : x ∈ Icc (-1 : ℝ) 1 := abs_le.mp (hδ.trans_le (min_le_left _ _)).le
  have hne : x ≠ 0 := by simpa using hx
  have hsq : |x| ^ 2 < 20 * ε := by
    rw [← Real.sq_sqrt (show 0 ≤ 20 * ε by positivity)]
    exact pow_lt_pow_left₀ (hδ.trans_le (min_le_right _ _)) (abs_nonneg _) (by decide)
  rw [Real.dist_eq]
  exact (hbound x hmem hne).trans_lt ((div_lt_iff₀ (by norm_num)).mpr (by linarith))

/-- The uniform factorial error bound for the Taylor expansion of `exp` on
`[-1,0]` first reaches one millionth at order nine. -/
theorem exp_taylor_negative_unit_factorial_error :
    (∀ (n : ℕ) (x : ℝ), x ∈ Icc (-1 : ℝ) 0 →
      |Real.exp x - ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ)| ≤
        1 / ((n + 1).factorial : ℝ)) ∧
    IsLeast {n : ℕ | 1 / ((n + 1).factorial : ℝ) ≤ 1 / 1000000} 9 := by
  have hder (n : ℕ) : iteratedDeriv n Real.exp = Real.exp := by
    simpa using iteratedDeriv_exp_const_mul n 1
  constructor
  · intro n x hx
    have hαβ : (-1 : ℝ) < 0 := by norm_num
    have ha : (0 : ℝ) ∈ Icc (-1) 0 := by norm_num
    have hm (t : ℝ) (ht : t ∈ uIcc 0 x) : |iteratedDeriv (n + 1) Real.exp t| ≤ 1 := by
      rw [hder, abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (uIcc_subset_Icc ha hx ht).2
    have h := taylor_error_of_deriv_bound hαβ ha hx Real.contDiff_exp hm
    have hpoly : taylorWithinEval Real.exp n (Icc (-1) 0) 0 x =
        ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) := by
      rw [taylor_eval_eq_sum_deriv hαβ ha Real.contDiff_exp]
      simp [hder, div_eq_inv_mul]
    rw [hpoly, sub_zero, one_mul] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hx.1, hx.2.trans zero_le_one⟩)
  · refine ⟨by norm_num [Nat.factorial_succ], ?_⟩
    intro n hn
    by_contra! hless
    have hfact : ((n + 1).factorial : ℝ) ≤ ((9 : ℕ).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : n + 1 ≤ 9)
    have hpos : 0 < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
    change 1 / ((n + 1).factorial : ℝ) ≤ (1 : ℝ) / 1000000 at hn
    have hlarge := (div_le_iff₀ hpos).mp hn
    have h9 : ((9 : ℕ).factorial : ℝ) = 362880 := by norm_num [Nat.factorial_succ]
    rw [h9] at hfact
    linarith

/-- `x^n √x` is `C^n` on `[0,1]` with zero Taylor polynomial at zero,
but admits no local remainder bound of order `n+1`. -/
theorem sqrt_power_remainder_obstruction (n : ℕ) :
    let g := fun x : ℝ ↦ x ^ n * Real.sqrt x
    ContDiffOn ℝ n g (Icc 0 1) ∧
    (∀ x, taylorWithinEval g n (Icc 0 1) 0 x = 0) ∧
    ¬ ∃ K > (0 : ℝ), ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) δ,
      |g x - taylorWithinEval g n (Icc 0 1) 0 x| ≤ K * x ^ (n + 1) := by
  intro g
  let p : ℝ := (n : ℝ) + 1 / 2
  let f (x : ℝ) := x ^ p
  have hgf : EqOn g f (Icc 0 1) := by
    intro x hx
    dsimp only [p, g, f]
    rw [Real.rpow_add_of_nonneg hx.1 (Nat.cast_nonneg _) (by norm_num),
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hcd : ContDiff ℝ n f := Real.contDiff_rpow_const_of_le (by dsimp [p]; linarith)
  have hcoeff (k : ℕ) (hk : k ≤ n) : iteratedDerivWithin k g (Icc 0 1) 0 = 0 := by
    have ha : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hpos : 0 < p - (k : ℝ) := by dsimp [p]; linarith
    rw [iteratedDerivWithin_congr hgf ha,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hcd.of_le (by exact_mod_cast hk)).contDiffAt ha,
      iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, Real.zero_rpow hpos.ne', mul_zero]
  have hTaylor (x : ℝ) : taylorWithinEval g n (Icc 0 1) 0 x = 0 := by
    rw [taylor_within_apply]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [hcoeff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_zero]
  refine ⟨hcd.contDiffOn.congr hgf, hTaylor, ?_⟩
  rintro ⟨K, hK, δ, hδ, hbound⟩
  let u : ℝ := min δ ((1 / (2 * K)) ^ (2 : ℕ))
  have ht : 0 < 1 / (2 * K) := by positivity
  have hu : 0 < u := lt_min hδ.1 (pow_pos ht 2)
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsafe : Real.sqrt u ≤ 1 / (2 * K) := by
    have hh := Real.sqrt_le_sqrt (min_le_right δ ((1 / (2 * K)) ^ 2))
    simpa only [Real.sqrt_sq ht.le] using hh
  have h := hbound u ⟨hu.le, min_le_left _ _⟩
  rw [hTaylor, sub_zero, show g u = u ^ n * Real.sqrt u from rfl,
    abs_of_nonneg (mul_nonneg (pow_nonneg hu.le _) hsu.le), pow_succ] at h
  have he : Real.sqrt u ≤ K * u := by
    apply le_of_mul_le_mul_left _ (pow_pos hu n)
    calc
      u ^ n * Real.sqrt u ≤ K * (u ^ n * u) := h
      _ = u ^ n * (K * u) := by ring
  have hlow : 1 ≤ K * Real.sqrt u := by
    apply le_of_mul_le_mul_left _ hsu
    calc
      Real.sqrt u * 1 = Real.sqrt u := mul_one _
      _ ≤ K * u := he
      _ = K * (Real.sqrt u) ^ 2 := congrArg (fun y ↦ K * y) (Real.sq_sqrt hu.le).symm
      _ = Real.sqrt u * (K * Real.sqrt u) := by ring
  have hhigh := mul_le_mul_of_nonneg_left hsafe hK.le
  have hcancel : K * (1 / (2 * K)) = 1 / 2 := by field_simp
  rw [hcancel] at hhigh
  linarith

/-- Ordinary ordered partial sums on a neighborhood induce a formal power
series on a smaller ball. Bounded terms at one positive interior radius give
absolute convergence on that smaller ball. -/
theorem powerSeriesAt_of_ordinary_sums {f : ℝ → ℝ} {a r : ℝ} {c : ℕ → ℝ}
    (hr : 0 < r) (h : ∀ y : ℝ, |y| < r →
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n * y ^ n) atTop (𝓝 (f (a + y)))) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c) a := by
  let s : ℝ≥0 := ⟨r / 2, by linarith⟩
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hs : 0 < (s : ℝ) := by change 0 < r / 2; linarith
  have hsr : (s : ℝ) < r := by change r / 2 < r; linarith
  let A (N : ℕ) := ∑ n ∈ Finset.range N, c n * (s : ℝ) ^ n
  have hA : Tendsto A atTop (𝓝 (f (a + (s : ℝ)))) := h s (by rwa [abs_of_pos hs])
  have hNext : Tendsto (fun n ↦ A (n + 1)) atTop (𝓝 (f (a + (s : ℝ)))) :=
    hA.comp (tendsto_add_atTop_nat 1)
  have hterm : Tendsto (fun n ↦ c n * (s : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [A, Finset.sum_range_succ, add_sub_cancel_left, sub_self] using hNext.sub hA
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hterm)
  have hp : (s : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound M fun n ↦ by
    simp only [p, FormalMultilinearSeries.ofScalars_norm]
    have hb := hM _ (mem_range_self n)
    simpa only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hs] using hb
  refine ⟨s, ⟨hp, ENNReal.coe_pos.mpr (show 0 < s from hs), ?_⟩⟩
  intro y hy
  have hyr : |y| < r := by
    have hys : |y| < (s : ℝ) := by simpa [Metric.eball_coe, Metric.mem_ball, Real.dist_eq] using hy
    exact hys.trans hsr
  have hmem := Metric.eball_subset_eball hp hy
  have hsum : Summable (fun n ↦ c n * y ^ n) := by
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using p.summable hmem
  have hval := tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat (h y hyr)
  have hh : HasSum (fun n ↦ c n * y ^ n) (f (a + y)) := hval ▸ hsum.hasSum
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hh

/-- Real analyticity at a point in an open domain is equivalent to ordinary
convergence of a scalar power series in a ball contained in that domain. -/
theorem analyticAt_iff_ordinary_power_expansion {f : ℝ → ℝ} {a : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (ha : a ∈ U) :
    AnalyticAt ℝ f a ↔ ∃ r > (0 : ℝ), Metric.ball a r ⊆ U ∧ ∃ c : ℕ → ℝ,
      ∀ y : ℝ, |y| < r →
        Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n * y ^ n) atTop (𝓝 (f (a + y))) := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := h.hasFPowerSeriesAt
    obtain ⟨u, hu, huU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
    obtain ⟨v, hv, hvR⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds (x := (0 : ℝ)) hR.r_pos)
    refine ⟨min u v, lt_min hu hv, (Metric.ball_subset_ball (min_le_left _ _)).trans huU,
      fun n ↦ iteratedDeriv n f a / (n.factorial : ℝ), ?_⟩
    intro y hy
    have hyv : y ∈ Metric.ball (0 : ℝ) v := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hy.trans_le (min_le_right _ _)
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      (hR.hasSum (hvR hyv)).tendsto_sum_nat
  · rintro ⟨r, hr, _, c, hc⟩
    exact (powerSeriesAt_of_ordinary_sums hr hc).analyticAt

/-- An ordinary local power expansion of a real function has its actual
derivatives divided by factorials as coefficients. -/
theorem ordinary_power_expansion_coefficients {f : ℝ → ℝ} {a r : ℝ} {c : ℕ → ℝ}
    (hr : 0 < r) (h : ∀ y : ℝ, |y| < r →
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n * y ^ n) atTop (𝓝 (f (a + y)))) :
    ∀ n : ℕ, c n = iteratedDeriv n f a / (n.factorial : ℝ) := by
  have hp := powerSeriesAt_of_ordinary_sums hr h
  have he := hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  exact fun n ↦ congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ he) n

private theorem iteratedFDeriv_expNegInvGlue_zero (n : ℕ) :
    iteratedFDeriv ℝ n expNegInvGlue 0 = 0 := by
  cases n with
  | zero =>
      ext
      simp [iteratedFDeriv_zero_apply]
  | succ n =>
      have hzero : EqOn expNegInvGlue (fun _ : ℝ ↦ (0 : ℝ)) (Iic 0) :=
        fun _ hx ↦ expNegInvGlue.zero_of_nonpos hx
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Iic 0)
        (expNegInvGlue.contDiff (n := (n + 1 : ℕ))).contDiffAt (show (0 : ℝ) ∈ Iic 0 by simp),
        iteratedFDerivWithin_congr hzero (by simp) (n + 1),
        iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero n)]
      rfl

/-- The smooth real function `exp(-1/x²)` extended by zero at the origin
has every derivative zero there and is not analytic there. -/
theorem smooth_flat_exp_square :
    let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else Real.exp (-1 / x ^ 2)
    ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ (∀ n : ℕ, iteratedDeriv n f 0 = 0) ∧ ¬ AnalyticAt ℝ f 0 := by
  intro f
  let q : ℝ → ℝ := fun x ↦ x ^ 2
  have hform : f = expNegInvGlue ∘ q := by
    funext x
    by_cases hx : x = 0
    · simp [f, q, hx]
    · have hpos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      simp [f, q, expNegInvGlue, hx, hpos.not_ge, div_eq_mul_inv]
  have hq : ContDiff ℝ (↑(⊤ : ℕ∞)) q := contDiff_id.pow 2
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) expNegInvGlue := expNegInvGlue.contDiff
  have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) f := hform ▸ hg.comp hq
  have hflat (n : ℕ) : iteratedDeriv n f 0 = 0 := by
    let S : ℝ := ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i q 0‖
    have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
    have hle := norm_iteratedFDeriv_comp_le (n := n) hg hq
      (WithTop.coe_le_coe.mpr le_top) 0 (C := 0) (D := 1 + S)
      (fun i _ ↦ by simp [q, iteratedFDeriv_expNegInvGlue_zero i])
      (fun i hi hin ↦ by
        have hterm : ‖iteratedFDeriv ℝ i q 0‖ ≤ S :=
          Finset.single_le_sum (f := fun k ↦ ‖iteratedFDeriv ℝ k q 0‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
        exact hterm.trans ((show S ≤ 1 + S by linarith).trans
          (le_self_pow₀ (by linarith) (Nat.ne_of_gt (Nat.succ_le_iff.mp hi)))))
    have hz : iteratedFDeriv ℝ n f 0 = 0 := by
      rw [hform]
      exact norm_le_zero_iff.mp (by simpa using hle)
    simp [iteratedDeriv_eq_iteratedFDeriv, hz]
  refine ⟨hcd, hflat, fun hf ↦ ?_⟩
  have hp := hf.hasFPowerSeriesAt
  have hseries : FormalMultilinearSeries.ofScalars ℝ
      (fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℝ)) = 0 := by
    ext n
    simp [hflat]
  have hzero := hp.locally_zero_iff.mpr hseries
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hzero
  have hr' : 0 < r / 2 := by linarith
  have hmem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr']
    linarith
  have hpos : 0 < f (r / 2) := by simp [f, hr'.ne', Real.exp_pos]
  exact hpos.ne' (hball hmem)

/-- A factorial bound for all positive-order derivatives on the centered
closed interval gives local analyticity and the stated common remainder bound. -/
theorem analyticAt_of_uniform_factorial_bound {f : ℝ → ℝ} {a r A B : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hB : 0 < B)
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f (Icc (a - r) (a + r)))
    (hder : ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Icc (a - r) (a + r),
      |iteratedDerivWithin k f (Icc (a - r) (a + r)) t| ≤ A * B ^ k * (k.factorial : ℝ)) :
    AnalyticAt ℝ f a ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min r (1 / B) →
      ∀ n : ℕ, ∀ x : ℝ, |x - a| ≤ ρ →
        |f x - taylorWithinEval f n (Icc (a - r) (a + r)) a x| ≤ A * (B * ρ) ^ (n + 1) := by
  let s := Icc (a - r) (a + r)
  let T (n : ℕ) := taylorWithinEval f n s a
  have hinterval : a - r < a + r := by linarith
  have ha : a ∈ s := ⟨by linarith, by linarith⟩
  have hx (x : ℝ) (h : |x - a| ≤ r) : x ∈ s := by
    obtain ⟨hl, hu⟩ := abs_le.mp h
    exact ⟨by linarith, by linarith⟩
  have herror (n : ℕ) (x : ℝ) (h : |x - a| ≤ r) :
      |f x - T n x| ≤ A * (B * |x - a|) ^ (n + 1) := by
    have hfn : ContDiffOn ℝ (n + 1) f s := hf.of_le (by norm_cast; exact le_top)
    obtain ⟨m, hm, _, hbound⟩ :=
      (taylor_sharp_remainder_on_Icc hinterval ha (hx x h) hfn).1
    have hdm := hder (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) m
      (uIcc_subset_Icc ha (hx x h) hm)
    have hN : 0 < ((n + 1).factorial : ℝ) := by positivity
    calc
      |f x - T n x| ≤ |iteratedDerivWithin (n + 1) f s m| * |x - a| ^ (n + 1) /
          ((n + 1).factorial : ℝ) := hbound
      _ ≤ (A * B ^ (n + 1) * ((n + 1).factorial : ℝ)) * |x - a| ^ (n + 1) /
          ((n + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdm (by positivity)) hN.le
      _ = A * (B * |x - a|) ^ (n + 1) := by
        rw [mul_pow]
        rw [show A * B ^ (n + 1) * ((n + 1).factorial : ℝ) * |x - a| ^ (n + 1) =
          (A * (B ^ (n + 1) * |x - a| ^ (n + 1))) * ((n + 1).factorial : ℝ) by ring,
          mul_div_cancel_right₀ _ hN.ne']
  refine ⟨?_, ?_⟩
  · have hq : 0 < min r (1 / B) := lt_min hr (by positivity)
    apply (powerSeriesAt_of_ordinary_sums hq (c := fun n ↦
      iteratedDerivWithin n f s a / (n.factorial : ℝ)) ?_).analyticAt
    intro y hy
    have hyr : |y| ≤ r := hy.le.trans (min_le_left _ _)
    have hyB : B * |y| < 1 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hB).mp (hy.trans_le (min_le_right _ _))
    apply (tendsto_add_atTop_iff_nat 1).mp
    have hpoly (n : ℕ) : T n (a + y) =
        ∑ k ∈ Finset.range (n + 1), iteratedDerivWithin k f s a / (k.factorial : ℝ) * y ^ k := by
      simp only [T, taylor_within_apply, add_sub_cancel_left, smul_eq_mul, div_eq_inv_mul,
        mul_comm, mul_assoc]
    simp_rw [← hpoly]
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hgeom : Tendsto (fun n : ℕ ↦ (B * |y|) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hyB).comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hgeom.const_mul A)
    simpa only [Real.dist_eq, abs_sub_comm (T n (a + y)), add_sub_cancel_left] using
      herror n (a + y) (by simpa only [add_sub_cancel_left] using hyr)
  · intro ρ _ hρ n x hxu
    have hxr := hxu.trans (hρ.le.trans (min_le_left _ _))
    exact (herror n x hxr).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hxu hB.le) _) hA.le)

/-- Bounds for all derivatives at the center alone allow a nonanalytic
function, even when it is smooth on the entire centered closed interval. -/
theorem pointwise_factorial_bound_does_not_imply_analyticity {r A B : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hB : 0 < B) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f (Icc (-r) r) ∧
      (∀ k : ℕ, 1 ≤ k →
        |iteratedDerivWithin k f (Icc (-r) r) 0| ≤ A * B ^ k * (k.factorial : ℝ)) ∧
      ¬ AnalyticAt ℝ f 0 := by
  obtain ⟨hf, hzero, hna⟩ := smooth_flat_exp_square
  refine ⟨_, hf.contDiffOn, fun k _ ↦ ?_, hna⟩
  have hfk : ContDiff ℝ k (fun x : ℝ ↦ if x = 0 then 0 else Real.exp (-1 / x ^ 2)) :=
    hf.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith : -r < r))
    hfk.contDiffAt (by constructor <;> linarith), hzero k, abs_zero]
  positivity

end MathLibrary.Analysis
