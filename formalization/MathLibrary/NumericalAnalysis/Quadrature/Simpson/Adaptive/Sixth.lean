import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Adaptive.Remainders
import Mathlib.Analysis.Calculus.Taylor

/-! # The sixth-order error for the five-node correction -/

open Finset Set Polynomial MeasureTheory intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.Simpson

noncomputable section

/-- Math Workspace anchor: h-56cdb0796f16310f
A bounded second derivative controls the first-order Taylor remainder with factor one half. -/
theorem quadratic_regularity_bound {u v w : ℝ → ℝ} {a b m M x : ℝ}
    (hm : m ∈ Icc a b) (hx : x ∈ Icc a b)
    (du : ∀ t ∈ Icc a b, HasDerivWithinAt u (v t) (Icc a b) t)
    (dv : ∀ t ∈ Icc a b, HasDerivWithinAt v (w t) (Icc a b) t)
    (bound : ∀ t ∈ Icc a b, |w t| ≤ M) :
    |u x - u m - v m * (x - m)| ≤ M * (x - m) ^ 2 / 2 := by
  have first (t : ℝ) (ht : t ∈ Icc a b) : |v t - v m| ≤ M * |t - m| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le dv
        (fun z hz => by simpa only [Real.norm_eq_abs] using bound z hz) hm ht
  have signed (ε : ℝ) (he : |ε| ≤ 1) :
      ε * (u x - u m - v m * (x - m)) ≤ M * (x - m) ^ 2 / 2 := by
    let Φ := fun t : ℝ => M * (t - m) ^ 2 / 2 - ε * (u t - u m - v m * (t - m))
    let derivative := fun t : ℝ => M * (t - m) - ε * (v t - v m)
    have phi (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt Φ (derivative t) (Icc a b) t := by
      have ht' := ((hasDerivAt_id t).sub_const m).hasDerivWithinAt (s := Icc a b)
      have poly := ((ht'.pow 2).const_mul M).div_const 2
      convert poly.sub ((((du t ht).sub_const (u m)).sub (ht'.const_mul (v m))).const_mul ε) using 1
      simp only [derivative, id_eq]
      ring
    have amplitude (t : ℝ) (ht : t ∈ Icc a b) :
        |ε * (v t - v m)| ≤ M * |t - m| := by
      rw [abs_mul]
      exact ((mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans_eq (one_mul _)).trans (first t ht)
    have cont : ContinuousOn Φ (Icc a b) := fun t ht => (phi t ht).continuousWithinAt
    have atBase : Φ m = 0 := by simp [Φ]
    have nonnegative : 0 ≤ Φ x := by
      rcases le_total m x with right | left
      · have inclusion : Icc m b ⊆ Icc a b := Icc_subset_Icc hm.1 le_rfl
        have mono : MonotoneOn Φ (Icc m b) := by
          apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc m b) (cont.mono inclusion)
          · intro t ht
            exact (phi t (inclusion (interior_subset ht))).mono (interior_subset.trans inclusion)
          · intro t ht
            have ht' : t ∈ Icc m b := interior_subset ht
            have h := le_abs_self (ε * (v t - v m))
            have h₁ := amplitude t (inclusion ht')
            rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)] at h₁
            exact sub_nonneg.mpr (h.trans h₁)
        rw [← atBase]
        exact mono ⟨le_rfl, hm.2⟩ ⟨right, hx.2⟩ right
      · have inclusion : Icc a m ⊆ Icc a b := Icc_subset_Icc le_rfl hm.2
        have anti : AntitoneOn Φ (Icc a m) := by
          apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a m) (cont.mono inclusion)
          · intro t ht
            exact (phi t (inclusion (interior_subset ht))).mono (interior_subset.trans inclusion)
          · intro t ht
            have ht' : t ∈ Icc a m := interior_subset ht
            have h := neg_abs_le (ε * (v t - v m))
            have h₁ := amplitude t (inclusion ht')
            rw [abs_of_nonpos (sub_nonpos.mpr ht'.2)] at h₁
            change M * (t - m) - ε * (v t - v m) ≤ 0
            linarith
        rw [← atBase]
        exact anti ⟨hx.1, left⟩ ⟨hm.1, le_rfl⟩ left
    exact sub_nonneg.mp nonnegative
  rw [abs_le]
  constructor
  · have h := signed (-1) (by norm_num)
    linarith
  · simpa only [one_mul] using signed 1 (by norm_num)

/-- Math Workspace anchor: h-c03013793aac67cf
The midpoint degree-five Taylor polynomial yields the original explicit seventh-power bound. -/
theorem simpson_corrected_sixth_bound {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (smooth : ContDiffOn ℝ 6 f (Icc a b))
    (sixth : ∀ t ∈ Icc a b, |iteratedDerivWithin 6 f (Icc a b) t| ≤ M) :
    |(∫ x in a..b, f x) - simpsonCorrected f a b| ≤ M * (b - a) ^ 7 / 172800 := by
  let I := Icc a b
  let m := panelMidpoint a b
  let D := fun k : ℕ => iteratedDerivWithin k f I
  let P := fun k : ℕ => taylorWithinEval (D k) (5 - k) I m
  have hm : m ∈ I := by
    change a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b
    constructor <;> linarith
  have m_nonneg : 0 ≤ M := (abs_nonneg (D 6 m)).trans (sixth m hm)
  have next (k : ℕ) : D (k + 1) = derivWithin (D k) I := by
    funext t
    exact iteratedDerivWithin_succ
  have pstep (k : ℕ) (hk : k < 5) (x : ℝ) : HasDerivAt (P k) (P (k + 1) x) x := by
    unfold P
    rw [show 5 - k = (4 - k) + 1 by omega, show 5 - (k + 1) = 4 - k by omega, next]
    exact hasDerivAt_taylorWithinEval_succ (D k) (4 - k)
  have pc (k : ℕ) (hk : k < 5) : Continuous (P k) := continuous_iff_continuousAt.mpr
    (fun x => (pstep k hk x).continuousAt)
  have fourth_formula (x : ℝ) : P 4 x = D 4 m + (x - m) * D 5 m := by
    change taylorWithinEval (D 4) 1 I m x = _
    have h : iteratedDerivWithin 1 (D 4) I m = D 5 m := by
      change iteratedDerivWithin (0 + 1) (D 4) I m = _
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_zero, ← next 4]
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    norm_num [smul_eq_mul, h]
  let p : ℝ[X] := ∑ k ∈ range 6, C (((Nat.factorial k : ℝ)⁻¹) * D k m) * (X - C m) ^ k
  have p_eval : p.eval = P 0 := by
    funext x
    have zero : D 0 = f := by simp [D]
    change p.eval x = taylorWithinEval (D 0) 5 I m x
    rw [zero, taylor_within_apply]
    simp only [p, eval_finset_sum, eval_mul, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul]
    apply sum_congr rfl
    intro k _
    change ((Nat.factorial k : ℝ)⁻¹ * D k m) * (x - m) ^ k = ((Nat.factorial k : ℝ)⁻¹ * (x - m) ^ k) * D k m
    ring
  have degree : p.natDegree ≤ 5 := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    apply (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    rw [natDegree_X_sub_C, mul_one]
    exact Nat.le_of_lt_succ (mem_range.mp hk)
  let g := fun t => f t - P 0 t
  let dg := fun k t => D k t - P k t
  have fourth_smooth : ContDiffOn ℝ 4 f I := smooth.of_le (by norm_num)
  have c4 := c4_of_contDiffOn hab fourth_smooth
  have gc : C4OnInterval g (dg 1) (dg 2) (dg 3) (dg 4) a b :=
    { continuous_f := c4.continuous_f.sub (pc 0 (by decide)).continuousOn
      continuous_first := c4.continuous_first.sub (pc 1 (by decide)).continuousOn
      continuous_second := c4.continuous_second.sub (pc 2 (by decide)).continuousOn
      continuous_third := c4.continuous_third.sub (pc 3 (by decide)).continuousOn
      continuous_fourth := c4.continuous_fourth.sub (pc 4 (by decide)).continuousOn
      deriv_f := fun t ht => (c4.deriv_f t ht).sub (pstep 0 (by decide) t)
      deriv_first := fun t ht => (c4.deriv_first t ht).sub (pstep 1 (by decide) t)
      deriv_second := fun t ht => (c4.deriv_second t ht).sub (pstep 2 (by decide) t)
      deriv_third := fun t ht => (c4.deriv_third t ht).sub (pstep 3 (by decide) t) }
  have bound (t : ℝ) (ht : t ∈ I) : |dg 4 t - 0| ≤ M * (b - a) ^ 2 / 8 := by
    change |D 4 t - P 4 t - 0| ≤ _
    rw [sub_zero, fourth_formula, sub_add_eq_sub_sub, mul_comm (t - m)]
    have h := quadratic_regularity_bound hm ht
      (fun x hx => interval_iterated_hasDerivWithinAt (k := 4) hab smooth (by decide) hx)
      (fun x hx => interval_iterated_hasDerivWithinAt (k := 5) hab smooth (by decide) hx) sixth
    have hdist : |t - m| ≤ (b - a) / 2 := by
      change t ∈ Icc a b at ht
      rw [abs_le]
      dsimp [m, panelMidpoint]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have sq : (t - m) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdist _
    calc
      _ ≤ M * (t - m) ^ 2 / 2 := h
      _ ≤ M * ((b - a) / 2) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sq m_nonneg) (by norm_num)
      _ = _ := by ring
  have removal : (∫ x in a..b, g x) - simpsonCorrected g a b =
      (∫ x in a..b, f x) - simpsonCorrected f a b := by
    have f_int : IntervalIntegrable f volume a b := c4.continuous_f.intervalIntegrable_of_Icc hab.le
    have p_int : IntervalIntegrable (P 0) volume a b := (pc 0 (by decide)).intervalIntegrable _ _
    have exact_p := simpsonCorrected_polynomial p degree a b
    rw [p_eval] at exact_p
    unfold g
    rw [integral_sub f_int p_int, simpsonCorrected_sub, exact_p]
    ring
  have error := simpson_diagnostic_deviation (c := 0) hab gc bound
  rw [removal] at error
  exact error.trans_eq (by ring)

end
end MathLibrary.NumericalAnalysis.Quadrature.Simpson
