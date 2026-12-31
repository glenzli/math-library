import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic slope of a positive finite Maxwell relaxation spectrum -/

namespace MathLibrary.MathematicalRheology

open Filter Set
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι]

/-- The exponential moment of order `n` of the finite relaxation spectrum.
Its zeroth moment is the relaxation function after subtracting the plateau.

Math Workspace anchor: h-d18db5f87e51503a
-/
noncomputable def relaxationMoment (w a : ι → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i, w i * Real.exp (-(a i) * t) * a i ^ n

/-- The instantaneous relative decay rate of the relaxation function.

Math Workspace anchor: h-d18db5f87e51503a
-/
noncomputable def relaxationSlope (w a : ι → ℝ) (t : ℝ) : ℝ :=
  relaxationMoment w a 1 t / relaxationMoment w a 0 t

private theorem moment_zero_pos [Nonempty ι] (w a : ι → ℝ) (hw : ∀ i, 0 < w i) (t : ℝ) :
    0 < relaxationMoment w a 0 t := by
  simpa [relaxationMoment] using
    (Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos (-(a i) * t)))
      (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty))

private theorem moment_hasDerivAt (w a : ι → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (relaxationMoment w a n) (-relaxationMoment w a (n + 1) t) t := by
  have hEach (i : ι) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t => w i * Real.exp (-(a i) * t) * a i ^ n)
        (-(w i * Real.exp (-(a i) * t) * a i ^ (n + 1))) t := by
    refine (((hasDerivAt_const_mul (x := t) (-(a i))).exp.const_mul (w i)).mul_const
      (a i ^ n)).congr_deriv ?_
    rw [pow_succ]
    ring
  simpa only [relaxationMoment, Finset.sum_neg_distrib] using HasDerivAt.fun_sum hEach

/-- The first moment divided by the zeroth is the negative logarithmic
derivative of the plateau-subtracted relaxation function.

Math Workspace anchor: h-d18db5f87e51503a
-/
theorem relaxation_slope_eq_neg_deriv (w a : ι → ℝ) (t : ℝ) :
    relaxationSlope w a t = -deriv (relaxationMoment w a 0) t / relaxationMoment w a 0 t := by
  rw [(moment_hasDerivAt w a 0 t).deriv, neg_neg]
  rfl

variable [Nonempty ι]

/-- The decaying branch weights stay positive, sum to one after normalization,
and express the logarithmic slope as a weighted mean.

Math Workspace anchor: h-d18db5f87e51503a
-/
theorem relaxation_slope_normalized_weights (w a : ι → ℝ) (hw : ∀ i, 0 < w i) (t : ℝ) :
    let p := fun i => w i * Real.exp (-(a i) * t) / relaxationMoment w a 0 t
    (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧ relaxationSlope w a t = ∑ i, p i * a i := by
  have hF := moment_zero_pos w a hw t
  refine ⟨fun i => div_pos (mul_pos (hw i) (Real.exp_pos _)) hF, ?_, ?_⟩
  · dsimp
    have hDen : (∑ i, w i * Real.exp (-(a i) * t)) = relaxationMoment w a 0 t := by
      simp [relaxationMoment]
    rw [← Finset.sum_div, hDen, div_self hF.ne']
  · simp only [relaxationSlope, div_mul_eq_mul_div, ← Finset.sum_div, relaxationMoment, pow_one]

/-- The derivative is the negative variance of the rates under their
time-dependent positive weights.

Math Workspace anchor: h-d18db5f87e51503a
-/
theorem relaxation_slope_derivative (w a : ι → ℝ) (hw : ∀ i, 0 < w i) (t : ℝ) :
    HasDerivAt (relaxationSlope w a)
      (-(∑ i, w i * Real.exp (-(a i) * t) * (a i - relaxationSlope w a t) ^ 2) /
        relaxationMoment w a 0 t) t := by
  let q := relaxationSlope w a t
  let mass := relaxationMoment w a 0 t
  let first := relaxationMoment w a 1 t
  let second := relaxationMoment w a 2 t
  have hMass : 0 < mass := moment_zero_pos w a hw t
  have hVariance :
      (∑ i, w i * Real.exp (-(a i) * t) * (a i - q) ^ 2) =
        second - 2 * q * first + q ^ 2 * mass := by
    calc
      _ = ∑ i, (w i * Real.exp (-(a i) * t) * a i ^ 2 -
          (2 * q) * (w i * Real.exp (-(a i) * t) * a i) +
          q ^ 2 * (w i * Real.exp (-(a i) * t))) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, first, second, mass, relaxationMoment, pow_one, pow_zero, mul_one]
  refine (HasDerivAt.fun_div (moment_hasDerivAt w a 1 t) (moment_hasDerivAt w a 0 t)
    hMass.ne').congr_deriv ?_
  change ((-second) * mass - first * (-first)) / mass ^ 2 =
    -(∑ i, w i * Real.exp (-(a i) * t) * (a i - q) ^ 2) / mass
  rw [hVariance, show q = first / mass from rfl]
  field_simp [hMass.ne']
  ring

/-- The slope never increases, is constant for equal rates, and decreases
strictly whenever at least two positive-weight branches have different rates.

Math Workspace anchor: h-d18db5f87e51503a
-/
theorem relaxation_slope_monotone (w a : ι → ℝ) (hw : ∀ i, 0 < w i) :
    AntitoneOn (relaxationSlope w a) (Ioi 0) ∧
    (∀ r : ℝ, (∀ i, a i = r) → ∀ t, relaxationSlope w a t = r) ∧
    ((∃ i j, a i ≠ a j) → StrictAntiOn (relaxationSlope w a) (Ioi 0)) := by
  have hCont : Continuous (relaxationSlope w a) :=
    continuous_iff_continuousAt.mpr fun t => (relaxation_slope_derivative w a hw t).continuousAt
  have hTerm (t : ℝ) (i : ι) :
      0 ≤ w i * Real.exp (-(a i) * t) * (a i - relaxationSlope w a t) ^ 2 :=
    mul_nonneg (mul_pos (hw i) (Real.exp_pos _)).le (sq_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · refine antitoneOn_of_deriv_nonpos (convex_Ioi _) hCont.continuousOn
      (fun t _ => (relaxation_slope_derivative w a hw t).differentiableAt.differentiableWithinAt) ?_
    intro t _
    rw [(relaxation_slope_derivative w a hw t).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => hTerm t i))
      (moment_zero_pos w a hw t).le
  · intro r h t
    have hMom : relaxationMoment w a 1 t = r * relaxationMoment w a 0 t := by
      simp only [relaxationMoment, pow_one, pow_zero, mul_one, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [h i]
      ring
    rw [relaxationSlope, hMom, mul_div_cancel_right₀ _ (moment_zero_pos w a hw t).ne']
  · rintro ⟨i, j, hij⟩
    refine strictAntiOn_of_deriv_neg (convex_Ioi _) hCont.continuousOn ?_
    intro t _
    have hNotAll : ∃ i, a i ≠ relaxationSlope w a t := by
      by_contra! hall
      exact hij ((hall i).trans (hall j).symm)
    obtain ⟨k, hk⟩ := hNotAll
    have hPos : 0 < ∑ i, w i * Real.exp (-(a i) * t) * (a i - relaxationSlope w a t) ^ 2 :=
      Finset.sum_pos' (fun i _ => hTerm t i) ⟨k, Finset.mem_univ k,
        mul_pos (mul_pos (hw k) (Real.exp_pos _)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩
    rw [(relaxation_slope_derivative w a hw t).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hPos) (moment_zero_pos w a hw t)

omit [Nonempty ι] in
/-- The slope converges to the smallest rate in the spectrum.

Math Workspace anchor: h-d18db5f87e51503a
-/
theorem relaxation_slope_tendsto_min (w a : ι → ℝ) (hw : ∀ i, 0 < w i)
    (r : ℝ) (hr : IsLeast (range a) r) : Tendsto (relaxationSlope w a) atTop (𝓝 r) := by
  classical
  let slow := ∑ i, if a i = r then w i else 0
  obtain ⟨i₀, hi₀⟩ := hr.1
  have hSlow : 0 < slow := Finset.sum_pos' (fun i _ => by
    split_ifs
    · exact (hw i).le
    · exact le_rfl) ⟨i₀, Finset.mem_univ i₀, by simpa [hi₀] using hw i₀⟩
  have hScaled (n : ℕ) (t : ℝ) :
      relaxationMoment w a n t * Real.exp (r * t) =
        ∑ i, w i * Real.exp (-(a i - r) * t) * a i ^ n := by
    rw [relaxationMoment, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = w i * (Real.exp (-(a i) * t) * Real.exp (r * t)) * a i ^ n := by ring
      _ = _ := by rw [← Real.exp_add, show -(a i) * t + r * t = -(a i - r) * t by ring]
  have hLim (n : ℕ) :
      Tendsto (fun t => relaxationMoment w a n t * Real.exp (r * t)) atTop (𝓝 (slow * r ^ n)) := by
    have hEach (i : ι) :
        Tendsto (fun t : ℝ => w i * Real.exp (-(a i - r) * t) * a i ^ n) atTop
          (𝓝 ((if a i = r then w i else 0) * r ^ n)) := by
      by_cases hi : a i = r
      · simp [hi]
      · have hRate : 0 < a i - r :=
          sub_pos.mpr (lt_of_le_of_ne (hr.2 ⟨i, rfl⟩) (fun h => hi h.symm))
        have hT : Tendsto (fun t : ℝ => (a i - r) * t) atTop atTop :=
          Tendsto.const_mul_atTop hRate tendsto_id
        have hExp : Tendsto (fun t : ℝ => Real.exp (-(a i - r) * t)) atTop (𝓝 0) := by
          simpa only [Function.comp_apply, neg_mul] using
            Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hT)
        have h := ((tendsto_const_nhds (x := w i)).mul hExp).mul (tendsto_const_nhds (x := a i ^ n))
        simpa [hi] using h
    simpa [hScaled, slow, Finset.sum_mul] using
      tendsto_finset_sum Finset.univ (fun i _ => hEach i)
  have hRatio := (hLim 1).div (hLim 0) (by simpa using hSlow.ne')
  convert hRatio using 1
  · funext t
    exact (mul_div_mul_right _ _ (Real.exp_ne_zero _)).symm
  · congr 1
    simp [hSlow.ne']

/-- A nonempty finite relaxation spectrum realizes its minimum rate.

Math Workspace anchor: h-d18db5f87e51503a
-/
theorem relaxation_slope_limit (w a : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ r, IsLeast (range a) r ∧ Tendsto (relaxationSlope w a) atTop (𝓝 r) := by
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  have hLeast : IsLeast (range a) (a i) := by
    refine ⟨⟨i, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hmin j (Finset.mem_univ j)
  exact ⟨a i, hLeast, relaxation_slope_tendsto_min w a hw (a i) hLeast⟩

end MathLibrary.MathematicalRheology
