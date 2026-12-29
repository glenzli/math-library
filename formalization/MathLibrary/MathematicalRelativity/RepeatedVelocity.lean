import MathLibrary.MathematicalRelativity.VelocityComposition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! # Iterating a fixed positive collinear velocity change -/

namespace MathLibrary.MathematicalRelativity

open Filter
open scoped Topology

noncomputable section

/-- Rapidity after `n` successive same-axis frame changes with relative speed `c / 3`.
Math Workspace anchor: h-ebbe54a642d9e990 -/
def repeatedThirdRapidity (n : ℕ) : ℝ :=
  (n : ℝ) / 2 * Real.log 2

/-- The velocity of the resulting frame relative to the original frame.
Math Workspace anchor: h-ebbe54a642d9e990 -/
def repeatedThirdVelocity (c : ℝ) (n : ℕ) : ℝ :=
  c * Real.tanh (repeatedThirdRapidity n)

private theorem one_third_rapidity : Real.artanh (1 / 3) = Real.log 2 / 2 := by
  rw [Real.artanh_eq_half_log (show (1 / 3 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)]
  rw [show (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 by norm_num]
  ring

private theorem tanh_exp_double (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq, Real.exp_neg, two_mul, Real.exp_add]
  have he := Real.exp_pos x
  have hden := add_pos he (inv_pos.mpr he)
  have hden₂ : 0 < Real.exp x * Real.exp x + 1 := by positivity
  field_simp [he.ne', hden.ne', hden₂.ne']

/-- The actual matrix power is the boost at negative accumulated rapidity and represents the
claimed velocity. The velocity also has the stated rational formula in `2 ^ n`.
Math Workspace anchor: h-ebbe54a642d9e990 -/
theorem repeatedThird_boost_and_velocity {c : ℝ} (hc : 0 < c) (n : ℕ) :
    (velocityMatrix (1 / 3)) ^ n = boostMatrix (-(repeatedThirdRapidity n)) ∧
    (velocityMatrix (1 / 3)) ^ n = velocityMatrix (repeatedThirdVelocity c n / c) ∧
    |repeatedThirdVelocity c n / c| < 1 ∧
    repeatedThirdVelocity c n = c * (((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ n + 1)) := by
  have hstep : |(1 / 3 : ℝ)| < 1 := by norm_num
  have hM (k : ℕ) : (velocityMatrix (1 / 3)) ^ k = boostMatrix (-(repeatedThirdRapidity k)) := by
    rw [velocityMatrix_eq_boost_neg_artanh hstep, one_third_rapidity]
    induction k with
    | zero => simp [repeatedThirdRapidity, boostMatrix_zero]
    | succ k ih =>
      rw [pow_succ, ih, boostMatrix_mul]
      congr 1
      simp [repeatedThirdRapidity, Nat.cast_succ]
      ring
  have hβ : repeatedThirdVelocity c n / c = Real.tanh (repeatedThirdRapidity n) :=
    mul_div_cancel_left₀ _ hc.ne'
  have hallow : |repeatedThirdVelocity c n / c| < 1 := by
    rw [hβ, abs_lt]
    exact ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  refine ⟨hM n, ?_, hallow, ?_⟩
  · rw [hM, velocityMatrix_eq_boost_neg_artanh hallow, hβ, Real.artanh_tanh]
  · unfold repeatedThirdVelocity
    rw [tanh_exp_double, show 2 * repeatedThirdRapidity n = (n : ℝ) * Real.log 2 by
      unfold repeatedThirdRapidity; ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- The strict threshold is crossed for exactly the indices starting at eight.
Math Workspace anchor: h-ebbe54a642d9e990 -/
theorem repeatedThird_velocity_threshold {c : ℝ} (hc : 0 < c) (n : ℕ) :
    99 * c / 100 < repeatedThirdVelocity c n ↔ 8 ≤ n := by
  have hd : 0 < (2 : ℝ) ^ n + 1 := by positivity
  rw [(repeatedThird_boost_and_velocity hc n).2.2.2,
    show 99 * c / 100 = c * (99 / 100) by ring, mul_lt_mul_iff_right₀ hc, lt_div_iff₀ hd]
  have h : (99 / 100 : ℝ) * (2 ^ n + 1) < 2 ^ n - 1 ↔ 199 < (2 : ℝ) ^ n := by
    constructor <;> intro h <;> linarith
  rw [h]
  constructor
  · intro hn
    by_contra! hsmall
    have hpow := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (Nat.le_of_lt_succ hsmall)
    norm_num at hpow
    linarith
  · intro hn
    have hpow := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hn
    norm_num at hpow
    linarith

private theorem repeatedThird_speed_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (repeatedThirdVelocity c) atTop (𝓝 c) := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  have hden : Tendsto (fun n : ℕ => (2 : ℝ) ^ n + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) hpow
  have hinv : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have heq : repeatedThirdVelocity c = fun n => c - (2 * c) * ((2 : ℝ) ^ n + 1)⁻¹ := by
    funext n
    rw [(repeatedThird_boost_and_velocity hc n).2.2.2, ← div_eq_mul_inv]
    field_simp [show (2 : ℝ) ^ n + 1 ≠ 0 by positivity]
    ring
  rw [heq]
  simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)

/-- Read the `q` null coordinate of the image of the unit time-axis vector.
Math Workspace anchor: h-ebbe54a642d9e990 -/
def timeAxisNullReadout (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  M 0 0 - M 1 0

/-- The velocities tend to `c`. The continuous null-coordinate readout of the actual
matrix powers diverges to infinity, so the matrices have no finite limit.
Math Workspace anchor: h-ebbe54a642d9e990 -/
theorem repeatedThird_velocity_and_matrix_limits {c : ℝ} (hc : 0 < c) :
    Tendsto (repeatedThirdVelocity c) atTop (𝓝 c) ∧
    (∀ n : ℕ, timeAxisNullReadout ((velocityMatrix (1 / 3)) ^ n) =
      (2 : ℝ) ^ ((n : ℝ) / 2)) ∧
    Tendsto (fun n : ℕ => timeAxisNullReadout ((velocityMatrix (1 / 3)) ^ n)) atTop atTop ∧
    ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      Tendsto (fun n : ℕ => (velocityMatrix (1 / 3)) ^ n) atTop (𝓝 M) := by
  have hExp (n : ℕ) :
      timeAxisNullReadout ((velocityMatrix (1 / 3)) ^ n) = Real.exp (repeatedThirdRapidity n) := by
    rw [(repeatedThird_boost_and_velocity hc n).1]
    change Real.cosh (-(repeatedThirdRapidity n)) - Real.sinh (-(repeatedThirdRapidity n)) = _
    simpa only [neg_neg] using Real.cosh_sub_sinh (-(repeatedThirdRapidity n))
  have hExpPow (n : ℕ) :
      Real.exp (repeatedThirdRapidity n) = Real.exp (Real.log 2 / 2) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    unfold repeatedThirdRapidity
    ring
  have he : 1 < Real.exp (Real.log 2 / 2) := Real.one_lt_exp_iff.mpr (by
    have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    linarith)
  have hunbounded : Tendsto (fun n : ℕ => timeAxisNullReadout ((velocityMatrix (1 / 3)) ^ n))
      atTop atTop := by
    simpa only [hExp, hExpPow] using tendsto_pow_atTop_atTop_of_one_lt he
  refine ⟨repeatedThird_speed_tendsto hc, ?_, hunbounded, ?_⟩
  · intro n
    rw [hExp, Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num)]
    congr 1
    unfold repeatedThirdRapidity
    ring
  · rintro ⟨M, hM⟩
    have hC : Continuous timeAxisNullReadout := by unfold timeAxisNullReadout; fun_prop
    exact (not_tendsto_atTop_of_tendsto_nhds (hC.continuousAt.tendsto.comp hM)) hunbounded

end

end MathLibrary.MathematicalRelativity
