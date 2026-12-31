import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite relaxation differences and Hankel positivity -/

namespace MathLibrary.MathematicalRheology

open Function Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The samples in (9.1), with positive exponential nodes represented by their
values between successive observation times.

Math Workspace anchor: h-516d5a9a8e67a498
-/
noncomputable def finiteRelaxationSample (w z : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ j, w j * z j ^ k

private def powerCharacter (z : ℝ) : AddChar ℕ ℝ where
  toFun k := z ^ k
  map_zero_eq_one' := pow_zero z
  map_add_eq_mul' _ _ := pow_add z _ _

private theorem power_forward_diff (z : ℝ) (k l : ℕ) :
    (fwdDiff (1 : ℕ))^[l] (fun t : ℕ => z ^ t) k = (z - 1) ^ l * z ^ k := by
  simpa only [powerCharacter, AddChar.coe_mk, pow_one] using
    fwdDiff_addChar_eq (powerCharacter z) k 1 l

private theorem alternating_diff_formula (w z : ι → ℝ) (k l : ℕ) :
    (-1 : ℝ) ^ l * (fwdDiff (1 : ℕ))^[l] (finiteRelaxationSample w z) k =
      ∑ j, w j * z j ^ k * (1 - z j) ^ l := by
  have hSamples : finiteRelaxationSample w z = ∑ j, w j • (fun t : ℕ => z j ^ t) := by
    funext t
    simp [finiteRelaxationSample, Finset.sum_apply, smul_eq_mul]
  rw [hSamples, fwdDiff_iter_finset_sum]
  simp only [Finset.sum_apply, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul,
    power_forward_diff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hSign : (1 - z j) ^ l = (-1 : ℝ) ^ l * (z j - 1) ^ l := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hSign]
  ring

/-- The explicit alternating differences in (9.3) are nonnegative at every
index and order for positive weights and nodes in `(0,1)`.

Math Workspace anchor: h-516d5a9a8e67a498
-/
theorem finite_relaxation_alternating_diffs (w z : ι → ℝ) (hw : ∀ j, 0 < w j)
    (hz : ∀ j, 0 < z j ∧ z j < 1) (k l : ℕ) :
    let d := (-1 : ℝ) ^ l * (fwdDiff (1 : ℕ))^[l] (finiteRelaxationSample w z) k
    d = (∑ j, w j * z j ^ k * (1 - z j) ^ l) ∧ 0 ≤ d := by
  refine ⟨alternating_diff_formula w z k l, ?_⟩
  dsimp only
  rw [alternating_diff_formula]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hw j).le (pow_nonneg (hz j).1.le k))
      (pow_nonneg (sub_nonneg.mpr (hz j).2.le) l)

/-- An `r` by `r` Hankel matrix as in Section 9.2, with entries `s (i + j)`.

Math Workspace anchor: h-516d5a9a8e67a498
-/
def sampledHankel (r : ℕ) (s : ℕ → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  .of fun i j => s (i.val + j.val)

private theorem hankel_quadratic (w z : ι → ℝ) {r : ℕ} (v : Fin r → ℝ) :
    v ⬝ᵥ (sampledHankel r (finiteRelaxationSample w z) *ᵥ v) =
      ∑ j, w j * (∑ i : Fin r, v i * z j ^ i.val) ^ 2 := by
  classical
  let V : Matrix (Fin r) ι ℝ := .of fun i j => z j ^ i.val
  have hFactor : sampledHankel r (finiteRelaxationSample w z) = V * diagonal w * Vᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [sampledHankel, Matrix.of_apply, finiteRelaxationSample, Matrix.mul_diagonal,
      Matrix.transpose_apply, V, pow_add]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hEval (j : ι) : (Vᵀ *ᵥ v) j = ∑ i : Fin r, v i * z j ^ i.val := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hFactor, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, hEval]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The ordinary Hankel matrix of a nonnegatively weighted finite spectrum is
positive semidefinite.

Math Workspace anchor: h-516d5a9a8e67a498
-/
theorem sampled_hankel_posSemidef (w z : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (r : ℕ) :
    (sampledHankel r (finiteRelaxationSample w z)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · change (sampledHankel r (finiteRelaxationSample w z))ᴴ = _
    ext i j
    simp [sampledHankel, Nat.add_comm]
  · have hv : star v = v := by ext i; simp
    rw [hv, hankel_quadratic]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)

/-- Subtracting the one-sample shift gives the weighted sum of polynomial
squares with weights `w j * (1 - z j)`.

Math Workspace anchor: h-516d5a9a8e67a498
-/
theorem sampled_hankel_difference_quadratic (w z : ι → ℝ) (hw : ∀ j, 0 < w j)
    (hz : ∀ j, 0 < z j ∧ z j < 1) {r : ℕ} (v : Fin r → ℝ) :
    let s := finiteRelaxationSample w z
    let H := sampledHankel r s - sampledHankel r (fun k => s (k + 1))
    v ⬝ᵥ (H *ᵥ v) = (∑ j, w j * (1 - z j) * (∑ i : Fin r, v i * z j ^ i.val) ^ 2) ∧
      0 ≤ v ⬝ᵥ (H *ᵥ v) := by
  have hDiff : sampledHankel r (finiteRelaxationSample w z) -
      sampledHankel r (fun k => finiteRelaxationSample w z (k + 1)) =
      sampledHankel r (finiteRelaxationSample (fun j => w j * (1 - z j)) z) := by
    ext i j
    simp only [Matrix.sub_apply, sampledHankel, Matrix.of_apply, finiteRelaxationSample,
      ← Finset.sum_sub_distrib, pow_succ]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  dsimp only
  rw [hDiff, hankel_quadratic]
  exact ⟨rfl, Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hw j).le (sub_nonneg.mpr (hz j).2.le)) (sq_nonneg _)⟩

/-- The three sample values in Exercise 9.3. Subsequent values are unused.

Math Workspace anchor: h-516d5a9a8e67a498
-/
noncomputable def hankelCounterexampleSample : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | _ => 0

/-- The two first-order differences, the second-order difference and all
alternating difference signs available from the three samples.

Math Workspace anchor: h-516d5a9a8e67a498
-/
theorem hankel_counterexample_diffs :
    let s := hankelCounterexampleSample
    (∀ k < 2, -(fwdDiff (1 : ℕ) s k) = 1 / 2) ∧
    (fwdDiff (1 : ℕ))^[2] s 0 = 0 ∧
    ∀ k l : ℕ, k + l ≤ 2 → 0 ≤ (-1 : ℝ) ^ l * (fwdDiff (1 : ℕ))^[l] s k := by
  dsimp only
  have hFirst (k : ℕ) (hk : k < 2) :
      -(fwdDiff (1 : ℕ) hankelCounterexampleSample k) = 1 / 2 := by
    interval_cases k <;> norm_num [fwdDiff, hankelCounterexampleSample]
  have hSecond : (fwdDiff (1 : ℕ))^[2] hankelCounterexampleSample 0 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, iterate_succ_apply', iterate_one]
    norm_num [fwdDiff, hankelCounterexampleSample]
  refine ⟨hFirst, hSecond, fun k l hkl => ?_⟩
  have hk : k ≤ 2 := by omega
  have hl : l ≤ 2 := by omega
  interval_cases l
  · interval_cases k <;> norm_num [hankelCounterexampleSample]
  · norm_num [iterate_one, hFirst k (by omega)]
  · obtain rfl : k = 0 := by omega
    simp [hSecond]

/-- The specified two-by-two matrix has determinant `-1/4`, and its quadratic
form at `(1,-2)` certifies failure of positive semidefiniteness.

Math Workspace anchor: h-516d5a9a8e67a498
-/
theorem hankel_counterexample_matrix :
    let H := sampledHankel 2 hankelCounterexampleSample
    H = !![1, 1 / 2; 1 / 2, 0] ∧ H.det = -(1 / 4) ∧ ¬H.PosSemidef := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 0]
  have hMatrix : sampledHankel 2 hankelCounterexampleSample = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, sampledHankel, hankelCounterexampleSample]
  dsimp only
  rw [hMatrix]
  refine ⟨rfl, by norm_num [B, Matrix.det_fin_two_of], fun h => ?_⟩
  let v : Fin 2 → ℝ := ![1, -2]
  have hNeg : star v ⬝ᵥ (B *ᵥ v) = -1 := by
    norm_num [v, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hNonneg := h.dotProduct_mulVec_nonneg v
  rw [hNeg] at hNonneg
  norm_num at hNonneg

/-- The observed prefix has no positive spectrum, regardless of later
samples. In fact, nonnegative weights already suffice for the contradiction.

Math Workspace anchor: h-516d5a9a8e67a498
-/
theorem hankel_counterexample_no_spectrum (w z : ι → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ¬∀ k ≤ 2, finiteRelaxationSample w z k = hankelCounterexampleSample k := by
  intro hPrefix
  have hSame : sampledHankel 2 (finiteRelaxationSample w z) =
      sampledHankel 2 hankelCounterexampleSample := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    exact hPrefix (i.val + j.val) (by omega)
  exact hankel_counterexample_matrix.2.2 (hSame ▸ sampled_hankel_posSemidef w z hw 2)

end MathLibrary.MathematicalRheology
