import MathLibrary.NumericalAnalysis.Quadrature.Romberg.Expansion.FixedColumn
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Finset.Fin

/-! # Exact weights and sharp independent perturbation of every Romberg column -/

open Finset Polynomial

namespace MathLibrary.NumericalAnalysis.Quadrature.Romberg

noncomputable section

/-- Moving back by `offset` grid levels multiplies the mesh by `2 ^ offset`. -/
theorem dyadicStep_sub (a b : ℝ) (initial : ℕ) {r offset : ℕ} (valid : offset ≤ r) :
    dyadicStep a b initial (r - offset) = (2 : ℝ) ^ offset * dyadicStep a b initial r := by
  induction offset with
  | zero => simp
  | succ offset ih =>
    have step := dyadicStep_succ a b initial (r - (offset + 1))
    rw [show r - (offset + 1) + 1 = r - offset by omega, ih (by omega)] at step
    rw [step, pow_succ]
    ring

private theorem entry_local {base other : ℕ → ℝ} {r j : ℕ} (valid : j ≤ r)
    (agree : ∀ i ≤ j, base (r - i) = other (r - i)) :
    entry base r j = entry other r j := by
  induction j generalizing r with
  | zero =>
    simpa only [entry, Nat.sub_zero] using agree 0 le_rfl
  | succ j ih =>
    rw [entry, entry, ih (by omega) (fun i hi => agree i (by omega)),
      ih (show j ≤ r - 1 by omega)]
    intro i hi
    rw [show r - 1 - i = r - (i + 1) by omega]
    exact agree (i + 1) (by omega)

private theorem entry_eval_polynomial (P : ℝ[X]) {r j : ℕ} (valid : j ≤ r)
    (degree : P.natDegree ≤ j) :
    entry (fun s => P.eval (dyadicStep 0 1 1 s ^ 2 / dyadicStep 0 1 1 r ^ 2)) r j = P.eval 0 := by
  let mesh := dyadicStep 0 1 1
  let A := fun i : ℕ => P.coeff (i + 1) / (mesh r ^ 2) ^ (i + 1)
  have expansion (s : ℕ) :
      P.eval (mesh s ^ 2 / mesh r ^ 2) =
        (∑ i ∈ range j, A i * mesh s ^ (2 * i + 2)) + P.eval 0 := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le degree)]
    simp only [eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    rw [sum_range_succ', pow_zero, mul_one, coeff_zero_eq_eval_zero]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [div_pow, ← pow_mul, Nat.mul_succ]
    dsimp only [A]
    ring
  change entry (fun s => P.eval (mesh s ^ 2 / mesh r ^ 2)) r j = _
  rw [funext expansion, entry_dyadic_expansion A (fun _ => P.eval 0) 0 1 1 j r j valid,
    entry_const]
  have empty : (range j).filter (fun i => j ≤ i) = ∅ :=
    filter_eq_empty_iff.mpr fun _ hi => Nat.not_le.mpr (mem_range.mp hi)
  rw [empty, sum_empty, zero_add]

/-- The interpolation node at the offset from the finest row. -/
def columnNode {j : ℕ} (i : Fin (j + 1)) : ℝ :=
  (4 : ℝ) ^ i.val

private theorem columnNode_strictMono (j : ℕ) :
    StrictMono (@columnNode j) := by
  intro i m him
  exact pow_lt_pow_right₀ (by norm_num) him

/-- Math Workspace anchor: h-3dd4f694c82a25f0
The product for the Lagrange weight in (10.4). -/
def columnWeight (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  ∏ m ∈ univ.erase i, -columnNode m / (columnNode i - columnNode m)

private theorem eval_basis_zero (j : ℕ) (i : Fin (j + 1)) :
    (Lagrange.basis univ columnNode i).eval 0 = columnWeight j i := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub,
    eval_X, zero_sub, columnWeight, div_eq_mul_inv]
  exact prod_congr rfl (fun _ _ => mul_comm _ _)

/-- Apply the exact column weights to a sequence of original row values. -/
theorem entry_column_weights {r j : ℕ} (valid : j ≤ r) (base : ℕ → ℝ) :
    entry base r j = ∑ i : Fin (j + 1), columnWeight j i * base (r - i.val) := by
  let values := fun i : Fin (j + 1) => base (r - i.val)
  let P := Lagrange.interpolate univ columnNode values
  have distinct : Set.InjOn (@columnNode j) ↑(univ : Finset (Fin (j + 1))) :=
    (columnNode_strictMono j).injective.injOn
  have degree : P.natDegree ≤ j := by
    apply Polynomial.natDegree_le_iff_degree_le.mpr
    simpa only [P, card_univ, Fintype.card_fin, Nat.add_sub_cancel] using
      Lagrange.degree_interpolate_le values distinct
  have match_rows : ∀ i ≤ j,
      base (r - i) = P.eval (dyadicStep 0 1 1 (r - i) ^ 2 / dyadicStep 0 1 1 r ^ 2) := by
    intro i hi
    have node : (dyadicStep 0 1 1 (r - i)) ^ 2 / (dyadicStep 0 1 1 r) ^ 2 =
        columnNode (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (j + 1)) := by
      rw [dyadicStep_sub 0 1 1 (hi.trans valid), mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
      norm_num [columnNode]
      have h := dyadicStep_pos (by norm_num : (0 : ℝ) < 1) (by decide : 0 < (1 : ℕ)) r
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ h.ne')
    rw [node]
    exact (Lagrange.eval_interpolate_at_node values distinct
      (mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (j + 1)))).symm
  rw [entry_local (other := fun s => P.eval (dyadicStep 0 1 1 s ^ 2 / dyadicStep 0 1 1 r ^ 2))
    valid match_rows, entry_eval_polynomial P valid degree]
  simp only [P, Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C, eval_basis_zero,
    values, mul_comm]

/-- Math Workspace anchor: h-3dd4f694c82a25f0
The actual Romberg entry is the weighted sum of its original trapezoidal inputs. -/
theorem trapezoidalEntry_column_weights (f : ℝ → ℝ) (initial : ℕ) (a b : ℝ)
    {r j : ℕ} (valid : j ≤ r) :
    trapezoidalEntry f initial a b r j =
      ∑ i : Fin (j + 1), columnWeight j i * trapezoidal_integral f (initial * 2 ^ (r - i.val)) a b :=
  entry_column_weights valid _

private theorem columnWeight_signed (j : ℕ) (i : Fin (j + 1)) :
    columnWeight j i = (-1 : ℝ) ^ i.val * |columnWeight j i| := by
  let factor := fun m : Fin (j + 1) => -columnNode m / (columnNode i - columnNode m)
  have split_sign (m : Fin (j + 1)) (hm : m ∈ (univ : Finset (Fin (j + 1))).erase i) :
      factor m = (if m < i then -1 else 1) * |factor m| := by
    have zpos : 0 < columnNode m := by unfold columnNode; positivity
    have hne := (mem_erase.mp hm).1
    by_cases hmi : m < i
    · have den := sub_pos.mpr (columnNode_strictMono j hmi)
      have neg : factor m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zpos.le) den.le
      simp [if_pos hmi, abs_of_nonpos neg]
    · have den := sub_neg.mpr (columnNode_strictMono j (lt_of_le_of_ne (le_of_not_gt hmi) hne.symm))
      have pos : 0 ≤ factor m := div_nonneg_of_nonpos (neg_nonpos.mpr zpos.le) den.le
      simp [if_neg hmi, abs_of_nonneg pos]
  have lower : ((univ : Finset (Fin (j + 1))).erase i).filter (fun m => m < i) = Iio i := by
    ext m
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Iio]
    exact ⟨And.right, fun hm => ⟨hm.ne, hm⟩⟩
  unfold columnWeight
  change (∏ m ∈ univ.erase i, factor m) = (-1 : ℝ) ^ i.val * |∏ m ∈ univ.erase i, factor m|
  rw [abs_prod]
  calc
    _ = ∏ m ∈ univ.erase i, (if m < i then -1 else 1) * |factor m| := prod_congr rfl split_sign
    _ = _ := by rw [prod_mul_distrib, ← prod_filter, lower, prod_const, Fin.card_Iio]

private theorem weight_mul_sign (j : ℕ) (i : Fin (j + 1)) :
    columnWeight j i * (-1 : ℝ) ^ i.val = |columnWeight j i| := by
  calc
    _ = ((-1 : ℝ) ^ i.val * |columnWeight j i|) * (-1 : ℝ) ^ i.val := by
      rw [← columnWeight_signed]
    _ = _ := by
      rw [mul_right_comm, ← mul_pow]
      norm_num

/-- The sum of the absolute input weights. -/
def columnWeightNorm (j : ℕ) : ℝ :=
  ∑ i : Fin (j + 1), |columnWeight j i|

/-- The closed product for the amplification in (10.5). -/
def columnAmplification (j : ℕ) : ℝ :=
  ∏ k ∈ range j, ((4 : ℝ) ^ (k + 1) + 1) / ((4 : ℝ) ^ (k + 1) - 1)

private theorem entry_alternating {r j : ℕ} (valid : j ≤ r) :
    entry (fun s => (-1 : ℝ) ^ s) r j = (-1 : ℝ) ^ r * columnAmplification j := by
  induction j generalizing r with
  | zero => simp [entry, columnAmplification]
  | succ j ih =>
    have last := pow_succ (-1 : ℝ) (r - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ r by omega), mul_neg_one] at last
    have phase : (-1 : ℝ) ^ (r - 1) = -((-1 : ℝ) ^ r) := by rw [last, neg_neg]
    have amp : columnAmplification (j + 1) = columnAmplification j *
        (((4 : ℝ) ^ (j + 1) + 1) / ((4 : ℝ) ^ (j + 1) - 1)) := prod_range_succ _ _
    rw [entry, ih (show j ≤ r by omega), ih (show j ≤ r - 1 by omega), phase, amp]
    ring

private theorem power_alternating_sub {r i : ℕ} (valid : i ≤ r) :
    (-1 : ℝ) ^ (r - i) = (-1 : ℝ) ^ r * (-1 : ℝ) ^ i := by
  have factored := pow_add (-1 : ℝ) (r - i) i
  rw [Nat.sub_add_cancel valid] at factored
  rw [factored, mul_assoc, ← mul_pow]
  norm_num

/-- Math Workspace anchor: h-3dd4f694c82a25f0
The sum of absolute weights is the exact product for the chosen column. -/
theorem columnWeightNorm_eq_product (j : ℕ) :
    columnWeightNorm j = columnAmplification j := by
  have equality := entry_alternating (r := j) (j := j) le_rfl
  rw [entry_column_weights le_rfl] at equality
  have summed : (∑ i : Fin (j + 1), columnWeight j i * (-1 : ℝ) ^ (j - i.val)) =
      (-1 : ℝ) ^ j * columnWeightNorm j := by
    rw [columnWeightNorm, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [power_alternating_sub (Nat.le_of_lt_succ i.isLt), ← mul_left_comm, weight_mul_sign]
  change (∑ i : Fin (j + 1), columnWeight j i * (-1 : ℝ) ^ (j - i.val)) = _ at equality
  rw [summed] at equality
  exact mul_left_cancel₀ (pow_ne_zero j (by norm_num)) equality

/-- Math Workspace anchor: h-3dd4f694c82a25f0
All columns have amplification at most `exp (8 / 9)`. -/
theorem columnWeightNorm_uniform (j : ℕ) :
    columnWeightNorm j ≤ Real.exp (8 / 9) := by
  rw [columnWeightNorm_eq_product]
  let ratio := fun k : ℕ => ((4 : ℝ) ^ (k + 1) + 1) / ((4 : ℝ) ^ (k + 1) - 1)
  have four (k : ℕ) : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (a := (4 : ℝ)) (by norm_num)
      (Nat.succ_le_succ (Nat.zero_le k))
  have factor_pos (k : ℕ) : 0 < ratio k := by
    dsimp [ratio]
    exact div_pos (by positivity) (by linarith [four k])
  have prod_positive : 0 < ∏ k ∈ range j, ratio k := prod_pos (fun k _ => factor_pos k)
  have geom_sum : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = 1 / 3 := by
    simp_rw [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
      (by norm_num : (1 / 4 : ℝ) < 1)]
    norm_num
  have finite_geom : (∑ k ∈ range j, (1 / 4 : ℝ) ^ (k + 1)) ≤ 1 / 3 := by
    rw [← geom_sum]
    exact Summable.sum_le_tsum _ (fun _ _ => by positivity)
      ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num)).mul_right
        (1 / 4 : ℝ) |>.congr fun k => (pow_succ _ _).symm)
  have log_bound : Real.log (∏ k ∈ range j, ratio k) ≤ 8 / 9 := by
    rw [Real.log_prod (fun k _ => (factor_pos k).ne')]
    calc
      _ ≤ ∑ k ∈ range j, (8 / 3 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by
        apply sum_le_sum
        intro k _
        let p : ℝ := (4 : ℝ) ^ (k + 1)
        have p4 : (4 : ℝ) ≤ p := four k
        have p0 : 0 < p := by linarith
        have d0 : 0 < p - 1 := by linarith
        calc
          Real.log (ratio k) ≤ ratio k - 1 := Real.log_le_sub_one_of_pos (factor_pos k)
          _ = 2 / (p - 1) := by
            change (p + 1) / (p - 1) - 1 = _
            field_simp [d0.ne']
            ring
          _ ≤ (8 / 3 : ℝ) / p := (div_le_div_iff₀ d0 p0).mpr (by linarith)
          _ = _ := by
            rw [div_pow, one_pow, mul_one_div]
      _ = (8 / 3 : ℝ) * ∑ k ∈ range j, (1 / 4 : ℝ) ^ (k + 1) := (mul_sum ..).symm
      _ ≤ (8 / 3 : ℝ) * (1 / 3) := mul_le_mul_of_nonneg_left finite_geom (by norm_num)
      _ = _ := by norm_num
  change (∏ k ∈ range j, ratio k) ≤ _
  rw [← Real.exp_log prod_positive]
  exact Real.exp_le_exp.mpr log_bound

private theorem entry_sub {r j : ℕ} (base shifted : ℕ → ℝ) :
    entry shifted r j - entry base r j = entry (fun k => shifted k - base k) r j := by
  exact ((entryLinear r j).map_sub shifted base).symm

/-- Math Workspace anchor: h-3dd4f694c82a25f0
Independent bounded perturbations in the input rows have the stated output bound. -/
theorem column_input_perturbation {r j : ℕ} (valid : j ≤ r) (base shifted : ℕ → ℝ)
    {δ : ℝ} (perturbation : ∀ i : Fin (j + 1), |shifted (r - i.val) - base (r - i.val)| ≤ δ) :
    |entry shifted r j - entry base r j| ≤ δ * columnWeightNorm j := by
  rw [entry_sub, entry_column_weights valid]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ ∑ i : Fin (j + 1), |columnWeight j i| * δ := by
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (perturbation i) (abs_nonneg _)
    _ = _ := by rw [columnWeightNorm, ← sum_mul, mul_comm δ]

/-- Math Workspace anchor: h-3dd4f694c82a25f0
There are admissible row perturbations attaining the bound for every nonnegative radius. -/
theorem column_input_perturbation_sharp {r j : ℕ} (valid : j ≤ r) (base : ℕ → ℝ)
    {δ : ℝ} (radius : 0 ≤ δ) :
    ∃ shifted : ℕ → ℝ, (∀ i : Fin (j + 1), |shifted (r - i.val) - base (r - i.val)| ≤ δ) ∧
      |entry shifted r j - entry base r j| = δ * columnWeightNorm j := by
  let shifted := fun s => base s + δ * (-1 : ℝ) ^ (r - s)
  have difference (i : Fin (j + 1)) :
      shifted (r - i.val) - base (r - i.val) = δ * (-1 : ℝ) ^ i.val := by
    have h : r - (r - i.val) = i.val := by have := (Nat.le_of_lt_succ i.isLt).trans valid; omega
    simp [shifted, h]
  use shifted
  constructor
  · intro i
    rw [difference, abs_mul, abs_of_nonneg radius, abs_neg_one_pow, mul_one]
  · rw [entry_sub, entry_column_weights valid]
    simp_rw [difference, mul_left_comm _ δ, weight_mul_sign, ← mul_sum]
    change |δ * columnWeightNorm j| = δ * columnWeightNorm j
    exact abs_of_nonneg (mul_nonneg radius (Finset.sum_nonneg fun _ _ => abs_nonneg _))

end

end MathLibrary.NumericalAnalysis.Quadrature.Romberg
