import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.LinearAlgebra

open Module Matrix
open scoped Matrix

local notation "R2" => Fin 2 → ℝ
local notation "R3" => Fin 3 → ℝ

/-- `ch07-ex01`. Orthogonal diagonalization of the specified ellipse and the complete
  sets of points realizing the two extreme distances to the origin. -/
theorem ellipse_diagonalization_and_extreme_distances :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![3, -3; -3, 11]
    let d := (Real.sqrt 10)⁻¹
    let Q : Matrix (Fin 2) (Fin 2) ℝ := d • !![3, -1; 1, 3]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 12]
    let p₁ := Q.col 0
    let p₂ := Q.col 1
    let near := Real.sqrt 2 • p₂
    let far := (2 * Real.sqrt 3) • p₁
    let q := fun x : R2 => x ⬝ᵥ (A *ᵥ x)
    let distance := fun x : R2 => Real.sqrt (x ⬝ᵥ x)
    Qᵀ * Q = 1 ∧ A * Q = Q * D ∧ Qᵀ * A * Q = D ∧
      (∀ x : R2, q x = 2 * (Qᵀ *ᵥ x) 0 ^ 2 + 12 * (Qᵀ *ᵥ x) 1 ^ 2) ∧
      q near = 24 ∧ q (-near) = 24 ∧ q far = 24 ∧ q (-far) = 24 ∧
      ∀ x : R2, q x = 24 →
        Real.sqrt 2 ≤ distance x ∧ distance x ≤ 2 * Real.sqrt 3 ∧
        (distance x = Real.sqrt 2 ↔ x = near ∨ x = -near) ∧
        (distance x = 2 * Real.sqrt 3 ↔ x = far ∨ x = -far) := by
  intro A d Q D p₁ p₂ near far q distance
  have hd : d ^ 2 = 1 / 10 := by
    change ((Real.sqrt 10)⁻¹) ^ 2 = 1 / 10
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h_orthogonal : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    all_goals nlinarith only [hd]
  have h_eigenbasis : A * Q = Q * D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Q, D, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h_diagonal : Qᵀ * A * Q = D := by
    rw [Matrix.mul_assoc, h_eigenbasis, ← Matrix.mul_assoc, h_orthogonal, one_mul]
  have h_q (x : R2) : q x = 3 * x 0 ^ 2 - 6 * x 0 * x 1 + 11 * x 1 ^ 2 := by
    simp [q, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have h_diag_coordinates (x : R2) : q x =
      2 * (Qᵀ *ᵥ x) 0 ^ 2 + 12 * (Qᵀ *ᵥ x) 1 ^ 2 := by
    have h₀ : (Qᵀ *ᵥ x) 0 = d * (3 * x 0 + x 1) := by
      simp [Q, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
      ring
    have h₁ : (Qᵀ *ᵥ x) 1 = d * (-x 0 + 3 * x 1) := by
      simp [Q, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
      ring
    rw [h₀, h₁]
    calc
      q x = 10 * d ^ 2 * q x := by rw [hd]; ring
      _ = _ := by rw [h_q]; ring
  let n := fun x : R2 => x ⬝ᵥ x
  have h_n (x : R2) : n x = x 0 ^ 2 + x 1 ^ 2 := by
    simp [n, dotProduct, Fin.sum_univ_two, pow_two]
  have h_nonneg (x : R2) : 0 ≤ n x := by rw [h_n]; positivity
  let a := Real.sqrt 2 * d
  let b := 2 * Real.sqrt 3 * d
  have h_a : a ^ 2 = 2 / 10 := by
    change (Real.sqrt 2 * d) ^ 2 = 2 / 10
    rw [mul_pow, hd, Real.sq_sqrt (by norm_num)]
    norm_num
  have h_b : b ^ 2 = 12 / 10 := by
    change (2 * Real.sqrt 3 * d) ^ 2 = 12 / 10
    rw [mul_pow, mul_pow, hd, Real.sq_sqrt (by norm_num)]
    norm_num
  have h_near : near = a • (![-1, 3] : R2) := by
    ext i
    fin_cases i <;> simp [near, p₂, Q, a, Matrix.col_apply, mul_assoc]
  have h_far : far = b • (![3, 1] : R2) := by
    ext i
    fin_cases i <;> simp [far, p₁, Q, b, Matrix.col_apply, mul_assoc]
  have h_q_neg (x : R2) : q (-x) = q x := by
    simp [h_q, Pi.neg_apply]
  have h_q_near : q near = 24 := by
    rw [h_near, h_q]
    simp
    nlinarith only [h_a]
  have h_q_far : q far = 24 := by
    rw [h_far, h_q]
    simp
    nlinarith only [h_b]
  have h_n_near : n near = 2 := by
    rw [h_near, h_n]
    simp
    nlinarith only [h_a]
  have h_n_far : n far = 12 := by
    rw [h_far, h_n]
    simp
    nlinarith only [h_b]
  have h_n_neg (x : R2) : n (-x) = n x := by simp [h_n, Pi.neg_apply]
  have h_sqrt_upper : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  refine ⟨h_orthogonal, h_eigenbasis, h_diagonal, h_diag_coordinates, h_q_near,
    (h_q_neg near).trans h_q_near, h_q_far, (h_q_neg far).trans h_q_far, ?_⟩
  intro x h_curve
  have h_min_identity : 12 * n x - q x = (3 * x 0 + x 1) ^ 2 := by rw [h_n, h_q]; ring
  have h_max_identity : q x - 2 * n x = (x 0 - 3 * x 1) ^ 2 := by rw [h_n, h_q]; ring
  have h_lower : 2 ≤ n x := by nlinarith only [h_curve, h_min_identity, sq_nonneg (3 * x 0 + x 1)]
  have h_upper : n x ≤ 12 := by nlinarith only [h_curve, h_max_identity, sq_nonneg (x 0 - 3 * x 1)]
  have h_dist_near : distance x = Real.sqrt 2 ↔ n x = 2 :=
    Real.sqrt_inj (h_nonneg _) (by norm_num)
  have h_dist_far : distance x = 2 * Real.sqrt 3 ↔ n x = 12 := by
    rw [← h_sqrt_upper]
    exact Real.sqrt_inj (h_nonneg _) (by norm_num)
  refine ⟨Real.sqrt_le_sqrt h_lower, h_sqrt_upper ▸ Real.sqrt_le_sqrt h_upper, ?_, ?_⟩
  · rw [h_dist_near]
    constructor
    · intro h
      have h_axis : 3 * x 0 + x 1 = 0 := by
        apply eq_zero_of_pow_eq_zero (n := 2)
        linarith only [h, h_curve, h_min_identity]
      let c := -x 0
      have h_coord : x = c • (![-1, 3] : R2) := by
        ext i
        fin_cases i <;> simp [c]
        linarith only [h_axis]
      have h_sq : c ^ 2 = a ^ 2 := by
        rw [h_coord, h_n] at h
        simp at h
        nlinarith only [h, h_a]
      have h_mul : (c - a) * (c + a) = 0 := by nlinarith only [h_sq]
      rw [h_coord, h_near]
      rcases mul_eq_zero.mp h_mul with h₀ | h₁
      · left
        rw [sub_eq_zero.mp h₀]
      · right
        rw [add_eq_zero_iff_eq_neg.mp h₁, neg_smul]
    · rintro (rfl | rfl)
      · exact h_n_near
      · exact (h_n_neg near).trans h_n_near
  · rw [h_dist_far]
    constructor
    · intro h
      have h_axis : x 0 - 3 * x 1 = 0 := by
        apply eq_zero_of_pow_eq_zero (n := 2)
        linarith only [h, h_curve, h_max_identity]
      let c := x 1
      have h_coord : x = c • (![3, 1] : R2) := by
        ext i
        fin_cases i <;> simp [c]
        linarith only [h_axis]
      have h_sq : c ^ 2 = b ^ 2 := by
        rw [h_coord, h_n] at h
        simp at h
        nlinarith only [h, h_b]
      have h_mul : (c - b) * (c + b) = 0 := by nlinarith only [h_sq]
      rw [h_coord, h_far]
      rcases mul_eq_zero.mp h_mul with h₀ | h₁
      · left
        rw [sub_eq_zero.mp h₀]
      · right
        rw [add_eq_zero_iff_eq_neg.mp h₁, neg_smul]
    · rintro (rfl | rfl)
      · exact h_n_far
      · exact (h_n_neg far).trans h_n_far

/-- `ch07-ex02`. The rank-one update is classified over the entire real parameter line,
  including the identity and singular cases and all unit Rayleigh maximizers. -/
theorem rank_one_update_eigenvalues_and_rayleigh_maximizers (t : ℝ) :
    let a : R3 := ![1, 1, 1]
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1 + t • Matrix.vecMulVec a a
    let T : End ℝ R3 := Matrix.toLin' A
    let L := Submodule.span ℝ {a}
    let d := fun x : R3 => a ⬝ᵥ x
    let R := fun x : R3 => (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x)
    let u := (Real.sqrt 3)⁻¹ • a
    let M := if 0 < t then 1 + 3 * t else 1
    (∀ x : R3, ∃! p : ℝ × R3, x = p.1 • a + p.2 ∧ d p.2 = 0) ∧
      (∀ x : R3, T x = (1 + 3 * t) • ((d x / 3) • a) + (x - (d x / 3) • a)) ∧
      (∀ μ : ℝ, T.HasEigenvalue μ ↔ μ = 1 ∨ μ = 1 + 3 * t) ∧
      (t = 0 → T.eigenspace 1 = ⊤) ∧
      (t ≠ 0 → (∀ x : R3, x ∈ T.eigenspace 1 ↔ d x = 0) ∧ T.eigenspace (1 + 3 * t) = L) ∧
      (∀ x : R3, x ⬝ᵥ x = 1 → R x ≤ M ∧
        (R x = M ↔ if 0 < t then x = u ∨ x = -u else if t < 0 then d x = 0 else True)) ∧
      (∃ x : R3, x ⬝ᵥ x = 1 ∧ R x = M) ∧
      (IsUnit A ↔ t ≠ -(1 / 3)) ∧ (t = -(1 / 3) → LinearMap.ker T = L) := by
  intro a A T L d R u M
  have ha (i : Fin 3) : a i = 1 := by fin_cases i <;> rfl
  have ha_nonzero : a ≠ 0 := by
    intro h
    have h_entry := congrFun h (0 : Fin 3)
    norm_num [a] at h_entry
  have h_dot (x : R3) : d x = x 0 + x 1 + x 2 := by
    simp [d, dotProduct, Fin.sum_univ_three, ha]
  have h₃ : d a = 3 := by rw [h_dot]; simp [ha]; norm_num
  have h_dot_smul (r : ℝ) (x : R3) : d (r • x) = r * d x := dotProduct_smul _ _ _
  have h_dot_add (x y : R3) : d (x + y) = d x + d y := dotProduct_add a x y
  have h_apply (x : R3) : T x = x + (t * d x) • a := by
    change A *ᵥ x = _
    rw [show A = 1 + t • Matrix.vecMulVec a a by rfl, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  have h_diag (x : R3) : T x = (1 + 3 * t) • ((d x / 3) • a) + (x - (d x / 3) • a) := by
    rw [h_apply, smul_smul]
    ext i
    simp [Pi.add_apply, Pi.sub_apply, ha]
    ring
  have h_unique (x : R3) : ∃! p : ℝ × R3, x = p.1 • a + p.2 ∧ d p.2 = 0 := by
    refine ⟨(d x / 3, x - (d x / 3) • a), ⟨?_, ?_⟩, ?_⟩
    · change x = (d x / 3) • a + (x - (d x / 3) • a)
      ext i
      simp [Pi.add_apply, Pi.sub_apply]
    · change a ⬝ᵥ (x - (d x / 3) • a) = 0
      rw [dotProduct_sub]
      change d x - d ((d x / 3) • a) = 0
      rw [h_dot_smul, h₃]
      ring
    · rintro ⟨c, w⟩ ⟨h_eq, h_orthogonal⟩
      have h_c : c = d x / 3 := by
        have he := congrArg d h_eq
        change d x = d (c • a + w) at he
        rw [h_dot_add, h_dot_smul, h₃, show d w = 0 from h_orthogonal, add_zero] at he
        linarith
      refine Prod.ext h_c ?_
      change w = x - (d x / 3) • a
      rw [← h_c, show x = c • a + w from h_eq]
      abel
  have h_dot_apply (x : R3) : d (T x) = (1 + 3 * t) * d x := by
    rw [h_apply, h_dot_add, h_dot_smul, h₃]
    ring
  have h_eig_a : T a = (1 + 3 * t) • a := by
    rw [h_apply, h₃]
    ext i
    simp [ha]
    ring
  have h_values (μ : ℝ) : T.HasEigenvalue μ ↔ μ = 1 ∨ μ = 1 + 3 * t := by
    constructor
    · intro h
      obtain ⟨x, hx⟩ := h.exists_hasEigenvector
      have h_eq := hx.apply_eq_smul
      by_cases h_zero : d x = 0
      · left
        rw [h_apply, h_zero, mul_zero, zero_smul, add_zero] at h_eq
        exact smul_left_injective ℝ hx.2 (h_eq.symm.trans (one_smul ℝ x).symm)
      · right
        have he := congrArg d h_eq
        rw [h_dot_apply, h_dot_smul] at he
        exact (mul_right_cancel₀ h_zero he).symm
    · rintro (rfl | rfl)
      · let v : R3 := ![1, -1, 0]
        have h_zero : d v = 0 := by norm_num [h_dot, v, Matrix.cons_val_two]
        have h_nonzero : v ≠ 0 := by
          intro h
          have h_entry := congrFun h (0 : Fin 3)
          norm_num [v] at h_entry
        apply End.hasEigenvalue_of_hasEigenvector (x := v)
        refine ⟨End.mem_eigenspace_iff.mpr ?_, h_nonzero⟩
        rw [h_apply, h_zero, mul_zero, zero_smul, add_zero, one_smul]
      · exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr h_eig_a, ha_nonzero⟩
  have h_plane (ht : t ≠ 0) (x : R3) : x ∈ T.eigenspace 1 ↔ d x = 0 := by
    rw [End.mem_eigenspace_iff, h_apply, one_smul, add_eq_left, smul_eq_zero, mul_eq_zero]
    simp [ht, ha_nonzero]
  have h_axis (ht : t ≠ 0) : T.eigenspace (1 + 3 * t) = L := by
    ext x
    change x ∈ T.eigenspace (1 + 3 * t) ↔ x ∈ Submodule.span ℝ {a}
    rw [End.mem_eigenspace_iff, Submodule.mem_span_singleton]
    constructor
    · intro h
      rw [h_apply] at h
      refine ⟨d x / 3, ?_⟩
      ext i
      have he := congrFun h i
      simp [ha] at he ⊢
      apply mul_left_cancel₀ ht
      nlinarith only [he]
    · rintro ⟨r, rfl⟩
      rw [map_smul, h_eig_a, smul_comm]
  have h_rayleigh (x : R3) (hx : x ⬝ᵥ x = 1) : R x = 1 + t * d x ^ 2 := by
    change (x ⬝ᵥ T x) / (x ⬝ᵥ x) = _
    rw [h_apply, dotProduct_add, dotProduct_smul, hx, div_one, dotProduct_comm x a]
    change 1 + (t * d x) * d x = _
    ring
  have h_length (x : R3) : (x ⬝ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have h_gap (x : R3) : 3 * (x ⬝ᵥ x) - d x ^ 2 =
      (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2 := by
    rw [h_length, h_dot]
    ring
  let r := (Real.sqrt 3)⁻¹
  have h_r : r ^ 2 = 1 / 3 := by
    change ((Real.sqrt 3)⁻¹) ^ 2 = 1 / 3
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h_unit_u : u ⬝ᵥ u = 1 := by
    rw [h_length]
    simp [u, ha]
    nlinarith only [h_r]
  have h_du : d u = 3 * r := by
    rw [show u = r • a by rfl, h_dot_smul, h₃, mul_comm]
  have h_du_sq : d u ^ 2 = 3 := by rw [h_du, mul_pow, h_r]; norm_num
  have h_bounds (x : R3) (hx : x ⬝ᵥ x = 1) : d x ^ 2 ≤ 3 := by
    have he := h_gap x
    rw [hx] at he
    linarith only [he, sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
  have h_top_line (x : R3) (hx : x ⬝ᵥ x = 1) : d x ^ 2 = 3 ↔ x = u ∨ x = -u := by
    constructor
    · intro h_max
      have h_eq := h_gap x
      rw [hx, h_max] at h_eq
      have h₁ : x 0 - x 1 = 0 := by
        apply eq_zero_of_pow_eq_zero (n := 2)
        linarith only [h_eq, sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
      have h₂ : x 0 - x 2 = 0 := by
        apply eq_zero_of_pow_eq_zero (n := 2)
        linarith only [h_eq, sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
      have h_coord : x = x 0 • a := by
        ext i
        fin_cases i <;> simp [ha, (sub_eq_zero.mp h₁).symm, (sub_eq_zero.mp h₂).symm]
      rw [h_length, ← sub_eq_zero.mp h₁, ← sub_eq_zero.mp h₂] at hx
      have h_mul : (x 0 - r) * (x 0 + r) = 0 := by nlinarith only [hx, h_r]
      rcases mul_eq_zero.mp h_mul with he | he
      · exact .inl (h_coord.trans (by rw [sub_eq_zero.mp he]))
      · exact .inr (h_coord.trans (by rw [add_eq_zero_iff_eq_neg.mp he, neg_smul]))
    · rintro (rfl | rfl)
      · exact h_du_sq
      · change (a ⬝ᵥ -u) ^ 2 = 3
        rw [dotProduct_neg, neg_sq]
        exact h_du_sq
  have h_maximizers (x : R3) (hx : x ⬝ᵥ x = 1) : R x ≤ M ∧
      (R x = M ↔ if 0 < t then x = u ∨ x = -u else if t < 0 then d x = 0 else True) := by
    rw [h_rayleigh x hx]
    by_cases hp : 0 < t
    · rw [show M = if 0 < t then 1 + 3 * t else 1 by rfl, if_pos hp, if_pos hp]
      refine ⟨by nlinarith only [mul_le_mul_of_nonneg_left (h_bounds x hx) hp.le], ?_⟩
      rw [h_top_line x hx |>.symm]
      constructor
      · intro h
        apply mul_left_cancel₀ hp.ne'
        linarith only [h]
      · intro h
        rw [h, mul_comm]
    · by_cases hn : t < 0
      · rw [show M = if 0 < t then 1 + 3 * t else 1 by rfl, if_neg hp, if_neg hp, if_pos hn]
        refine ⟨by nlinarith only [mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg (d x))], ?_⟩
        constructor
        · intro h
          apply eq_zero_of_pow_eq_zero (n := 2)
          exact (mul_eq_zero.mp (add_eq_left.mp h)).resolve_left hn.ne
        · intro h
          simp [h]
      · have h_zero : t = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
        simp [M, h_zero]
  have h_det : A.det = 1 + 3 * t := by
    rw [Matrix.det_fin_three]
    simp [A, Matrix.vecMulVec_apply, ha]
    ring
  refine ⟨h_unique, h_diag, h_values, ?_, fun ht => ⟨h_plane ht, h_axis ht⟩, h_maximizers,
    ?_, ?_, ?_⟩
  · intro ht
    ext x
    rw [End.mem_eigenspace_iff, h_apply, ht]
    simp
  · by_cases hp : 0 < t
    · exact ⟨u, h_unit_u, (h_maximizers u h_unit_u).2.mpr (if_pos hp ▸ Or.inl rfl)⟩
    · let v : R3 := (Real.sqrt 2)⁻¹ • ![1, -1, 0]
      have h_sqrt : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
        rw [inv_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have h_unit : v ⬝ᵥ v = 1 := by
        rw [h_length]
        simp [v, Matrix.cons_val_two]
        nlinarith only [h_sqrt]
      have h_d : d v = 0 := by simp [v, h_dot, Matrix.cons_val_two]
      exact ⟨v, h_unit, (h_maximizers v h_unit).2.mpr (by simp [hp, h_d])⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, h_det]
    constructor <;> intro h h_eq <;> apply h <;> linarith only [h_eq]
  · intro h
    have ht : t ≠ 0 := by rw [h]; norm_num
    have h_zero : 1 + 3 * t = 0 := by linarith only [h]
    rw [← End.eigenspace_zero, ← h_zero]
    exact h_axis ht

end MathLibrary.LinearAlgebra
