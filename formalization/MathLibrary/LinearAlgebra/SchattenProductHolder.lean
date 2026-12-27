import MathLibrary.LinearAlgebra.SingularValueLogMajorization
import MathLibrary.LinearAlgebra.LowRankApproximation
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.MeanInequalities

namespace MathLibrary.LinearAlgebra

open Finset Module LowRankApproximation
open scoped BigOperators Matrix Matrix.Norms.L2Operator

private theorem weighted_prefix_difference_nonneg {N : ℕ} {u v w : ℕ → ℝ}
    (hPrefix : ∀ k ≤ N, ∑ i ∈ range k, u i ≤ ∑ i ∈ range k, v i)
    (hw₀ : ∀ i < N, 0 ≤ w i) (hw : AntitoneOn w (Set.Iio N)) :
    0 ≤ ∑ i ∈ range N, w i * (v i - u i) := by
  cases N with
  | zero => simp
  | succ N =>
    have hDiff (k : ℕ) (hk : k ≤ N + 1) : 0 ≤ ∑ i ∈ range k, (v i - u i) := by
      rw [sum_sub_distrib]
      exact sub_nonneg.mpr (hPrefix k hk)
    have hab := sum_range_by_parts w (fun i => v i - u i) (N + 1)
    simp only [smul_eq_mul, Nat.add_sub_cancel] at hab
    rw [hab]
    refine sub_nonneg.mpr ((sum_nonpos ?_).trans
      (mul_nonneg (hw₀ N (Nat.lt_succ_self N)) (hDiff _ le_rfl)))
    intro i hi
    have hiN := mem_range.mp hi
    have hi₁ : i + 1 < N + 1 := Nat.succ_lt_succ hiN
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hw (show i < N + 1 by omega) hi₁ (Nat.le_succ i)))
      (hDiff _ hi₁.le)

private theorem sum_le_of_supporting_slopes {N : ℕ} {u v w : ℕ → ℝ} {f : ℝ → ℝ}
    (hPrefix : ∀ k ≤ N, ∑ i ∈ range k, u i ≤ ∑ i ∈ range k, v i)
    (hw₀ : ∀ i < N, 0 ≤ w i) (hw : AntitoneOn w (Set.Iio N))
    (hPoint : ∀ i < N, f (u i) + w i * (v i - u i) ≤ f (v i)) :
    (∑ i ∈ range N, f (u i)) ≤ ∑ i ∈ range N, f (v i) := by
  calc
    _ ≤ (∑ i ∈ range N, f (u i)) + ∑ i ∈ range N, w i * (v i - u i) :=
      le_add_of_nonneg_right (weighted_prefix_difference_nonneg hPrefix hw₀ hw)
    _ = ∑ i ∈ range N, (f (u i) + w i * (v i - u i)) := sum_add_distrib.symm
    _ ≤ _ := sum_le_sum fun i hi => hPoint i (mem_range.mp hi)

/-- Weak prefix comparison bounds every positive-part sum.
Math Workspace anchor: h-68728416cc994f67 -/
theorem positive_part_sum_le_of_weak_prefix {N : ℕ} {u v : ℕ → ℝ} (t : ℝ)
    (hu : AntitoneOn u (Set.Iio N))
    (hPrefix : ∀ k ≤ N, ∑ i ∈ range k, u i ≤ ∑ i ∈ range k, v i) :
    (∑ i ∈ range N, max (u i - t) 0) ≤ ∑ i ∈ range N, max (v i - t) 0 := by
  let w (i : ℕ) : ℝ := if t < u i then 1 else 0
  have hw₀ (i : ℕ) : 0 ≤ w i := by
    dsimp only [w]
    split_ifs <;> norm_num
  have hw : AntitoneOn w (Set.Iio N) := by
    intro i hi j hj hij
    by_cases h : t < u j
    · have h' := h.trans_le (hu hi hj hij)
      simp only [w, if_pos h, if_pos h', le_refl]
    · simpa only [w, if_neg h] using hw₀ i
  refine sum_le_of_supporting_slopes (f := fun x => max (x - t) 0) hPrefix (fun i _ => hw₀ i) hw ?_
  intro i _
  by_cases h : t < u i
  · simp only [w, if_pos h, max_eq_left (sub_nonneg.mpr h.le), one_mul]
    calc
      _ = v i - t := by ring
      _ ≤ _ := le_max_left _ _
  · simp only [w, if_neg h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), zero_mul, add_zero]
    exact le_max_right _ _

/-- The sum of positive-rate exponentials increases under weak prefix comparison.
Math Workspace anchor: h-68728416cc994f67 -/
theorem exp_sum_le_of_weak_prefix {N : ℕ} {u v : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (hu : AntitoneOn u (Set.Iio N))
    (hPrefix : ∀ k ≤ N, ∑ i ∈ range k, u i ≤ ∑ i ∈ range k, v i) :
    (∑ i ∈ range N, Real.exp (p * u i)) ≤ ∑ i ∈ range N, Real.exp (p * v i) := by
  let w (i : ℕ) := p * Real.exp (p * u i)
  have hw₀ (i : ℕ) : 0 ≤ w i := mul_nonneg hp.le (Real.exp_nonneg _)
  have hw : AntitoneOn w (Set.Iio N) := by
    intro i hi j hj hij
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu hi hj hij) hp.le)) hp.le
  refine sum_le_of_supporting_slopes (f := fun x => Real.exp (p * x)) hPrefix (fun i _ => hw₀ i) hw ?_
  intro i _
  calc
    _ = Real.exp (p * u i) * (p * (v i - u i) + 1) := by
      dsimp only [w]
      ring
    _ ≤ Real.exp (p * u i) * Real.exp (p * (v i - u i)) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- For nonnegative sequences with a decreasing left sequence, prefix-product comparison
bounds all positive power sums.
Only the positive prefix of the left sequence is used when passing to logarithms.
Math Workspace anchor: h-6bf28328be8fa49a -/
theorem rpow_sum_le_of_nonnegative_prefix_products {N : ℕ} {a b : ℕ → ℝ} {p : ℝ}
    (hp : 0 < p) (ha : AntitoneOn a (Set.Iio N))
    (ha₀ : ∀ i < N, 0 ≤ a i) (hb₀ : ∀ i < N, 0 ≤ b i)
    (hProducts : ∀ k ≤ N, ∏ i ∈ range k, a i ≤ ∏ i ∈ range k, b i) :
    (∑ i ∈ range N, a i ^ p) ≤ ∑ i ∈ range N, b i ^ p := by
  classical
  let hx : ∃ j : ℕ, j = N ∨ a j = 0 := ⟨N, Or.inl rfl⟩
  let r := Nat.find hx
  have hr : r ≤ N := Nat.find_min' hx (Or.inl rfl)
  have haPos (i : ℕ) (hi : i < r) : 0 < a i := by
    refine lt_of_le_of_ne (ha₀ i (hi.trans_le hr)) ?_
    intro hz
    exact (not_le_of_gt hi) (Nat.find_min' hx (Or.inr hz.symm))
  have haZero (i : ℕ) (hir : r ≤ i) (hiN : i < N) : a i = 0 := by
    have hrN : r < N := hir.trans_lt hiN
    have hZero : a r = 0 := (Nat.find_spec hx).resolve_left hrN.ne
    exact ((ha hrN hiN hir).trans_eq hZero).antisymm (ha₀ i hiN)
  have hbPos (i : ℕ) (hi : i < r) : 0 < b i := by
    have hProd : 0 < ∏ j ∈ range r, b j :=
      (prod_pos fun j hj => haPos j (mem_range.mp hj)).trans_le (hProducts r hr)
    exact lt_of_le_of_ne (hb₀ i (hi.trans_le hr))
      ((prod_ne_zero_iff.mp hProd.ne' i (mem_range.mpr hi)).symm)
  have hLogA : AntitoneOn (fun i => Real.log (a i)) (Set.Iio r) :=
    fun _ hi j hj hij => Real.log_le_log (haPos j hj)
      (ha ((show _ < r from hi).trans_le hr) ((show j < r from hj).trans_le hr) hij)
  have hLog (k : ℕ) (hk : k ≤ r) :
      ∑ i ∈ range k, Real.log (a i) ≤ ∑ i ∈ range k, Real.log (b i) := by
    rw [← Real.log_prod (fun i hi => (haPos i ((mem_range.mp hi).trans_le hk)).ne'),
      ← Real.log_prod (fun i hi => (hbPos i ((mem_range.mp hi).trans_le hk)).ne')]
    exact Real.log_le_log (prod_pos fun i hi => haPos i ((mem_range.mp hi).trans_le hk))
      (hProducts k (hk.trans hr))
  calc
    _ = ∑ i ∈ range r, a i ^ p := by
      symm
      refine sum_subset (range_mono hr) fun i hi hir => ?_
      rw [haZero i (Nat.le_of_not_gt (fun h => hir (mem_range.mpr h))) (mem_range.mp hi),
        Real.zero_rpow hp.ne']
    _ = ∑ i ∈ range r, Real.exp (p * Real.log (a i)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [Real.rpow_def_of_pos (haPos i (mem_range.mp hi)), mul_comm]
    _ ≤ ∑ i ∈ range r, Real.exp (p * Real.log (b i)) :=
      exp_sum_le_of_weak_prefix hp hLogA hLog
    _ = ∑ i ∈ range r, b i ^ p := by
      refine sum_congr rfl fun i hi => ?_
      rw [Real.rpow_def_of_pos (hbPos i (mem_range.mp hi)), mul_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hr)
      (fun i hi _ => Real.rpow_nonneg (hb₀ i (mem_range.mp hi)) _)

section MatrixProduct

variable {𝕜 : Type*} [RCLike 𝕜] {m n d : ℕ}

/-- Entrywise products of the two padded singular spectra bound the power sum of the product.
Math Workspace anchor: h-6bf28328be8fa49a -/
theorem rectangular_singular_value_mul_rpow_sum_le
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin d) 𝕜) {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ range (max m (max n d)), (A * B).toEuclideanLin.singularValues i ^ p) ≤
      ∑ i ∈ range (max m (max n d)),
        A.toEuclideanLin.singularValues i ^ p * B.toEuclideanLin.singularValues i ^ p := by
  let a (i : ℕ) := A.toEuclideanLin.singularValues i
  let b (i : ℕ) := B.toEuclideanLin.singularValues i
  let c (i : ℕ) := (A * B).toEuclideanLin.singularValues i
  change (∑ i ∈ range (max m (max n d)), c i ^ p) ≤
    ∑ i ∈ range (max m (max n d)), a i ^ p * b i ^ p
  have h := rpow_sum_le_of_nonnegative_prefix_products (N := max m (max n d))
    (a := c) (b := fun i => a i * b i) hp
    ((A * B).toEuclideanLin.singularValues_antitone.antitoneOn _)
    (fun i _ => (A * B).toEuclideanLin.singularValues_nonneg i)
    (fun i _ => mul_nonneg (A.toEuclideanLin.singularValues_nonneg i)
      (B.toEuclideanLin.singularValues_nonneg i)) ?_
  · refine h.trans_eq (sum_congr rfl fun i _ => ?_)
    exact Real.mul_rpow (A.toEuclideanLin.singularValues_nonneg i) (B.toEuclideanLin.singularValues_nonneg i)
  · intro k _
    rw [prod_mul_distrib, ← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range,
      ← Fin.prod_univ_eq_prod_range]
    exact rectangular_singular_value_prefix_product_mul_le A B k

private theorem schatten_norm_eq_padded {a b N : ℕ} (A : Matrix (Fin a) (Fin b) 𝕜)
    {p : ℝ} (hp : 0 < p) (hN : b ≤ N) :
    schatten_norm A.toEuclideanLin p =
      (∑ i ∈ range N, A.toEuclideanLin.singularValues i ^ p) ^ (1 / p) := by
  unfold schatten_norm
  rw [Fin.sum_univ_eq_sum_range (fun i => A.toEuclideanLin.singularValues i ^ p),
    finrank_euclideanSpace_fin]
  congr 1
  refine sum_subset (range_mono hN) fun i _ hi => ?_
  have hbi : b ≤ i := Nat.le_of_not_gt fun h => hi (mem_range.mpr h)
  rw [A.toEuclideanLin.singularValues_of_finrank_le (by rwa [finrank_euclideanSpace_fin]),
    Real.zero_rpow hp.ne']

/-- Rectangular Schatten Hölder for finite positive exponents. The library's Hölder triple
asserts the exact reciprocal relation and allows the result exponent below one.
Math Workspace anchor: h-32e827a79519b3a4 -/
theorem schatten_product_holder (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin d) 𝕜)
    {p q s : ℝ} (h : q.HolderTriple s p) :
    schatten_norm (A * B).toEuclideanLin p ≤
      schatten_norm A.toEuclideanLin q * schatten_norm B.toEuclideanLin s := by
  let N := max m (max n d)
  have hn : n ≤ N := (le_max_left n d).trans (le_max_right m (max n d))
  have hd : d ≤ N := (le_max_right n d).trans (le_max_right m (max n d))
  let a (i : ℕ) := A.toEuclideanLin.singularValues i
  let b (i : ℕ) := B.toEuclideanLin.singularValues i
  let c (i : ℕ) := (A * B).toEuclideanLin.singularValues i
  let X : ℝ := ∑ i ∈ range N, a i ^ q
  let Y : ℝ := ∑ i ∈ range N, b i ^ s
  let Z : ℝ := ∑ i ∈ range N, c i ^ p
  have hX : 0 ≤ X := sum_nonneg fun i _ => Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) _
  have hY : 0 ≤ Y := sum_nonneg fun i _ => Real.rpow_nonneg (B.toEuclideanLin.singularValues_nonneg i) _
  have hZ : 0 ≤ Z := sum_nonneg fun i _ => Real.rpow_nonneg ((A * B).toEuclideanLin.singularValues_nonneg i) _
  have hPow : Z ≤ ∑ i ∈ range N, (a i * b i) ^ p := by
    refine (rectangular_singular_value_mul_rpow_sum_le A B h.pos').trans_eq ?_
    exact sum_congr rfl fun i _ => (Real.mul_rpow (A.toEuclideanLin.singularValues_nonneg i)
      (B.toEuclideanLin.singularValues_nonneg i)).symm
  have hHolder : (∑ i ∈ range N, (a i * b i) ^ p) ≤ X ^ (p / q) * Y ^ (p / s) :=
    Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg (range N) h
      (fun i _ => A.toEuclideanLin.singularValues_nonneg i)
      (fun i _ => B.toEuclideanLin.singularValues_nonneg i)
  rw [schatten_norm_eq_padded (A * B) h.pos' hd, schatten_norm_eq_padded A h.pos hn,
    schatten_norm_eq_padded B h.symm.pos hd]
  change Z ^ (1 / p) ≤ X ^ (1 / q) * Y ^ (1 / s)
  have hq : p / q * (1 / p) = 1 / q := by field_simp [h.ne_zero', h.ne_zero]
  have hs : p / s * (1 / p) = 1 / s := by field_simp [h.ne_zero', h.symm.ne_zero]
  calc
    _ ≤ (X ^ (p / q) * Y ^ (p / s)) ^ (1 / p) :=
      Real.rpow_le_rpow hZ (hPow.trans hHolder) h.one_div_nonneg'
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hX _) (Real.rpow_nonneg hY _),
        ← Real.rpow_mul hX, ← Real.rpow_mul hY, hq, hs]

private theorem matrix_op_norm_eq_first_singular_value {a b : ℕ} (A : Matrix (Fin a) (Fin b) 𝕜) :
    ‖A‖ = A.toEuclideanLin.singularValues 0 := by
  rw [Matrix.l2_opNorm_def]
  exact operator_norm_eq_first_singular_value A.toEuclideanLin

private theorem rpow_bound_of_product_bound {x y z p : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hp : 0 < p)
    (h : x ≤ y ^ p * z) :
    x ^ (1 / p) ≤ y * z ^ (1 / p) := by
  calc
    _ ≤ (y ^ p * z) ^ (1 / p) := Real.rpow_le_rpow hx h (one_div_nonneg.mpr hp.le)
    _ = _ := by rw [Real.mul_rpow (Real.rpow_nonneg hy _) hz, one_div, Real.rpow_rpow_inv hy hp.ne']

/-- The endpoint with the left exponent infinite and the right exponent finite.
Math Workspace anchor: h-32e827a79519b3a4 -/
theorem schatten_product_holder_left_infinite (A : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin n) (Fin d) 𝕜) {p : ℝ} (hp : 0 < p) :
    schatten_norm (A * B).toEuclideanLin p ≤ ‖A‖ * schatten_norm B.toEuclideanLin p := by
  let N := max m (max n d)
  have hd : d ≤ N := (le_max_right n d).trans (le_max_right m (max n d))
  have hTop (i : ℕ) : A.toEuclideanLin.singularValues i ≤ ‖A‖ := by
    rw [matrix_op_norm_eq_first_singular_value]
    exact A.toEuclideanLin.singularValues_antitone (Nat.zero_le i)
  rw [schatten_norm_eq_padded (A * B) hp hd, schatten_norm_eq_padded B hp hd]
  refine rpow_bound_of_product_bound (sum_nonneg fun i _ =>
    Real.rpow_nonneg ((A * B).toEuclideanLin.singularValues_nonneg i) _) (norm_nonneg A)
    (sum_nonneg fun i _ => Real.rpow_nonneg (B.toEuclideanLin.singularValues_nonneg i) _) hp ?_
  refine (rectangular_singular_value_mul_rpow_sum_le A B hp).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (B.toEuclideanLin.singularValues_nonneg i) _)
  exact Real.rpow_le_rpow (A.toEuclideanLin.singularValues_nonneg i) (hTop i) hp.le

/-- The endpoint with the left exponent finite and the right exponent infinite.
Math Workspace anchor: h-32e827a79519b3a4 -/
theorem schatten_product_holder_right_infinite (A : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin n) (Fin d) 𝕜) {p : ℝ} (hp : 0 < p) :
    schatten_norm (A * B).toEuclideanLin p ≤ schatten_norm A.toEuclideanLin p * ‖B‖ := by
  let N := max m (max n d)
  have hd : d ≤ N := (le_max_right n d).trans (le_max_right m (max n d))
  have hn : n ≤ N := (le_max_left n d).trans (le_max_right m (max n d))
  have hTop (i : ℕ) : B.toEuclideanLin.singularValues i ≤ ‖B‖ := by
    rw [matrix_op_norm_eq_first_singular_value]
    exact B.toEuclideanLin.singularValues_antitone (Nat.zero_le i)
  rw [schatten_norm_eq_padded (A * B) hp hd, schatten_norm_eq_padded A hp hn, mul_comm]
  refine rpow_bound_of_product_bound (sum_nonneg fun i _ =>
    Real.rpow_nonneg ((A * B).toEuclideanLin.singularValues_nonneg i) _) (norm_nonneg B)
    (sum_nonneg fun i _ => Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) _) hp ?_
  refine (rectangular_singular_value_mul_rpow_sum_le A B hp).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm (‖B‖ ^ p)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (B.toEuclideanLin.singularValues_nonneg i) (hTop i) hp.le)
    (Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) _)

end MatrixProduct

end MathLibrary.LinearAlgebra
