import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Anisotropic.Weighted
import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Weights.Low

/-! # The mixed Lipschitz and second-derivative estimate -/

open Finset Set
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- Math Workspace anchor: h-85e5f833923a82e0
The source's Lipschitz bound follows from the exact midpoint increment. -/
theorem dyadic_lipschitz_difference {g : ℝ → ℝ} {H : ℝ} (ℓ : ℕ)
    (hLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ H * |x - y|) :
    |dyadicDifference (ℓ + 1) g| ≤ H * dyadicStep (ℓ + 1) / 2 := by
  let h := dyadicStep (ℓ + 1)
  let n := (2 : ℕ) ^ ℓ
  have hpos : 0 < h := inv_pos.mpr (pow_pos (by norm_num) _)
  have width : (2 * (n : ℝ)) * h = 1 := by
    unfold h n dyadicStep
    push_cast
    rw [pow_succ]
    field_simp
  rw [dyadic_midpoint_formula, abs_mul, abs_of_pos hpos]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpos.le).trans ?_
  have bounds : ∀ i ∈ range n, |g ((2 * (i : ℝ) + 1) * h) -
      (g ((2 * (i : ℝ)) * h) + g ((2 * (i : ℝ) + 2) * h)) / 2| ≤ H * h := by
    intro i hi
    let a := (2 * (i : ℝ)) * h
    let m := (2 * (i : ℝ) + 1) * h
    let b := (2 * (i : ℝ) + 2) * h
    have jle : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
    have a0 : 0 ≤ a := by positivity
    have b1 : b ≤ 1 := by
      rw [← width]
      exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
    have am : a ≤ m := mul_le_mul_of_nonneg_right (by linarith) hpos.le
    have mb : m ≤ b := mul_le_mul_of_nonneg_right (by linarith) hpos.le
    have hleft := hLip m ⟨a0.trans am, mb.trans b1⟩ a ⟨a0, am.trans (mb.trans b1)⟩
    have hright := hLip m ⟨a0.trans am, mb.trans b1⟩ b ⟨a0.trans (am.trans mb), b1⟩
    rw [show m - a = h by unfold m a; ring, abs_of_pos hpos] at hleft
    rw [show m - b = -h by unfold m b; ring, abs_neg, abs_of_pos hpos] at hright
    change |g m - (g a + g b) / 2| ≤ _
    rw [show g m - (g a + g b) / 2 = ((g m - g a) + (g m - g b)) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hleft hright)) (by norm_num)).trans_eq
      (by ring)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum bounds) hpos.le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    h * ((n : ℝ) * (H * h)) = ((2 * (n : ℝ)) * h) * (H * h / 2) := by ring
    _ = _ := by rw [width, one_mul]

/-- The exact positive-level bound expressed as a power of one half. -/
theorem dyadic_lipschitz_half_power {g : ℝ → ℝ} {H : ℝ} (ℓ : ℕ)
    (hLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ H * |x - y|) :
    |dyadicDifference (ℓ + 1) g| ≤ (H / 2) * (1 / 2 : ℝ) ^ (ℓ + 1) := by
  exact (dyadic_lipschitz_difference ℓ hLip).trans_eq (by
    simp only [dyadicStep, one_div, inv_pow]
    ring)

private theorem difference_sub (ℓ : ℕ) (f g : ℝ → ℝ) :
    dyadicDifference ℓ (fun x => f x - g x) = dyadicDifference ℓ f - dyadicDifference ℓ g := by
  cases ℓ with
  | zero => exact dyadicTrapezoid_sub 0 f g
  | succ n => simp only [dyadicDifference, dyadicTrapezoid_sub]; ring

private theorem difference_c2_decay {f first second : ℝ → ℝ} {B : ℝ}
    (h0 : 0 ≤ B) (ℓ : ℕ) (smooth : C2OnInterval f first second 0 1)
    (v : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B) (curvature : ∀ y ∈ Icc (0 : ℝ) 1, |second y| ≤ B) :
    |dyadicDifference ℓ f| ≤ B * (1 / 4 : ℝ) ^ ℓ := by
  cases ℓ with
  | zero => simpa only [pow_zero, mul_one] using dyadic_zero_bound v
  | succ ℓ =>
    have pow_pos' : 0 < (4 : ℝ) ^ (ℓ + 1) := pow_pos (by norm_num) _
    refine (dyadic_difference_bound ℓ smooth curvature).trans ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left h0 pow_pos' (by linarith)

/-- Math Workspace anchor: h-85e5f833923a82e0
The positive vertical difference inherits the horizontal Lipschitz constant of the second derivative. -/
theorem anisotropic_vertical_difference_lipschitz {f first second : ℝ → ℝ → ℝ}
    {K x x' : ℝ} (m : ℕ) (left : C2OnInterval (f x) (first x) (second x) 0 1)
    (right : C2OnInterval (f x') (first x') (second x') 0 1)
    (mixed : ∀ y ∈ Icc (0 : ℝ) 1, |second x y - second x' y| ≤ K * |x - x'|) :
    |dyadicDifference (m + 1) (f x) - dyadicDifference (m + 1) (f x')| ≤
      (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (m + 1) * K * |x - x'| := by
  let C := K * |x - x'|
  have smooth : C2OnInterval (fun y => f x y - f x' y) (fun y => first x y - first x' y)
      (fun y => second x y - second x' y) 0 1 :=
    ⟨left.continuous_f.sub right.continuous_f, left.continuous_first.sub right.continuous_first,
      left.continuous_second.sub right.continuous_second, fun y hy => (left.deriv_f y hy).sub (right.deriv_f y hy),
      fun y hy => (left.deriv_first y hy).sub (right.deriv_first y hy)⟩
  have bound := dyadic_difference_bound (M := C) m smooth mixed
  rw [difference_sub] at bound
  refine bound.trans_eq ?_
  rw [show (1 / 4 : ℝ) ^ (m + 1) = ((4 : ℝ) ^ (m + 1))⁻¹ by rw [one_div, inv_pow]]
  rw [div_eq_mul_inv, mul_inv_rev]
  unfold C
  rw [show (4 : ℝ)⁻¹ = 1 / 4 by rw [one_div]]
  ring

/-- The actual general tensor block in two coordinates is the two successive differences. -/
theorem dyadicBlock_two_axes (i j : ℕ) (f : ℝ → ℝ → ℝ) :
    dyadicBlock ![i, j] (fun z => f (z 0) (z 1)) = tensorDifference i j f := by
  change axisEval (deltaStencil i) (fun x => axisEval (deltaStencil j) (f x)) = tensorDifference i j f
  simp_rw [deltaStencil_eval, tensorDifference]

/-- The power product equals the original exponent in (18.1) for rates (1,2). -/
theorem anisotropic_two_axis_decay (i j : ℕ) :
    (1 / 2 : ℝ) ^ i * (1 / 4 : ℝ) ^ j = (2 : ℝ) ^ (-weightedLevel ![1, 2] ![i, j]) := by
  have level_eq : weightedLevel (![1, 2] : Fin 2 → ℝ) ![i, j] = (↑(i + 2 * j) : ℝ) := by
    simp [weightedLevel, Fin.sum_univ_two, Nat.cast_add, Nat.cast_mul]
  have pow_eq : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by rw [pow_mul]; norm_num
  rw [level_eq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, pow_add, ← pow_eq]
  simp only [one_div, inv_pow, mul_inv_rev]
  ring

/-- Math Workspace anchor: h-85e5f833923a82e0
The mixed hypotheses of Example 18.1 give the actual anisotropic tensor estimate. -/
theorem anisotropic_lipschitz_c2 {f first second : ℝ → ℝ → ℝ} {H K B : ℝ}
    (cont : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) (Icc (0, 0) (1, 1)))
    (xLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |f x y - f x' y| ≤ H * |x - x'|)
    (secondLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |second x y - second x' y| ≤ K * |x - x'|)
    (bounded : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |second x y| ≤ B)
    (smooth : ∀ x ∈ Icc (0 : ℝ) 1, C2OnInterval (f x) (first x) (second x) 0 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ i j : ℕ,
      |dyadicBlock ![i, j] (fun z => f (z 0) (z 1))| ≤ A * (2 : ℝ) ^ (-weightedLevel ![1, 2] ![i, j]) := by
  let M := sSup ((fun z : ℝ × ℝ => |f z.1 z.2|) '' Icc ((0, 0) : ℝ × ℝ) (1, 1))
  have compact : IsCompact ((fun z : ℝ × ℝ => |f z.1 z.2|) '' Icc ((0, 0) : ℝ × ℝ) (1, 1)) :=
    isCompact_Icc.image_of_continuousOn cont.abs
  have fnorm (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      |f x y| ≤ M := by
    have member : (x, y) ∈ Set.Icc ((0, 0) : ℝ × ℝ) (1, 1) :=
      ⟨⟨hx.1, hy.1⟩, ⟨hx.2, hy.2⟩⟩
    exact le_csSup compact.bddAbove (Set.mem_image_of_mem (fun z : ℝ × ℝ => |f z.1 z.2|) member)
  let A := 1 + |M| + |H| + |K| + |B|
  have pos : 0 < A := by unfold A; positivity
  have aM : M ≤ A := by unfold A; linarith [le_abs_self M, abs_nonneg H, abs_nonneg K, abs_nonneg B]
  have aH : H ≤ A := by unfold A; linarith [le_abs_self H, abs_nonneg M, abs_nonneg K, abs_nonneg B]
  have aK : K ≤ A := by unfold A; linarith [le_abs_self K, abs_nonneg M, abs_nonneg H, abs_nonneg B]
  have aB : B ≤ A := by unfold A; linarith [le_abs_self B, abs_nonneg M, abs_nonneg H, abs_nonneg K]
  refine ⟨A, pos, fun i j => ?_⟩
  let g := fun x => dyadicDifference j (f x)
  have bound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |g x| ≤ A * (1 / 4 : ℝ) ^ j :=
    difference_c2_decay pos.le j (smooth x hx) (fun y hy => (fnorm x hx y hy).trans aM)
      (fun y hy => (bounded x hx y hy).trans aB)
  have lip (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (x' : ℝ) (hx' : x' ∈ Icc (0 : ℝ) 1) :
      |g x - g x'| ≤ (A * (1 / 4 : ℝ) ^ j) * |x - x'| := by
    cases j with
    | zero =>
      change |dyadicDifference 0 (f x) - dyadicDifference 0 (f x')| ≤ _
      rw [← difference_sub, pow_zero, mul_one]
      exact dyadic_zero_bound (fun y hy => (xLip x hx x' hx' y hy).trans
        (mul_le_mul_of_nonneg_right aH (abs_nonneg _)))
    | succ m =>
      change |dyadicDifference (m + 1) (f x) - dyadicDifference (m + 1) (f x')| ≤ _
      have est := anisotropic_vertical_difference_lipschitz m (smooth x hx) (smooth x' hx')
        (secondLip x hx x' hx')
      have quarter : (1 / 4 : ℝ) * K ≤ A := by linarith
      refine est.trans ?_
      rw [show (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (m + 1) * K =
        ((1 / 4 : ℝ) * K) * (1 / 4 : ℝ) ^ (m + 1) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right quarter (by positivity)) (abs_nonneg _)
  rw [dyadicBlock_two_axes, ← anisotropic_two_axis_decay]
  change |dyadicDifference i g| ≤ _
  cases i with
  | zero => simpa only [pow_zero, one_mul] using dyadic_zero_bound bound
  | succ i =>
    have h := dyadic_lipschitz_half_power i lip
    refine h.trans ?_
    have decrease : A * (1 / 4 : ℝ) ^ j / 2 ≤ A * (1 / 4 : ℝ) ^ j := by
      have nn : 0 ≤ A * (1 / 4 : ℝ) ^ j := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_right decrease (by positivity)).trans_eq (by ring)

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
