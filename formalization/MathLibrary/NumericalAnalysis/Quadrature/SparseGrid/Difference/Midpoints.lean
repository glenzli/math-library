import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.LowLevels.Dyadic
import Mathlib.Analysis.Convex.Deriv

/-! # The exact dyadic midpoint increment and its sharp second-derivative bound -/

open Filter Finset Set
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- The mesh width on the unit interval at a dyadic level. -/
def dyadicStep (ℓ : ℕ) : ℝ := ((2 : ℝ) ^ ℓ)⁻¹

private theorem paired_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    rw [Finset.sum_range_succ f (2 * n + 1), Finset.sum_range_succ f (2 * n), ih,
      Finset.sum_range_succ (fun i => f (2 * i) + f (2 * i + 1)) n, add_assoc]

private theorem panel_sum (f : ℝ → ℝ) (ℓ : ℕ) :
    ∑ i ∈ range ((2 : ℕ) ^ ℓ),
      trapezoidal_integral f 1 ((i : ℝ) * dyadicStep ℓ) (((i : ℝ) + 1) * dyadicStep ℓ) =
      dyadicTrapezoid ℓ f := by
  have eq := sum_trapezoidal_integral_adjacent_intervals (f := f) (N := (2 : ℕ) ^ ℓ)
    (a := 0) (h := dyadicStep ℓ) (pow_pos (by decide) _)
  have endpoint : (↑((2 : ℕ) ^ ℓ) : ℝ) * dyadicStep ℓ = 1 := by
    rw [dyadicStep, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
  simpa only [zero_add, endpoint, dyadicTrapezoid] using eq

private theorem coarser_step (ℓ : ℕ) : dyadicStep ℓ = 2 * dyadicStep (ℓ + 1) := by
  simp only [dyadicStep, pow_succ]
  field_simp

/-- Math Workspace anchor: h-4962e41d077a7cb9
Equation (17.1) for the actual positive-level trapezoidal difference. -/
theorem dyadic_midpoint_formula (g : ℝ → ℝ) (ℓ : ℕ) :
    let h := dyadicStep (ℓ + 1)
    dyadicDifference (ℓ + 1) g = h * ∑ i ∈ range ((2 : ℕ) ^ ℓ),
      (g ((2 * (i : ℝ) + 1) * h) - (g ((2 * (i : ℝ)) * h) + g ((2 * (i : ℝ) + 2) * h)) / 2) := by
  dsimp only
  let h := dyadicStep (ℓ + 1)
  rw [dyadicDifference, ← panel_sum, ← panel_sum, pow_succ', paired_sum,
    coarser_step ℓ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [trapezoidal_integral_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  rw [show 2 * (i : ℝ) + 1 + 1 = 2 * (i : ℝ) + 2 by ring,
    show (i : ℝ) * (2 * h) = (2 * (i : ℝ)) * h by ring,
    show ((i : ℝ) + 1) * (2 * h) = (2 * (i : ℝ) + 2) * h by ring]
  ring

private theorem interval_convex_of_second {g first second : ℝ → ℝ}
    (sm : C2OnInterval g first second 0 1) (sgn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ second x) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) g := by
  have derivative (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (deriv g) (second x) x := by
    apply (sm.deriv_first x hx).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact (sm.deriv_f t ht).deriv
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _) sm.continuous_f
  · rw [interior_Icc]
    exact fun x hx => (sm.deriv_f x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun x hx => (derivative x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    change 0 ≤ deriv (deriv g) x
    rw [(derivative x hx).deriv]
    exact sgn x hx

private theorem midpoint_deviation {g first second : ℝ → ℝ} {M x h : ℝ}
    (sm : C2OnInterval g first second 0 1) (hb : ∀ t ∈ Icc (0 : ℝ) 1, |second t| ≤ M)
    (left : x - h ∈ Icc (0 : ℝ) 1) (right : x + h ∈ Icc (0 : ℝ) 1) :
    |g x - (g (x - h) + g (x + h)) / 2| ≤ M * h ^ 2 / 2 := by
  let q := fun t : ℝ => (M / 2) * t ^ 2
  have qc : Continuous q := continuous_const.mul (continuous_id.pow 2)
  have qd (t : ℝ) : HasDerivAt q (M * t) t := by
    convert ((hasDerivAt_id t).pow 2).const_mul (M / 2) using 1
    simp only [id_eq]
    ring
  have q₁d (t : ℝ) : HasDerivAt (fun u : ℝ => M * u) M t := by
    simpa only [mul_one] using (hasDerivAt_id t).const_mul M
  have add_sm : C2OnInterval (fun t => q t + g t) (fun t => M * t + first t)
      (fun t => M + second t) 0 1 :=
    ⟨qc.continuousOn.add sm.continuous_f,
      (continuous_const.mul continuous_id).continuousOn.add sm.continuous_first,
      continuousOn_const.add sm.continuous_second, fun t ht => (qd t).add (sm.deriv_f t ht),
      fun t ht => (q₁d t).add (sm.deriv_first t ht)⟩
  have sub_sm : C2OnInterval (fun t => q t - g t) (fun t => M * t - first t)
      (fun t => M - second t) 0 1 :=
    ⟨qc.continuousOn.sub sm.continuous_f,
      (continuous_const.mul continuous_id).continuousOn.sub sm.continuous_first,
      continuousOn_const.sub sm.continuous_second, fun t ht => (qd t).sub (sm.deriv_f t ht),
      fun t ht => (q₁d t).sub (sm.deriv_first t ht)⟩
  have plus := interval_convex_of_second add_sm (fun t ht => by
    have low := (abs_le.mp (hb t (Ioo_subset_Icc_self ht))).1
    linarith)
  have minus := interval_convex_of_second sub_sm (fun t ht =>
    sub_nonneg.mpr ((abs_le.mp (hb t (Ioo_subset_Icc_self ht))).2))
  have midsum : (1 / 2 : ℝ) * (x - h) + (1 / 2 : ℝ) * (x + h) = x := by ring
  have p := plus.2 left right (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have m := minus.2 left right (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul, midsum] at p m
  dsimp only [q] at p m
  exact abs_le.mpr ⟨by linarith only [m], by linarith only [p]⟩

/-- Math Workspace anchor: h-4962e41d077a7cb9
Equation (17.2), with the source's factor of one quarter. -/
theorem dyadic_difference_bound {g first second : ℝ → ℝ} {M : ℝ} (ℓ : ℕ)
    (sm : C2OnInterval g first second 0 1) (hb : ∀ t ∈ Icc (0 : ℝ) 1, |second t| ≤ M) :
    |dyadicDifference (ℓ + 1) g| ≤ M / (4 * (4 : ℝ) ^ (ℓ + 1)) := by
  let h := dyadicStep (ℓ + 1)
  have hpos : 0 < h := inv_pos.mpr (pow_pos (by norm_num) _)
  let n := (2 : ℕ) ^ ℓ
  have width : (2 * (n : ℝ)) * h = 1 := by
    unfold h n dyadicStep
    push_cast
    rw [pow_succ]
    field_simp
  rw [dyadic_midpoint_formula, abs_mul, abs_of_pos hpos]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpos.le).trans ?_
  have bounds : ∀ i ∈ range n, |g ((2 * (i : ℝ) + 1) * h) -
      (g ((2 * (i : ℝ)) * h) + g ((2 * (i : ℝ) + 2) * h)) / 2| ≤ M * h ^ 2 / 2 := by
    intro i hi
    have small : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
    have hlo : 0 ≤ (2 * (i : ℝ)) * h := by positivity
    have hhi : (2 * (i : ℝ) + 2) * h ≤ 1 := by
      rw [← width]
      exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
    have ordered : (2 * (i : ℝ)) * h ≤ (2 * (i : ℝ) + 2) * h :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    have dev := midpoint_deviation (x := (2 * (i : ℝ) + 1) * h) sm hb
      (left := by rw [show (2 * (i : ℝ) + 1) * h - h = (2 * (i : ℝ)) * h by ring]
                  exact ⟨hlo, ordered.trans hhi⟩)
      (right := by rw [show (2 * (i : ℝ) + 1) * h + h = (2 * (i : ℝ) + 2) * h by ring]
                   exact ⟨hlo.trans ordered, hhi⟩)
    rw [show (2 * (i : ℝ) + 1) * h - h = (2 * (i : ℝ)) * h by ring,
      show (2 * (i : ℝ) + 1) * h + h = (2 * (i : ℝ) + 2) * h by ring] at dev
    exact dev
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum bounds) hpos.le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have sq : ((2 : ℝ) ^ (ℓ + 1)) ^ 2 = (4 : ℝ) ^ (ℓ + 1) := by
    rw [← pow_mul, mul_comm (ℓ + 1) 2, pow_mul]
    norm_num
  calc
    h * ((n : ℝ) * (M * h ^ 2 / 2)) =
        ((2 * (n : ℝ)) * h) * (M * h ^ 2 / 4) := by ring
    _ = _ := by rw [width, one_mul]; simp only [h, dyadicStep, inv_pow, sq]; ring

/-- Math Workspace anchor: h-4962e41d077a7cb9
The two endpoints give the source's norm-one bound in the zero level. -/
theorem dyadic_zero_bound {g : ℝ → ℝ} {M : ℝ}
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M) :
    |dyadicDifference 0 g| ≤ M := by
  change |dyadicTrapezoid 0 g| ≤ M
  simp only [dyadicTrapezoid, pow_zero, trapezoidal_integral_one, sub_zero]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have two := (abs_add_le (g 0) (g 1)).trans
    (add_le_add (hb 0 ⟨le_rfl, zero_le_one⟩) (hb 1 ⟨zero_le_one, le_rfl⟩))
  linarith

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
