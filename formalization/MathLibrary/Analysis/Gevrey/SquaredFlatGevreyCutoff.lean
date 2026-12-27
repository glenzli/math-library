import MathLibrary.Analysis.Gevrey.FlatGevreyCutoff
import MathLibrary.Analysis.Gevrey.SharpFlatCutoff
import Mathlib.Tactic.NormNum

namespace MathLibrary.Analysis

open Filter Metric Set
open scoped ContDiff Topology

/-- The exponent-two member has the real formula used in the exercise. -/
theorem gevreyFlatCutoff_two_eq (x : ℝ) :
    gevreyFlatCutoff 2 x = if 0 < x then Real.exp (-(1 / x ^ 2)) else 0 := by
  by_cases hx : 0 < x
  · simp [gevreyFlatCutoff, hx, Real.rpow_neg hx.le, one_div]
  · simp [gevreyFlatCutoff, hx]

/-- The exponent-two cutoff has exact global Gevrey order `3/2`, with sharpness in every
neighborhood of its flat point.

Math Workspace anchor: h-97e8b1561b13f84a
-/
theorem gevreyFlatCutoff_two_exact_order :
    (ContDiff ℝ ∞ (gevreyFlatCutoff 2) ∧
      (∀ n : ℕ, iteratedDeriv n (gevreyFlatCutoff 2) 0 = 0) ∧
      ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ (n : ℕ) (x : ℝ),
        |iteratedDeriv n (gevreyFlatCutoff 2) x| ≤ C * A ^ n * (n.factorial : ℝ) ^ ((3 : ℝ) / 2)) ∧
    ∀ σ : ℝ, 1 ≤ σ → σ < 3 / 2 → ∀ {U : Set ℝ}, U ∈ 𝓝 (0 : ℝ) →
      ¬ GevreyOn σ (gevreyFlatCutoff 2) U := by
  have hTwo : (0 : ℝ) < 2 := by norm_num
  have hOrder : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  refine ⟨?_, ?_⟩
  · simpa only [hOrder] using gevreyFlatCutoff_smooth_flat_and_global_bound hTwo
  · intro σ hσ hLower U hU hGevrey
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hU
    have hLower' : σ < 1 + (2 : ℝ)⁻¹ := by simpa only [← one_div, hOrder] using hLower
    have hLocal : GevreyOn σ (gevreyFlatCutoff 2) (ball 0 r) := by
      refine ⟨hGevrey.1.mono hBall, ?_⟩
      intro a b hIcc
      exact hGevrey.2 (hIcc.trans hBall)
    exact gevreyFlatCutoff_not_gevreyOn hTwo hσ hLower' isOpen_ball (mem_ball_self hr) hLocal

/-- The order `4/3` fails on every neighborhood of the origin.

Math Workspace anchor: h-97e8b1561b13f84a
-/
theorem gevreyFlatCutoff_two_not_four_thirds {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ)) :
    ¬ GevreyOn (4 / 3) (gevreyFlatCutoff 2) U :=
  gevreyFlatCutoff_two_exact_order.2 (4 / 3) (by norm_num) (by norm_num) hU

/-- The paired solution's hypothetical `4/3` estimate forces an inverse-cube
decay bound, with the same leading constant. -/
theorem gevreyFlatCutoff_two_inv_cube_decay_of_four_thirds_bound {ρ A C : ℝ}
    (hρ : 0 < ρ) (hA : 0 < A) (hC : 0 < C)
    (hBound : ∀ (n : ℕ) (x : ℝ), x ∈ Icc 0 ρ →
      |iteratedDeriv n (gevreyFlatCutoff 2) x| ≤ C * A ^ n * (n.factorial : ℝ) ^ ((4 : ℝ) / 3)) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ x : ℝ, 0 < x → x < r →
      Real.exp (-(1 / x ^ 2)) ≤ C * Real.exp (-(c / x ^ 3)) := by
  have hSmooth := gevreyFlatCutoff_two_exact_order.1.1
  have hDeriv (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) ρ) :
      iteratedDerivWithin n (gevreyFlatCutoff 2) (Icc 0 ρ) x =
        iteratedDeriv n (gevreyFlatCutoff 2) x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hρ)
      ((contDiff_infty.mp hSmooth n).contDiffAt) hx
  have hZero (n : ℕ) :
      iteratedDerivWithin n (gevreyFlatCutoff 2) (Icc 0 ρ) 0 = 0 := by
    rw [hDeriv n 0 (left_mem_Icc.mpr hρ.le)]
    exact gevreyFlatCutoff_two_exact_order.1.2.1 n
  obtain ⟨c, hc, r, hr, hDecay⟩ :=
    gevrey_flat_exp_decay (σ := 4 / 3) hρ hA hC (by norm_num) hSmooth.contDiffOn hZero
      (fun n x hx => by simpa only [hDeriv n x hx] using hBound n x hx)
  refine ⟨c, r, hc, hr, ?_⟩
  intro x hx hxr
  have h := hDecay x hx hxr
  rw [gevreyFlatCutoff_two_eq, if_pos hx, abs_of_pos (Real.exp_pos _),
    show -((4 / 3 : ℝ) - 1)⁻¹ = -3 by norm_num,
    Real.rpow_neg hx.le, show (3 : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, neg_div] at h
  exact h

end MathLibrary.Analysis
