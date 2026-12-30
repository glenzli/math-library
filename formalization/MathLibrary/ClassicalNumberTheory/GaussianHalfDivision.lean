import MathLibrary.ClassicalNumberTheory.GaussianNormUnits

namespace MathLibrary.ClassicalNumberTheory

/-- The actual two-coordinate rounding error has squared norm at most one half,
sharpening the fixed Mathlib strict less-than-one bound to the source constant.
Math Workspace anchor: h-ff5942174c9bd132 -/
theorem gaussian_actual_round_error_half (a b : GaussianInt) :
    Complex.normSq ((a/b:ℂ)-((a/b:GaussianInt):ℂ))≤1/2 := by
  let z := (a/b:ℂ)-((a/b:GaussianInt):ℂ)
  have hr : |z.re|≤1/2 := by
    dsimp [z]
    rw [GaussianInt.toComplex_re_div]
    exact abs_sub_round _
  have hi : |z.im|≤1/2 := by
    dsimp [z]
    rw [GaussianInt.toComplex_im_div]
    exact abs_sub_round _
  have hr2 := (sq_le_sq₀ (abs_nonneg z.re) (by norm_num : (0:ℝ)≤1/2)).mpr hr
  have hi2 := (sq_le_sq₀ (abs_nonneg z.im) (by norm_num : (0:ℝ)≤1/2)).mpr hi
  rw [sq_abs] at hr2 hi2
  change Complex.normSq z≤1/2
  rw [Complex.normSq_apply]
  nlinarith

/-- Actual Euclidean quotient and remainder, with the exact integer form of
the source half-norm inequality and strict descent for nonzero divisor.
Math Workspace anchor: h-ff5942174c9bd132 -/
theorem gaussian_actual_half_division (a b : GaussianInt) (hb : b≠0) :
    a=(a/b)*b+a%b ∧
    2*(a%b).norm≤b.norm ∧ (a%b).norm<b.norm := by
  have hbC : (b:ℂ)≠0 := fun h => hb (GaussianInt.toComplex_eq_zero.mp h)
  have hnorm : ((a%b).norm:ℝ)=Complex.normSq (b:ℂ)*Complex.normSq ((a/b:ℂ)-((a/b:GaussianInt):ℂ)) := by
    calc
      _ = Complex.normSq (a-b*(a/b:GaussianInt):ℂ) := by simp [GaussianInt.mod_def]
      _ = _ := by rw [←Complex.normSq_mul,mul_sub,mul_div_cancel₀ _ hbC]
  have hhalf := mul_le_mul_of_nonneg_left (gaussian_actual_round_error_half a b) (Complex.normSq_nonneg (b:ℂ))
  rw [←hnorm,←GaussianInt.intCast_real_norm] at hhalf
  have h2 : 2*(a%b).norm≤b.norm := by
    exact_mod_cast (show 2*((a%b).norm:ℝ)≤(b.norm:ℝ) by linarith)
  refine ⟨?_,h2,?_⟩
  · rw [GaussianInt.mod_def]
    ring
  · exact GaussianInt.norm_mod_lt a hb

/-- Euclidean division in the exact existential form (including the real half
bound) used in the textbook, with its actual rounding witnesses.
Math Workspace anchor: h-ff5942174c9bd132 -/
theorem gaussian_half_division (a b : GaussianInt) (hb : b≠0) :
    ∃ q r : GaussianInt, a=q*b+r ∧ (r.norm:ℝ)≤(b.norm:ℝ)/2 ∧
      (b.norm:ℝ)/2<(b.norm:ℝ) := by
  obtain ⟨he,h2,_⟩ := gaussian_actual_half_division a b hb
  have h2R : (2:ℝ)*((a%b).norm:ℝ)≤(b.norm:ℝ) := by exact_mod_cast h2
  have hpos : (0:ℝ)<(b.norm:ℝ) := by exact_mod_cast (GaussianInt.norm_pos.mpr hb)
  exact ⟨a/b,a%b,he,by linarith,by linarith⟩

/-- The integer norm descent measure is well founded, so an iteration
with strict remainder-norm decreases cannot be infinite.
Math Workspace anchor: h-ff5942174c9bd132 -/
theorem gaussian_norm_descent_wellFounded :
    WellFounded (fun a b : GaussianInt => a.norm.natAbs<b.norm.natAbs) :=
  (measure (fun a : GaussianInt => a.norm.natAbs)).wf

end MathLibrary.ClassicalNumberTheory
