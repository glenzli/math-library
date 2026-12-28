import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix Set
open scoped Matrix.Norms.L2Operator ENNReal NNReal

/-- Math Workspace anchor: h-e60a118540e3e7ca

The exact difference of squared norms for the two scalar Cayley shifts. -/
theorem complex_cayley_sq_norm_difference (z : ℂ) :
    ‖z + 1‖ ^ 2 - ‖z - 1‖ ^ 2 = 4 * z.re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
  simp
  ring

private theorem complex_cayley_norm_lt_one {z : ℂ} (hz : 0 < z.re) :
    ‖(z - 1) / (z + 1)‖ < 1 := by
  have hzPlus : z + 1 ≠ 0 := by
    intro hz0
    have h := congrArg Complex.re hz0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h
    linarith
  have hSq : ‖z - 1‖ ^ 2 < ‖z + 1‖ ^ 2 := by
    linarith [complex_cayley_sq_norm_difference z]
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hzPlus)]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq

/-- Math Workspace anchor: h-e60a118540e3e7ca

For an actual complex matrix with right-half-plane spectrum, the Cayley denominator
is invertible and the Cayley transform has spectrum and spectral radius strictly inside
the unit disk. -/
theorem matrix_cayley_right_half_plane_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (hB : spectrum ℂ B ⊆ {z | 0 < z.re}) :
    let R := (B - 1) * (B + 1)⁻¹
    IsUnit (B + 1) ∧ spectrum ℂ R ⊆ Metric.ball 0 1 ∧ spectralRadius ℂ R < 1 := by
  intro R
  have hMinus : (-1 : ℂ) ∉ spectrum ℂ B := by
    intro h
    have hr := hB h
    norm_num at hr
  have hPlus : IsUnit (B + 1) := by
    simpa only [map_neg, map_one, neg_sub, sub_neg_eq_add] using (spectrum.notMem_iff.mp hMinus).neg
  have hDet := (Matrix.isUnit_iff_isUnit_det _).mp hPlus
  have hCayley : R * (B + 1) = B - 1 := by
    change ((B - 1) * (B + 1)⁻¹) * (B + 1) = B - 1
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDet, Matrix.mul_one]
  let C := algebraMap ℂ (Matrix n n ℂ)
  have hSpec : spectrum ℂ R ⊆ Metric.ball 0 1 := by
    intro w hw
    have hNonUnit : ¬IsUnit ((C w - R) * (B + 1)) := by
      intro hu
      apply spectrum.mem_iff.mp hw
      have hu' := hu.mul (Matrix.isUnit_nonsing_inv_iff.mpr hPlus)
      simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDet, Matrix.mul_one] using hu'
    have hProduct : (C w - R) * (B + 1) = w • (B + 1) - (B - 1) := by
      rw [Matrix.sub_mul, hCayley, Algebra.smul_def]
    have hwOne : w ≠ 1 := by
      intro hw1
      subst w
      apply hNonUnit
      rw [hProduct, one_smul]
      have hTwo : ((B + 1) - (B - 1)) = C (2 : ℂ) := by
        change _ = algebraMap ℂ (Matrix n n ℂ) (2 : ℂ)
        rw [Algebra.algebraMap_eq_smul_one, two_smul]
        abel
      rw [hTwo]
      exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map C
    let μ := (w + 1) / (1 - w)
    have hμCoeff : (w - 1) * μ = -(w + 1) := by
      dsimp only [μ]
      field_simp [sub_ne_zero.mpr hwOne.symm]
      ring
    have hFactor : (C w - R) * (B + 1) = (w - 1) • (B - C μ) := by
      rw [hProduct, smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, hμCoeff]
      module
    have hμ : μ ∈ spectrum ℂ B := by
      by_contra hNot
      have hUnit : IsUnit (B - C μ) := by
        simpa only [neg_sub] using (spectrum.notMem_iff.mp hNot).neg
      apply hNonUnit
      rw [hFactor, Algebra.smul_def]
      exact ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hwOne)).map C).mul hUnit
    have hμPos : 0 < μ.re := hB hμ
    have hμPlus : μ + 1 ≠ 0 := by
      intro h0
      have h := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h
      linarith
    have hInverse : (μ - 1) / (μ + 1) = w := by
      apply (div_eq_iff hμPlus).mpr
      dsimp only [μ]
      field_simp [sub_ne_zero.mpr hwOne.symm]
      ring
    rw [Metric.mem_ball, dist_zero_right, ← hInverse]
    exact complex_cayley_norm_lt_one hμPos
  refine ⟨hPlus, hSpec, ?_⟩
  classical
  by_cases h : (spectrum ℂ R).Nonempty
  · exact spectrum.spectralRadius_lt_of_forall_lt_of_nonempty h fun w hw => by
      have hh := hSpec hw
      rw [Metric.mem_ball, dist_zero_right] at hh
      exact_mod_cast hh
  · rw [Set.not_nonempty_iff_eq_empty] at h
    simp [spectralRadius, h]

end

end MathLibrary.LinearAlgebra
