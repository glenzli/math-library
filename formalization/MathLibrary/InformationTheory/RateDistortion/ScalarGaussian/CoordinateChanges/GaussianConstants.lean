import MathLibrary.InformationTheory.RateDistortion.ScalarGaussian.CoordinateChanges.Transformations

/-!
# Constant Gaussian reproductions and recentering
-/

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

noncomputable section

theorem gaussian_integrable_sq_sub (m : ℝ) (v : ℝ≥0) (y : ℝ) :
    Integrable (fun x : ℝ => (x-y)^2) (gaussianReal m v) := by
  have h : MemLp (fun x : ℝ => x-y) 2 (gaussianReal m v) := by
    exact (memLp_id_gaussianReal 2).sub (memLp_const y)
  exact h.integrable_sq

theorem gaussian_square_about_constant (m : ℝ) (v : ℝ≥0) (y : ℝ) :
    (∫ x, (x-y)^2 ∂gaussianReal m v) = (v:ℝ)+(m-y)^2 := by
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  have hcenter : (∫ x, (x-m)^2 ∂gaussianReal m v) = (v:ℝ) := by
    have h := variance_fun_id_gaussianReal (μ := m) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
    exact h
  have hshift : (∫ x, x-m ∂gaussianReal m v) = 0 := by
    rw [integral_sub h1 (integrable_const m), integral_id_gaussianReal]
    simp
  have hadd : (fun x : ℝ => (x-y)^2) =
      fun x => ((x-m)^2 + (2*(m-y))*(x-m)) + (m-y)^2 := by
    funext x
    ring
  have hd : Integrable (fun x : ℝ => x-m) (gaussianReal m v) :=
    h1.sub (integrable_const m)
  have hlin : Integrable (fun x : ℝ => (2*(m-y))*(x-m)) (gaussianReal m v) := hd.const_mul _
  have hsq := gaussian_integrable_sq_sub m v m
  have hsum : Integrable (fun x : ℝ => (x-m)^2+(2*(m-y))*(x-m)) (gaussianReal m v) :=
    hsq.add hlin
  rw [hadd, integral_add hsum (integrable_const ((m-y)^2)),
    integral_add hsq hlin, integral_const_mul, hcenter, hshift]
  simp

theorem gaussian_constant_distortion (m : ℝ) (v : ℝ≥0) (y : ℝ) :
    squareDistortion (constantReproduction (gaussianReal m v) y) =
      ENNReal.ofReal ((v:ℝ)+(m-y)^2) := by
  rw [constantReproduction_distortion, ← ofReal_integral_eq_lintegral_ofReal
    (gaussian_integrable_sq_sub m v y) (.of_forall fun x => sq_nonneg _),
    gaussian_square_about_constant]

theorem gaussian_constant_best (m : ℝ) (v : ℝ≥0) (y : ℝ) :
    squareDistortion (constantReproduction (gaussianReal m v) y) ≥ (v:ℝ≥0∞) ∧
      (squareDistortion (constantReproduction (gaussianReal m v) y) = (v:ℝ≥0∞) ↔ y = m) := by
  rw [gaussian_constant_distortion, ← ENNReal.ofReal_coe_nnreal]
  refine ⟨ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg (m-y))), ?_⟩
  constructor
  · intro h
    have hh := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (NNReal.coe_nonneg _)] at hh
    have hm : (m-y)^2 = 0 := by linarith
    exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hm)).symm
  · rintro rfl
    simp

/-- Math Workspace anchor: #h-fce7465061522b1c

Translation to the mean and its inverse preserve all attainable information
values and distortions, so the Gaussian rate-distortion function is centered. -/
theorem gaussian_scalarRateDistortion_center (m : ℝ) (v : ℝ≥0) (D : ℝ≥0∞) :
    scalarRateDistortion (gaussianReal m v) D = scalarRateDistortion (gaussianReal 0 v) D := by
  have h := scalarRateDistortion_translate (gaussianReal m v) D (-m)
  rw [gaussianReal_map_add_const, add_neg_cancel] at h
  exact h.symm

end

end MathLibrary.InformationTheory.RateDistortion.ScalarGaussian
