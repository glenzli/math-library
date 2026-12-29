import MathLibrary.MathematicalRelativity.OpticalFlatJacobi

/-! Two distinct flat contraction rates and their exact first caustic. -/

open Matrix Set
open scoped Matrix.Norms.Frobenius

namespace MathLibrary.MathematicalRelativity

/-- The two independent inward optical screen slopes are `a` and `b`.
Math Workspace anchor: h-4794c7e60c5244de -/
noncomputable def opticalAnisotropicBeam (a b t : ℝ) : OpticalScreenMatrix :=
  Matrix.diagonal ![1 - a * t, 1 - b * t]

private theorem optical_anisotropic_path (a b : ℝ) : opticalAnisotropicBeam a b =
    opticalFlatJacobiPath 1 (Matrix.diagonal ![-a, -b]) := by
  funext t
  ext i j
  fin_cases i <;> fin_cases j <;> simp [opticalAnisotropicBeam, opticalFlatJacobiPath] <;> ring

/-- Before the first zero the determinant is positive, and both exact roots can be read off.
Math Workspace anchor: h-4794c7e60c5244de -/
theorem optical_anisotropic_determinant {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    (∀ t, (opticalAnisotropicBeam a b t).det = (1 - a*t) * (1 - b*t)) ∧
    (∀ t < 1/a, 0 < (opticalAnisotropicBeam a b t).det) ∧
    (opticalAnisotropicBeam a b (1/a)).det = 0 := by
  have ha := hb.trans hab
  have hdet (t : ℝ) : (opticalAnisotropicBeam a b t).det = (1-a*t)*(1-b*t) := by
    simp [opticalAnisotropicBeam]
  refine ⟨hdet, ?_, ?_⟩
  · intro t ht
    have ht' := ht.trans (one_div_lt_one_div_of_lt hb hab)
    have h1 : a*t < 1 := by linarith [(lt_div_iff₀ ha).mp ht]
    have h2 : b*t < 1 := by linarith [(lt_div_iff₀ hb).mp ht']
    rw [hdet]
    exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
  · rw [hdet]
    field_simp
    ring

/-- The faster principal direction reaches a caustic earlier than the affine tangent bound;
its nonzero initial shear gives the strict curvature of the radius even in flat space.
Math Workspace anchor: h-4794c7e60c5244de -/
theorem optical_flat_anisotropic_focusing {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    IsOpticalJacobiOn (opticalAnisotropicBeam a b) (fun _ => 0) univ ∧
    opticalWronskian (opticalAnisotropicBeam a b) 0 = 0 ∧
    opticalExpansion (opticalAnisotropicBeam a b) 0 = -(a+b) ∧
    opticalFocusingDeadline 0 (opticalExpansion (opticalAnisotropicBeam a b) 0) = 2/(a+b) ∧
    0 < 1/a ∧ 1/a < 2/(a+b) ∧
    opticalShear (opticalDeformation (opticalAnisotropicBeam a b) 0) =
      Matrix.diagonal ![(b-a)/2, (a-b)/2] ∧
    ‖opticalShear (opticalDeformation (opticalAnisotropicBeam a b) 0)‖ ^ 2 = (a-b)^2/2 ∧
    0 < ‖opticalShear (opticalDeformation (opticalAnisotropicBeam a b) 0)‖ ^ 2 ∧
    HasDerivAt (deriv (opticalAreaRadius (opticalAnisotropicBeam a b))) (-((a-b)^2)/4) 0 := by
  have ha := hb.trans hab
  let A := opticalAnisotropicBeam a b
  let V : OpticalScreenMatrix := Matrix.diagonal ![-a, -b]
  have hA : IsOpticalJacobiOn A (fun _ => 0) univ := by
    dsimp only [A]
    rw [optical_anisotropic_path]
    exact optical_flat_path_is_jacobi 1 V
  have hvel : deriv A 0 = V := by
    dsimp only [A]
    rw [optical_anisotropic_path]
    exact (optical_flat_path_derivative 1 V 0).deriv
  have hA0 : A 0 = 1 := by
    dsimp only [A]
    rw [optical_anisotropic_path]
    simp [opticalFlatJacobiPath]
  have hB : opticalDeformation A 0 = V := by simp [opticalDeformation, hvel, hA0]
  have hVtrace : V.trace = -(a+b) := by
    simp [V]
    ring
  have htheta : opticalExpansion A 0 = -(a+b) := by rw [opticalExpansion, hB, hVtrace]
  have hW0 : opticalWronskian A 0 = 0 := by simp [opticalWronskian, hA0, hvel, V]
  have hW : ∀ t, opticalWronskian A t = 0 := fun t =>
    (optical_wronskian_constant convex_univ hA (fun _ _ => transpose_zero) (mem_univ 0) (mem_univ t)).trans hW0
  have hfirst : 0 < 1/a := one_div_pos.mpr ha
  have hcompare : 1/a < 2/(a+b) := (div_lt_div_iff₀ ha (add_pos ha hb)).mpr (by linarith)
  have hbound : opticalFocusingDeadline 0 (opticalExpansion A 0) = 2/(a+b) := by
    rw [opticalFocusingDeadline, htheta, abs_neg, abs_of_pos (add_pos ha hb), zero_add]
  have hsin : opticalShear (opticalDeformation A 0) = Matrix.diagonal ![(b-a)/2, (a-b)/2] := by
    rw [hB, opticalShear, hVtrace]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V] <;> ring
  have hVV : (V*V).trace = a^2+b^2 := by
    simp [V, Fin.sum_univ_two]
    ring
  have hs : ‖opticalShear (opticalDeformation A 0)‖ ^ 2 = (a-b)^2/2 := by
    rw [hB]
    have htr := optical_trace_square_decomposition V (by simp [V])
    rw [hVV, hVtrace] at htr
    linarith only [htr, show a^2+b^2 - (-(a+b))^2/2 = (a-b)^2/2 by ring]
  have hspos : 0 < ‖opticalShear (opticalDeformation A 0)‖ ^ 2 := by
    rw [hs]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hab))) (by norm_num)
  refine ⟨hA, hW0, htheta, hbound, hfirst, hcompare, hsin, hs, hspos, ?_⟩
  have harea := optical_twist_free_area_equation (s := Iio (1/a)) (curvature := fun _ => 0) isOpen_Iio
    (fun t _ => hA t (mem_univ t)) (fun t ht => ((optical_anisotropic_determinant hb hab).2.1 t ht).ne')
    (fun t _ => hW t) (show (0 : ℝ) ∈ Iio (1/a) from hfirst)
  have hRadius : opticalAreaRadius A 0 = 1 := by simp [opticalAreaRadius, hA0]
  rw [hs, hRadius, Matrix.trace_zero] at harea
  convert harea using 1
  ring

end MathLibrary.MathematicalRelativity
