import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! The normalized cusp Fermat potential and its true two-coordinate stationary equation. -/

namespace MathLibrary.MathematicalRelativity

/-- cuspFermat.
Math Workspace anchor: h-f900aecd23988815 -/
noncomputable def cuspFermat (u v : ℝ) (x : ℝ × ℝ) : ℝ :=
  x.1 ^ 2 / 2 + x.1 * x.2 ^ 2 / 2 + 3 * x.2 ^ 4 / 8 - u * x.1 - v * x.2

/-- cuspFermatReduced.
Math Workspace anchor: h-d57f203a082ad3d7 -/
noncomputable def cuspFermatReduced (u v q : ℝ) : ℝ :=
  q ^ 4 / 4 + u * q ^ 2 / 2 - v * q - u ^ 2 / 2

/-- cuspImage.
Math Workspace anchor: h-d57f203a082ad3d7 -/
noncomputable def cuspImage (u q : ℝ) : ℝ × ℝ := (u - q ^ 2 / 2, q)

/-- cuspSource.
Math Workspace anchor: h-0dc64d378d75088e -/
noncomputable def cuspSource (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 + x.2 ^ 2 / 2, x.1 * x.2 + 3 * x.2 ^ 3 / 2)

/-- cuspCubic.
Math Workspace anchor: h-d57f203a082ad3d7 -/
noncomputable def cuspCubic (u v q : ℝ) : ℝ := q ^ 3 + u * q - v

/-- cuspGradient.
Math Workspace anchor: h-f900aecd23988815 -/
noncomputable def cuspGradient (u v : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  cuspSource x - (u, v)

/-- cuspJacobian.
Math Workspace anchor: h-0dc64d378d75088e -/
noncomputable def cuspJacobian (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, x.2; x.2, x.1 + 9 * x.2 ^ 2 / 2]

/-- cuspSignedMagnification.
Math Workspace anchor: h-0dc64d378d75088e -/
noncomputable def cuspSignedMagnification (u q : ℝ) : ℝ :=
  (cuspJacobian (cuspImage u q)).det⁻¹

/-- cusp fermat completed square.
Math Workspace anchor: h-d57f203a082ad3d7 -/
theorem cusp_fermat_completed_square (u v : ℝ) (x : ℝ × ℝ) :
    cuspFermat u v x = (x.1 - u + x.2 ^ 2 / 2) ^ 2 / 2 + cuspFermatReduced u v x.2 := by
  unfold cuspFermat cuspFermatReduced
  ring

/-- cusp fermat at image.
Math Workspace anchor: h-d57f203a082ad3d7 -/
theorem cusp_fermat_at_image (u v q : ℝ) :
    cuspFermat u v (cuspImage u q) = cuspFermatReduced u v q := by
  rw [cusp_fermat_completed_square]
  unfold cuspImage
  ring

/-- cusp fermat reduced hasDerivAt.
Math Workspace anchor: h-d57f203a082ad3d7 -/
theorem cusp_fermat_reduced_hasDerivAt (u v q : ℝ) :
    HasDerivAt (cuspFermatReduced u v) (cuspCubic u v q) q := by
  have h := (((hasDerivAt_pow 4 q).div_const 4).add
    (((hasDerivAt_pow 2 q).const_mul u).div_const 2)).sub ((hasDerivAt_id q).const_mul v)
  convert h.sub_const (u ^ 2 / 2) using 1
  unfold cuspCubic
  ring

/-- cusp cubic hasDerivAt.
Math Workspace anchor: h-d57f203a082ad3d7 -/
theorem cusp_cubic_hasDerivAt (u v q : ℝ) :
    HasDerivAt (cuspCubic u v) (u + 3 * q ^ 2) q := by
  have h := ((hasDerivAt_pow 3 q).add ((hasDerivAt_id q).const_mul u)).sub_const v
  convert h using 1
  ring

/-- cusp fermat hasFDerivAt.
Math Workspace anchor: h-f900aecd23988815 -/
theorem cusp_fermat_hasFDerivAt (u v : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (cuspFermat u v)
      ((cuspGradient u v x).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (cuspGradient u v x).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h := (((((h₁.pow 2).const_mul (1 / 2)).add ((h₁.mul (h₂.pow 2)).const_mul (1 / 2))).add
      ((h₂.pow 4).const_mul (3 / 8))).sub (h₁.const_mul u)).sub (h₂.const_mul v)
  convert h using 1
  · funext w
    simp only [cuspFermat, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  · apply ContinuousLinearMap.ext
    intro w
    simp [cuspGradient, cuspSource, div_eq_mul_inv]
    ring

/-- cusp source hasFDerivAt.
Math Workspace anchor: h-0dc64d378d75088e -/
theorem cusp_source_hasFDerivAt (x : ℝ × ℝ) :
    HasFDerivAt cuspSource
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (x.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (x.1 + 9 * x.2 ^ 2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h := (h₁.add ((h₂.pow 2).const_mul (1 / 2))).prodMk
    ((h₁.mul h₂).add ((h₂.pow 3).const_mul (3 / 2)))
  convert h using 1
  · funext w
    apply Prod.ext <;> dsimp [cuspSource] <;> ring
  · apply ContinuousLinearMap.ext
    intro w
    ext <;> simp [div_eq_mul_inv] <;> ring

/-- cusp fermat gradient hasFDerivAt.
Math Workspace anchor: h-0dc64d378d75088e -/
theorem cusp_fermat_gradient_hasFDerivAt (u v : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (cuspGradient u v)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (x.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (x.1 + 9 * x.2 ^ 2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
  (cusp_source_hasFDerivAt x).sub_const (u, v)

/-- cusp jacobian actual columns.
Math Workspace anchor: h-0dc64d378d75088e -/
theorem cusp_jacobian_actual_columns (x : ℝ × ℝ) :
    fderiv ℝ cuspSource x (1, 0) = (cuspJacobian x 0 0, cuspJacobian x 1 0) ∧
      fderiv ℝ cuspSource x (0, 1) = (cuspJacobian x 0 1, cuspJacobian x 1 1) := by
  rw [(cusp_source_hasFDerivAt x).fderiv]
  simp [cuspJacobian]

/-- cusp fermat stationary iff.
Math Workspace anchor: h-d57f203a082ad3d7 -/
theorem cusp_fermat_stationary_iff (u v : ℝ) (x : ℝ × ℝ) :
    fderiv ℝ (cuspFermat u v) x = 0 ↔ x = cuspImage u x.2 ∧ cuspCubic u v x.2 = 0 := by
  rw [(cusp_fermat_hasFDerivAt u v x).fderiv]
  constructor
  · intro h
    have h₀ := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) h
    have h₁ := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) h
    simp [cuspGradient, cuspSource] at h₀ h₁
    have hp : x.1 = (cuspImage u x.2).1 := by unfold cuspImage; linarith
    refine ⟨Prod.ext hp rfl, ?_⟩
    have hP : x.1 = u - x.2 ^ 2 / 2 := hp
    rw [hP] at h₁
    unfold cuspCubic
    nlinarith [h₁]
  · rintro ⟨hp, h⟩
    have h₀ : x.1 = u - x.2 ^ 2 / 2 := congrArg Prod.fst hp
    have hG₀ : (cuspGradient u v x).1 = 0 := by
      simp [cuspGradient, cuspSource, h₀]
    have hG₁ : (cuspGradient u v x).2 = 0 := by
      unfold cuspCubic at h
      simp [cuspGradient, cuspSource, h₀]
      nlinarith [h]
    rw [hG₀, hG₁, zero_smul, zero_smul, zero_add]

/-- cusp jacobian schur.
Math Workspace anchor: h-0dc64d378d75088e -/
theorem cusp_jacobian_schur (x : ℝ × ℝ) :
    (cuspJacobian x) 0 0 = 1 ∧ (cuspJacobian x).det =
      (cuspJacobian x) 1 1 - (cuspJacobian x) 1 0 * (cuspJacobian x) 0 1 := by
  rw [Matrix.det_fin_two]
  simp [cuspJacobian, mul_comm]

/-- cusp stationary jacobian det.
Math Workspace anchor: h-0dc64d378d75088e -/
theorem cusp_stationary_jacobian_det (u v q : ℝ) :
    (cuspJacobian (cuspImage u q)).det = deriv (cuspCubic u v) q := by
  rw [(cusp_cubic_hasDerivAt u v q).deriv, Matrix.det_fin_two]
  simp [cuspJacobian, cuspImage]
  ring

/-- cusp signed magnification eq.
Math Workspace anchor: h-0dc64d378d75088e -/
theorem cusp_signed_magnification_eq (u v q : ℝ) :
    cuspSignedMagnification u q = (deriv (cuspCubic u v) q)⁻¹ := by
  unfold cuspSignedMagnification
  rw [cusp_stationary_jacobian_det u v]

/-- cusp fermat example images.
Math Workspace anchor: h-25012aed0af0e48f -/
theorem cusp_fermat_example_images (x : ℝ × ℝ) :
    fderiv ℝ (cuspFermat (-4) 0) x = 0 ↔ x = (-6, -2) ∨ x = (-4, 0) ∨ x = (-6, 2) := by
  rw [cusp_fermat_stationary_iff]
  have hf : cuspCubic (-4) 0 x.2 = x.2 * ((x.2 + 2) * (x.2 - 2)) := by
    unfold cuspCubic
    ring
  rw [hf, mul_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero]
  constructor
  · rintro ⟨hx, hq | hq | hq⟩
    · exact Or.inr (Or.inl (hx.trans (by rw [hq]; norm_num [cuspImage])))
    · exact Or.inl (hx.trans (by rw [hq]; norm_num [cuspImage]))
    · exact Or.inr (Or.inr (hx.trans (by rw [hq]; norm_num [cuspImage])))
  · rintro (rfl | rfl | rfl) <;> norm_num [cuspImage]

/-- cusp fermat example values.
Math Workspace anchor: h-25012aed0af0e48f -/
theorem cusp_fermat_example_values :
    cuspFermat (-4) 0 (-6, -2) - cuspFermat (-4) 0 (-4, 0) = -4 ∧
      cuspFermat (-4) 0 (-6, 2) - cuspFermat (-4) 0 (-4, 0) = -4 ∧
      cuspSignedMagnification (-4) (-2) = 1 / 8 ∧ cuspSignedMagnification (-4) 0 = -1 / 4 ∧
      cuspSignedMagnification (-4) 2 = 1 / 8 ∧
      cuspSignedMagnification (-4) (-2) + cuspSignedMagnification (-4) 0 + cuspSignedMagnification (-4) 2 = 0 := by
  simp only [cusp_signed_magnification_eq _ 0, (cusp_cubic_hasDerivAt _ _ _).deriv]
  norm_num [cuspFermat]

end MathLibrary.MathematicalRelativity
