import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace MathLibrary.GeometricMeasureTheory

open Function Set WithLp
open scoped Matrix

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

noncomputable section

/-- The open cube on which the plateau example is posed.

Math Workspace anchor: h-f94e03e2fe291587
-/
def vectorCoareaPlateauDomain : Set 𝔼[3] := {p | ∀ i, p i ∈ Ioo (-1 : ℝ) 1}

/-- The actual smooth map taking the first coordinate and the plateau function of the second.

Math Workspace anchor: h-f94e03e2fe291587
-/
def vectorCoareaPlateauMap (p : 𝔼[3]) : 𝔼[2] := toLp 2 ![p 0, expNegInvGlue (p 1)]

private abbrev inputProjection (i : Fin 3) : 𝔼[3] →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i

theorem vector_coarea_plateau_map_contDiff : ContDiff ℝ 1 vectorCoareaPlateauMap := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · exact (inputProjection 0).contDiff
  · exact expNegInvGlue.contDiff.comp (inputProjection 1).contDiff

private theorem expNegInvGlue_hasDerivAt (y : ℝ) :
    HasDerivAt expNegInvGlue ((y⁻¹)^2 * expNegInvGlue y) y := by
  simpa only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X] using
    expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) y

/-- The plateau derivative vanishes exactly on the nonpositive axis and is positive elsewhere.

Math Workspace anchor: h-f94e03e2fe291587
-/
theorem vector_coarea_plateau_glue_deriv_sign (y : ℝ) :
    (deriv expNegInvGlue y = 0 ↔ y ≤ 0) ∧ (0 < deriv expNegInvGlue y ↔ 0 < y) := by
  rw [(expNegInvGlue_hasDerivAt y).deriv]
  rcases le_or_gt y 0 with hy | hy
  · rw [expNegInvGlue.zero_of_nonpos hy, mul_zero]
    simp [hy, not_lt_of_ge hy]
  · have hpos : 0 < (y⁻¹)^2 * expNegInvGlue y :=
      mul_pos (pow_pos (inv_pos.mpr hy) 2) (expNegInvGlue.pos_of_pos hy)
    exact ⟨⟨fun h => (hpos.ne' h).elim, fun h => (hy.not_ge h).elim⟩,
      ⟨fun _ => hy, fun _ => hpos⟩⟩

private def plateauDerivative (w : ℝ) : 𝔼[3] →L[ℝ] 𝔼[2] :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![inputProjection 0, w • inputProjection 1])

private theorem vector_coarea_plateau_hasFDerivAt (p : 𝔼[3]) :
    HasFDerivAt vectorCoareaPlateauMap (plateauDerivative (deriv expNegInvGlue (p 1))) p := by
  have hDeriv : HasDerivAt expNegInvGlue (deriv expNegInvGlue (p 1)) (p 1) := by
    rw [(expNegInvGlue_hasDerivAt (p 1)).deriv]
    exact expNegInvGlue_hasDerivAt (p 1)
  have hp : HasFDerivAt (fun v : 𝔼[3] => ![v 0, expNegInvGlue (v 1)])
      (ContinuousLinearMap.pi ![inputProjection 0, deriv expNegInvGlue (p 1) • inputProjection 1]) p := by
    apply hasFDerivAt_pi.2
    intro i
    fin_cases i
    · exact (inputProjection 0).hasFDerivAt
    · exact hDeriv.comp_hasFDerivAt p (inputProjection 1).hasFDerivAt
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp p hp

theorem vector_coarea_plateau_fderiv_apply (p v : 𝔼[3]) :
    fderiv ℝ vectorCoareaPlateauMap p v =
      toLp 2 ![v 0, deriv expNegInvGlue (p 1) * v 1] := by
  rw [(vector_coarea_plateau_hasFDerivAt p).fderiv]
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- The actual Fréchet derivative has the two stated rows in orthonormal Cartesian coordinates.

Math Workspace anchor: h-f94e03e2fe291587
-/
theorem vector_coarea_plateau_fderiv_matrix (p : 𝔼[3]) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ vectorCoareaPlateauMap p).toLinearMap =
        !![1, 0, 0; 0, deriv expNegInvGlue (p 1), 0] := by
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  change (fderiv ℝ vectorCoareaPlateauMap p (EuclideanSpace.basisFun (Fin 3) ℝ j)) i = _
  rw [EuclideanSpace.basisFun_apply, vector_coarea_plateau_fderiv_apply]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single, Matrix.cons_val_two]

theorem vector_coarea_plateau_fderiv_surjective_iff (p : 𝔼[3]) :
    Surjective (fderiv ℝ vectorCoareaPlateauMap p) ↔ 0 < p 1 := by
  have hZero := (vector_coarea_plateau_glue_deriv_sign (p 1)).1
  constructor
  · intro h
    by_contra hn
    obtain ⟨v, hv⟩ := h (toLp 2 ![0, 1])
    have he := congrArg (fun x : 𝔼[2] => x 1) hv
    rw [vector_coarea_plateau_fderiv_apply, hZero.mpr (le_of_not_gt hn)] at he
    change (0 : ℝ) * v 1 = 1 at he
    simp at he
  · intro hy y
    have hne := ((vector_coarea_plateau_glue_deriv_sign (p 1)).2.mpr hy).ne'
    refine ⟨toLp 2 ![y 0, y 1 / deriv expNegInvGlue (p 1), 0], ?_⟩
    rw [vector_coarea_plateau_fderiv_apply]
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · change deriv expNegInvGlue (p 1) * (y 1 / deriv expNegInvGlue (p 1)) = y 1
      field_simp

/-- The two-dimensional coarea factor is the square root of the determinant of the
row Gram matrix of the actual derivative.

Math Workspace anchor: h-f94e03e2fe291587
-/
def vectorCoareaPlateauJacobian (p : 𝔼[3]) : ℝ :=
  let D := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ vectorCoareaPlateauMap p).toLinearMap
  Real.sqrt (D * D.transpose).det

theorem vector_coarea_plateau_jacobian_eq (p : 𝔼[3]) :
    vectorCoareaPlateauJacobian p = |deriv expNegInvGlue (p 1)| := by
  unfold vectorCoareaPlateauJacobian
  rw [vector_coarea_plateau_fderiv_matrix]
  let w := deriv expNegInvGlue (p 1)
  have hGram : (!![1, 0, 0; 0, w, 0] : Matrix (Fin 2) (Fin 3) ℝ) *
      (!![1, 0, 0; 0, w, 0] : Matrix (Fin 2) (Fin 3) ℝ).transpose = !![1, 0; 0, w^2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two, pow_two]
  change Real.sqrt ((!![1, 0, 0; 0, w, 0] : Matrix (Fin 2) (Fin 3) ℝ) *
      (!![1, 0, 0; 0, w, 0] : Matrix (Fin 2) (Fin 3) ℝ).transpose).det = |w|
  rw [hGram, Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero, Real.sqrt_sq_eq_abs]

end

end MathLibrary.GeometricMeasureTheory
