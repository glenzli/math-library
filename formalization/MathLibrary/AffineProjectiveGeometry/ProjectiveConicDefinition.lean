import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveConicDefinition

open scoped Matrix

noncomputable section

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

abbrev Coordinates := Fin 3 → ℝ
abbrev Form := QuadraticForm ℝ Coordinates

/-- A conic equation is a nonzero real homogeneous quadratic form. -/
abbrev Equation := {q : Form // q ≠ 0}

/-- The matrix of the quadratic form represents its associated bilinear form. -/
theorem associated_eq_dotProduct (q : Form) (p r : Coordinates) :
    QuadraticMap.associated q p r = p ⬝ᵥ q.toMatrix' *ᵥ r := by
  rw [← Matrix.toBilin'_apply']
  exact congrArg (fun B : LinearMap.BilinForm ℝ Coordinates => B p r)
    (Matrix.toBilin'_toMatrix' (QuadraticMap.associated q)).symm

/-- Evaluating the associated bilinear form on a diagonal gives the original equation. -/
theorem form_eq_dotProduct (q : Form) (p : Coordinates) :
    q p = p ⬝ᵥ q.toMatrix' *ᵥ p :=
  (QuadraticMap.associated_eq_self_apply ℝ q p).symm.trans (associated_eq_dotProduct q p p)

/-- Polarization divides the difference of the three quadratic values by two. -/
theorem associated_polarization (q : Form) (p r : Coordinates) :
    QuadraticMap.associated q p r = (q (p + r) - q p - q r) / 2 := by
  rw [QuadraticMap.associated_apply, Module.End.smul_def,
    QuadraticMap.half_moduleEnd_apply_eq_half_smul, invOf_eq_inv, smul_eq_mul, div_eq_mul_inv,
    mul_comm]

/-- Each diagonal entry is the coefficient of the corresponding square. -/
theorem matrix_diagonal (q : Form) (i : Fin 3) :
    q.toMatrix' i i = q (Pi.single i 1) :=
  (LinearMap.BilinForm.toMatrix'_apply (QuadraticMap.associated q) i i).trans
    (QuadraticMap.associated_eq_self_apply ℝ q (Pi.single i 1))

/-- Each off-diagonal entry is half the mixed coefficient on its coordinate plane. -/
theorem matrix_mixed (q : Form) (i j : Fin 3) :
    q.toMatrix' i j = (q (Pi.single i 1 + Pi.single j 1) -
      q (Pi.single i 1) - q (Pi.single j 1)) / 2 :=
  (LinearMap.BilinForm.toMatrix'_apply (QuadraticMap.associated q) i j).trans
    (associated_polarization q (Pi.single i 1) (Pi.single j 1))

/-- The quadratic form of a coefficient matrix is its value on a diagonal. -/
theorem formOfMatrix_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Coordinates) :
    A.toQuadraticMap' p = p ⬝ᵥ A *ᵥ p := Matrix.toBilin'_apply' A p p

/-- A symmetric coefficient matrix is recovered from the quadratic form that it defines. -/
theorem toMatrix_of_symmetric (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm) :
    A.toQuadraticMap'.toMatrix' = A := by
  have hB (x y : Coordinates) : Matrix.toBilin' A x y = Matrix.toBilin' A y x := by
    have hrow : x ᵥ* A = A *ᵥ x := by
      simpa only [hA.eq] using Matrix.vecMul_transpose A x
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.dotProduct_mulVec x,
      hrow, dotProduct_comm]
  change LinearMap.BilinForm.toMatrix'
    (QuadraticMap.associatedHom ℝ (Matrix.toBilin' A).toQuadraticMap) = A
  rw [QuadraticMap.associated_left_inverse ℝ hB, LinearMap.BilinForm.toMatrix'_toBilin']

/-- Every real quadratic equation has a unique symmetric matrix in homogeneous coordinates. -/
theorem exists_unique_symmetric_matrix (q : Form) :
    ∃! A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm ∧ ∀ p, q p = p ⬝ᵥ A *ᵥ p := by
  refine ⟨q.toMatrix', ⟨q.isSymm_toMatrix', form_eq_dotProduct q⟩, ?_⟩
  rintro A ⟨hA, hq⟩
  have h : A.toQuadraticMap' = q := QuadraticMap.ext fun p => (formOfMatrix_apply A p).trans (hq p).symm
  rw [← h, toMatrix_of_symmetric A hA]

/-- Math Workspace anchor: h-b00f3cdf7785e702. The projective zero locus of the conic equation. -/
def conic (q : Equation) : Set (Projectivization ℝ Coordinates) := {P | q.val P.rep = 0}

/-- The symmetric matrix of a nondegenerate equation is invertible. -/
def Nondegenerate (q : Equation) : Prop := IsUnit q.val.toMatrix'

/-- Nondegeneracy is equivalent to the nonvanishing of the determinant. -/
theorem nondegenerate_iff_det_ne_zero (q : Equation) :
    Nondegenerate q ↔ q.val.toMatrix'.det ≠ 0 := by
  rw [Nondegenerate, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- A singular point is on the conic and its associated linear functional vanishes. -/
def singularLocus (q : Equation) : Set (Projectivization ℝ Coordinates) :=
  {P | P ∈ conic q ∧ QuadraticMap.associated q.val P.rep = 0}

/-- Membership in the conic can be checked with any nonzero representative. -/
theorem mk_mem_conic_iff (q : Equation) {p : Coordinates} (hp : p ≠ 0) :
    Projectivization.mk ℝ p hp ∈ conic q ↔ q.val p = 0 := by
  obtain ⟨k, hk⟩ := Projectivization.exists_smul_eq_mk_rep ℝ p hp
  change q.val (Projectivization.mk ℝ p hp).rep = 0 ↔ _
  rw [← hk]
  change q.val ((k : ℝ) • p) = 0 ↔ _
  rw [QuadraticMap.map_smul, smul_eq_mul, mul_eq_zero, or_iff_right (mul_ne_zero k.ne_zero k.ne_zero)]

/-- The singularity test can also be made with any nonzero representative. -/
theorem mk_mem_singularLocus_iff (q : Equation) {p : Coordinates} (hp : p ≠ 0) :
    Projectivization.mk ℝ p hp ∈ singularLocus q ↔ QuadraticMap.associated q.val p = 0 := by
  obtain ⟨k, hk⟩ := Projectivization.exists_smul_eq_mk_rep ℝ p hp
  change (Projectivization.mk ℝ p hp ∈ conic q ∧
    QuadraticMap.associated q.val (Projectivization.mk ℝ p hp).rep = 0) ↔ _
  rw [mk_mem_conic_iff q hp, ← hk]
  change (q.val p = 0 ∧ QuadraticMap.associated q.val ((k : ℝ) • p) = 0) ↔ _
  rw [map_smul, smul_eq_zero, or_iff_right k.ne_zero]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [← QuadraticMap.associated_eq_self_apply ℝ q.val p, h, LinearMap.zero_apply]

/-- A nonzero scalar multiple is again a conic equation. -/
def scaleEquation (q : Equation) (c : ℝ) (hc : c ≠ 0) : Equation :=
  ⟨c • q.val, smul_ne_zero hc q.property⟩

/-- Scaling the equation scales its symmetric coefficient matrix by the same scalar. -/
theorem scaleEquation_matrix (q : Equation) (c : ℝ) (hc : c ≠ 0) :
    (scaleEquation q c hc).val.toMatrix' = c • q.val.toMatrix' :=
  QuadraticMap.toMatrix'_smul c q.val

/-- The projective zero locus, nondegeneracy and singular locus are invariant under scaling. -/
theorem scaleEquation_invariants (q : Equation) (c : ℝ) (hc : c ≠ 0) :
    conic (scaleEquation q c hc) = conic q ∧
    (Nondegenerate (scaleEquation q c hc) ↔ Nondegenerate q) ∧
    singularLocus (scaleEquation q c hc) = singularLocus q := by
  have hconic : conic (scaleEquation q c hc) = conic q := by
    ext P
    change (c • q.val) P.rep = 0 ↔ q.val P.rep = 0
    rw [QuadraticMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc]
  refine ⟨hconic, ?_, ?_⟩
  · rw [nondegenerate_iff_det_ne_zero, nondegenerate_iff_det_ne_zero,
      scaleEquation_matrix, Matrix.det_smul, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ hc)]
  · ext P
    change (P ∈ conic (scaleEquation q c hc) ∧ QuadraticMap.associated (c • q.val) P.rep = 0) ↔
      (P ∈ conic q ∧ QuadraticMap.associated q.val P.rep = 0)
    rw [hconic, map_smul, LinearMap.smul_apply, smul_eq_zero, or_iff_right hc]

private theorem unitForm_apply (p : Coordinates) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).toQuadraticMap' p = p ⬝ᵥ p := by
  rw [formOfMatrix_apply, Matrix.one_mulVec]

/-- The equation `x² + y² + z² = 0` has the identity as its coefficient matrix. -/
def positiveEquation : Equation := by
  refine ⟨(1 : Matrix (Fin 3) (Fin 3) ℝ).toQuadraticMap', ?_⟩
  intro h
  have hz := DFunLike.congr_fun h (![1, 0, 0] : Coordinates)
  norm_num [unitForm_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two] at hz

/-- The exhibited equation is the sum of the squares of the three coordinates. -/
theorem positiveEquation_apply (p : Coordinates) :
    positiveEquation.val p = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  change (1 : Matrix (Fin 3) (Fin 3) ℝ).toQuadraticMap' p = _
  rw [unitForm_apply]
  simp [dotProduct, Fin.sum_univ_three, pow_two, add_assoc]

/-- The sum of three real squares gives a nondegenerate conic with an empty real locus. -/
theorem positiveEquation_nondegenerate_and_empty :
    Nondegenerate positiveEquation ∧ conic positiveEquation = ∅ := by
  constructor
  · change IsUnit (1 : Matrix (Fin 3) (Fin 3) ℝ).toQuadraticMap'.toMatrix'
    rw [toMatrix_of_symmetric _ Matrix.isSymm_one]
    exact isUnit_one
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro P hP
    change (1 : Matrix (Fin 3) (Fin 3) ℝ).toQuadraticMap' P.rep = 0 at hP
    rw [unitForm_apply, dotProduct_self_eq_zero] at hP
    exact P.rep_nonzero hP

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveConicDefinition
