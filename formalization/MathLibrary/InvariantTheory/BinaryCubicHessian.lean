import MathLibrary.InvariantTheory.BinaryCubicDiscriminant
import MathLibrary.InvariantTheory.BinaryQuadraticConjugation
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace MathLibrary.InvariantTheory

open scoped Matrix
open MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- Math Workspace anchor: h-43a07ee8c5d70ec5

The matrix of actual second polynomial partial derivatives in the binary coordinates. -/
def binaryCubicHessianMatrix (f : MvPolynomial (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K) :=
  fun i j => pderiv i (pderiv j f)

/-- Math Workspace anchor: h-43a07ee8c5d70ec5

The normalized Hessian as an actual binary quadratic form with ordinary coefficients. -/
def binaryCubicHessian (f : MvPolynomial (Fin 2) K) : BinaryQuadraticForm K :=
  let c := binaryCubicCoefficients f
  binaryQuadraticOfCoefficients (3 * c.a * c.c - c.b ^ 2)
    (9 * c.a * c.d - c.b * c.c) (3 * c.b * c.d - c.c ^ 2)

omit [NeZero (2 : K)] in
private theorem binaryCubic_hessianMatrix_eval (c : Cubic K) (z : Fin 2 → K) :
    (fun i j => aeval z (binaryCubicHessianMatrix (binaryCubicOfCoefficients c) i j) :
      Matrix (Fin 2) (Fin 2) K) =
      !![6 * c.a * z 0 + 2 * c.b * z 1, 2 * c.b * z 0 + 2 * c.c * z 1;
         2 * c.b * z 0 + 2 * c.c * z 1, 2 * c.c * z 0 + 6 * c.d * z 1] := by
  have h2 (i : Fin 2) : pderiv i (2 : MvPolynomial (Fin 2) K) = 0 :=
    (pderiv i).map_natCast 2
  have h3 (i : Fin 2) : pderiv i (3 : MvPolynomial (Fin 2) K) = 0 :=
    (pderiv i).map_natCast 3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binaryCubicHessianMatrix, binaryCubic_ofCoefficients_eq, h2, h3] <;> ring

/-- Math Workspace anchor: h-43a07ee8c5d70ec5

At each point the normalized Hessian equals one quarter of the determinant of second derivatives. -/
theorem binaryCubicHessian_apply {f : MvPolynomial (Fin 2) K}
    (hf : f.IsHomogeneous 3) (z : Fin 2 → K) :
    binaryCubicHessian f z =
      Matrix.det (fun i j : Fin 2 => aeval z (binaryCubicHessianMatrix f i j)) / 4 := by
  obtain ⟨c, rfl⟩ : ∃ c, binaryCubicOfCoefficients c = f :=
    ⟨binaryCubicCoefficients f, binaryCubic_coefficient_chart f hf⟩
  rw [binaryCubicHessian, binaryCubic_coefficients_ofCoefficients, binaryQuadraticOfCoefficients_apply,
    binaryCubic_hessianMatrix_eval, Matrix.det_fin_two_of]
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  apply (eq_div_iff h4).2
  ring

/-- Math Workspace anchor: h-43a07ee8c5d70ec5

The ordinary quadratic discriminant of the normalized Hessian is minus three
times the ordinary cubic discriminant. -/
theorem binaryCubicHessian_discriminant (f : MvPolynomial (Fin 2) K) :
    binaryQuadraticDiscriminant (binaryCubicHessian f) = -3 * binaryCubicDiscriminant f := by
  rw [binaryCubicHessian, binaryQuadraticDiscriminant_ofCoefficients, binaryCubicDiscriminant]
  unfold Cubic.discr
  ring

/-- Math Workspace anchor: h-43a07ee8c5d70ec5

With a prescribed square factor, the Hessian is its square times the negative
of the bracket squared. -/
theorem binaryCubicHessian_square_mul_apply (u v z : Fin 2 → K) :
    binaryCubicHessian (binaryCubicLinearFactor u ^ 2 * binaryCubicLinearFactor v) z =
      -(binaryCubicBracket u v ^ 2) * (u 0 * z 0 + u 1 * z 1) ^ 2 := by
  let c : Cubic K := ⟨u 0 ^ 2 * v 0, u 0 ^ 2 * v 1 + 2 * u 0 * u 1 * v 0,
    2 * u 0 * u 1 * v 1 + u 1 ^ 2 * v 0, u 1 ^ 2 * v 1⟩
  have hp : binaryCubicOfCoefficients c = binaryCubicLinearFactor u ^ 2 * binaryCubicLinearFactor v := by
    simp only [binaryCubic_ofCoefficients_eq, binaryCubicLinearFactor, c, map_mul, map_add,
      map_pow, map_ofNat]
    ring
  rw [← hp, binaryCubicHessian, binaryCubic_coefficients_ofCoefficients, binaryQuadraticOfCoefficients_apply]
  simp only [c, binaryCubicBracket]
  ring

/-- Math Workspace anchor: h-43a07ee8c5d70ec5

The Hessian vanishes on the cube of a linear form. -/
theorem binaryCubicHessian_cube (u : Fin 2 → K) :
    binaryCubicHessian (binaryCubicLinearFactor u ^ 3) = 0 := by
  apply QuadraticMap.ext
  intro z
  rw [pow_succ, binaryCubicHessian_square_mul_apply]
  simp [binaryCubicBracket]

@[simp] private theorem binaryCubicHessian_zero :
    binaryCubicHessian (0 : MvPolynomial (Fin 2) K) = 0 := by
  simpa [binaryCubicLinearFactor] using (binaryCubicHessian_cube (0 : Fin 2 → K))

omit [NeZero (2 : K)] in
private theorem linearFactor_smul (t : K) (u : Fin 2 → K) :
    binaryCubicLinearFactor (t • u) = C t * binaryCubicLinearFactor u := by
  simp [binaryCubicLinearFactor, mul_add, mul_assoc]

/-- Math Workspace anchor: h-43a07ee8c5d70ec5

Over an algebraically closed field of characteristic different from two and three,
the normalized Hessian vanishes exactly for zero and cubes of nonzero linear forms. -/
theorem binaryCubicHessian_eq_zero_iff [NeZero (3 : K)] [IsAlgClosed K]
    {f : MvPolynomial (Fin 2) K} (hf : f.IsHomogeneous 3) :
    binaryCubicHessian f = 0 ↔ f = 0 ∨ ∃ u : Fin 2 → K, u ≠ 0 ∧ f = binaryCubicLinearFactor u ^ 3 := by
  constructor
  · intro hz
    by_cases hf0 : f = 0
    · exact Or.inl hf0
    refine Or.inr ?_
    have hprod : -3 * binaryCubicDiscriminant f = 0 := by
      rw [← binaryCubicHessian_discriminant, hz]
      simp [binaryQuadraticDiscriminant]
    have hdisc := (mul_eq_zero.mp hprod).resolve_left (neg_ne_zero.mpr (NeZero.ne (3 : K)))
    obtain ⟨u, v, hu, hv, rfl⟩ := (binaryCubic_discriminant_eq_zero_iff hf hf0).mp hdisc
    have hh (z : Fin 2 → K) : -(binaryCubicBracket u v ^ 2) * (u 0 * z 0 + u 1 * z 1) ^ 2 = 0 := by
      rw [← binaryCubicHessian_square_mul_apply, hz]
      rfl
    have hb : binaryCubicBracket u v = 0 := by
      by_contra hne
      apply hu
      funext i
      fin_cases i
      · simpa [hne, sq_eq_zero_iff, mul_eq_zero] using hh ![1, 0]
      · simpa [hne, sq_eq_zero_iff, mul_eq_zero] using hh ![0, 1]
    obtain ⟨t, ht, rfl⟩ := (binaryCubic_bracket_eq_zero_iff hu hv).mp hb
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t (n := 3) (by decide)
    have hs0 : s ≠ 0 := by
      intro hs0
      apply ht
      rw [← hs, hs0]
      norm_num
    refine ⟨s • u, smul_ne_zero hs0 hu, ?_⟩
    simp only [linearFactor_smul, mul_pow, ← map_pow, hs]
    ring
  · rintro (rfl | ⟨u, -, rfl⟩)
    · exact binaryCubicHessian_zero
    · exact binaryCubicHessian_cube u

end

end MathLibrary.InvariantTheory
