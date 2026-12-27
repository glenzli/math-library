import MathLibrary.InvariantTheory.BinaryCubicDiscriminant
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic

namespace MathLibrary.InvariantTheory

open scoped Matrix
open MvPolynomial

noncomputable section

/-- Math Workspace anchor: h-faa8395c119f7956

The coefficients and the three brackets of xy(x−2y) both give discriminant four. -/
theorem binaryCubic_bracket_exercise_discriminants :
    let f : MvPolynomial (Fin 2) ℂ := X 0 * X 1 * (X 0 - C 2 * X 1)
    let u : Fin 2 → ℂ := ![1, 0]
    let v : Fin 2 → ℂ := ![0, 1]
    let w : Fin 2 → ℂ := ![1, -2]
    let product := binaryCubicBracket u v ^ 2 * binaryCubicBracket u w ^ 2 * binaryCubicBracket v w ^ 2
    binaryCubicCoefficients f = ⟨0, 1, -2, 0⟩ ∧
      (binaryCubicBracket u v, binaryCubicBracket u w, binaryCubicBracket v w) = (1, -2, -1) ∧
      binaryCubicDiscriminant f = 4 ∧ binaryCubicDiscriminant f = product ∧ product = 4 := by
  dsimp only
  let f : MvPolynomial (Fin 2) ℂ := X 0 * X 1 * (X 0 - C 2 * X 1)
  let c : Cubic ℂ := ⟨0, 1, -2, 0⟩
  have hc : binaryCubicOfCoefficients c = f := by
    simp [f, c, binaryCubic_ofCoefficients_eq]
    ring
  have hfactor : f = binaryCubicLinearFactor ![1, 0] *
      binaryCubicLinearFactor ![0, 1] * binaryCubicLinearFactor ![1, -2] := by
    simp [f, binaryCubicLinearFactor, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change binaryCubicCoefficients f = c
    rw [← hc, binaryCubic_coefficients_ofCoefficients]
  · norm_num [binaryCubicBracket]
  · change binaryCubicDiscriminant f = 4
    rw [← hc, binaryCubic_discriminant_ofCoefficients]
    norm_num [Cubic.discr, c]
  · change binaryCubicDiscriminant f = _
    rw [hfactor, binaryCubic_discriminant_brackets]
  · norm_num [binaryCubicBracket]

/-- Math Workspace anchor: h-faa8395c119f7956

The leading coefficient is zero and dehomogenization has degree two. The root
represented by (1,0) is a genuine projective point outside the chart (t,1). -/
theorem binaryCubic_bracket_exercise_root_at_infinity :
    let f : MvPolynomial (Fin 2) ℂ := X 0 * X 1 * (X 0 - C 2 * X 1)
    (binaryCubicCoefficients f).a = 0 ∧
      binaryCubicDehomogenize f = Polynomial.X * (Polynomial.X - Polynomial.C 2) ∧
      (binaryCubicDehomogenize f).natDegree = 2 ∧
      (∀ r : ℂ, aeval ![r, 0] f = 0) ∧
      ∀ t : ℂ,
        Projectivization.mk ℂ (![1, 0] : Fin 2 → ℂ) (by
          intro hz
          have h := congr_fun hz 0
          norm_num at h) ≠
        Projectivization.mk ℂ (![t, 1] : Fin 2 → ℂ) (by
          intro hz
          have h := congr_fun hz 1
          norm_num at h) := by
  dsimp only
  let f : MvPolynomial (Fin 2) ℂ := X 0 * X 1 * (X 0 - C 2 * X 1)
  have hdehom : binaryCubicDehomogenize f = Polynomial.X * (Polynomial.X - Polynomial.C 2) := by
    simp [f, binaryCubicDehomogenize, Polynomial.algebraMap_eq]
  refine ⟨congrArg Cubic.a binaryCubic_bracket_exercise_discriminants.1, hdehom, ?_, ?_, ?_⟩
  · rw [hdehom, Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)]
    simp
  · intro r
    simp
  · intro t heq
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp heq
    have ha0 : a = 0 := by simpa using congr_fun ha 1
    have h := congr_fun ha 0
    norm_num [ha0] at h

end

end MathLibrary.InvariantTheory
