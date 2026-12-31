import MathLibrary.MathematicalRheology.IntervalSquareExamples
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit conjugate and even–odd decompositions of two polynomials -/

namespace MathLibrary.MathematicalRheology

open Polynomial

/-- The whole-line polynomial in Exercise 40.1.

Math Workspace anchor: h-51eea0f154314834
-/
noncomputable def wholeLineSquareExample : ℝ[X] := (X ^ 2 + 1) * (X - 2) ^ 2

/-- The two conjugate factors have real part `X(X-2)` and imaginary parts
`±(X-2)`. The returned real square sum and all three degrees are exact.

Math Workspace anchor: h-51eea0f154314834
-/
theorem whole_line_square_factorization :
    let U : ℝ[X] := X * (X - 2)
    let V : ℝ[X] := X - 2
    let R : ℂ[X] := (X - 2) * (X + C Complex.I)
    let Rbar : ℂ[X] := (X - 2) * (X - C Complex.I)
    R = U.map Complex.ofRealHom + C Complex.I * V.map Complex.ofRealHom ∧
    Rbar = U.map Complex.ofRealHom - C Complex.I * V.map Complex.ofRealHom ∧
    R.map (starRingEnd ℂ) = Rbar ∧
    wholeLineSquareExample.map Complex.ofRealHom = R * Rbar ∧
    wholeLineSquareExample = U ^ 2 + V ^ 2 ∧
    wholeLineSquareExample.natDegree = 4 ∧ U.natDegree = 2 ∧ V.natDegree = 1 := by
  have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hPair : ((X : ℂ[X]) + C Complex.I) * (X - C Complex.I) = X ^ 2 + 1 := by
    calc
      _ = X ^ 2 - (C Complex.I) ^ 2 := by ring
      _ = _ := by rw [hI, sub_neg_eq_add]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat]
    ring
  · simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat]
    ring
  · simp [sub_eq_add_neg]
  · simp only [wholeLineSquareExample, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_sub, Polynomial.map_ofNat]
    rw [← hPair]
    ring
  · unfold wholeLineSquareExample
    ring
  · unfold wholeLineSquareExample
    compute_degree!
  · compute_degree!
  · compute_degree!

/-- For the quadratic of Exercise 40.4, the interval-to-line substitution
with truncation degree two gives exactly the polynomial `X²`.

Math Workspace anchor: h-e9f2e3f076e9b3e1
-/
theorem interval_weight_pulled_square (t : ℝ) :
    (1 + t ^ 2) ^ 2 * intervalSquareWeight.eval (t ^ 2 / (1 + t ^ 2)) =
      ((X : ℝ[X]) ^ 2).eval t := by
  have hDenom : 1 + t ^ 2 ≠ 0 := (by positivity : 0 < 1 + t ^ 2).ne'
  simp only [intervalSquareWeight, eval_mul, eval_sub, eval_one, eval_X, eval_pow]
  field_simp [hDenom]
  ring

/-- The pulled-back sum of squares is entirely odd. Its constant odd
coefficient recovers the specified weighted square on `[0,1]`.

Math Workspace anchor: h-e9f2e3f076e9b3e1
-/
theorem interval_weight_even_odd_recovery :
    let Q : ℝ[X] := X ^ 2
    let U : ℝ[X] := X
    let V : ℝ[X] := 0
    let Ueven : ℝ[X] := 0
    let Uodd : ℝ[X] := 1
    let Veven : ℝ[X] := 0
    let Vodd : ℝ[X] := 0
    Q = U ^ 2 + V ^ 2 ∧
    U = Ueven.comp (X ^ 2) + X * Uodd.comp (X ^ 2) ∧
    V = Veven.comp (X ^ 2) + X * Vodd.comp (X ^ 2) ∧
    (∀ x : ℝ, (1 - x) ^ (0 : ℕ) * Uodd.eval (x / (1 - x)) = 1) ∧
    intervalSquareWeight = X * (1 - X) * Uodd ^ 2 := by
  dsimp only
  have hCertificate := interval_weighted_quadratic_certificate.2.2.2.2.2
  refine ⟨by simp, by simp, by simp, fun x => by simp, ?_⟩
  simpa using hCertificate

end MathLibrary.MathematicalRheology
