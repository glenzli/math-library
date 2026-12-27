import MathLibrary.LinearAlgebra.CompanionPencilKernel
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial

/-- The actual lift of the constant root of `P(z) = z² - 2z + 1` modulo `h²` gives
both coefficient vectors of a length-two Jordan chain for its companion matrix.
Math Workspace anchor: h-05749d20f9fad5d1 -/
theorem exercise_180_3_companion_jordan_chain :
    let R := companionTruncation ℂ 2
    let q : ℂ[X] →+* R := Ideal.Quotient.mk _
    let h := q X
    let p : ℂ[X] := X ^ 2 - 2 * X + 1
    let A : Fin 3 → Matrix (Fin 1) (Fin 1) ℂ :=
      fun j => Matrix.of fun _ _ => (![1, -2, 1] : Fin 3 → ℂ) j
    let z := companionTruncatedParameter 2 (1 : ℂ)
    let C : Matrix (Fin 2) (Fin 2) ℂ :=
      !![0, 1; -(A 2 0 0)⁻¹ * A 0 0 0, -(A 2 0 0)⁻¹ * A 1 0 0]
    let v₀ : Fin 2 → ℂ := ![1, 1]
    let v₁ : Fin 2 → ℂ := ![0, 1]
    p.comp (1 + X) = X ^ 2 ∧ h ^ 2 = 0 ∧
      C = !![0, 1; -1, 2] ∧ v₀ ≠ 0 ∧ (C - 1) *ᵥ v₀ = 0 ∧ (C - 1) *ᵥ v₁ = v₀ ∧
      ∃ x : LinearMap.ker (companionMatrixPolynomialValue (companionTruncatedCoefficients A 2) z).mulVecLin,
        x.val = 1 ∧ companionTruncatedConstant ℂ 2 (by decide) (x.val 0) = 1 ∧
        let u : Fin 2 → R := fun j => (companionTruncatedRootEquiv A 2 1 x).val j 0
        u = ![1, 1 + h] ∧ u = fun j => q (Polynomial.C (v₀ j)) + h * q (Polynomial.C (v₁ j)) := by
  intro R q h p A z C v₀ v₁
  have hPolynomial : p.comp (1 + X) = X ^ 2 := by
    simp only [p, add_comp, sub_comp, pow_comp, mul_comp, X_comp, ofNat_comp, one_comp]
    ring
  have hh : h ^ 2 = 0 := by
    change q X ^ 2 = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hz : z = 1 + h := by simp [z, h, q, companionTruncatedParameter]
  have hC : C = !![0, 1; -1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [C, A, Matrix.cons_val_two]
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    norm_num [v₀] at h00
  have hChain₀ : (C - 1) *ᵥ v₀ = 0 := by
    rw [hC]
    ext j
    fin_cases j <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply, v₀]
  have hChain₁ : (C - 1) *ᵥ v₁ = v₀ := by
    rw [hC]
    ext j
    fin_cases j <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply, v₀, v₁]
  have hRoot : (1 : Fin 1 → R) ∈
      LinearMap.ker (companionMatrixPolynomialValue (companionTruncatedCoefficients A 2) z).mulVecLin := by
    rw [LinearMap.mem_ker]
    ext i
    fin_cases i
    simp [companionMatrixPolynomialValue, companionTruncatedCoefficients, Matrix.mulVecLin,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, hz, map_ofNat]
    convert hh using 1
    ring
  let x : LinearMap.ker (companionMatrixPolynomialValue (companionTruncatedCoefficients A 2) z).mulVecLin :=
    ⟨1, hRoot⟩
  refine ⟨hPolynomial, hh, hC, hv₀, hChain₀, hChain₁, x, rfl, ?_, ?_⟩
  · change companionTruncatedConstant ℂ 2 (by decide) 1 = 1
    exact map_one _
  · have hzPlain : companionTruncatedParameter 2 (1 : ℂ) = 1 + h := hz
    let u : Fin 2 → R := fun j => (companionTruncatedRootEquiv A 2 1 x).val j 0
    have hLift : u = ![1, 1 + h] := by
      ext j
      fin_cases j <;> simp [u, x, hzPlain]
    refine ⟨hLift, ?_⟩
    change u = _
    rw [hLift]
    ext j
    fin_cases j <;> simp [v₀, v₁]

end MathLibrary.LinearAlgebra
