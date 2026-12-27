import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Unitary
open scoped Matrix MatrixOrder ComplexOrder CFC

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private theorem matrix_trace_mul_re_nonneg {P B : Matrix (Fin n) (Fin n) 𝕜}
    (hP : 0 ≤ P) (hB : 0 ≤ B) : 0 ≤ RCLike.re (P * B).trace := by
  let S := CFC.sqrt P
  have hS : Sᴴ = S := (CFC.sqrt_nonneg P).posSemidef.isHermitian.eq
  have hSq : S * S = P := CFC.sqrt_mul_sqrt_self P hP
  have h := (hB.posSemidef.conjTranspose_mul_mul_same S).trace_nonneg
  rw [hS, Matrix.trace_mul_cycle, hSq] at h
  exact (RCLike.nonneg_iff.mp h).1

private theorem matrix_trace_mul_re_mono {P A B : Matrix (Fin n) (Fin n) 𝕜}
    (hP : 0 ≤ P) (hAB : A ≤ B) : RCLike.re (P * A).trace ≤ RCLike.re (P * B).trace := by
  have h := matrix_trace_mul_re_nonneg hP (sub_nonneg.mpr hAB)
  rw [Matrix.mul_sub, Matrix.trace_sub, map_sub] at h
  exact sub_nonneg.mp h

private theorem matrix_hermitian_product_trace_real {P A : Matrix (Fin n) (Fin n) 𝕜}
    (hP : P.IsHermitian) (hA : A.IsHermitian) :
    (P * A).trace = (RCLike.re (P * A).trace : 𝕜) := by
  have h : star ((P * A).trace) = (P * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hP.eq, Matrix.trace_mul_comm]
  exact (RCLike.conj_eq_iff_re.mp h).symm

private theorem matrix_conj_effect (U : unitary (Matrix (Fin n) (Fin n) 𝕜))
    {D : Matrix (Fin n) (Fin n) 𝕜} (hD : 0 ≤ D) :
    0 ≤ conjStarAlgAut 𝕜 _ U D := by
  exact (hD.posSemidef.mul_mul_conjTranspose_same (U : Matrix (Fin n) (Fin n) 𝕜)).nonneg

/-- Math Workspace anchor: h-2da7fa380fc2f2ed
The spectral projection onto the positive eigenspaces realizes the actual CFC positive part. -/
theorem matrix_positive_support_exists {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) : ∃ Q, 0 ≤ Q ∧ Q ≤ 1 ∧ Q * Q = Q ∧ Q * A = A⁺ := by
  let U := hA.eigenvectorUnitary
  let f (i : Fin n) : 𝕜 := if 0 < hA.eigenvalues i then 1 else 0
  let D := Matrix.diagonal f
  let Q := conjStarAlgAut 𝕜 _ U D
  have hD0 : 0 ≤ D := (Matrix.PosSemidef.diagonal fun i => by
    by_cases hi : 0 < hA.eigenvalues i <;> simp [f, hi]).nonneg
  have hD1 : 0 ≤ (1 - D) := by
    change 0 ≤ 1 - Matrix.diagonal f
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    exact (Matrix.PosSemidef.diagonal fun i => by
      by_cases hi : 0 < hA.eigenvalues i <;> simp [f, hi]).nonneg
  have hQ0 : 0 ≤ Q := matrix_conj_effect U hD0
  have hQ1 : Q ≤ 1 := by
    have h := matrix_conj_effect U hD1
    rw [map_sub, map_one] at h
    exact sub_nonneg.mp h
  have hDIdem : D * D = D := by
    change Matrix.diagonal f * Matrix.diagonal f = Matrix.diagonal f
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : 0 < hA.eigenvalues i <;> simp [f, hi]
  have hQIdem : Q * Q = Q := by
    change (conjStarAlgAut 𝕜 _ U D) * (conjStarAlgAut 𝕜 _ U D) = _
    rw [← map_mul, hDIdem]
  refine ⟨Q, hQ0, hQ1, hQIdem, ?_⟩
  have hApos : A⁺ = conjStarAlgAut 𝕜 _ U
      (Matrix.diagonal (fun i => (((hA.eigenvalues i)⁺ : ℝ) : 𝕜))) := by
    rw [CFC.posPart_def, cfcₙ_eq_cfc, hA.cfc_eq]
    rfl
  calc
    Q * A = Q * conjStarAlgAut 𝕜 _ U (Matrix.diagonal (fun i => (hA.eigenvalues i : 𝕜))) := by
      nth_rw 1 [hA.spectral_theorem]
      rfl
    _ = conjStarAlgAut 𝕜 _ U (D * Matrix.diagonal (fun i => (hA.eigenvalues i : 𝕜))) :=
      (map_mul (conjStarAlgAut 𝕜 _ U) _ _).symm
    _ = A⁺ := by
      rw [hApos, Matrix.diagonal_mul_diagonal]
      congr 2
      funext i
      by_cases hi : 0 < hA.eigenvalues i
      · simp [f, hi, posPart_of_nonneg hi.le]
      · simp [f, hi, posPart_of_nonpos (le_of_not_gt hi)]

/-- Math Workspace anchor: h-2da7fa380fc2f2ed
The real positive-part trace is the attained maximum over the Loewner interval [0,1]. -/
theorem positive_part_trace_variational {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) :
    IsGreatest {r : ℝ | ∃ Q : Matrix (Fin n) (Fin n) 𝕜, 0 ≤ Q ∧ Q ≤ 1 ∧
      (Q * A).trace = (r : 𝕜)} (RCLike.re A⁺.trace) := by
  obtain ⟨Q, hQ, hQ1, _, hProd⟩ := matrix_positive_support_exists hA
  refine ⟨⟨Q, hQ, hQ1, ?_⟩, ?_⟩
  · have h := matrix_hermitian_product_trace_real hQ.posSemidef.isHermitian hA
    simpa only [hProd] using h
  · rintro _ ⟨P, hP, hP1, hEq⟩
    have h1 := matrix_trace_mul_re_mono hP (CFC.le_posPart hA.isSelfAdjoint)
    have h2 := matrix_trace_mul_re_nonneg (sub_nonneg.mpr hP1) (CFC.posPart_nonneg A)
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, map_sub] at h2
    rw [hEq, RCLike.ofReal_re] at h1
    exact h1.trans (sub_nonneg.mp h2)

/-- Math Workspace anchor: h-2da7fa380fc2f2ed
The positive-part trace is monotone on Hermitian matrices in Loewner order. -/
theorem positive_part_trace_monotone {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    RCLike.re A⁺.trace ≤ RCLike.re B⁺.trace := by
  obtain ⟨P, hP, hP1, hEq⟩ := (positive_part_trace_variational hA).1
  have h := matrix_trace_mul_re_mono hP hAB
  rw [hEq, RCLike.ofReal_re] at h
  exact h.trans ((positive_part_trace_variational hB).2
    ⟨P, hP, hP1, matrix_hermitian_product_trace_real hP.posSemidef.isHermitian hB⟩)

/-- Math Workspace anchor: h-2da7fa380fc2f2ed
The positive-part trace is convex on the real space of Hermitian matrices. -/
theorem convexOn_positive_part_trace :
    ConvexOn ℝ {A : Matrix (Fin n) (Fin n) 𝕜 | A.IsHermitian}
      (fun A => RCLike.re A⁺.trace) := by
  have hConvex : Convex ℝ {A : Matrix (Fin n) (Fin n) 𝕜 | A.IsHermitian} := by
    intro A hA B hB s t _ _ _
    exact (hA.smul (show IsSelfAdjoint s from rfl)).add (hB.smul (show IsSelfAdjoint t from rfl))
  refine ⟨hConvex, ?_⟩
  intro A hA B hB s t hs ht hst
  have hC := hConvex hA hB hs ht hst
  obtain ⟨Q, hQ, hQ1, hEq⟩ := (positive_part_trace_variational hC).1
  have hFirst : RCLike.re (Q * A).trace ≤ RCLike.re A⁺.trace :=
    (positive_part_trace_variational hA).2
      ⟨Q, hQ, hQ1, matrix_hermitian_product_trace_real hQ.posSemidef.isHermitian hA⟩
  have hSecond : RCLike.re (Q * B).trace ≤ RCLike.re B⁺.trace :=
    (positive_part_trace_variational hB).2
      ⟨Q, hQ, hQ1, matrix_hermitian_product_trace_real hQ.posSemidef.isHermitian hB⟩
  have hLeft : RCLike.re (s • A + t • B)⁺.trace =
      s * RCLike.re (Q * A).trace + t * RCLike.re (Q * B).trace := by
    simpa only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      map_add, RCLike.smul_re, RCLike.ofReal_re] using (congrArg RCLike.re hEq).symm
  change RCLike.re (s • A + t • B)⁺.trace ≤ s * RCLike.re A⁺.trace + t * RCLike.re B⁺.trace
  rw [hLeft]
  exact add_le_add (mul_le_mul_of_nonneg_left hFirst hs) (mul_le_mul_of_nonneg_left hSecond ht)

end MathLibrary.LinearAlgebra
