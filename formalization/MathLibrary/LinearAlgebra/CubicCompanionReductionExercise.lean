import MathLibrary.LinearAlgebra.CompanionPencilLinearization
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped BigOperators Polynomial

private def cubicElimination {S ι : Type*} [CommRing S] [Fintype ι]
    (B₁ B₂ : Matrix ι ι S) : (Fin 3 → ι → S) ≃ₗ[S] (Fin 3 → ι → S) where
  toFun w := ![w 0, w 1, w 2 + B₁.mulVec (w 0) + B₂.mulVec (w 1)]
  invFun w := ![w 0, w 1, w 2 - B₁.mulVec (w 0) - B₂.mulVec (w 1)]
  left_inv w := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · change w 2 + B₁.mulVec (w 0) + B₂.mulVec (w 1) - B₁.mulVec (w 0) - B₂.mulVec (w 1) = w 2
      abel
  right_inv w := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · change w 2 - B₁.mulVec (w 0) - B₂.mulVec (w 1) + B₁.mulVec (w 0) + B₂.mulVec (w 1) = w 2
      abel
  map_add' u v := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · change u 2 + v 2 + B₁.mulVec (u 0 + v 0) + B₂.mulVec (u 1 + v 1) =
        (u 2 + B₁.mulVec (u 0) + B₂.mulVec (u 1)) + (v 2 + B₁.mulVec (v 0) + B₂.mulVec (v 1))
      simp only [Matrix.mulVec_add]
      abel
  map_smul' c w := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · change c • w 2 + B₁.mulVec (c • w 0) + B₂.mulVec (c • w 1) =
        c • (w 2 + B₁.mulVec (w 0) + B₂.mulVec (w 1))
      simp only [Matrix.mulVec_smul, smul_add]

/-- The three actual companion input blocks and two auxiliary coefficient matrices for a
cubic. The last-row operation and its explicit two-sided inverse are over the polynomial ring.
Math Workspace anchor: h-788d273d7ea20d18 -/
theorem exercise_179_3_cubic_companion_reduction {R ι : Type*} [CommRing R] [Fintype ι]
    (A : Fin 4 → Matrix ι ι R) (x : ι → R[X]) (y : Fin 2 → ι → R[X]) :
    let Aₚ := companionPolynomialCoefficients A
    let z : R[X] := Polynomial.X
    let B₁ := Aₚ 1 + z • Aₚ 2 + z ^ 2 • Aₚ 3
    let B₂ := Aₚ 2 + z • Aₚ 3
    let u := companionPencilInputTransform z (x, y)
    let w := companionPencilAction Aₚ z u
    let p := (companionMatrixPolynomialValue Aₚ z).mulVec x
    u = ![x, z • x + y 0, z ^ 2 • x + z • y 0 + y 1] ∧
      w = ![-y 0, -y 1, p + B₁.mulVec (y 0) + B₂.mulVec (y 1)] ∧
      companionPencilOutputTransform Aₚ z w = (p, y) ∧
      ∃ E : (Fin 3 → ι → R[X]) ≃ₗ[R[X]] (Fin 3 → ι → R[X]),
        (∀ v, E v = ![v 0, v 1, v 2 + B₁.mulVec (v 0) + B₂.mulVec (v 1)]) ∧
        (∀ v, E.symm v = ![v 0, v 1, v 2 - B₁.mulVec (v 0) - B₂.mulVec (v 1)]) ∧
        E w = ![-y 0, -y 1, p] := by
  intro Aₚ z B₁ B₂ u w p
  have hU₀ : u 0 = x := rfl
  have hStep₁ : u 1 = z • u 0 + y 0 := rfl
  have hStep₂ : u 2 = z • u 1 + y 1 := rfl
  have hU₁ : u 1 = z • x + y 0 := by rw [hStep₁, hU₀]
  have hU₂ : u 2 = z ^ 2 • x + z • y 0 + y 1 := by
    rw [hStep₂, hU₁, smul_add, smul_smul, pow_two]
  have hW₀ : w 0 = -y 0 := by
    change z • u 0 - u 1 = -y 0
    rw [hStep₁]
    abel
  have hW₁ : w 1 = -y 1 := by
    change z • u 1 - u 2 = -y 1
    rw [hStep₂]
    abel
  have hRaw : w 2 = (Aₚ 0).mulVec (u 0) + (Aₚ 1).mulVec (u 1) + B₂.mulVec (u 2) := by
    change Fin.lastCases (motive := fun _ => ι → R[X])
      ((∑ j : Fin 2, (Aₚ j.castSucc.castSucc).mulVec (u j.castSucc)) + B₂.mulVec (u 2))
      (fun j => z • u j.castSucc - u j.succ) (Fin.last 2) = _
    rw [Fin.lastCases_last, Fin.sum_univ_two]
    rfl
  have hp : p = (Aₚ 0).mulVec x + z • (Aₚ 1).mulVec x +
      z ^ 2 • (Aₚ 2).mulVec x + z ^ 3 • (Aₚ 3).mulVec x := by
    unfold p companionMatrixPolynomialValue
    rw [Fin.sum_univ_four]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Fin.val_zero, Fin.val_one, pow_zero, one_smul, pow_one]
    abel
  have hW₂ : w 2 = p + B₁.mulVec (y 0) + B₂.mulVec (y 1) := by
    rw [hRaw, hU₀, hU₁, hU₂, hp]
    have hz₂ : z * z = z ^ 2 := (pow_two z).symm
    have hz₃ : z ^ 2 * z = z ^ 3 := (pow_succ z 2).symm
    simp only [B₁, B₂, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, smul_add, smul_smul, hz₂, hz₃]
    abel
  refine ⟨?_, ?_, companionPencil_block_reduction Aₚ z (x, y), ?_⟩
  · funext j
    fin_cases j
    · exact hU₀
    · exact hU₁
    · exact hU₂
  · funext j
    fin_cases j
    · exact hW₀
    · exact hW₁
    · exact hW₂
  · refine ⟨cubicElimination B₁ B₂, fun _ => rfl, fun _ => rfl, ?_⟩
    change ![w 0, w 1, w 2 + B₁.mulVec (w 0) + B₂.mulVec (w 1)] = _
    rw [hW₀, hW₁, hW₂, Matrix.mulVec_neg, Matrix.mulVec_neg]
    have hLast : p + B₁.mulVec (y 0) + B₂.mulVec (y 1) + -B₁.mulVec (y 0) + -B₂.mulVec (y 1) = p := by
      abel
    rw [hLast]

end MathLibrary.LinearAlgebra
