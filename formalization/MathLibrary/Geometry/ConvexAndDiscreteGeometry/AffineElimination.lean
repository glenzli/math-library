import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators

noncomputable section

/--
The vertices of exercise 1.2 in source order.
Math Workspace anchor: h-58595c220294d24f
-/
def diamondVertex : Fin 4 → ℝ × ℝ := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

/--
The initial coefficients of exercise 1.2.
Math Workspace anchor: h-58595c220294d24f
-/
def diamondWeights : Fin 4 → ℝ := ![1 / 6, 1 / 2, 1 / 6, 1 / 6]

/--
The affine dependence with its first coefficient fixed to one.
Math Workspace anchor: h-58595c220294d24f
-/
def diamondDependence : Fin 4 → ℝ := ![1, -1, 1, -1]

/--
The coefficients obtained by subtracting the minimum ratio times the dependence.
Math Workspace anchor: h-58595c220294d24f
-/
def diamondReducedWeights (i : Fin 4) : ℝ := diamondWeights i - (1 / 6) * diamondDependence i

private theorem diamond_sum (w : Fin 4 → ℝ) :
    (∑ i, w i • diamondVertex i) = (w 0 - w 2, w 1 - w 3) := by
  ext <;> simp [diamondVertex, Fin.sum_univ_succ, smul_eq_mul] <;> ring

/--
The two zero-sum conditions determine the normalized affine dependence uniquely.
Math Workspace anchor: h-58595c220294d24f
-/
theorem diamond_dependence_iff (w : Fin 4 → ℝ) :
    w 0 = 1 ∧ (∑ i, w i) = 0 ∧ (∑ i, w i • diamondVertex i) = 0 ↔ w = diamondDependence := by
  rw [diamond_sum]
  constructor
  · rintro ⟨h₀, hsum, hvector⟩
    have h₁ : w 0 - w 2 = 0 := congrArg Prod.fst hvector
    have h₂ : w 1 - w 3 = 0 := congrArg Prod.snd hvector
    have hs : w 0 + w 1 + w 2 + w 3 = 0 := by
      simpa [Fin.sum_univ_succ, add_assoc] using hsum
    funext i
    fin_cases i <;> simp [diamondDependence] <;> linarith
  · rintro rfl
    refine ⟨rfl, by norm_num [diamondDependence, Fin.sum_univ_succ], ?_⟩
    change ((1 : ℝ) - 1, (-1 : ℝ) - (-1)) = (0, 0)
    norm_num

/--
The minimum ratio is `1/6`, attained by precisely the first and third terms.
Math Workspace anchor: h-58595c220294d24f
-/
theorem diamond_minimum_ratio :
    IsLeast ((fun i => diamondWeights i / diamondDependence i) ''
      {i | 0 < diamondDependence i}) (1 / 6) ∧
    (∀ i, 0 < diamondDependence i ↔ i = 0 ∨ i = 2) ∧
    ∀ i, (0 < diamondDependence i ∧ diamondWeights i / diamondDependence i = 1 / 6) ↔
      i = 0 ∨ i = 2 := by
  refine ⟨⟨⟨0, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · norm_num [diamondDependence]
  · norm_num [diamondDependence, diamondWeights]
  · rintro _ ⟨i, hi, rfl⟩
    change 0 < diamondDependence i at hi
    fin_cases i <;> norm_num [diamondDependence] at hi <;>
      norm_num [diamondDependence, diamondWeights]
  · intro i
    fin_cases i <;> norm_num [diamondDependence] <;> decide
  · intro i
    fin_cases i <;> norm_num [diamondDependence, diamondWeights] <;> decide

/--
The new weights are a convex coefficient vector and exactly two of them vanish.
Math Workspace anchor: h-58595c220294d24f
-/
theorem diamond_elimination_weights :
    diamondReducedWeights = ![0, 2 / 3, 0, 1 / 3] ∧
    (∀ i, 0 ≤ diamondReducedWeights i) ∧ (∑ i, diamondReducedWeights i) = 1 ∧
    ∀ i, diamondReducedWeights i = 0 ↔ i = 0 ∨ i = 2 := by
  have heq : diamondReducedWeights = ![0, 2 / 3, 0, 1 / 3] := by
    funext i
    fin_cases i <;> norm_num [diamondReducedWeights, diamondWeights, diamondDependence]
  rw [heq]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num <;> decide

/--
The two-term combination has the same value as the original four-term combination.
Math Workspace anchor: h-58595c220294d24f
-/
theorem diamond_elimination_point :
    (∑ i, diamondWeights i • diamondVertex i) = ((0, 1 / 3) : ℝ × ℝ) ∧
    (∑ i, diamondReducedWeights i • diamondVertex i) =
      (2 / 3 : ℝ) • diamondVertex 1 + (1 / 3 : ℝ) • diamondVertex 3 ∧
    (2 / 3 : ℝ) • diamondVertex 1 + (1 / 3 : ℝ) • diamondVertex 3 = (0, 1 / 3) := by
  simp only [diamond_sum, diamond_elimination_weights.1]
  norm_num [diamondWeights, diamondVertex, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
