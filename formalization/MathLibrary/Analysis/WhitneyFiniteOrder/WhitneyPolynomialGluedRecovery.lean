import MathLibrary.Analysis.WhitneyFiniteOrder.FiniteWhitneyGluedJet
import MathLibrary.Analysis.WhitneyFiniteOrder.WhitneyExactPolynomialAndFiniteJets

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Polynomial Set MathLibrary.Analysis.Whitney

/-- The global Whitney blend recovers every derivative of the polynomial that
supplied the data, independently of the choice of cutoff.

Math Workspace anchor: h-5ff433c1abe05556
-/
theorem gluedJet_eq_iteratedDeriv_of_polynomial_data {m j : ℕ} {E : Set ℝ}
    {f : ℕ → ℝ → ℝ} {P : Polynomial ℝ} {a b : ℝ} (hE : IsCompact E)
    (ha : IsLeast E a) (hb : IsGreatest E b) (hDegree : P.natDegree ≤ m)
    (hData : ∀ j ≤ m, EqOn (f j) (iteratedDeriv j P.eval) E) (hj : j ≤ m)
    (χ : ℝ → ℝ) : gluedJet m j E f χ a b = iteratedDeriv j P.eval := by
  have hBase {p : ℝ} (hp : p ∈ E) : jetTaylor m 0 f p = P.eval := by
    rw [jetTaylor_zero_eq_jetPolynomial_eval, jetPolynomial_eq_of_polynomial_data hDegree hData hp]
  have hTaylor {p : ℝ} (hp : p ∈ E) : jetTaylor m j f p = iteratedDeriv j P.eval := by
    rw [← iteratedDeriv_jetTaylor_zero hj f p, hBase hp]
  funext x
  by_cases hx : x ∈ E
  · exact (gluedJet_eqOn_set m j f χ a b hx).trans (hData j hj hx)
  · rcases compact_complement_gap_cases hE ha hb hx with hLeft | hRight | ⟨g, hGap⟩
    · rw [gluedJet_eqOn_left m j f χ ha hLeft, hTaylor ha.1]
    · rw [gluedJet_eqOn_right m j f χ ha hb hRight, hTaylor hb.1]
    · have hBlend : gapSmoothBlend m f χ g.left g.right = P.eval := by
        funext y
        simp only [gapSmoothBlend, hBase g.left_mem, hBase g.right_mem, sub_self, mul_zero, add_zero]
      rw [gluedJet_eqOn_gap m j f χ a b g hGap, hBlend]

/-- The six specified data of the quadratic example on `{0, 1}`. -/
noncomputable def squareTwoPointJet (j : ℕ) (x : ℝ) : ℝ := by
  classical
  exact match j with
  | 0 => if x = 1 then 1 else 0
  | 1 => if x = 1 then 2 else 0
  | 2 => 2
  | _ => 0

/-- The two explicit endpoint Taylor formulas both give `x²`, and the actual
global construction with any cutoff gives that same function.

Math Workspace anchor: h-aec945ebd126aa7b
-/
theorem squareTwoPointJet_gluedJet_eq_square (χ : ℝ → ℝ) :
    jetTaylor 2 0 squareTwoPointJet 0 = (fun x : ℝ => x ^ 2) ∧
      jetTaylor 2 0 squareTwoPointJet 1 = (fun x : ℝ => 1 + 2 * (x - 1) + (x - 1) ^ 2) ∧
      gluedJet 2 0 ({0, 1} : Set ℝ) squareTwoPointJet χ 0 1 = (fun x : ℝ => x ^ 2) := by
  let P : Polynomial ℝ := X ^ 2
  have hEval : P.eval = fun x : ℝ => x ^ 2 := by
    funext x
    simp [P]
  have hDegree : P.natDegree ≤ 2 := Polynomial.natDegree_X_pow_le 2
  have hData : ∀ j ≤ 2, EqOn (squareTwoPointJet j) (iteratedDeriv j P.eval) ({0, 1} : Set ℝ) := by
    intro j hj x hx
    have hOrder : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rw [hEval]
    rcases hx with rfl | rfl <;> rcases hOrder with rfl | rfl | rfl <;>
      norm_num [squareTwoPointJet, iteratedDeriv_pow, Nat.descFactorial]
  have hE : IsCompact ({0, 1} : Set ℝ) := isCompact_singleton.insert 0
  have ha : IsLeast ({0, 1} : Set ℝ) 0 := by
    refine ⟨by simp, ?_⟩
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num
  have hb : IsGreatest ({0, 1} : Set ℝ) 1 := by
    refine ⟨by simp, ?_⟩
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [jetTaylor_zero_eq_jetPolynomial_eval,
      jetPolynomial_eq_of_polynomial_data hDegree hData ha.1, hEval]
  · rw [jetTaylor_zero_eq_jetPolynomial_eval,
      jetPolynomial_eq_of_polynomial_data hDegree hData hb.1, hEval]
    funext x
    ring
  · rw [gluedJet_eq_iteratedDeriv_of_polynomial_data hE ha hb hDegree hData (Nat.zero_le 2),
      iteratedDeriv_zero, hEval]

end MathLibrary.Analysis.WhitneyFiniteOrder
