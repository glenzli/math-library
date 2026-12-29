import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! # The three-sample Simpson panel and its exactness -/

open MeasureTheory Polynomial intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.Simpson

noncomputable section

def panelMidpoint (a b : ℝ) : ℝ := (a + b) / 2

def panelHalfWidth (a b : ℝ) : ℝ := (b - a) / 2

/-- Math Workspace anchor: h-35139113c4f5520d
The Simpson value uses two endpoints and the midpoint, with weights `1,4,1`. -/
def simpsonPanel (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  panelHalfWidth a b / 3 * (f a + 4 * f (panelMidpoint a b) + f b)

/-- Math Workspace anchor: h-35139113c4f5520d
The error convention is integral minus quadrature. -/
def simpsonError (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ x in a..b, f x) - simpsonPanel f a b

/-- Math Workspace anchor: h-35139113c4f5520d
Exactness through degree `r`, with a failing polynomial of degree `r+1`. -/
def HasAlgebraicPrecision (quadrature : (ℝ → ℝ) → ℝ) (a b : ℝ) (r : ℕ) : Prop :=
  (∀ p : ℝ[X], p.natDegree ≤ r → quadrature p.eval = ∫ x in a..b, p.eval x) ∧
    ∃ p : ℝ[X], p.natDegree = r + 1 ∧ quadrature p.eval ≠ ∫ x in a..b, p.eval x

/-- Math Workspace anchor: h-35139113c4f5520d
The Simpson panel is the cancellation of one coarse and two fine trapezoids. -/
theorem simpsonPanel_from_trapezoids (f : ℝ → ℝ) (a b : ℝ) :
    simpsonPanel f a b =
      (4 * (trapezoidal_integral f 1 a (panelMidpoint a b) +
        trapezoidal_integral f 1 (panelMidpoint a b) b) - trapezoidal_integral f 1 a b) / 3 := by
  simp only [simpsonPanel, panelHalfWidth, trapezoidal_integral_one]
  generalize f (panelMidpoint a b) = middle
  unfold panelMidpoint
  ring

/-- Math Workspace anchor: h-35139113c4f5520d
Pullback to the reference interval scales the quadrature error by the half-width. -/
theorem simpsonError_from_reference (f : ℝ → ℝ) (a b : ℝ) :
    simpsonError f a b = panelHalfWidth a b *
      simpsonError (fun s => f (panelMidpoint a b + panelHalfWidth a b * s)) (-1) 1 := by
  have left : panelMidpoint a b + panelHalfWidth a b * (-1) = a := by
    unfold panelMidpoint panelHalfWidth
    ring
  have right : panelMidpoint a b + panelHalfWidth a b * 1 = b := by
    unfold panelMidpoint panelHalfWidth
    ring
  have integral : panelHalfWidth a b *
      (∫ s in (-1 : ℝ)..1, f (panelMidpoint a b + panelHalfWidth a b * s)) = ∫ x in a..b, f x := by
    simpa only [smul_eq_mul, left, right] using
      (smul_integral_comp_add_mul (a := (-1 : ℝ)) (b := (1 : ℝ)) f
        (panelHalfWidth a b) (panelMidpoint a b))
  have mid : panelMidpoint (-1) 1 = 0 := by norm_num [panelMidpoint]
  have width : panelHalfWidth (-1) 1 = 1 := by norm_num [panelHalfWidth]
  simp only [simpsonError, simpsonPanel, left, right, mid, width, mul_zero, add_zero]
  rw [← integral]
  ring

private theorem simpsonPanel_add (f g : ℝ → ℝ) (a b : ℝ) :
    simpsonPanel (fun x => f x + g x) a b = simpsonPanel f a b + simpsonPanel g a b := by
  unfold simpsonPanel
  ring

private theorem simpsonPanel_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ) :
    simpsonPanel (fun x => ∑ i ∈ s, f i x) a b = ∑ i ∈ s, simpsonPanel (f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [simpsonPanel]
  | insert i s fresh ih => simp only [Finset.sum_insert fresh, simpsonPanel_add, ih]

private theorem simpsonPanel_const_mul (q : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    simpsonPanel (fun x => q * f x) a b = q * simpsonPanel f a b := by
  unfold simpsonPanel
  ring

theorem simpsonPanel_monomial {k : ℕ} (degree : k ≤ 3) (a b : ℝ) :
    simpsonPanel (fun x => x ^ k) a b = ∫ x in a..b, x ^ k := by
  rw [integral_pow]
  interval_cases k <;> norm_num [simpsonPanel, panelHalfWidth, panelMidpoint] <;> ring

/-- Math Workspace anchor: h-a81778cc46ca63f6
Any real polynomial of degree at most three is integrated exactly. -/
theorem simpsonPanel_polynomial (p : ℝ[X]) (degree : p.natDegree ≤ 3) (a b : ℝ) :
    simpsonPanel p.eval a b = ∫ x in a..b, p.eval x := by
  have evaluate (x : ℝ) : p.eval x = ∑ i ∈ Finset.range 4, p.coeff i * x ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := 4) (by omega)]
    simp [Polynomial.eval_finset_sum]
  simp_rw [evaluate]
  rw [simpsonPanel_sum, intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i member
    have degree_i : i ≤ 3 := Nat.le_of_lt_succ (Finset.mem_range.mp member)
    rw [simpsonPanel_const_mul, simpsonPanel_monomial degree_i, intervalIntegral.integral_const_mul]
  · intro i _
    exact (continuous_const.mul (continuous_id.pow i)).intervalIntegrable _ _

/-- Math Workspace anchor: h-a81778cc46ca63f6
The quartic gives a nonzero error on every positive-length interval. -/
theorem simpsonError_quartic (a b : ℝ) :
    simpsonError (fun x => x ^ 4) a b = -(b - a) ^ 5 / 120 := by
  rw [simpsonError, integral_pow]
  norm_num [simpsonPanel, panelHalfWidth, panelMidpoint]
  ring

theorem simpsonError_quartic_reference : simpsonError (fun x => x ^ 4) (-1) 1 = -4 / 15 := by
  rw [simpsonError_quartic]
  norm_num

/-- Math Workspace anchor: h-a81778cc46ca63f6
The Simpson panel has algebraic precision exactly three. -/
theorem simpsonPanel_precision {a b : ℝ} (ordered : a < b) :
    HasAlgebraicPrecision (fun f => simpsonPanel f a b) a b 3 := by
  refine ⟨fun p degree => simpsonPanel_polynomial p degree a b, X ^ 4, by simp, ?_⟩
  intro wrong
  have negative : simpsonError (fun x => x ^ 4) a b < 0 := by
    rw [simpsonError_quartic]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos (sub_pos.mpr ordered) _)) (by norm_num)
  have zero : simpsonError (fun x => x ^ 4) a b = 0 := by
    rw [simpsonError, sub_eq_zero]
    simpa using wrong.symm
  exact (ne_of_lt negative) zero

/-- Math Workspace anchor: h-de3bcde7d948d6a0
The quadratic interpolant, expanded in the monomial basis. -/
def referenceInterpolant (g : ℝ → ℝ) : ℝ[X] :=
  C (g 0) + C ((g 1 - g (-1)) / 2) * X + C ((g (-1) + g 1) / 2 - g 0) * X ^ 2

theorem referenceInterpolant_weights (g : ℝ → ℝ) (s : ℝ) :
    (referenceInterpolant g).eval s =
      s * (s - 1) / 2 * g (-1) + (1 - s ^ 2) * g 0 + s * (s + 1) / 2 * g 1 := by
  simp [referenceInterpolant]
  ring

theorem referenceInterpolant_samples (g : ℝ → ℝ) :
    (referenceInterpolant g).eval (-1) = g (-1) ∧
      (referenceInterpolant g).eval 0 = g 0 ∧ (referenceInterpolant g).eval 1 = g 1 := by
  simp [referenceInterpolant_weights]

theorem referenceInterpolant_degree (g : ℝ → ℝ) : (referenceInterpolant g).natDegree ≤ 2 := by
  unfold referenceInterpolant
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le (R := ℝ) 2)

/-- Math Workspace anchor: h-de3bcde7d948d6a0
The three distinct samples determine the quadratic interpolant. -/
theorem referenceInterpolant_unique (g : ℝ → ℝ) (p : ℝ[X]) (degree : p.natDegree ≤ 2)
    (left : p.eval (-1) = g (-1)) (middle : p.eval 0 = g 0) (right : p.eval 1 = g 1) :
    p = referenceInterpolant g := by
  classical
  let nodes : Finset ℝ := {-1, 0, 1}
  have card : nodes.card = 3 := by norm_num [nodes, Finset.card_insert_of_notMem]
  have pDegree : p.degree < (nodes.card : WithBot ℕ) := by
    rw [card]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le degree))
  have qDegree : (referenceInterpolant g).degree < (nodes.card : WithBot ℕ) := by
    rw [card]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (referenceInterpolant_degree g)))
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq nodes pDegree qDegree
  intro x member
  have ⟨atLeft, atMiddle, atRight⟩ := referenceInterpolant_samples g
  simp only [nodes, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl
  · exact left.trans atLeft.symm
  · exact middle.trans atMiddle.symm
  · exact right.trans atRight.symm

/-- Math Workspace anchor: h-de3bcde7d948d6a0
Integrating the quadratic interpolant gives the reference weights. -/
theorem integral_referenceInterpolant (g : ℝ → ℝ) :
    (∫ s in (-1 : ℝ)..1, (referenceInterpolant g).eval s) = (g (-1) + 4 * g 0 + g 1) / 3 := by
  rw [← simpsonPanel_polynomial _ ((referenceInterpolant_degree g).trans (by decide))]
  have ⟨left, middle, right⟩ := referenceInterpolant_samples g
  have mid : panelMidpoint (-1) 1 = 0 := by norm_num [panelMidpoint]
  have width : panelHalfWidth (-1) 1 = 1 := by norm_num [panelHalfWidth]
  rw [simpsonPanel, mid, width, left, middle, right]
  ring

end

end MathLibrary.NumericalAnalysis.Quadrature.Simpson
