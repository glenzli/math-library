import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Error.Composite
import MathLibrary.NumericalAnalysis.Quadrature.Romberg.Polynomials.ExactErrors

/-! # Nested Simpson panels and the five-node correction -/

open Finset Polynomial intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Gaussian (Rule)

namespace MathLibrary.NumericalAnalysis.Quadrature.Simpson

noncomputable section

/-- The refined value uses the two equal Simpson panels. -/
def simpsonTwo (f : ℝ → ℝ) (a b : ℝ) : ℝ := simpsonComposite f 2 a b

/-- The signed difference of the refined and coarse values. -/
def simpsonDifference (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  simpsonTwo f a b - simpsonPanel f a b

/-- The corrected value adds one fifteenth of the signed difference. -/
def simpsonCorrected (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  simpsonTwo f a b + simpsonDifference f a b / 15

theorem simpsonComposite_one (f : ℝ → ℝ) (a b : ℝ) :
    simpsonComposite f 1 a b = simpsonPanel f a b := by
  have last : gridPoint a (smallStep a b 1) 2 = b := gridPoint_last (by decide)
  simp only [simpsonComposite, sum_range_one, mul_zero, gridPoint_zero, zero_add, Nat.mul_one, last]

theorem simpsonTwo_split (f : ℝ → ℝ) (a b : ℝ) :
    simpsonTwo f a b = simpsonPanel f a (panelMidpoint a b) +
      simpsonPanel f (panelMidpoint a b) b := by
  have middle : gridPoint a (smallStep a b 2) 2 = panelMidpoint a b := by
    norm_num [gridPoint, smallStep, panelMidpoint]
    ring
  have last : gridPoint a (smallStep a b 2) 4 = b := gridPoint_last (by decide)
  simp only [simpsonTwo, simpsonComposite, sum_range_succ, sum_range_zero,
    mul_zero, gridPoint_zero, zero_add, Nat.mul_one, middle, last]

/-- Math Workspace anchor: h-08c6fd3c62cb8ed9
The fine rule collects both midpoint endpoint weights and uses five physical nodes. -/
theorem simpsonTwo_weights (f : ℝ → ℝ) (a b : ℝ) :
    simpsonTwo f a b =
      (b - a) / 12 * (f a + 4 * f ((3 * a + b) / 4) + 2 * f (panelMidpoint a b) +
        4 * f ((a + 3 * b) / 4) + f b) := by
  have leftMid : panelMidpoint a (panelMidpoint a b) = (3 * a + b) / 4 := by
    unfold panelMidpoint
    ring
  have rightMid : panelMidpoint (panelMidpoint a b) b = (a + 3 * b) / 4 := by
    unfold panelMidpoint
    ring
  rw [simpsonTwo_split, simpsonPanel, simpsonPanel, leftMid, rightMid]
  unfold panelHalfWidth panelMidpoint
  ring

/-- Math Workspace anchor: h-96997fb37b193bbe
The signed correction gives the published five weights at the true quarter-grid nodes. -/
theorem simpsonCorrected_weights (f : ℝ → ℝ) (a b : ℝ) :
    simpsonCorrected f a b =
      (b - a) / 90 * (7 * f a + 32 * f ((3 * a + b) / 4) + 12 * f (panelMidpoint a b) +
        32 * f ((a + 3 * b) / 4) + 7 * f b) := by
  unfold simpsonCorrected simpsonDifference
  rw [simpsonTwo_weights, simpsonPanel]
  unfold panelHalfWidth
  ring

/-- Math Workspace anchor: h-08c6fd3c62cb8ed9
Both derivations describe the same five-node rule for every input. -/
theorem simpsonCorrected_eq_romberg (f : ℝ → ℝ) (a b : ℝ) :
    simpsonCorrected f a b = Romberg.trapezoidalEntry f 1 a b 2 2 := by
  unfold simpsonCorrected simpsonDifference simpsonTwo
  rw [← simpsonComposite_one f a b, simpsonComposite_from_trapezoids f a b (by decide : 0 < 2),
    simpsonComposite_from_trapezoids f a b (by decide : 0 < 1), Romberg.trapezoidalEntry_two_two_levels]
  norm_num
  ring

theorem simpsonCorrected_sub (f g : ℝ → ℝ) (a b : ℝ) :
    simpsonCorrected (fun x => f x - g x) a b =
      simpsonCorrected f a b - simpsonCorrected g a b := by
  simp_rw [simpsonCorrected_weights]
  ring

private theorem simpsonCorrected_add (f g : ℝ → ℝ) (a b : ℝ) :
    simpsonCorrected (fun x => f x + g x) a b =
      simpsonCorrected f a b + simpsonCorrected g a b := by
  simp_rw [simpsonCorrected_weights]
  ring

private theorem simpsonCorrected_const_mul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    simpsonCorrected (fun x => c * f x) a b = c * simpsonCorrected f a b := by
  simp_rw [simpsonCorrected_weights]
  ring

private theorem simpsonCorrected_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ) :
    simpsonCorrected (fun x => ∑ i ∈ s, f i x) a b = ∑ i ∈ s, simpsonCorrected (f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [simpsonCorrected_weights]
  | insert i s hi ih => simp only [sum_insert hi, simpsonCorrected_add, ih]

private theorem simpsonCorrected_monomial {k : ℕ} (hk : k ≤ 5) (a b : ℝ) :
    simpsonCorrected (fun x => x ^ k) a b = ∫ x in a..b, x ^ k := by
  rw [simpsonCorrected_weights, integral_pow]
  interval_cases k <;> norm_num [panelMidpoint] <;> ring

/-- Math Workspace anchor: h-08c6fd3c62cb8ed9
The actual corrected value integrates every polynomial of degree at most five. -/
theorem simpsonCorrected_polynomial (p : ℝ[X]) (hp : p.natDegree ≤ 5) (a b : ℝ) :
    simpsonCorrected p.eval a b = ∫ x in a..b, p.eval x := by
  have evaluate (x : ℝ) : p.eval x = ∑ j ∈ range 6, p.coeff j * x ^ j := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := 6) (by omega)]
    simp [eval_finset_sum]
  simp_rw [evaluate]
  rw [simpsonCorrected_sum, integral_finset_sum]
  · apply sum_congr rfl
    intro j hj
    rw [simpsonCorrected_const_mul, simpsonCorrected_monomial (by have := mem_range.mp hj; omega),
      integral_const_mul]
  · intro j _
    exact (continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _

/-- Math Workspace anchor: h-08c6fd3c62cb8ed9
Both the symmetric five weights and the integral annihilate the centered fifth power. -/
theorem simpsonCorrected_centered_fifth (a b : ℝ) :
    simpsonCorrected (fun x => (x - panelMidpoint a b) ^ 5) a b = 0 ∧
      (∫ x in a..b, (x - panelMidpoint a b) ^ 5) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [simpsonCorrected_weights]
    unfold panelMidpoint
    ring
  · rw [integral_comp_sub_right (f := fun x : ℝ => x ^ 5), integral_pow]
    unfold panelMidpoint
    ring

/-- Math Workspace anchor: h-08c6fd3c62cb8ed9
The unit-interval sextic disagrees with the positive-weight corrected rule by one over 2688. -/
theorem simpsonCorrected_sextic :
    simpsonCorrected (fun x => x ^ 6) 0 1 = 55 / 384 ∧
      (∫ x in (0 : ℝ)..1, x ^ 6) = 1 / 7 ∧
      simpsonCorrected (fun x => x ^ 6) 0 1 - (∫ x in (0 : ℝ)..1, x ^ 6) = 1 / 2688 := by
  have q := (simpsonCorrected_eq_romberg (fun x => x ^ 6) 0 1).trans Romberg.sextic_row_two_from_samples
  have i : (∫ x in (0 : ℝ)..1, x ^ 6) = 1 / 7 := by rw [integral_pow]; norm_num
  exact ⟨q, i, by rw [q, i]; norm_num⟩

/-- Math Workspace anchor: h-248f19743f425539
The three actual values in the quartic exercise reuse the earlier Simpson benchmark. -/
theorem simpson_quartic_unit_values :
    let f : ℝ → ℝ := fun x => x ^ 4
    (∫ x in (0 : ℝ)..1, f x) = 1 / 5 ∧ simpsonPanel f 0 1 = 5 / 24 ∧
      simpsonTwo f 0 1 = 77 / 384 := by
  obtain ⟨i, coarse, fine, _, _, _⟩ := simpsonComposite_quartic_unit_small_meshes
  rw [simpsonComposite_one] at coarse
  exact ⟨i, coarse, fine⟩

/-- Math Workspace anchor: h-f1c62c6913768619
The original quartic exercise has negative correction and recovers exactly one fifth. -/
theorem simpsonCorrected_quartic_exercise :
    let f : ℝ → ℝ := fun x => x ^ 4
    (∫ x in (0 : ℝ)..1, f x) = 1 / 5 ∧ simpsonPanel f 0 1 = 5 / 24 ∧
    simpsonTwo f 0 1 = 77 / 384 ∧ simpsonDifference f 0 1 = -1 / 128 ∧
    (∫ x in (0 : ℝ)..1, f x) - simpsonTwo f 0 1 = -1 / 1920 ∧
    (∫ x in (0 : ℝ)..1, f x) - simpsonTwo f 0 1 = simpsonDifference f 0 1 / 15 ∧
    simpsonCorrected f 0 1 = 1 / 5 := by
  obtain ⟨i, coarse, fine⟩ := simpson_quartic_unit_values
  dsimp only
  rw [i, coarse, fine]
  unfold simpsonCorrected simpsonDifference
  rw [coarse, fine]
  norm_num

end
end MathLibrary.NumericalAnalysis.Quadrature.Simpson
