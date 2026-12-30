import MathLibrary.ComplexAnalysis.Chapter5Zeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Explicit polynomial and exponential orders of vanishing -/

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set
open scoped ENNReal

private theorem hasZeroOrderOn_univ_of_factor {f g : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hm : 0 < m) (hg : Differentiable ℂ g) (he : ∀ z, f z = (z - a) ^ m * g z) (h : g a ≠ 0) :
    HasZeroOrderOn f univ a m :=
  ⟨hm, 1, zero_lt_one, subset_univ _, g, hg.differentiableOn, fun z _ => he z, h⟩

/-- Math Workspace anchor: h-06c1d759f4264cfc
The actual polynomial of Example 5.3. -/
noncomputable def twoRootPolynomial (z : ℂ) : ℂ := (z - 1) ^ 2 * (z + 2)

/-- Math Workspace anchor: h-06c1d759f4264cfc -/
theorem twoRootPolynomial_zero_iff (z : ℂ) : twoRootPolynomial z = 0 ↔ z = 1 ∨ z = -2 := by
  rw [twoRootPolynomial, mul_eq_zero, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0),
    sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Math Workspace anchor: h-06c1d759f4264cfc -/
theorem twoRootPolynomial_zero_orders :
    (∀ t : ℂ, twoRootPolynomial (1 + t) = 3 * t ^ 2 + t ^ 3) ∧
      HasZeroOrderOn twoRootPolynomial univ 1 2 ∧ HasZeroOrderOn twoRootPolynomial univ (-2) 1 := by
  refine ⟨fun t => by unfold twoRootPolynomial; ring, ?_, ?_⟩
  · exact hasZeroOrderOn_univ_of_factor (by decide) (differentiable_id.add_const 2) (fun _ => rfl) (by norm_num)
  · refine hasZeroOrderOn_univ_of_factor (g := fun z => (z - 1) ^ 2) (by decide)
      ((differentiable_id.sub_const 1).pow 2) (fun z => ?_) (by norm_num)
    unfold twoRootPolynomial
    ring

/-- Math Workspace anchor: h-6096cca36b23b67b
The scalar coefficients of the exponential centered at zero on all of `ℂ`. -/
theorem complexExp_scalarPowerSeries :
    HasFPowerSeriesOnBall Complex.exp (FormalMultilinearSeries.ofScalars ℂ (fun n => (n.factorial : ℂ)⁻¹)) 0 ∞ := by
  apply (centeredPowerSeriesOn_iff (by simp : (0 : ℝ≥0∞) < ∞)).mp
  intro z _
  have hs := NormedSpace.expSeries_div_hasSum_exp z
  rw [← Complex.exp_eq_exp_ℂ] at hs
  simpa [powerSeriesPartialSum, div_eq_mul_inv, mul_comm] using hs.tendsto_sum_nat

private theorem differentiable_complexExp_tail (m : ℕ) :
    Differentiable ℂ (centeredSeriesTail 0 (fun n => (n.factorial : ℂ)⁻¹) m) :=
  fun z => ((centeredSeriesTail_hasFPowerSeriesOnBall complexExp_scalarPowerSeries m).analyticAt_of_mem
    (show z ∈ eball (0 : ℂ) ∞ by simp)).differentiableAt

/-- Math Workspace anchor: h-6096cca36b23b67b
Removing the constant and linear term leaves `z²` times the exact shifted exponential series. -/
theorem complexExp_sub_linear_factor (z : ℂ) :
    Complex.exp z - 1 - z = z ^ 2 * centeredSeriesTail 0 (fun n => (n.factorial : ℂ)⁻¹) 2 z := by
  have h := powerSeries_eq_partialSum_add_tail complexExp_scalarPowerSeries
    (show z ∈ eball (0 : ℂ) ∞ by simp) 2
  have hp : powerSeriesPartialSum 0 (fun n => (n.factorial : ℂ)⁻¹) 2 z = 1 + z := by
    norm_num [powerSeriesPartialSum, Finset.sum_range_succ, Nat.factorial]
  rw [hp, sub_zero] at h
  linear_combination h

/-- Math Workspace anchor: h-6096cca36b23b67b -/
theorem complexExp_sub_linear_zero_order :
    centeredSeriesTail 0 (fun n => (n.factorial : ℂ)⁻¹) 2 0 = 1 / 2 ∧
      HasZeroOrderOn (fun z : ℂ => Complex.exp z - 1 - z) univ 0 2 := by
  have hc : centeredSeriesTail 0 (fun n => (n.factorial : ℂ)⁻¹) 2 0 = 1 / 2 := by
    rw [centeredSeriesTail_at_center]
    norm_num [Nat.factorial]
  refine ⟨hc, hasZeroOrderOn_univ_of_factor (g := centeredSeriesTail 0 (fun n => (n.factorial : ℂ)⁻¹) 2)
    (by decide) (differentiable_complexExp_tail 2) (fun z => ?_) (by rw [hc]; norm_num)⟩
  simpa only [sub_zero] using complexExp_sub_linear_factor z

/-- Math Workspace anchor: h-8986ccdf657c754e
The family's quartic term vanishes when the parameter is `1/2`. -/
noncomputable def quadraticExponentialRemainder (parameter z : ℂ) : ℂ := Complex.exp (z ^ 2) - 1 - z ^ 2 - parameter * z ^ 4

/-- Math Workspace anchor: h-8986ccdf657c754e -/
theorem quadraticExponentialRemainder_expansion (parameter z : ℂ) :
    quadraticExponentialRemainder parameter z = (1 / 2 - parameter) * z ^ 4 + z ^ 6 / 6 +
      z ^ 8 * centeredSeriesTail 0 (fun n => (n.factorial : ℂ)⁻¹) 4 (z ^ 2) := by
  have h := powerSeries_eq_partialSum_add_tail complexExp_scalarPowerSeries
    (show z ^ 2 ∈ eball (0 : ℂ) ∞ by simp) 4
  have hp : powerSeriesPartialSum 0 (fun n => (n.factorial : ℂ)⁻¹) 4 (z ^ 2) =
      1 + z ^ 2 + z ^ 4 / 2 + z ^ 6 / 6 := by
    norm_num [powerSeriesPartialSum, Finset.sum_range_succ, Nat.factorial]
    ring
  rw [hp, sub_zero, ← pow_mul] at h
  unfold quadraticExponentialRemainder
  linear_combination h

/-- Math Workspace anchor: h-8986ccdf657c754e -/
theorem quadraticExponentialRemainder_quartic {parameter : ℂ} (hparameter : parameter ≠ 1 / 2) :
    let g := fun z : ℂ => (1 / 2 - parameter) + z ^ 2 / 6 +
      z ^ 4 * centeredSeriesTail 0 (fun n => (n.factorial : ℂ)⁻¹) 4 (z ^ 2)
    Differentiable ℂ g ∧ (∀ z, quadraticExponentialRemainder parameter z = z ^ 4 * g z) ∧
      g 0 = 1 / 2 - parameter ∧ HasZeroOrderOn (quadraticExponentialRemainder parameter) univ 0 4 := by
  intro g
  have ht := (differentiable_complexExp_tail 4).comp (differentiable_id.pow 2)
  have hg : Differentiable ℂ g := by
    dsimp only [g]
    exact ((differentiable_id.pow 2).div_const 6 |>.const_add (1 / 2 - parameter)).add
      ((differentiable_id.pow 4).mul ht)
  have hcenter : g 0 = 1 / 2 - parameter := by simp [g]
  have hfactor (z : ℂ) : quadraticExponentialRemainder parameter z = z ^ 4 * g z := by
    rw [quadraticExponentialRemainder_expansion]
    dsimp only [g]
    ring
  exact ⟨hg, hfactor, hcenter, hasZeroOrderOn_univ_of_factor (by decide) hg
    (fun z => by simpa only [sub_zero] using hfactor z) (by rw [hcenter]; exact sub_ne_zero.mpr hparameter.symm)⟩

/-- Math Workspace anchor: h-8986ccdf657c754e -/
theorem quadraticExponentialRemainder_sextic :
    let g := fun z : ℂ => 1 / 6 + z ^ 2 * centeredSeriesTail 0 (fun n => (n.factorial : ℂ)⁻¹) 4 (z ^ 2)
    Differentiable ℂ g ∧ (∀ z, quadraticExponentialRemainder (1 / 2) z = z ^ 6 * g z) ∧
      g 0 = 1 / 6 ∧ HasZeroOrderOn (quadraticExponentialRemainder (1 / 2)) univ 0 6 := by
  intro g
  have ht := (differentiable_complexExp_tail 4).comp (differentiable_id.pow 2)
  have hg : Differentiable ℂ g := by
    dsimp only [g]
    exact ((differentiable_id.pow 2).mul ht).const_add (1 / 6)
  have hcenter : g 0 = 1 / 6 := by simp [g]
  have hfactor (z : ℂ) : quadraticExponentialRemainder (1 / 2) z = z ^ 6 * g z := by
    rw [quadraticExponentialRemainder_expansion]
    dsimp only [g]
    ring
  exact ⟨hg, hfactor, hcenter, hasZeroOrderOn_univ_of_factor (by decide) hg
    (fun z => by simpa only [sub_zero] using hfactor z) (by rw [hcenter]; norm_num)⟩

end MathLibrary.ComplexAnalysis
