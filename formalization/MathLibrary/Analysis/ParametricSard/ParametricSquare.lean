import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MathLibrary.Analysis

open MeasureTheory Set

noncomputable def parametricSquare (p : ℝ × ℝ) : ℝ := p.1 ^ 2 - p.2

theorem fderiv_parametricSquare_apply (p v : ℝ × ℝ) :
    fderiv ℝ parametricSquare p v = 2 * p.1 * v.1 - v.2 := by
  have hSquare : HasDerivAt (fun x : ℝ => x ^ 2) (2 * p.1) p.1 := by
    simpa using hasDerivAt_pow 2 p.1
  have hFirst := hSquare.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hTotal : HasFDerivAt parametricSquare
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hFirst.sub (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  rw [hTotal.fderiv]
  rfl

/-- Math Workspace anchor: h-382b2e691a7c4feb
-/
theorem surjective_fderiv_parametricSquare (p : ℝ × ℝ) :
    Function.Surjective (fderiv ℝ parametricSquare p) := by
  intro z
  refine ⟨(0, -z), ?_⟩
  rw [fderiv_parametricSquare_apply]
  simp

theorem hasDerivAt_parametricSquare_section (b x : ℝ) :
    HasDerivAt (fun t => parametricSquare (t, b)) (2 * x) x := by
  have hSquare : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  exact hSquare.sub_const b

theorem parametricSquare_section_surjective_iff (b x : ℝ) :
    Function.Surjective (fderiv ℝ (fun t => parametricSquare (t, b)) x) ↔ x ≠ 0 := by
  have hDerivative (v : ℝ) : fderiv ℝ (fun t => parametricSquare (t, b)) x v = (2 * x) * v := by
    rw [fderiv_eq_smul_deriv, (hasDerivAt_parametricSquare_section b x).deriv, smul_eq_mul, mul_comm v]
  constructor
  · intro hOnto hZero
    obtain ⟨v, hv⟩ := hOnto 1
    rw [hDerivative, hZero] at hv
    norm_num at hv
  · intro hNonzero z
    refine ⟨z / (2 * x), ?_⟩
    rw [hDerivative, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hNonzero)]

/-- Math Workspace anchor: h-382b2e691a7c4feb
-/
theorem parametricSquare_solutions_of_pos {b : ℝ} (hb : 0 < b) :
    {x : ℝ | parametricSquare (x, b) = 0} = {Real.sqrt b, -Real.sqrt b} ∧
      Real.sqrt b ≠ -Real.sqrt b := by
  refine ⟨?_, by linarith [Real.sqrt_pos_of_pos hb]⟩
  ext x
  change x ^ 2 - b = 0 ↔ x ∈ ({Real.sqrt b, -Real.sqrt b} : Set ℝ)
  calc
    x ^ 2 - b = 0 ↔ x ^ 2 = b := sub_eq_zero
    _ ↔ x ^ 2 = (Real.sqrt b) ^ 2 := by rw [Real.sq_sqrt hb.le]
    _ ↔ _ := by rw [sq_eq_sq_iff_eq_or_eq_neg, mem_insert_iff, mem_singleton_iff]

/-- Math Workspace anchor: h-382b2e691a7c4feb
-/
theorem parametricSquare_solutions_zero :
    {x : ℝ | parametricSquare (x, 0) = 0} = {0} := by
  ext x
  change x ^ 2 - 0 = 0 ↔ x ∈ ({0} : Set ℝ)
  rw [sub_zero, sq_eq_zero_iff, mem_singleton_iff]

/-- Math Workspace anchor: h-382b2e691a7c4feb
-/
theorem parametricSquare_solutions_of_neg {b : ℝ} (hb : b < 0) :
    {x : ℝ | parametricSquare (x, b) = 0} = ∅ := by
  ext x
  change x ^ 2 - b = 0 ↔ x ∈ (∅ : Set ℝ)
  simp only [sub_eq_zero, mem_empty_iff_false, iff_false]
  exact ne_of_gt (hb.trans_le (sq_nonneg x))

/-- Math Workspace anchor: h-382b2e691a7c4feb
-/
theorem parametricSquare_exceptional_parameters :
    {b : ℝ | ∃ x, parametricSquare (x, b) = 0 ∧
      ¬ Function.Surjective (fderiv ℝ (fun t => parametricSquare (t, b)) x)} = {0} := by
  ext b
  simp only [mem_setOf_eq, parametricSquare_section_surjective_iff, not_ne_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [parametricSquare] using hx
  · rintro rfl
    exact ⟨0, by simp [parametricSquare], rfl⟩

theorem volume_parametricSquare_exceptional_parameters :
    volume {b : ℝ | ∃ x, parametricSquare (x, b) = 0 ∧
      ¬ Function.Surjective (fderiv ℝ (fun t => parametricSquare (t, b)) x)} = 0 := by
  rw [parametricSquare_exceptional_parameters, Real.volume_singleton]

end MathLibrary.Analysis
