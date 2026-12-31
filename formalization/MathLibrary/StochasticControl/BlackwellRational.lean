import MathLibrary.StochasticControl.MarkovDiscountLimit
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The stationary discounted value is rational in the discount parameter. -/

open Matrix Polynomial
open scoped BigOperators Polynomial

namespace MathLibrary.StochasticControl.AverageCost

noncomputable section

variable {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]

private def discountMatrix (P : Kernel S) (β : ℝ) : Matrix S S ℝ :=
  1 - β • Matrix.of (fun x y => (P x).weight y)

omit [Nonempty S] in
private theorem discountMatrix_mulVec (P : Kernel S) (β : ℝ) (f : S → ℝ) :
    discountMatrix P β *ᵥ f = f - (fun x => β * P.expect f x) := by
  rw [discountMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rfl

private theorem discountMatrix_injective (P : Kernel S) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β < 1) :
    Function.Injective (Matrix.toLin' (discountMatrix P β)) := by
  apply (injective_iff_map_eq_zero _).2
  intro f hf
  rw [Matrix.toLin'_apply, discountMatrix_mulVec] at hf
  have heq (x : S) : (0 : S → ℝ) x + β * P.expect f x = f x := by
    have hx := congrFun (sub_eq_zero.mp hf) x
    exact (zero_add _).trans hx.symm
  have hz (x : S) : (0 : S → ℝ) x + β * P.expect 0 x = (0 : S → ℝ) x := by
    have he : P.expect (0 : S → ℝ) = 0 := P.expect_const 0
    simp [he]
  exact (eq_discounted_cost_of_equation P 0 hβ hβ₁ heq).trans
    (eq_discounted_cost_of_equation P 0 hβ hβ₁ hz).symm

private theorem discountMatrix_det_ne_zero (P : Kernel S) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β < 1) :
    (discountMatrix P β).det ≠ 0 := by
  intro hdet
  have he : LinearMap.det (Matrix.toLin' (discountMatrix P β)) = 0 :=
    (LinearMap.det_toLin' _).trans hdet
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he)
    (LinearMap.ker_eq_bot.mpr (discountMatrix_injective P hβ hβ₁))

private theorem discountMatrix_mul_discounted_cost (P : Kernel S) (r : S → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β < 1) : discountMatrix P β *ᵥ discounted_cost P r β = r := by
  rw [discountMatrix_mulVec]
  funext x
  have hx := discounted_cost_equation P r hβ hβ₁ x
  simp only [Pi.sub_apply]
  linarith only [hx]

/-- Math Workspace anchor: h-2bc5b25d98cbdbf5

The fixed-policy value is the nonsingular resolvent of its transition kernel. -/
theorem discounted_cost_resolvent (P : Kernel S) (r : S → ℝ) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β < 1) :
    discounted_cost P r β = (1 - β • Matrix.of (fun x y => (P x).weight y))⁻¹ *ᵥ r := by
  have hu := isUnit_iff_ne_zero.mpr (discountMatrix_det_ne_zero P hβ hβ₁)
  change discounted_cost P r β = (discountMatrix P β)⁻¹ *ᵥ r
  calc
    _ = (discountMatrix P β)⁻¹ *ᵥ (discountMatrix P β *ᵥ discounted_cost P r β) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    _ = _ := congrArg ((discountMatrix P β)⁻¹ *ᵥ ·) (discountMatrix_mul_discounted_cost P r hβ hβ₁)

private def polynomialDiscountMatrix (P : Kernel S) : Matrix S S ℝ[X] :=
  1 - (X : ℝ[X]) • Matrix.of (fun x y => C ((P x).weight y))

omit [Nonempty S] in
private theorem eval_polynomialDiscountMatrix (P : Kernel S) (β : ℝ) :
    (polynomialDiscountMatrix P).map (evalRingHom β) = discountMatrix P β := by
  ext x y
  by_cases h : x = y <;>
    simp [polynomialDiscountMatrix, discountMatrix, h, mul_comm β]

/-- Math Workspace anchor: h-2bc5b25d98cbdbf5

Each value coordinate is rational with no pole on the discounted interval. -/
theorem discounted_cost_rational (P : Kernel S) (r : S → ℝ) (x : S) :
    ∃ p q : ℝ[X], ∀ β ∈ Set.Ioo (0 : ℝ) 1,
      q.eval β ≠ 0 ∧ discounted_cost P r β x = p.eval β / q.eval β := by
  let A := polynomialDiscountMatrix P
  let b := fun y => C (r y)
  refine ⟨(A.updateCol x b).det, A.det, fun β hβ => ?_⟩
  have hA : A.map (evalRingHom β) = discountMatrix P β := eval_polynomialDiscountMatrix P β
  have hdet : A.det.eval β = (discountMatrix P β).det := by
    change (evalRingHom β) A.det = _
    rw [RingHom.map_det]
    change (A.map (evalRingHom β)).det = _
    rw [hA]
  have hnum : ((A.updateCol x b).det).eval β = (discountMatrix P β).cramer r x := by
    change (evalRingHom β) (A.updateCol x b).det = _
    rw [RingHom.map_det]
    change ((A.updateCol x b).map (evalRingHom β)).det = _
    rw [Matrix.map_updateCol, hA, Matrix.cramer_apply]
    simp [b, Function.comp_def]
  rw [hdet, hnum]
  have hd := discountMatrix_det_ne_zero P hβ.1.le hβ.2
  refine ⟨hd, (eq_div_iff hd).2 ?_⟩
  let B := discountMatrix P β
  have hB : B *ᵥ (B.det • discounted_cost P r β) = B *ᵥ B.cramer r := by
    rw [Matrix.mulVec_smul, discountMatrix_mul_discounted_cost P r hβ.1.le hβ.2, Matrix.mulVec_cramer]
  have he := discountMatrix_injective P hβ.1.le hβ.2 hB
  have hx := congrFun he x
  simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using hx

end

end MathLibrary.StochasticControl.AverageCost
