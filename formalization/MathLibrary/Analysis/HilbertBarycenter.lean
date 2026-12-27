import Mathlib.Algebra.BigOperators.Option
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The finite Hilbert barycenter identity

Adjoin the reference point with weight minus one and apply Mathlib's
zero-total-weight inner-product identity. Splitting off that point
recovers the squared barycenter identity for weights summing to one.
-/

namespace MathLibrary.Analysis.HilbertBarycenter

open scoped BigOperators InnerProductSpace

/-- The weighted squared distances from a reference point split into
its squared distance from the barycenter and half the pairwise sum.

Math Workspace anchor: h-3b4d17f0171f83cf 平方重心恒等式
-/
theorem weighted_norm_sub_sq_eq_barycenter_pairwise
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (w : ι → ℝ) (y : ι → E) (hw : ∑ i ∈ s, w i = 1) (p : E) :
    (∑ i ∈ s, w i * ‖y i - p‖ ^ 2) =
      ‖(∑ i ∈ s, w i • y i) - p‖ ^ 2 +
        1 / 2 * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖y i - y j‖ ^ 2 := by
  let weight : Option ι → ℝ := fun i => i.elim (-1) w
  let point : Option ι → E := fun i => i.elim p y
  have hZero : ∑ i ∈ s.insertNone, weight i = 0 := by
    simp [Finset.sum_insertNone, weight, hw]
  have hVector : (∑ i ∈ s.insertNone, weight i • point i) = (∑ i ∈ s, w i • y i) - p := by
    simp [Finset.sum_insertNone, weight, point, sub_eq_add_neg, add_comm]
  have hSplit (i : Option ι) :
      (∑ j ∈ s.insertNone, weight i * weight j * ‖point i - point j‖ ^ 2) =
        -(weight i * ‖point i - p‖ ^ 2) +
          ∑ j ∈ s, weight i * w j * ‖point i - y j‖ ^ 2 := by
    simp [Finset.sum_insertNone, weight, point]
  have hNone :
      (∑ j ∈ s.insertNone, weight none * weight j * ‖point none - point j‖ ^ 2) =
        -(∑ j ∈ s, w j * ‖y j - p‖ ^ 2) := by
    rw [hSplit none]
    simp only [weight, point, Option.elim_none, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, neg_zero, zero_add, neg_mul, one_mul, Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]
  have hSome (i : ι) :
      (∑ j ∈ s.insertNone, weight (some i) * weight j * ‖point (some i) - point j‖ ^ 2) =
        -(w i * ‖y i - p‖ ^ 2) + ∑ j ∈ s, w i * w j * ‖y i - y j‖ ^ 2 := by
    exact hSplit (some i)
  have h := inner_sum_smul_sum_smul_of_sum_eq_zero point hZero point hZero
  rw [hVector, real_inner_self_eq_norm_sq] at h
  simp_rw [← pow_two] at h
  rw [Finset.sum_insertNone, hNone] at h
  simp_rw [hSome, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h
  linarith only [h]

/-- The same identity in a complex space uses the real part of its inner product.

Math Workspace anchor: h-3b4d17f0171f83cf 平方重心恒等式
-/
theorem weighted_norm_sub_sq_eq_barycenter_pairwise_complex
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (w : ι → ℝ) (y : ι → E) (hw : ∑ i ∈ s, w i = 1) (p : E) :
    (∑ i ∈ s, w i * ‖y i - p‖ ^ 2) =
      ‖(∑ i ∈ s, (w i : ℂ) • y i) - p‖ ^ 2 +
        1 / 2 * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖y i - y j‖ ^ 2 := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  exact weighted_norm_sub_sq_eq_barycenter_pairwise s w y hw p

/-- The centered variance is the part that remains after subtracting
the squared distance from the reference point to the barycenter. -/
theorem weighted_norm_sub_sq_eq_barycenter_variance
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (w : ι → ℝ) (y : ι → E) (hw : ∑ i ∈ s, w i = 1) (p : E) :
    let center := ∑ i ∈ s, w i • y i
    (∑ i ∈ s, w i * ‖y i - p‖ ^ 2) =
      ‖center - p‖ ^ 2 + ∑ i ∈ s, w i * ‖y i - center‖ ^ 2 := by
  let center := ∑ i ∈ s, w i • y i
  have hCenter := weighted_norm_sub_sq_eq_barycenter_pairwise s w y hw center
  change (∑ i ∈ s, w i * ‖y i - p‖ ^ 2) =
      ‖center - p‖ ^ 2 + ∑ i ∈ s, w i * ‖y i - center‖ ^ 2
  change _ = ‖center - center‖ ^ 2 + _ at hCenter
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hCenter
  rw [hCenter]
  exact weighted_norm_sub_sq_eq_barycenter_pairwise s w y hw p

/-- At the two equally weighted points 1 and -1 with reference point 0,
the two sides of the unsquared version are respectively 1 and 1/2.

Math Workspace anchor: h-3b4d17f0171f83cf 平方重心恒等式
-/
theorem ordinary_distance_barycenter_counterexample :
    let w : Fin 2 → ℝ := fun _ => 1 / 2
    let y : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    let p : ℝ := 0
    let center := ∑ i, w i • y i
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ center = 0 ∧
      (∑ i, w i * ‖y i - p‖) = 1 ∧
      ‖center - p‖ + 1 / 2 * ∑ i, ∑ j, w i * w j * ‖y i - y j‖ = 1 / 2 := by
  dsimp only
  refine ⟨fun _ => by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Fin.sum_univ_two, smul_eq_mul, Real.norm_eq_abs]

end MathLibrary.Analysis.HilbertBarycenter
