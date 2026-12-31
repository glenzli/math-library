import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.TightCutCoupling

variable {I J E : Type*} [DecidableEq E]

/-- The total weight of choices carrying a fixed crossing-edge label. -/
def marginal [Fintype I] (weight : I → ℝ) (label : I → E) (edge : E) : ℝ :=
  ∑ i, if label i = edge then weight i else 0

/-- Equation (16.2), coupling two choices that use the same positive-weight crossing edge. -/
noncomputable def gluedWeight (a : I → ℝ) (b : J → ℝ) (left : I → E) (right : J → E)
    (p : E → ℝ) (i : I) (j : J) : ℝ :=
  if left i = right j ∧ 0 < p (left i) then a i * b j / p (left i) else 0

theorem gluedWeight_nonneg {a : I → ℝ} {b : J → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (left : I → E) (right : J → E) (p : E → ℝ) (i : I) (j : J) :
    0 ≤ gluedWeight a b left right p i j := by
  unfold gluedWeight
  split
  · next h => exact div_nonneg (mul_nonneg (ha i) (hb j)) h.2.le
  · exact le_rfl

theorem label_eq_of_gluedWeight_pos {a : I → ℝ} {b : J → ℝ} {left : I → E} {right : J → E}
    {p : E → ℝ} {i : I} {j : J} (h : 0 < gluedWeight a b left right p i j) : left i = right j := by
  by_contra hn
  simp [gluedWeight, hn] at h

theorem gluedWeight_swap (a : I → ℝ) (b : J → ℝ) (left : I → E) (right : J → E)
    (p : E → ℝ) (i : I) (j : J) : gluedWeight a b left right p i j = gluedWeight b a right left p j i := by
  by_cases h : left i = right j
  · simp [gluedWeight, h, mul_comm]
  · simp [gluedWeight, h, Ne.symm h]

section Marginals

variable [Fintype I] [Fintype J]

/-- The glued weights retain all original left weights, including labels with zero marginal weight. -/
theorem sum_gluedWeight_right (a : I → ℝ) (b : J → ℝ) (left : I → E) (right : J → E) (p : E → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hleft : ∀ e, marginal a left e = p e) (hright : ∀ e, marginal b right e = p e)
    (i : I) : (∑ j, gluedWeight a b left right p i j) = a i := by
  by_cases h : 0 < p (left i)
  · have hterm (j : J) : gluedWeight a b left right p i j =
        a i / p (left i) * (if right j = left i then b j else 0) := by
      by_cases he : left i = right j
      · rw [gluedWeight, if_pos ⟨he, h⟩, if_pos he.symm, div_mul_eq_mul_div]
      · simp [gluedWeight, he, Ne.symm he]
    calc
      _ = a i / p (left i) * marginal b right (left i) := by
        simp only [hterm, marginal, Finset.mul_sum]
      _ = _ := by rw [hright, div_mul_cancel₀ _ h.ne']
  · have hle : a i ≤ marginal a left (left i) := by
      simpa [marginal] using Finset.single_le_sum
        (f := fun k => if left k = left i then a k else 0)
        (fun k _ => by
          change 0 ≤ if left k = left i then a k else 0
          split
          · exact ha k
          · exact le_rfl) (Finset.mem_univ i)
    have hzero : a i = 0 := by linarith [hleft (left i), ha i]
    simp [gluedWeight, h, hzero]

/-- The glued weights retain all original right weights. -/
theorem sum_gluedWeight_left (a : I → ℝ) (b : J → ℝ) (left : I → E) (right : J → E) (p : E → ℝ)
    (hb : ∀ j, 0 ≤ b j) (hleft : ∀ e, marginal a left e = p e) (hright : ∀ e, marginal b right e = p e)
    (j : J) : (∑ i, gluedWeight a b left right p i j) = b j := by
  simp_rw [gluedWeight_swap a b left right p]
  exact sum_gluedWeight_right b a right left p hb hright hleft j

/-- Coupling normalized weights leaves their total weight equal to one. -/
theorem sum_gluedWeight_eq_one (a : I → ℝ) (b : J → ℝ) (left : I → E) (right : J → E) (p : E → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hleft : ∀ e, marginal a left e = p e) (hright : ∀ e, marginal b right e = p e)
    (hsum : ∑ i, a i = 1) : (∑ i, ∑ j, gluedWeight a b left right p i j) = 1 := by
  simp_rw [sum_gluedWeight_right a b left right p ha hleft hright]
  exact hsum

/-- The shared crossing-edge label also retains its original total weight.

Math Workspace anchor: h-1f0277abded95807 -/
theorem gluedWeight_label_mass (a : I → ℝ) (b : J → ℝ) (left : I → E) (right : J → E) (p : E → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hleft : ∀ e, marginal a left e = p e) (hright : ∀ e, marginal b right e = p e)
    (e : E) : (∑ i, ∑ j, if left i = e then gluedWeight a b left right p i j else 0) = p e := by
  rw [← hleft]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : left i = e
  · simp [h, sum_gluedWeight_right a b left right p ha hleft hright]
  · simp [h]

/-- Averaging a statistic of the left choice ignores the matching right choice. -/
theorem gluedWeight_left_statistic (a : I → ℝ) (b : J → ℝ) (left : I → E) (right : J → E) (p : E → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hleft : ∀ e, marginal a left e = p e) (hright : ∀ e, marginal b right e = p e)
    (f : I → ℝ) :
    (∑ i, ∑ j, gluedWeight a b left right p i j * f i) = ∑ i, a i * f i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, sum_gluedWeight_right a b left right p ha hleft hright]

end Marginals

end MathLibrary.NetworkFlow.TightCutCoupling
