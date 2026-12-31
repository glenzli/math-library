import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Arithmetic and harmonic averages of any finite laminate -/

set_option autoImplicit false

open scoped BigOperators

namespace MathLibrary.MathematicalHomogenization

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Conductivity normal to a stack with thickness fractions `p`. -/
def weightedLayerHarmonic (p a : ι → ℝ) : ℝ :=
  (∑ i, p i / a i)⁻¹

/-- Conductivity tangent to the same stack. -/
def weightedLayerArithmetic (p a : ι → ℝ) : ℝ :=
  ∑ i, p i * a i

/-- Exercise 1.2. Permuting layers preserves the normal conductivity. The
arithmetic and harmonic readouts agree exactly on constant positive support.
Math Workspace anchor: h-accfa49bd0331856 -/
theorem finite_layer_means (p a : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i, 0 < a i) (hsum : ∑ i, p i = 1) :
    let H := weightedLayerHarmonic p a
    let M := weightedLayerArithmetic p a
    (∀ e : Equiv.Perm ι, weightedLayerHarmonic (p ∘ e) (a ∘ e) = H) ∧
    H ≤ M ∧ (H = M ↔ ∀ i j, 0 < p i → 0 < p j → a i = a j) := by
  classical
  let R := ∑ i, p i / a i
  let H := weightedLayerHarmonic p a
  let M := weightedLayerArithmetic p a
  change (∀ e : Equiv.Perm ι, weightedLayerHarmonic (p ∘ e) (a ∘ e) = H) ∧
    H ≤ M ∧ (H = M ↔ ∀ i j, 0 < p i → 0 < p j → a i = a j)
  have hexists : ∃ i, 0 < p i := by
    by_contra! hn
    have hz (i : ι) : p i = 0 := le_antisymm (hn i) (hp i)
    simp [hz] at hsum
  obtain ⟨k, hk⟩ := hexists
  have hR : 0 < R := Finset.sum_pos'
    (fun i _ => div_nonneg (hp i) (ha i).le) ⟨k, Finset.mem_univ k, div_pos hk (ha k)⟩
  have hHR : H * R = 1 := inv_mul_cancel₀ (ne_of_gt hR)
  have hnonneg (i : ι) : 0 ≤ p i * ((a i - H) ^ 2 / a i) :=
    mul_nonneg (hp i) (div_nonneg (sq_nonneg _) (ha i).le)
  have hlocal (i : ι) :
      p i * ((a i - H) ^ 2 / a i) =
        p i * a i - (2 * H) * p i + H ^ 2 * (p i / a i) := by
    field_simp [ne_of_gt (ha i)]
    ring
  have hgap : ∑ i, p i * ((a i - H) ^ 2 / a i) = M - H := by
    simp_rw [hlocal, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    change M - (2 * H) * 1 + H ^ 2 * R = _
    rw [show H ^ 2 * R = H * (H * R) by ring, hHR]
    ring
  have hle : H ≤ M := by
    apply sub_nonneg.mp
    rw [← hgap]
    exact Finset.sum_nonneg (fun i _ => hnonneg i)
  refine ⟨?_, hle, ?_⟩
  · intro e
    change (∑ i, p (e i) / a (e i))⁻¹ = (∑ i, p i / a i)⁻¹
    exact congrArg (fun x : ℝ => x⁻¹) (Equiv.sum_comp e (fun i => p i / a i))
  · constructor
    · intro heq
      have hzsum : ∑ i, p i * ((a i - H) ^ 2 / a i) = 0 := by
        rw [hgap, heq, sub_self]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp hzsum
      have hval (i : ι) (hi : 0 < p i) : a i = H := by
        have hdiv := (mul_eq_zero.mp (hz i (Finset.mem_univ i))).resolve_left (ne_of_gt hi)
        have hsq := (div_eq_zero_iff.mp hdiv).resolve_right (ne_of_gt (ha i))
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
      intro i j hi hj
      exact (hval i hi).trans (hval j hj).symm
    · intro heq
      have hterm (i : ι) : p i / a i = p i / a k := by
        rcases (hp i).eq_or_lt with hzero | hpos
        · simp [← hzero]
        · rw [heq i k hpos hk]
      have hRspec : R = 1 / a k := by
        unfold R
        simp_rw [hterm, ← Finset.sum_div, hsum]
      have hHspec : H = a k := by
        change R⁻¹ = _
        rw [hRspec, one_div, inv_inv]
      symm
      apply sub_eq_zero.mp
      rw [← hgap]
      apply Finset.sum_eq_zero
      intro i _
      rcases (hp i).eq_or_lt with hzero | hpos
      · simp [← hzero]
      · rw [heq i k hpos hk, hHspec]
        simp

end

end MathLibrary.MathematicalHomogenization
