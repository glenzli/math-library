import MathLibrary.MathematicalControl.CausalSmallGain
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sign

/-!
# The exact incremental gain of a scalar system with memory

The causal recurrence expands to a finite convolution. Inputs aligned with the
signs of its coefficients give the partial absolute impulse sums exactly.
-/

namespace MathLibrary.MathematicalControl

open Filter Finset
open scoped BigOperators NNReal Topology

noncomputable section

/-- The scalar state recurrence from zero initial state.
Math Workspace anchor: h-3bc4473e47dd9a36. -/
def scalarMemoryState (a b : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => a * scalarMemoryState a b u k + b * u k

/-- The state equals the finite convolution with the actual impulse coefficients.
Math Workspace anchor: h-3bc4473e47dd9a36. -/
theorem scalar_memory_state_convolution (a b : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    scalarMemoryState a b u k = ∑ j ∈ range k, b * a ^ j * u (k - 1 - j) := by
  induction k with
  | zero => simp [scalarMemoryState]
  | succ k ih =>
    calc
      _ = a * (∑ j ∈ range k, b * a ^ j * u (k - 1 - j)) + b * u k := by rw [scalarMemoryState, ih]
      _ = (∑ j ∈ range k, b * a ^ (j + 1) * u (k.succ - 1 - (j + 1))) +
          b * a ^ 0 * u (k.succ - 1 - 0) := by
        rw [mul_sum]
        congr 1
        · apply sum_congr rfl
          intro j _
          rw [show k.succ - 1 - (j + 1) = k - 1 - j by omega, pow_succ]
          ring
        · simp
      _ = _ := (sum_range_succ' (fun j : ℕ => b * a ^ j * u (k + 1 - 1 - j)) k).symm

/-- The candidate induced gain is the complete sum of absolute impulse coefficients.
Math Workspace anchor: h-3bc4473e47dd9a36. -/
def scalarMemoryGain (a b : ℝ) : ℝ := |b| / (1 - |a|)

/-- The geometric partial sum in the state estimates has its usual closed form.
Math Workspace anchor: h-3bc4473e47dd9a36. -/
theorem scalar_memory_geometric_sum (r : ℝ) (hr : r < 1) (k : ℕ) :
    ∑ j ∈ range k, r ^ j = (1 - r ^ k) / (1 - r) :=
  (eq_div_iff (sub_ne_zero.mpr hr.ne')).2 (geom_sum_mul_neg r k)

private theorem scalar_memory_state_abs_le (a b : ℝ) (ha : |a| < 1)
    (u : BoundedSequence ℝ) (k : ℕ) : |scalarMemoryState a b u k| ≤ scalarMemoryGain a b * ‖u‖ := by
  rw [scalar_memory_state_convolution]
  calc
    _ ≤ ∑ j ∈ range k, |b * a ^ j * u (k - 1 - j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range k, |b| * |a| ^ j * ‖u‖ := by
      apply sum_le_sum
      intro j _
      rw [abs_mul, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm (k - 1 - j)) (by positivity)
    _ = |b| * ((1 - |a| ^ k) / (1 - |a|)) * ‖u‖ := by
      rw [← sum_mul, ← mul_sum, scalar_memory_geometric_sum _ ha]
    _ ≤ |b| * (1 / (1 - |a|)) * ‖u‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          ((div_le_div_iff_of_pos_right (sub_pos.mpr ha)).2 (sub_le_self _ (by positivity))) (abs_nonneg _))
        (norm_nonneg _)
    _ = _ := by simp [scalarMemoryGain, div_eq_mul_inv]

/-- The stable scalar recurrence acts on bounded sequences with the supremum norm.
Math Workspace anchor: h-3bc4473e47dd9a36. -/
def scalarMemoryMap (a b : ℝ) (ha : |a| < 1) (u : BoundedSequence ℝ) : BoundedSequence ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (scalarMemoryState a b u)
    (scalarMemoryGain a b * ‖u‖) fun k => by
      simpa only [Real.norm_eq_abs] using scalar_memory_state_abs_le a b ha u k

/-- The bounded output has the actual recursively defined state at every instant.
Math Workspace anchor: h-3bc4473e47dd9a36. -/
theorem scalar_memory_map_apply (a b : ℝ) (ha : |a| < 1) (u : BoundedSequence ℝ) (k : ℕ) :
    scalarMemoryMap a b ha u k = scalarMemoryState a b u k := rfl

/-- The output supremum norm is bounded by the absolute impulse sum times the input norm.
Math Workspace anchor: h-3bc4473e47dd9a36. -/
theorem scalar_memory_map_norm_le (a b : ℝ) (ha : |a| < 1) (u : BoundedSequence ℝ) :
    ‖scalarMemoryMap a b ha u‖ ≤ scalarMemoryGain a b * ‖u‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro k
  simpa only [scalar_memory_map_apply, Real.norm_eq_abs] using scalar_memory_state_abs_le a b ha u k

private theorem scalar_memory_state_sub (a b : ℝ) (u v : ℕ → ℝ) (k : ℕ) :
    scalarMemoryState a b (fun j => u j - v j) k = scalarMemoryState a b u k - scalarMemoryState a b v k := by
  induction k with
  | zero => simp [scalarMemoryState]
  | succ k ih => simp only [scalarMemoryState, ih]; ring

/-- Subtracting two outputs is the same as applying the recurrence to the input difference.
Math Workspace anchor: h-3bc4473e47dd9a36. -/
theorem scalar_memory_map_sub (a b : ℝ) (ha : |a| < 1) (u v : BoundedSequence ℝ) :
    scalarMemoryMap a b ha (u - v) = scalarMemoryMap a b ha u - scalarMemoryMap a b ha v := by
  ext k
  exact scalar_memory_state_sub a b u v k

/-- The scalar recurrence depends only on the input prefix.
Math Workspace anchor: h-3bc4473e47dd9a36. -/
theorem scalar_memory_map_causal (a b : ℝ) (ha : |a| < 1) : CausalSequenceMap (scalarMemoryMap a b ha) := by
  intro k u v huv j hj
  simp only [scalar_memory_map_apply]
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [scalarMemoryState, ih (by omega), huv j (by omega)]

private theorem scalar_memory_abs_sign_le (z : ℝ) : |Real.sign z| ≤ 1 := by
  rcases Real.sign_apply_eq z with h | h | h <;> rw [h] <;> norm_num

private theorem scalar_memory_mul_sign_eq_abs (z : ℝ) : z * Real.sign z = |z| := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp
  · simp [Real.sign_of_pos h, abs_of_pos h]

/-- The input aligns all coefficients contributing to a prescribed sample and is zero afterwards.
Math Workspace anchor: h-3bc4473e47dd9a36. -/
def scalarMemoryAlignedInput (a b : ℝ) (k : ℕ) : BoundedSequence ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i => if i < k then Real.sign (b * a ^ (k - 1 - i)) else 0) 1 (by
      intro i
      by_cases h : i < k
      · simpa only [if_pos h, Real.norm_eq_abs] using scalar_memory_abs_sign_le (b * a ^ (k - 1 - i))
      · simp [h])

/-- The sign-aligned input is in the closed unit ball.
Math Workspace anchor: h-3bc4473e47dd9a36. -/
theorem scalar_memory_aligned_norm_le (a b : ℝ) (k : ℕ) : ‖scalarMemoryAlignedInput a b k‖ ≤ 1 := by
  unfold scalarMemoryAlignedInput
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _

/-- At the prescribed time the sign-aligned input attains the partial absolute impulse sum.
Math Workspace anchor: h-3bc4473e47dd9a36. -/
theorem scalar_memory_aligned_response (a b : ℝ) (ha : |a| < 1) (k : ℕ) :
    scalarMemoryMap a b ha (scalarMemoryAlignedInput a b k) k = |b| * ∑ j ∈ range k, |a| ^ j := by
  rw [scalar_memory_map_apply, scalar_memory_state_convolution, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hi : k - 1 - j < k := by omega
  have hindex : k - 1 - (k - 1 - j) = j := by omega
  change b * a ^ j * (if k - 1 - j < k then Real.sign (b * a ^ (k - 1 - (k - 1 - j))) else 0) = _
  rw [if_pos hi, hindex, scalar_memory_mul_sign_eq_abs, abs_mul, abs_pow]

/-- The partial absolute impulse sums converge to the exact gain.
Math Workspace anchor: h-3bc4473e47dd9a36. -/
theorem scalar_memory_gain_limit (a b : ℝ) (ha : |a| < 1) :
    Tendsto (fun k : ℕ => |b| * ∑ j ∈ range k, |a| ^ j) atTop (𝓝 (scalarMemoryGain a b)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg a) ha
  simpa only [scalar_memory_geometric_sum _ ha, scalarMemoryGain, sub_zero, one_div, div_eq_mul_inv, one_mul] using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub h).div_const (1 - |a|)).const_mul |b|

/-- The absolute impulse sum is the least incremental gain, including the zero-gain case.
Math Workspace anchor: h-3bc4473e47dd9a36. -/
theorem scalar_memory_incremental_gain_iff (a b : ℝ) (ha : |a| < 1) (γ : ℝ) :
    (∀ u v, ‖scalarMemoryMap a b ha u - scalarMemoryMap a b ha v‖ ≤ γ * ‖u - v‖) ↔
      scalarMemoryGain a b ≤ γ := by
  constructor
  · intro h
    have hγ : 0 ≤ γ := by
      have hnonneg := (norm_nonneg _).trans (h (BoundedContinuousFunction.const ℕ 1) 0)
      simpa only [sub_zero, BoundedContinuousFunction.norm_const_eq, norm_one, mul_one] using hnonneg
    have hzero : scalarMemoryMap a b ha 0 = 0 := norm_le_zero_iff.mp (by
      simpa only [norm_zero, mul_zero] using scalar_memory_map_norm_le a b ha 0)
    apply le_of_tendsto' (scalar_memory_gain_limit a b ha)
    intro k
    let u := scalarMemoryAlignedInput a b k
    let y := scalarMemoryMap a b ha u
    have hb : ‖y‖ ≤ γ * ‖u‖ := by simpa only [hzero, sub_zero] using h u 0
    calc
      _ = y k := (scalar_memory_aligned_response a b ha k).symm
      _ ≤ ‖y‖ := BoundedContinuousFunction.apply_le_norm y k
      _ ≤ γ * ‖u‖ := hb
      _ ≤ γ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (scalar_memory_aligned_norm_le a b k) hγ
  · intro h u v
    rw [← scalar_memory_map_sub]
    exact (scalar_memory_map_norm_le a b ha (u - v)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

end

end MathLibrary.MathematicalControl
