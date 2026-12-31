import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The causal small-gain theorem for bounded sequences

Bounded sequences are bounded continuous functions on discrete natural time. The
complete supremum metric gives the fixed point, and coordinate evaluation transfers
causality from its iterates to the limit.
-/

namespace MathLibrary.MathematicalControl

open Filter Function
open scoped NNReal Topology

noncomputable section

/-- Bounded signals indexed by nonnegative integer time, with the supremum norm.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
abbrev BoundedSequence (E : Type*) [NormedAddCommGroup E] := BoundedContinuousFunction ℕ E

variable {E : Type*} [NormedAddCommGroup E]

/-- Agreement through time k includes time k.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
def SequencePrefixEq (k : ℕ) (u v : BoundedSequence E) : Prop := ∀ j ≤ k, u j = v j

/-- A causal map preserves agreement on every initial segment.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
def CausalSequenceMap (G : BoundedSequence E → BoundedSequence E) : Prop :=
  ∀ k u v, SequencePrefixEq k u v → SequencePrefixEq k (G u) (G v)

/-- A Lipschitz constant is exactly an incremental gain in the supremum norm.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
theorem bounded_sequence_incremental_gain_iff (G : BoundedSequence E → BoundedSequence E) (γ : ℝ≥0) :
    LipschitzWith γ G ↔ ∀ u v, ‖G u - G v‖ ≤ (γ : ℝ) * ‖u - v‖ :=
  lipschitzWith_iff_norm_sub_le

/-- The two feedback equations with independent external inputs.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
def IsBoundedFeedbackSolution (G₁ G₂ : BoundedSequence E → BoundedSequence E) (d₁ d₂ : BoundedSequence E)
    (y : BoundedSequence E × BoundedSequence E) : Prop :=
  y.1 = G₁ (d₁ + y.2) ∧ y.2 = G₂ (d₂ + y.1)

/-- Substitution reduces the first feedback output to a fixed point of this map.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
def feedbackFirstMap (G₁ G₂ : BoundedSequence E → BoundedSequence E) (d₁ d₂ z : BoundedSequence E) :
    BoundedSequence E := G₁ (d₁ + G₂ (d₂ + z))

private theorem feedback_translate_gain (d : BoundedSequence E) :
    LipschitzWith 1 (fun z : BoundedSequence E => d + z) :=
  LipschitzWith.of_dist_le_mul fun _ _ => by simp [dist_eq_norm]

/-- The substituted map has gain at most the product of the two incremental gains.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
theorem feedback_first_gain (G₁ G₂ : BoundedSequence E → BoundedSequence E) {γ₁ γ₂ : ℝ≥0}
    (h₁ : LipschitzWith γ₁ G₁) (h₂ : LipschitzWith γ₂ G₂) (d₁ d₂ : BoundedSequence E) :
    LipschitzWith (γ₁ * γ₂) (feedbackFirstMap G₁ G₂ d₁ d₂) := by
  simpa only [feedbackFirstMap, Function.comp_def, one_mul, mul_one] using
    h₁.comp ((feedback_translate_gain d₁).comp (h₂.comp (feedback_translate_gain d₂)))

/-- Starting from zero, successive iterates have geometrically decreasing differences.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
theorem small_gain_feedback_iteration_bound (G₁ G₂ : BoundedSequence E → BoundedSequence E)
    {γ₁ γ₂ : ℝ≥0} (h₁ : LipschitzWith γ₁ G₁) (h₂ : LipschitzWith γ₂ G₂)
    (d₁ d₂ : BoundedSequence E) (j : ℕ) :
    let f := feedbackFirstMap G₁ G₂ d₁ d₂
    ‖(f^[j]) 0 - (f^[j + 1]) 0‖ ≤ ‖f 0‖ * ((γ₁ : ℝ) * γ₂) ^ j := by
  simpa only [dist_eq_norm, zero_sub, norm_neg, NNReal.coe_mul] using
    (feedback_first_gain G₁ G₂ h₁ h₂ d₁ d₂).dist_iterate_succ_le_geometric 0 j

private theorem feedback_first_fixed (G₁ G₂ : BoundedSequence E → BoundedSequence E)
    (d₁ d₂ : BoundedSequence E) {y : BoundedSequence E × BoundedSequence E}
    (hy : IsBoundedFeedbackSolution G₁ G₂ d₁ d₂ y) : IsFixedPt (feedbackFirstMap G₁ G₂ d₁ d₂) y.1 := by
  change G₁ (d₁ + G₂ (d₂ + y.1)) = y.1
  rw [← hy.2, ← hy.1]

/-- The product condition gives existence and uniqueness of the complete pair of bounded outputs.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
theorem small_gain_feedback_existsUnique [CompleteSpace E] (G₁ G₂ : BoundedSequence E → BoundedSequence E)
    {γ₁ γ₂ : ℝ≥0} (h₁ : LipschitzWith γ₁ G₁) (h₂ : LipschitzWith γ₂ G₂) (hq : γ₁ * γ₂ < 1)
    (d₁ d₂ : BoundedSequence E) : ∃! y, IsBoundedFeedbackSolution G₁ G₂ d₁ d₂ y := by
  let f := feedbackFirstMap G₁ G₂ d₁ d₂
  have hf : ContractingWith (γ₁ * γ₂) f := ⟨hq, feedback_first_gain G₁ G₂ h₁ h₂ d₁ d₂⟩
  let first := ContractingWith.fixedPoint f hf
  let second := G₂ (d₂ + first)
  refine ⟨(first, second), ⟨hf.fixedPoint_isFixedPt.eq.symm, rfl⟩, ?_⟩
  intro y hy
  have hy₁ : y.1 = first := hf.fixedPoint_unique (feedback_first_fixed G₁ G₂ d₁ d₂ hy)
  refine Prod.ext hy₁ ?_
  change y.2 = G₂ (d₂ + first)
  exact hy.2.trans (congrArg (fun z => G₂ (d₂ + z)) hy₁)

private theorem sequencePrefixEq_add {k : ℕ} {u v s t : BoundedSequence E}
    (hu : SequencePrefixEq k u v) (hs : SequencePrefixEq k s t) : SequencePrefixEq k (u + s) (v + t) := by
  intro j hj
  simp only [BoundedContinuousFunction.add_apply, hu j hj, hs j hj]

/-- If the inputs agree through time k, both solutions agree through that time.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
theorem small_gain_feedback_causal [CompleteSpace E] (G₁ G₂ : BoundedSequence E → BoundedSequence E)
    {γ₁ γ₂ : ℝ≥0} (h₁ : LipschitzWith γ₁ G₁) (h₂ : LipschitzWith γ₂ G₂) (hq : γ₁ * γ₂ < 1)
    (hc₁ : CausalSequenceMap G₁) (hc₂ : CausalSequenceMap G₂) (k : ℕ)
    (d₁ d₂ r₁ r₂ : BoundedSequence E) (hd₁ : SequencePrefixEq k d₁ r₁) (hd₂ : SequencePrefixEq k d₂ r₂)
    {y z : BoundedSequence E × BoundedSequence E}
    (hy : IsBoundedFeedbackSolution G₁ G₂ d₁ d₂ y) (hz : IsBoundedFeedbackSolution G₁ G₂ r₁ r₂ z) :
    SequencePrefixEq k y.1 z.1 ∧ SequencePrefixEq k y.2 z.2 := by
  let f := feedbackFirstMap G₁ G₂ d₁ d₂
  let g := feedbackFirstMap G₁ G₂ r₁ r₂
  have hf : ContractingWith (γ₁ * γ₂) f := ⟨hq, feedback_first_gain G₁ G₂ h₁ h₂ d₁ d₂⟩
  have hg : ContractingWith (γ₁ * γ₂) g := ⟨hq, feedback_first_gain G₁ G₂ h₁ h₂ r₁ r₂⟩
  have hIter (i : ℕ) : SequencePrefixEq k ((f^[i]) 0) ((g^[i]) 0) := by
    induction i with
    | zero => intro j _; rfl
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact hc₁ k _ _ (sequencePrefixEq_add hd₁ (hc₂ k _ _ (sequencePrefixEq_add hd₂ ih)))
  have htendF := hf.tendsto_iterate_fixedPoint (0 : BoundedSequence E)
  have htendG := hg.tendsto_iterate_fixedPoint (0 : BoundedSequence E)
  rw [← hf.fixedPoint_unique (feedback_first_fixed G₁ G₂ d₁ d₂ hy)] at htendF
  rw [← hg.fixedPoint_unique (feedback_first_fixed G₁ G₂ r₁ r₂ hz)] at htendG
  have hfirst : SequencePrefixEq k y.1 z.1 := by
    intro j hj
    have hc : Continuous (fun u : BoundedSequence E => u j) :=
      (BoundedContinuousFunction.lipschitz_eval_const j).continuous
    have hleft := (hc.tendsto y.1).comp htendF
    have hright := (hc.tendsto z.1).comp htendG
    exact tendsto_nhds_unique hleft (hright.congr' (Eventually.of_forall fun i => (hIter i j hj).symm))
  refine ⟨hfirst, ?_⟩
  rw [hy.2, hz.2]
  exact hc₂ k _ _ (sequencePrefixEq_add hd₂ hfirst)

private theorem feedback_difference_step (G : BoundedSequence E → BoundedSequence E) {γ : ℝ≥0}
    (hG : LipschitzWith γ G) (d r y z : BoundedSequence E) :
    ‖G (d + y) - G (r + z)‖ ≤ (γ : ℝ) * (‖d - r‖ + ‖y - z‖) := by
  have h := (bounded_sequence_incremental_gain_iff G γ).mp hG (d + y) (r + z)
  rw [show d + y - (r + z) = (d - r) + (y - z) by abel] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) γ.coe_nonneg)

/-- The two feedback output differences satisfy the exact separate disturbance bounds (9.2).
Math Workspace anchor: h-57b01b1a469cbb8a. -/
theorem small_gain_feedback_difference_bounds (G₁ G₂ : BoundedSequence E → BoundedSequence E)
    {γ₁ γ₂ : ℝ≥0} (h₁ : LipschitzWith γ₁ G₁) (h₂ : LipschitzWith γ₂ G₂) (hq : γ₁ * γ₂ < 1)
    (d₁ d₂ r₁ r₂ : BoundedSequence E) {y z : BoundedSequence E × BoundedSequence E}
    (hy : IsBoundedFeedbackSolution G₁ G₂ d₁ d₂ y) (hz : IsBoundedFeedbackSolution G₁ G₂ r₁ r₂ z) :
    ‖y.1 - z.1‖ ≤ ((γ₁ : ℝ) * ‖d₁ - r₁‖ + (γ₁ : ℝ) * γ₂ * ‖d₂ - r₂‖) / (1 - (γ₁ : ℝ) * γ₂) ∧
    ‖y.2 - z.2‖ ≤ ((γ₂ : ℝ) * ‖d₂ - r₂‖ + (γ₁ : ℝ) * γ₂ * ‖d₁ - r₁‖) / (1 - (γ₁ : ℝ) * γ₂) := by
  have hqr : (γ₁ : ℝ) * γ₂ < 1 := by exact_mod_cast hq
  have hp := sub_pos.mpr hqr
  have hfirst : ‖y.1 - z.1‖ ≤ (γ₁ : ℝ) * (‖d₁ - r₁‖ + ‖y.2 - z.2‖) := by
    rw [hy.1, hz.1]
    exact feedback_difference_step G₁ h₁ d₁ r₁ y.2 z.2
  have hsecond : ‖y.2 - z.2‖ ≤ (γ₂ : ℝ) * (‖d₂ - r₂‖ + ‖y.1 - z.1‖) := by
    rw [hy.2, hz.2]
    exact feedback_difference_step G₂ h₂ d₂ r₂ y.1 z.1
  constructor
  · apply (le_div_iff₀ hp).2
    nlinarith only [hfirst, mul_le_mul_of_nonneg_left hsecond γ₁.coe_nonneg]
  · apply (le_div_iff₀ hp).2
    nlinarith only [hsecond, mul_le_mul_of_nonneg_left hfirst γ₂.coe_nonneg]

/-- For zero-preserving maps the difference estimates give amplitude bounds relative to zero.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
theorem small_gain_feedback_amplitude_bounds (G₁ G₂ : BoundedSequence E → BoundedSequence E)
    {γ₁ γ₂ : ℝ≥0} (h₁ : LipschitzWith γ₁ G₁) (h₂ : LipschitzWith γ₂ G₂) (hq : γ₁ * γ₂ < 1)
    (hzero₁ : G₁ 0 = 0) (hzero₂ : G₂ 0 = 0) (d₁ d₂ : BoundedSequence E)
    {y : BoundedSequence E × BoundedSequence E} (hy : IsBoundedFeedbackSolution G₁ G₂ d₁ d₂ y) :
    ‖y.1‖ ≤ ((γ₁ : ℝ) * ‖d₁‖ + (γ₁ : ℝ) * γ₂ * ‖d₂‖) / (1 - (γ₁ : ℝ) * γ₂) ∧
    ‖y.2‖ ≤ ((γ₂ : ℝ) * ‖d₂‖ + (γ₁ : ℝ) * γ₂ * ‖d₁‖) / (1 - (γ₁ : ℝ) * γ₂) := by
  have hz : IsBoundedFeedbackSolution G₁ G₂ 0 0 (0, 0) := by
    simp [IsBoundedFeedbackSolution, hzero₁, hzero₂]
  simpa only [sub_zero] using small_gain_feedback_difference_bounds G₁ G₂ h₁ h₂ hq d₁ d₂ 0 0 hy hz

/-- Keep the initial segment and pad all later entries by zero.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
def boundedSequencePrefixZero (k : ℕ) (u : BoundedSequence E) : BoundedSequence E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun j => if j ≤ k then u j else 0) ‖u‖ (by
    intro j
    by_cases hj : j ≤ k
    · simpa only [if_pos hj] using BoundedContinuousFunction.norm_coe_le_norm u j
    · simp [hj])

/-- The zero-padded signal agrees pointwise with its defining initial segment.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
theorem bounded_sequence_prefix_zero_apply (k j : ℕ) (u : BoundedSequence E) :
    boundedSequencePrefixZero k u j = if j ≤ k then u j else 0 := rfl

private theorem prefix_zero_eq (k : ℕ) {u v : BoundedSequence E} (h : SequencePrefixEq k u v) :
    boundedSequencePrefixZero k u = boundedSequencePrefixZero k v := by
  ext j
  by_cases hj : j ≤ k
  · simpa only [bounded_sequence_prefix_zero_apply, if_pos hj] using h j hj
  · simp only [bounded_sequence_prefix_zero_apply, if_neg hj]

private theorem prefix_zero_agrees (k : ℕ) (u : BoundedSequence E) : SequencePrefixEq k u (boundedSequencePrefixZero k u) := by
  intro j hj
  simp only [bounded_sequence_prefix_zero_apply, if_pos hj]

/-- Zero-padding a finite prefix is nonexpansive in the supremum metric.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
theorem bounded_sequence_prefix_zero_gain (k : ℕ) :
    LipschitzWith 1 (boundedSequencePrefixZero (E := E) k) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  simp only [NNReal.coe_one, one_mul]
  refine BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr fun j => ?_
  by_cases hj : j ≤ k
  · simpa only [bounded_sequence_prefix_zero_apply, if_pos hj] using
      (BoundedContinuousFunction.dist_coe_le_dist (f := u) (g := v) j)
  · simp [bounded_sequence_prefix_zero_apply, hj]

/-- An arbitrary finite set of initial inputs defines a bounded signal by zero padding.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
def boundedSequenceFromPrefix {k : ℕ} (u : Fin (k + 1) → E) : BoundedSequence E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun j => if h : j ≤ k then u ⟨j, Nat.lt_succ_of_le h⟩ else 0) ‖u‖ (by
      intro j
      by_cases hj : j ≤ k
      · simpa only [dif_pos hj] using norm_le_pi_norm u ⟨j, Nat.lt_succ_of_le hj⟩
      · simp [hj])

/-- The zero-padded input restricts to the originally specified finite vector.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
theorem bounded_sequence_from_prefix_apply {k : ℕ} (u : Fin (k + 1) → E) (j : Fin (k + 1)) :
    boundedSequenceFromPrefix u j = u j := by
  change (if h : (j : ℕ) ≤ k then u ⟨j, Nat.lt_succ_of_le h⟩ else 0) = u j
  rw [dif_pos (Nat.le_of_lt_succ j.isLt)]

/-- The finite prefix equations, represented by zero-padding, have a unique solution.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
theorem small_gain_truncated_existsUnique [CompleteSpace E] (G₁ G₂ : BoundedSequence E → BoundedSequence E)
    {γ₁ γ₂ : ℝ≥0} (h₁ : LipschitzWith γ₁ G₁) (h₂ : LipschitzWith γ₂ G₂) (hq : γ₁ * γ₂ < 1)
    (k : ℕ) (d₁ d₂ : BoundedSequence E) :
    ∃! y, IsBoundedFeedbackSolution ((boundedSequencePrefixZero k) ∘ G₁) ((boundedSequencePrefixZero k) ∘ G₂)
      (boundedSequencePrefixZero k d₁) (boundedSequencePrefixZero k d₂) y := by
  have hT := bounded_sequence_prefix_zero_gain (E := E) k
  exact small_gain_feedback_existsUnique _ _ (by simpa only [one_mul] using hT.comp h₁)
    (by simpa only [one_mul] using hT.comp h₂) hq _ _

/-- The truncated equations can be solved from finite inputs alone.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
theorem small_gain_finite_input_existsUnique [CompleteSpace E] (G₁ G₂ : BoundedSequence E → BoundedSequence E)
    {γ₁ γ₂ : ℝ≥0} (h₁ : LipschitzWith γ₁ G₁) (h₂ : LipschitzWith γ₂ G₂) (hq : γ₁ * γ₂ < 1)
    (k : ℕ) (d₁ d₂ : Fin (k + 1) → E) :
    ∃! y, IsBoundedFeedbackSolution ((boundedSequencePrefixZero k) ∘ G₁) ((boundedSequencePrefixZero k) ∘ G₂)
      (boundedSequenceFromPrefix d₁) (boundedSequenceFromPrefix d₂) y := by
  have hzero (d : Fin (k + 1) → E) :
      boundedSequencePrefixZero k (boundedSequenceFromPrefix d) = boundedSequenceFromPrefix d := by
    ext j
    rw [bounded_sequence_prefix_zero_apply]
    by_cases hj : j ≤ k
    · rw [if_pos hj]
    · rw [if_neg hj]
      change 0 = (if h : j ≤ k then d ⟨j, Nat.lt_succ_of_le h⟩ else 0)
      rw [dif_neg hj]
  simpa only [hzero] using small_gain_truncated_existsUnique G₁ G₂ h₁ h₂ hq k
    (boundedSequenceFromPrefix d₁) (boundedSequenceFromPrefix d₂)

/-- Restricting a full solution and padding it by zero gives a solution of the truncated equations.
Math Workspace anchor: h-57b01b1a469cbb8a. -/
theorem small_gain_prefix_is_truncated_solution (G₁ G₂ : BoundedSequence E → BoundedSequence E)
    (hc₁ : CausalSequenceMap G₁) (hc₂ : CausalSequenceMap G₂) (k : ℕ) (d₁ d₂ : BoundedSequence E)
    {y : BoundedSequence E × BoundedSequence E} (hy : IsBoundedFeedbackSolution G₁ G₂ d₁ d₂ y) :
    IsBoundedFeedbackSolution ((boundedSequencePrefixZero k) ∘ G₁) ((boundedSequencePrefixZero k) ∘ G₂)
      (boundedSequencePrefixZero k d₁) (boundedSequencePrefixZero k d₂)
      (boundedSequencePrefixZero k y.1, boundedSequencePrefixZero k y.2) := by
  constructor
  · change boundedSequencePrefixZero k y.1 =
      boundedSequencePrefixZero k (G₁ (boundedSequencePrefixZero k d₁ + boundedSequencePrefixZero k y.2))
    rw [hy.1]
    exact prefix_zero_eq k (hc₁ k _ _ (sequencePrefixEq_add (prefix_zero_agrees k d₁) (prefix_zero_agrees k y.2)))
  · change boundedSequencePrefixZero k y.2 =
      boundedSequencePrefixZero k (G₂ (boundedSequencePrefixZero k d₂ + boundedSequencePrefixZero k y.1))
    rw [hy.2]
    exact prefix_zero_eq k (hc₂ k _ _ (sequencePrefixEq_add (prefix_zero_agrees k d₂) (prefix_zero_agrees k y.1)))

end

end MathLibrary.MathematicalControl
