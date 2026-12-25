import MathLibrary.InformationTheory.FiniteLogSum
import MathLibrary.InformationTheory.FiniteChannel

/-! Relative-entropy contraction for a common finite stochastic channel. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal Classical

noncomputable section

variable {α β : Type*}

/-- A common transition preserves containment of the first PMF's support in the second one's. -/
theorem channel_support_mono (p q : PMF α) (W : α → PMF β) (h : p.support ⊆ q.support) :
    (p.bind W).support ⊆ (q.bind W).support := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := (PMF.mem_support_bind_iff p W y).1 hy
  exact (PMF.mem_support_bind_iff q W y).2 ⟨x, h hx, hxy⟩

private def columnWeight (p : PMF α) (W : α → PMF β) (y : β) (x : α) : ℝ≥0 :=
  (p x).toNNReal * (W x y).toNNReal

private theorem columnWeight_zero_iff (p : PMF α) (W : α → PMF β) (y : β) (x : α) :
    columnWeight p W y x = 0 ↔ p x * W x y = 0 := by
  rw [columnWeight, ← ENNReal.toNNReal_mul, ENNReal.toNNReal_eq_zero_iff,
    or_iff_left (ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y))]

private theorem columnWeight_support (p q : PMF α) (W : α → PMF β) (h : p.support ⊆ q.support)
    (y : β) (x : α) (hx : columnWeight q W y x = 0) : columnWeight p W y x = 0 := by
  rw [columnWeight_zero_iff, mul_eq_zero] at hx ⊢
  rcases hx with hq | hw
  · left
    by_contra hp
    exact (q.mem_support_iff x).1 (h ((p.mem_support_iff x).2 hp)) hq
  · exact Or.inr hw

private theorem columnWeight_sum [Fintype α] (p : PMF α) (W : α → PMF β) (y : β) :
    ∑ x, columnWeight p W y x = (p.bind W y).toNNReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toNNReal_sum]
  · simp only [columnWeight, ENNReal.toNNReal_mul]
  · exact fun x _ => ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y)

private theorem divergence_finite_atom_sum [Fintype α] (p q : PMF α) (h : p.support ⊆ q.support) :
    (klDivergence p q).toReal = ∑ x, relativeEntropyAtomReal (p x).toNNReal (q x).toNNReal := by
  rw [klDivergence_toReal p q h]
  simp only [relativeEntropyAtomReal, Finset.sum_div]
  rfl

private theorem channel_column_term_sum [Fintype α] [Fintype β] (p q : PMF α) (W : α → PMF β)
    (h : p.support ⊆ q.support) :
    (∑ y, ∑ x, relativeEntropyAtomReal (columnWeight p W y x) (columnWeight q W y x)) =
      (klDivergence p q).toReal := by
  rw [divergence_finite_atom_sum p q h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have ht (y : β) : relativeEntropyAtomReal (columnWeight p W y x) (columnWeight q W y x) =
      (W x y).toReal * relativeEntropyAtomReal (p x).toNNReal (q x).toNNReal := by
    unfold columnWeight
    rw [mul_comm (p x).toNNReal, mul_comm (q x).toNNReal, relativeEntropyAtomReal_scale]
    rfl
  simp only [ht, ← Finset.sum_mul, sum_mass_toReal, one_mul]

private theorem channel_kl_column_equal_iff [Fintype α] (p q : PMF α) (W : α → PMF β)
    (h : p.support ⊆ q.support) (y : β) :
    relativeEntropyAtomReal (p.bind W y).toNNReal (q.bind W y).toNNReal =
        ∑ x, relativeEntropyAtomReal (columnWeight p W y x) (columnWeight q W y x) ↔
      ∀ x, (p x * W x y) * q.bind W y = (q x * W x y) * p.bind W y := by
  by_cases hy : q.bind W y = 0
  · have hp : p.bind W y = 0 := by
      by_contra hp
      exact ((q.bind W).mem_support_iff y).1 (channel_support_mono p q W h
        (((p.bind W).mem_support_iff y).2 hp)) hy
    have hzq (x : α) : columnWeight q W y x = 0 := by
      have hsum : ∑ x, columnWeight q W y x = 0 := by rw [columnWeight_sum, hy, ENNReal.toNNReal_zero]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => zero_le _).1 hsum x (Finset.mem_univ _)
    have hzp (x : α) : columnWeight p W y x = 0 := columnWeight_support p q W h y x (hzq x)
    simp only [hy, hp, ENNReal.toNNReal_zero, relativeEntropyAtomReal_zero, hzp,
      Finset.sum_const_zero, mul_zero, implies_true]
  · have hB : 0 < ∑ x, columnWeight q W y x := by
      rw [columnWeight_sum]
      exact pos_of_ne_zero fun hz => (ENNReal.toNNReal_eq_zero_iff _).1 hz |>.elim hy ((q.bind W).apply_ne_top y)
    have hc := (finiteLogSumReal_positive Finset.univ (columnWeight p W y) (columnWeight q W y) hB
      (fun x _ => columnWeight_support p q W h y x)).2
    rw [columnWeight_sum, columnWeight_sum] at hc
    rw [hc]
    simp only [Finset.mem_univ, true_implies]
    have hy' : (q.bind W y).toNNReal ≠ 0 :=
      (show 0 < (q.bind W y).toNNReal by simpa only [columnWeight_sum] using hB).ne'
    have he (p' : PMF α) (x : α) : (columnWeight p' W y x : ℝ≥0∞) = p' x * W x y := by
      simp only [columnWeight, ENNReal.coe_mul, ENNReal.coe_toNNReal (p'.apply_ne_top x),
        ENNReal.coe_toNNReal ((W x).apply_ne_top y)]
    have hnn (x : α) :
        columnWeight p W y x * (q.bind W y).toNNReal = columnWeight q W y x * (p.bind W y).toNNReal ↔
          (p x * W x y) * q.bind W y = (q x * W x y) * p.bind W y := by
      rw [← ENNReal.coe_inj, ENNReal.coe_mul, ENNReal.coe_mul, he, he,
        ENNReal.coe_toNNReal ((q.bind W).apply_ne_top y), ENNReal.coe_toNNReal ((p.bind W).apply_ne_top y)]
    constructor
    · intro hh x
      apply (hnn x).1
      rw [hh x, mul_right_comm, div_mul_cancel₀ _ hy', mul_comm]
    · intro hh x
      rw [div_mul_eq_mul_div, eq_div_iff_mul_eq hy', mul_comm ((p.bind W y).toNNReal)]
      exact (hnn x).2 (hh x)

private theorem channel_kl_finite [Fintype α] [Fintype β] (p q : PMF α) (W : α → PMF β)
    (h : p.support ⊆ q.support) :
    (klDivergence (p.bind W) (q.bind W)).toReal ≤ (klDivergence p q).toReal ∧
      ((klDivergence (p.bind W) (q.bind W)).toReal = (klDivergence p q).toReal ↔
        ∀ y x, (p x * W x y) * q.bind W y = (q x * W x y) * p.bind W y) := by
  have hcol (y : β) : relativeEntropyAtomReal (p.bind W y).toNNReal (q.bind W y).toNNReal ≤
      ∑ x, relativeEntropyAtomReal (columnWeight p W y x) (columnWeight q W y x) := by
    rw [← columnWeight_sum p W y, ← columnWeight_sum q W y]
    exact finiteLogSumReal Finset.univ _ _ fun x _ => columnWeight_support p q W h y x
  rw [divergence_finite_atom_sum _ _ (channel_support_mono p q W h), ← channel_column_term_sum p q W h]
  refine ⟨Finset.sum_le_sum fun y _ => hcol y, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le fun y _ => hcol y]
  simp only [Finset.mem_univ, true_implies, channel_kl_column_equal_iff p q W h]

/-- A common finite channel cannot increase the extended KL divergence in bits. -/
theorem channel_kl_contraction [Fintype α] [Fintype β] (p q : PMF α) (W : α → PMF β) :
    klDivergence (p.bind W) (q.bind W) ≤ klDivergence p q := by
  by_cases h : p.support ⊆ q.support
  · exact (ENNReal.toReal_le_toReal ((klDivergence_ne_top_iff _ _).2 (channel_support_mono p q W h))
      ((klDivergence_ne_top_iff _ _).2 h)).1 (channel_kl_finite p q W h).1
  · have ht : klDivergence p q = ⊤ := not_ne_iff.mp fun hf => h ((klDivergence_ne_top_iff p q).1 hf)
    rw [ht]
    exact le_top

/-- For supported inputs, equality in contraction is equivalent to equality of the cross
products in every output column, including columns of mass zero. -/
theorem channel_kl_eq_iff_cross_products [Fintype α] [Fintype β] (p q : PMF α) (W : α → PMF β)
    (h : p.support ⊆ q.support) :
    klDivergence (p.bind W) (q.bind W) = klDivergence p q ↔
      ∀ y x, (p x * W x y) * q.bind W y = (q x * W x y) * p.bind W y := by
  rw [← ENNReal.toReal_eq_toReal_iff' ((klDivergence_ne_top_iff _ _).2 (channel_support_mono p q W h))
    ((klDivergence_ne_top_iff _ _).2 h)]
  exact (channel_kl_finite p q W h).2

/-- For finite divergence equality holds exactly when every positive reference transition
into a supported output has the output column's likelihood ratio. -/
theorem channel_kl_eq_iff_ratios [Fintype α] [Fintype β] (p q : PMF α) (W : α → PMF β)
    (h : p.support ⊆ q.support) :
    klDivergence (p.bind W) (q.bind W) = klDivergence p q ↔
      ∀ y, q.bind W y ≠ 0 → ∀ x, q x * W x y ≠ 0 →
        (p x).toReal / (q x).toReal = (p.bind W y).toReal / (q.bind W y).toReal := by
  rw [channel_kl_eq_iff_cross_products p q W h]
  have hcast (x : α) (y : β) :
      ((p x * W x y) * q.bind W y = (q x * W x y) * p.bind W y) ↔
        (p x).toReal * (W x y).toReal * (q.bind W y).toReal =
          (q x).toReal * (W x y).toReal * (p.bind W y).toReal := by
    rw [← ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y)) ((q.bind W).apply_ne_top y))
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (q.apply_ne_top x) ((W x).apply_ne_top y)) ((p.bind W).apply_ne_top y)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hr (x : α) (y : β) (hy : q.bind W y ≠ 0) (hx : q x * W x y ≠ 0) :
      ((p x * W x y) * q.bind W y = (q x * W x y) * p.bind W y) ↔
        (p x).toReal / (q x).toReal = (p.bind W y).toReal / (q.bind W y).toReal := by
    have hq : (q x).toReal ≠ 0 := (ENNReal.toReal_pos ((mul_ne_zero_iff.1 hx).1) (q.apply_ne_top x)).ne'
    have hw : (W x y).toReal ≠ 0 := (ENNReal.toReal_pos ((mul_ne_zero_iff.1 hx).2) ((W x).apply_ne_top y)).ne'
    have hy' : (q.bind W y).toReal ≠ 0 := (ENNReal.toReal_pos hy ((q.bind W).apply_ne_top y)).ne'
    rw [hcast, div_eq_div_iff hq hy']
    rw [mul_right_comm (p x).toReal, mul_right_comm (q x).toReal, mul_left_inj' hw, mul_comm (q x).toReal]
  constructor
  · intro hh y hy x hx
    exact (hr x y hy hx).1 (hh y x)
  · intro hh y x
    by_cases hy : q.bind W y = 0
    · have hp : p.bind W y = 0 := by
        by_contra hp
        exact ((q.bind W).mem_support_iff y).1 (channel_support_mono p q W h
          (((p.bind W).mem_support_iff y).2 hp)) hy
      simp [hy, hp]
    · by_cases hx : q x * W x y = 0
      · have hpw : p x * W x y = 0 := (columnWeight_zero_iff p W y x).1
          (columnWeight_support p q W h y x ((columnWeight_zero_iff q W y x).2 hx))
        simp [hx, hpw]
      · exact (hr x y hy hx).2 (hh y hy x hx)

private theorem channel_swap_column_fst (p : PMF α) (W : α → PMF β) :
    ((channelJoint p W).map Prod.swap).map Prod.fst = p.bind W :=
  (PMF.map_comp Prod.swap (channelJoint p W) Prod.fst).trans (channelJoint_snd p W)

private theorem channel_posterior_equal_cell [Fintype α] [Fintype β] (p q : PMF α) (W : α → PMF β)
    (y : β) (x : α) (hp : ((channelJoint p W).map Prod.swap).map Prod.fst y ≠ 0)
    (hq : ((channelJoint q W).map Prod.swap).map Prod.fst y ≠ 0) :
    conditionalRow ((channelJoint p W).map Prod.swap) y hp x =
      conditionalRow ((channelJoint q W).map Prod.swap) y hq x ↔
        (p x * W x y) * q.bind W y = (q x * W x y) * p.bind W y := by
  have hr : p.bind W y ≠ 0 := channel_swap_column_fst p W ▸ hp
  have hs : q.bind W y ≠ 0 := channel_swap_column_fst q W ▸ hq
  have hr' := (ENNReal.toReal_pos hr ((p.bind W).apply_ne_top y)).ne'
  have hs' := (ENNReal.toReal_pos hs ((q.bind W).apply_ne_top y)).ne'
  have hx := (conditionalRow ((channelJoint p W).map Prod.swap) y hp).apply_ne_top x
  have hy := (conditionalRow ((channelJoint q W).map Prod.swap) y hq).apply_ne_top x
  rw [← ENNReal.toReal_eq_toReal_iff' hx hy, channelJoint_posterior, channelJoint_posterior,
    ENNReal.toReal_div, ENNReal.toReal_div, div_eq_div_iff hr' hs',
    ← ENNReal.toReal_mul, ← ENNReal.toReal_mul,
    ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y)) ((q.bind W).apply_ne_top y))
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (q.apply_ne_top x) ((W x).apply_ne_top y)) ((p.bind W).apply_ne_top y))]

/-- The supported equality criterion can also be stated as equality of both posteriors at each
output of positive mass under the first prior. No posterior is required on its null outputs. -/
theorem channel_kl_eq_iff_posteriors [Fintype α] [Fintype β] (p q : PMF α) (W : α → PMF β)
    (h : p.support ⊆ q.support) :
    klDivergence (p.bind W) (q.bind W) = klDivergence p q ↔
      ∀ y (hp : ((channelJoint p W).map Prod.swap).map Prod.fst y ≠ 0)
        (hq : ((channelJoint q W).map Prod.swap).map Prod.fst y ≠ 0),
        conditionalRow ((channelJoint p W).map Prod.swap) y hp =
          conditionalRow ((channelJoint q W).map Prod.swap) y hq := by
  rw [channel_kl_eq_iff_cross_products p q W h]
  constructor
  · intro hh y hp hq
    apply PMF.ext
    intro x
    exact (channel_posterior_equal_cell p q W y x hp hq).2 (hh y x)
  · intro hh y x
    by_cases hp : p.bind W y = 0
    · have hz := hp
      rw [PMF.bind_apply, ENNReal.tsum_eq_zero] at hz
      rw [hp, hz x, zero_mul, mul_zero]
    · have hq : q.bind W y ≠ 0 := ((q.bind W).mem_support_iff y).1
        (channel_support_mono p q W h (((p.bind W).mem_support_iff y).2 hp))
      have hp' : ((channelJoint p W).map Prod.swap).map Prod.fst y ≠ 0 := (channel_swap_column_fst p W).symm ▸ hp
      have hq' : ((channelJoint q W).map Prod.swap).map Prod.fst y ≠ 0 := (channel_swap_column_fst q W).symm ▸ hq
      exact (channel_posterior_equal_cell p q W y x hp' hq').1
        (congrArg (fun r : PMF α => r x) (hh y hp' hq'))

/-- For infinite input divergence, equality holds exactly when an output remains possible
only under the first input law. -/
theorem channel_kl_eq_iff_singular [Fintype α] [Fintype β] (p q : PMF α) (W : α → PMF β)
    (h : ¬ p.support ⊆ q.support) :
    klDivergence (p.bind W) (q.bind W) = klDivergence p q ↔
      ∃ y, q.bind W y = 0 ∧ p.bind W y ≠ 0 := by
  have ht : klDivergence p q = ⊤ := not_ne_iff.mp fun hf => h ((klDivergence_ne_top_iff p q).1 hf)
  rw [ht, ← not_ne_iff, klDivergence_ne_top_iff]
  simp only [Set.subset_def, PMF.mem_support_iff]
  push Not
  exact exists_congr fun _ => and_comm

end

end MathLibrary.InformationTheory
