import MathLibrary.StochasticControl.AverageBellman

/-! Common minorization and the span contraction of the average Bellman operator. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.AverageCost

universe u v

noncomputable section

variable {S : Type u} [Fintype S] [Nonempty S]

theorem coordinate_diff_le_span (f : S → ℝ) (x y : S) : f x - f y ≤ span f :=
  sub_le_sub (le_upper_value f x) (lower_value_le f y)

theorem span_le_iff_pairwise {f : S → ℝ} {B : ℝ} :
    span f ≤ B ↔ ∀ x y, f x - f y ≤ B := by
  constructor
  · exact fun h x y => (coordinate_diff_le_span f x y).trans h
  · intro h
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    unfold span upper_value lower_value
    rw [hx, hy]
    exact h x y

theorem span_le_of_coordinate_bounds {f : S → ℝ} {lo hi : ℝ}
    (hl : ∀ x, lo ≤ f x) (hh : ∀ x, f x ≤ hi) : span f ≤ hi - lo :=
  span_le_iff_pairwise.2 fun x y => sub_le_sub (hh x) (hl y)

theorem span_eq_of_differences {f g : S → ℝ} (h : ∀ x y, f x - f y = g x - g y) : span f = span g :=
  le_antisymm
    (span_le_iff_pairwise.2 fun x y => (h x y).trans_le (coordinate_diff_le_span g x y))
    (span_le_iff_pairwise.2 fun x y => (h x y).symm.trans_le (coordinate_diff_le_span f x y))

theorem span_add_le (f g : S → ℝ) : span (f + g) ≤ span f + span g := by
  apply span_le_iff_pairwise.2
  intro x y
  change (f x + g x) - (f y + g y) ≤ _
  linarith only [coordinate_diff_le_span f x y, coordinate_diff_le_span g x y]

theorem span_sub_comm (f g : S → ℝ) : span (f - g) = span (g - f) := by
  apply le_antisymm <;> apply span_le_iff_pairwise.2 <;> intro x y
  · have h := coordinate_diff_le_span (g - f) y x
    simp only [Pi.sub_apply] at h ⊢
    linarith only [h]
  · have h := coordinate_diff_le_span (f - g) y x
    simp only [Pi.sub_apply] at h ⊢
    linarith only [h]

theorem span_le_twice_sup_norm (f : S → ℝ) : span f ≤ 2 * Discounted.sup_norm f := by
  apply span_le_iff_pairwise.2
  intro x y
  linarith only [(abs_le.mp (Discounted.abs_le_sup_norm f x)).2,
    (abs_le.mp (Discounted.abs_le_sup_norm f y)).1]

theorem sup_norm_le_span_at_zero {f : S → ℝ} {z : S} (hz : f z = 0) :
    Discounted.sup_norm f ≤ span f := by
  apply Discounted.sup_norm_le
  intro x
  rw [abs_le]
  constructor
  · linarith only [coordinate_diff_le_span f z x, hz]
  · simpa only [hz, sub_zero] using coordinate_diff_le_span f x z

/-- Math Workspace anchor: h-422fd3907b86a066

Every feasible transition row dominates the same positive portion of a probability law. -/
structure CommonMinorization (m : Stage.{u, v} S) (ν : Distribution S) (ε : ℝ) : Prop where
  pos : 0 < ε
  le_one : ε ≤ 1
  weight_le (x : S) (a : m.Action x) (y : S) : ε * ν.weight y ≤ (m.transition x a).weight y

omit [Nonempty S] in
private theorem residual_mass_sum (p ν : Distribution S) (ε : ℝ) :
    ∑ y, (p.weight y - ε * ν.weight y) = 1 - ε := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_eq_one, ν.sum_eq_one, mul_one]

/-- The part of a dominated probability row left after the common regeneration. -/
def residual_row (p ν : Distribution S) (ε : ℝ) (hε : ε < 1)
    (h : ∀ y, ε * ν.weight y ≤ p.weight y) : Distribution S where
  weight y := (p.weight y - ε * ν.weight y) / (1 - ε)
  nonneg y := div_nonneg (sub_nonneg.mpr (h y)) (sub_nonneg.mpr hε.le)
  sum_eq_one := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, residual_mass_sum, ← div_eq_mul_inv]
    exact div_self (sub_pos.mpr hε).ne'

omit [Nonempty S] in
theorem row_mixture (p ν : Distribution S) (ε : ℝ) (hε : ε < 1)
    (h : ∀ y, ε * ν.weight y ≤ p.weight y) (y : S) :
    p.weight y = ε * ν.weight y + (1 - ε) * (residual_row p ν ε hε h).weight y := by
  change p.weight y = ε * ν.weight y + (1 - ε) * ((p.weight y - ε * ν.weight y) / (1 - ε))
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (sub_pos.mpr hε).ne']
  ring

omit [Nonempty S] in
theorem unit_minorized_row (p ν : Distribution S) (h : ∀ y, ν.weight y ≤ p.weight y) : p = ν := by
  have hs : ∑ y, (p.weight y - ν.weight y) = 0 := by
    simpa only [one_mul, sub_self] using residual_mass_sum p ν 1
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sub_nonneg.mpr (h y))).1 hs
  exact distribution_eq_of_weights fun y => sub_eq_zero.mp (hz y (Finset.mem_univ y))

theorem minorized_expectation_bounds (p ν : Distribution S) (ε : ℝ)
    (h : ∀ y, ε * ν.weight y ≤ p.weight y) (f : S → ℝ) :
    ε * ν.mean f + (1 - ε) * lower_value f ≤ p.mean f ∧
      p.mean f ≤ ε * ν.mean f + (1 - ε) * upper_value f := by
  let r : S → ℝ := fun y => p.weight y - ε * ν.weight y
  have hr (y : S) : 0 ≤ r y := sub_nonneg.mpr (h y)
  have hs : ∑ y, r y = 1 - ε := residual_mass_sum p ν ε
  have hm : p.mean f = ε * ν.mean f + ∑ y, r y * f y := by
    simp only [Distribution.mean, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by unfold r; ring
  have hlo : ∑ y, r y * lower_value f ≤ ∑ y, r y * f y :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (lower_value_le f y) (hr y)
  have hhi : ∑ y, r y * f y ≤ ∑ y, r y * upper_value f :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_upper_value f y) (hr y)
  rw [← Finset.sum_mul, hs] at hlo hhi
  rw [hm]
  exact ⟨add_le_add (le_refl _) hlo, add_le_add (le_refl _) hhi⟩

/-- Math Workspace anchor: h-422fd3907b86a066

The common part cancels from the span, leaving contraction by `1 - ε`. -/
theorem bellman_span_contraction {m : Stage.{u, v} S} {ν : Distribution S} {ε : ℝ}
    (hm : CommonMinorization m ν ε) (f g : S → ℝ) :
    span (average_bellman m f - average_bellman m g) ≤ (1 - ε) * span (f - g) := by
  let lo := ε * ν.mean (f - g) + (1 - ε) * lower_value (f - g)
  let hi := ε * ν.mean (f - g) + (1 - ε) * upper_value (f - g)
  have bounds (x : S) (a : m.Action x) :
      lo ≤ m.action_value f x a - m.action_value g x a ∧
        m.action_value f x a - m.action_value g x a ≤ hi := by
    simp only [Stage.action_value, add_sub_add_left_eq_sub, ← Distribution.mean_sub]
    exact minorized_expectation_bounds (m.transition x a) ν ε (hm.weight_le x a) (f - g)
  have hlo (x : S) : lo ≤ (average_bellman m f - average_bellman m g) x := by
    obtain ⟨a, ha⟩ := m.exists_minimizer f x
    change lo ≤ m.bellman f x - m.bellman g x
    linarith only [(bounds x a).1, ha, m.bellman_le g x a]
  have hhi (x : S) : (average_bellman m f - average_bellman m g) x ≤ hi := by
    obtain ⟨a, ha⟩ := m.exists_minimizer g x
    change m.bellman f x - m.bellman g x ≤ hi
    linarith only [(bounds x a).2, ha, m.bellman_le f x a]
  exact (span_le_of_coordinate_bounds hlo hhi).trans_eq (by unfold lo hi span; ring)

def normalize {α : Type*} (z : α) (f : α → ℝ) (x : α) : ℝ := f x - f z

@[simp] theorem normalize_at {α : Type*} (z : α) (f : α → ℝ) : normalize z f z = 0 := sub_self _

def relative_bellman (m : Stage.{u, v} S) (z : S) (v : S → ℝ) : S → ℝ :=
  normalize z (average_bellman m v)

omit [Nonempty S] in
@[simp] theorem relative_bellman_at (m : Stage.{u, v} S) (z : S) (v : S → ℝ) :
    relative_bellman m z v z = 0 := normalize_at _ _

theorem span_normalized_difference (z : S) (f g : S → ℝ) :
    span (normalize z f - normalize z g) = span (f - g) := by
  apply span_eq_of_differences
  intro x y
  simp only [normalize, Pi.sub_apply]
  ring

theorem relative_bellman_contraction {m : Stage.{u, v} S} {ν : Distribution S} {ε : ℝ}
    (hm : CommonMinorization m ν ε) (z : S) (f g : S → ℝ) :
    span (relative_bellman m z f - relative_bellman m z g) ≤ (1 - ε) * span (f - g) := by
  simpa only [relative_bellman, span_normalized_difference] using bellman_span_contraction hm f g

end

end MathLibrary.StochasticControl.AverageCost
