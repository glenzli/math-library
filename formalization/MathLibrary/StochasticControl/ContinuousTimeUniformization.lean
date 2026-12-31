import MathLibrary.StochasticControl.DiscountedBellman

/-! Finite rate rows and the algebra of discount uniformization with state-dependent actions. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.ContinuousTime

noncomputable section

universe u v
variable {S : Type u} [Fintype S]

/-- Math Workspace anchor: h-07636e2ad6c1742f

Finite state-dependent action sets, off-diagonal transition rates, and cost rates. -/
structure RateControl (S : Type u) where
  Action : S → Type v
  actionFintype (i : S) : Fintype (Action i)
  actionNonempty (i : S) : Nonempty (Action i)
  rate (i : S) : Action i → S → ℝ
  rate_nonneg (i : S) (a : Action i) (j : S) : j ≠ i → 0 ≤ rate i a j
  cost (i : S) : Action i → ℝ

attribute [instance] RateControl.actionFintype RateControl.actionNonempty

namespace RateControl

variable (m : RateControl.{u, v} S)

open Classical in
private def offRate (i : S) (a : m.Action i) (j : S) : ℝ :=
  if j = i then 0 else m.rate i a j

omit [Fintype S] in
private theorem offRate_nonneg (i : S) (a : m.Action i) (j : S) : 0 ≤ m.offRate i a j := by
  classical
  unfold offRate
  split_ifs with h
  · exact le_rfl
  · exact m.rate_nonneg i a j h

/-- Math Workspace anchor: h-07636e2ad6c1742f

The total exit rate sums the genuine off-diagonal rates. -/
def exitRate (i : S) (a : m.Action i) : ℝ :=
  ∑ j, m.offRate i a j

open Classical in
/-- Math Workspace anchor: h-07636e2ad6c1742f

The exit rate is exactly the off-diagonal sum. -/
theorem exitRate_eq_sum (i : S) (a : m.Action i) :
    m.exitRate i a = ∑ j, (if j = i then 0 else m.rate i a j) := rfl

theorem exitRate_nonneg (i : S) (a : m.Action i) : 0 ≤ m.exitRate i a :=
  Finset.sum_nonneg (fun j _ => m.offRate_nonneg i a j)

open Classical in
/-- Math Workspace anchor: h-07636e2ad6c1742f

The diagonal entry is minus the original total exit rate. -/
def generatorEntry (i : S) (a : m.Action i) (j : S) : ℝ :=
  if j = i then -m.exitRate i a else m.rate i a j

open Classical in
private theorem generatorEntry_eq (i : S) (a : m.Action i) (j : S) :
    m.generatorEntry i a j = m.offRate i a j - if j = i then m.exitRate i a else 0 := by
  by_cases h : j = i <;> simp [generatorEntry, offRate, h]

/-- Math Workspace anchor: h-07636e2ad6c1742f

Each generator row sums to zero. -/
theorem generatorEntry_row_sum (i : S) (a : m.Action i) : ∑ j, m.generatorEntry i a j = 0 := by
  classical
  simp only [m.generatorEntry_eq, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact sub_self _

/-- Math Workspace anchor: h-07636e2ad6c1742f

The generator acts by summing the original rate-weighted increments. -/
def generatorAction (w : S → ℝ) (i : S) (a : m.Action i) : ℝ :=
  ∑ j, m.offRate i a j * (w j - w i)

/-- Math Workspace anchor: h-07636e2ad6c1742f

The increment form is the original generator row applied to the state vector. -/
theorem generatorAction_eq_row (w : S → ℝ) (i : S) (a : m.Action i) :
    m.generatorAction w i a = ∑ j, m.generatorEntry i a j * w j := by
  classical
  simp only [generatorAction, m.generatorEntry_eq, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

open Classical in
/-- Math Workspace anchor: h-7824215eab38b549

The common clock draws from a genuine probability row. -/
def uniformizedRow {Λ : ℝ} (hΛ : 0 < Λ) (i : S) (a : m.Action i)
    (hbound : m.exitRate i a ≤ Λ) : Distribution S where
  weight j := m.offRate i a j / Λ + if j = i then 1 - m.exitRate i a / Λ else 0
  nonneg j := add_nonneg (div_nonneg (m.offRate_nonneg i a j) hΛ.le) (by
    split_ifs
    · exact sub_nonneg.mpr ((div_le_one hΛ).mpr hbound)
    · exact le_rfl)
  sum_eq_one := by
    simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change m.exitRate i a * Λ⁻¹ + (1 - m.exitRate i a * Λ⁻¹) = 1
    ring

/-- Math Workspace anchor: h-7824215eab38b549

The diagonal probability is the remaining probability of staying put. -/
theorem uniformizedRow_self {Λ : ℝ} (hΛ : 0 < Λ) (i : S) (a : m.Action i) (hbound : m.exitRate i a ≤ Λ) :
    (m.uniformizedRow hΛ i a hbound).weight i = 1 - m.exitRate i a / Λ := by
  classical
  simp [uniformizedRow, offRate]

/-- Math Workspace anchor: h-7824215eab38b549

Each off-diagonal probability is the original rate divided by the clock intensity. -/
theorem uniformizedRow_off {Λ : ℝ} (hΛ : 0 < Λ) (i : S) (a : m.Action i) (hbound : m.exitRate i a ≤ Λ)
    (j : S) (hji : j ≠ i) : (m.uniformizedRow hΛ i a hbound).weight j = m.rate i a j / Λ := by
  classical
  simp [uniformizedRow, offRate, hji]

/-- Math Workspace anchor: h-7824215eab38b549

Clock rate times an off-diagonal probability is the original jump intensity. -/
theorem uniformizedRow_intensity {Λ : ℝ} (hΛ : 0 < Λ) (i : S) (a : m.Action i) (hbound : m.exitRate i a ≤ Λ)
    (j : S) (hji : j ≠ i) : Λ * (m.uniformizedRow hΛ i a hbound).weight j = m.rate i a j := by
  rw [m.uniformizedRow_off hΛ i a hbound j hji, mul_div_cancel₀ _ hΛ.ne']

/-- Math Workspace anchor: h-7824215eab38b549

Clock rate times the mean increment gives the actual generator. -/
theorem uniformized_generator {Λ : ℝ} (hΛ : 0 < Λ) (i : S) (a : m.Action i) (hbound : m.exitRate i a ≤ Λ)
    (w : S → ℝ) : Λ * ((m.uniformizedRow hΛ i a hbound).mean w - w i) = m.generatorAction w i a := by
  classical
  have he : (m.uniformizedRow hΛ i a hbound).mean w =
      (∑ j, m.offRate i a j / Λ * w j) + (1 - m.exitRate i a / Λ) * w i := by
    simp only [Distribution.mean, uniformizedRow, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [he]
  calc
    _ = Λ * (∑ j, m.offRate i a j / Λ * w j) - m.exitRate i a * w i := by
      field_simp [hΛ.ne']
      ring
    _ = (∑ j, m.offRate i a j * w j) - m.exitRate i a * w i := by
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by
        rw [← mul_assoc, mul_div_cancel₀ _ hΛ.ne']
    _ = _ := by simp only [generatorAction, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, exitRate]

/-- Math Workspace anchor: h-24181ecda7e61cfe

The discrete discount factor is clock rate divided by the sum of discount and clock rates. -/
def uniformizedDiscount (ρ Λ : ℝ) : ℝ := Λ / (ρ + Λ)

/-- Math Workspace anchor: h-24181ecda7e61cfe

The source discrete discount is nonnegative and strictly below one. -/
theorem uniformizedDiscount_bounds {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 < Λ) :
    0 ≤ uniformizedDiscount ρ Λ ∧ uniformizedDiscount ρ Λ < 1 := by
  have hsum := add_pos hρ hΛ
  exact ⟨div_nonneg hΛ.le hsum.le, (div_lt_one hsum).mpr (by linarith only [hρ])⟩

/-- Math Workspace anchor: h-24181ecda7e61cfe

The original action families and probability rows form the uniformized discounted stage. -/
def uniformizedStage (ρ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (bound : ∀ i a, m.exitRate i a ≤ Λ) : Stage.{u, v} S where
  Action := m.Action
  actionFintype := m.actionFintype
  actionNonempty := m.actionNonempty
  transition := fun i a => m.uniformizedRow hΛ i a (bound i a)
  cost := fun i a => m.cost i a / (ρ + Λ)

/-- Math Workspace anchor: h-24181ecda7e61cfe

This is the minimum of the original running cost plus generator terms. -/
def generatorMinimum (w : S → ℝ) (i : S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a => m.cost i a + m.generatorAction w i a)

private theorem uniformized_action_identity {ρ Λ : ℝ} (hsum : 0 < ρ + Λ) (hΛ : 0 < Λ)
    (bound : ∀ i a, m.exitRate i a ≤ Λ) (w : S → ℝ) (i : S) (a : m.Action i) :
    (ρ + Λ) * Discounted.action_value (m.uniformizedStage ρ hΛ bound) (uniformizedDiscount ρ Λ) w i a -
      Λ * w i = m.cost i a + m.generatorAction w i a := by
  rw [Discounted.action_value_eq, ← m.uniformized_generator hΛ i a (bound i a) w]
  change (ρ + Λ) * (m.cost i a / (ρ + Λ) + Λ / (ρ + Λ) * (m.uniformizedRow hΛ i a (bound i a)).mean w)
    - Λ * w i = m.cost i a + Λ * ((m.uniformizedRow hΛ i a (bound i a)).mean w - w i)
  field_simp [hsum.ne']
  ring

/-- Math Workspace anchor: h-c994b3199dfd6a0f

The common positive denominator identity also covers zero real discount. -/
theorem uniformized_bellman_identity_of_pos_sum {ρ Λ : ℝ} (hsum : 0 < ρ + Λ) (hΛ : 0 < Λ)
    (bound : ∀ i a, m.exitRate i a ≤ Λ) (w : S → ℝ) (i : S) :
    (ρ + Λ) * Discounted.bellman (m.uniformizedStage ρ hΛ bound) (uniformizedDiscount ρ Λ) w i -
      Λ * w i = m.generatorMinimum w i := by
  let K := m.uniformizedStage ρ hΛ bound
  let β := uniformizedDiscount ρ Λ
  let f (a : m.Action i) := m.cost i a + m.generatorAction w i a
  change _ = Finset.univ.inf' Finset.univ_nonempty f
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  obtain ⟨b, hb⟩ := Discounted.exists_minimizing_action K β w i
  apply le_antisymm
  · rw [ha]
    calc
      _ ≤ (ρ + Λ) * Discounted.action_value K β w i a - Λ * w i :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left (Discounted.bellman_le K β w i a) hsum.le) _
      _ = f a := m.uniformized_action_identity hsum hΛ bound w i a
  · change Finset.univ.inf' Finset.univ_nonempty f ≤ (ρ + Λ) * Discounted.bellman K β w i - Λ * w i
    rw [← hb, m.uniformized_action_identity hsum hΛ bound]
    exact Finset.inf'_le f (Finset.mem_univ b)

/-- Math Workspace anchor: h-24181ecda7e61cfe

Rescaling the Bellman action minimum yields the generator action minimum. -/
theorem uniformized_bellman_identity {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 < Λ)
    (bound : ∀ i a, m.exitRate i a ≤ Λ) (w : S → ℝ) (i : S) :
    (ρ + Λ) * Discounted.bellman (m.uniformizedStage ρ hΛ bound) (uniformizedDiscount ρ Λ) w i -
      Λ * w i = m.generatorMinimum w i :=
  m.uniformized_bellman_identity_of_pos_sum (add_pos hρ hΛ) hΛ bound w i

/-- Math Workspace anchor: h-24181ecda7e61cfe

The uniformized fixed point and the discounted generator equation are equivalent. -/
theorem uniformized_fixed_point_iff {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 < Λ)
    (bound : ∀ i a, m.exitRate i a ≤ Λ) (w : S → ℝ) :
    Discounted.bellman (m.uniformizedStage ρ hΛ bound) (uniformizedDiscount ρ Λ) w = w ↔
      ∀ i, ρ * w i = m.generatorMinimum w i := by
  constructor
  · intro hw i
    have he := m.uniformized_bellman_identity hρ hΛ bound w i
    rw [hw] at he
    linarith only [he]
  · intro hw
    funext i
    apply sub_eq_zero.mp
    have he := m.uniformized_bellman_identity hρ hΛ bound w i
    rw [← hw i] at he
    have hz : (ρ + Λ) *
        (Discounted.bellman (m.uniformizedStage ρ hΛ bound) (uniformizedDiscount ρ Λ) w i - w i) = 0 := by
      nlinarith only [he]
    exact (mul_eq_zero.mp hz).resolve_left (add_pos hρ hΛ).ne'

variable [Nonempty S]

/-- Math Workspace anchor: h-24181ecda7e61cfe

Uniformized Bellman contracts the sup norm with the original discount factor. -/
theorem uniformized_bellman_contraction {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 < Λ)
    (bound : ∀ i a, m.exitRate i a ≤ Λ) (f g : S → ℝ) :
    let T := Discounted.bellman (m.uniformizedStage ρ hΛ bound) (uniformizedDiscount ρ Λ)
    Discounted.sup_norm (T f - T g) ≤ uniformizedDiscount ρ Λ * Discounted.sup_norm (f - g) :=
  Discounted.bellman_contraction _ (uniformizedDiscount_bounds hρ hΛ).1 f g

/-- Math Workspace anchor: h-24181ecda7e61cfe

The generator equation has a unique solution, and uniformized iteration converges from every starting table. -/
theorem discounted_generator_equation_solution {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 < Λ)
    (bound : ∀ i a, m.exitRate i a ≤ Λ) :
    ∃! u : S → ℝ, (∀ i, ρ * u i = m.generatorMinimum u i) ∧
      ∀ (w : S → ℝ) (r : ℝ), 0 < r → ∃ N : ℕ, ∀ n ≥ N,
        Discounted.sup_norm ((Discounted.bellman
          (m.uniformizedStage ρ hΛ bound) (uniformizedDiscount ρ Λ))^[n] w - u) < r := by
  obtain ⟨hβ, hβ₁⟩ := uniformizedDiscount_bounds hρ hΛ
  obtain ⟨u, hu, uniq⟩ := Discounted.bellman_fixed_point (m.uniformizedStage ρ hΛ bound) hβ hβ₁
  refine ⟨u, ⟨(m.uniformized_fixed_point_iff hρ hΛ bound u).mp hu, ?_⟩, ?_⟩
  · exact fun w _ hr => Discounted.value_iteration_converges _ hβ hβ₁ hu w hr
  · exact fun p hp => uniq p ((m.uniformized_fixed_point_iff hρ hΛ bound p).mpr hp.1)

end RateControl

end

end MathLibrary.StochasticControl.ContinuousTime
