import MathLibrary.StochasticControl.MarkovDiscountLimit
import MathLibrary.StochasticControl.MultichainPoisson

/-! The fixed-policy discounted expansion for finite chains with multiple closed classes. -/

open Filter
open scoped Topology

namespace MathLibrary.StochasticControl.AverageCost

open Discounted

noncomputable section

variable {S : Type*} [Fintype S] [Nonempty S]

theorem expect_discounted_cost (P : Kernel S) (r : S → ℝ) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β < 1) :
    P.expect (discounted_cost P r β) = discounted_cost P (P.expect r) β := by
  have he : r + (fun x => β * P.expect (discounted_cost P r β) x) = discounted_cost P r β :=
    funext (discounted_cost_equation P r hβ hβ₁)
  apply eq_discounted_cost_of_equation P (P.expect r) hβ hβ₁
  simpa only [Kernel.expect_add, Kernel.expect_scale, Pi.add_apply] using
    congrFun (congrArg P.expect he)

private theorem discounted_add_harmonic (P : Kernel S) (r : S → ℝ) {g : S → ℝ}
    (hg : P.expect g = g) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β < 1) :
    discounted_cost P (r + g) β =
      discounted_cost P r β + (fun x => g x / (1 - β)) := by
  symm
  apply eq_discounted_cost_of_equation P (r + g) hβ hβ₁
  intro x
  have hs : P.expect (fun y => g y / (1 - β)) = fun y => g y / (1 - β) := by
    simp only [div_eq_mul_inv, mul_comm _ ((1 - β)⁻¹), P.expect_scale, hg]
  have hscale : (g x / (1 - β)) * (1 - β) = g x :=
    div_mul_cancel₀ _ (sub_pos.mpr hβ₁).ne'
  rw [P.expect_add, hs]
  simp only [Pi.add_apply]
  nlinarith only [hscale, discounted_cost_equation P r hβ hβ₁ x]

/-- Math Workspace anchor: h-8cf7dbfd06be80db

The discounted resolvent splits into gain, bias, and a remaining resolvent on Ph. -/
theorem multichain_discount_poisson_identity (P : Kernel S) {r h : S → ℝ}
    (hh : h - P.expect h = r - P.recurrentProjection r) {β : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β < 1) (x : S) :
    discounted_cost P r β x = P.recurrentProjection r x / (1 - β) + h x -
      (1 - β) * discounted_cost P (P.expect h) β x := by
  have hscalar : Poisson P (r - P.recurrentProjection r) 0 h := by
    intro y
    simpa only [Pi.sub_apply, sub_zero] using congrFun hh y
  have he := discounted_add_harmonic P (r - P.recurrentProjection r)
    (P.expect_recurrentProjection r) hβ hβ₁
  rw [sub_add_cancel] at he
  rw [congrFun he x]
  simp only [Pi.add_apply, discounted_poisson_identity hscalar hβ hβ₁, zero_div, zero_add,
    expect_discounted_cost P h hβ hβ₁]
  ring

private theorem expect_abs_le_sup_norm (P : Kernel S) (f : S → ℝ) (x : S) :
    |P.expect f x| ≤ sup_norm f := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · simpa only [Kernel.expect, Distribution.mean_const] using
      mean_mono (P x) (f := fun _ => -sup_norm f) (g := f)
        (fun y => (abs_le.mp (abs_le_sup_norm f y)).1)
  · simpa only [Kernel.expect, Distribution.mean_const] using
      mean_mono (P x) (f := f) (g := fun _ => sup_norm f)
        (fun y => (abs_le.mp (abs_le_sup_norm f y)).2)

private theorem discounted_coboundary_bound (P : Kernel S) {q w : S → ℝ}
    (hw : Poisson P q 0 w) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β < 1) (x : S) :
    |discounted_cost P q β x| ≤ 2 * sup_norm w := by
  have hδ := sub_pos.mpr hβ₁
  rw [discounted_poisson_identity hw hβ hβ₁, zero_div, zero_add]
  calc
    _ ≤ |w x| + |(1 - β) * P.expect (discounted_cost P w β) x| := abs_sub _ _
    _ ≤ sup_norm w + (1 - β) * sup_norm (discounted_cost P w β) := by
      rw [abs_mul, abs_of_pos hδ]
      exact add_le_add (abs_le_sup_norm w x)
        (mul_le_mul_of_nonneg_left (expect_abs_le_sup_norm _ _ _) hδ.le)
    _ ≤ _ := by
      have h := (le_div_iff₀ hδ).mp (discounted_cost_bound P w hβ hβ₁)
      linarith only [h]

/-- Math Workspace anchor: h-8cf7dbfd06be80db

A second Poisson equation bounds the resolvent remainder on normalized biases. -/
theorem multichain_discount_remainder_bound (P : Kernel S) {h : S → ℝ}
    (hπ : P.recurrentProjection h = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : ℝ), 0 ≤ β → β < 1 → ∀ x,
      |discounted_cost P (P.expect h) β x| ≤ K := by
  obtain ⟨w, ⟨hw, _⟩, _⟩ := P.multichain_poisson (P.expect h)
  rw [P.recurrentProjection_expect, hπ, sub_zero] at hw
  have hp : Poisson P (P.expect h) 0 w := by
    intro x
    simpa only [Pi.sub_apply, sub_zero] using congrFun hw x
  exact ⟨2 * sup_norm w, mul_nonneg (by norm_num) (sup_norm_nonneg w),
    fun β hβ hβ₁ x => discounted_coboundary_bound P hp hβ hβ₁ x⟩

/-- Math Workspace anchor: h-8cf7dbfd06be80db

The gain and bias give a uniform first-order expansion from below one. -/
theorem multichain_discount_expansion (P : Kernel S) {r h : S → ℝ}
    (hh : h - P.expect h = r - P.recurrentProjection r) (hπ : P.recurrentProjection h = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : ℝ), 0 ≤ β → β < 1 → ∀ x,
      |discounted_cost P r β x - P.recurrentProjection r x / (1 - β) - h x| ≤ K * (1 - β) := by
  obtain ⟨K, hK, hb⟩ := multichain_discount_remainder_bound P hπ
  refine ⟨K, hK, fun β hβ hβ₁ x => ?_⟩
  rw [multichain_discount_poisson_identity P hh hβ hβ₁]
  rw [show P.recurrentProjection r x / (1 - β) + h x -
        (1 - β) * discounted_cost P (P.expect h) β x - P.recurrentProjection r x / (1 - β) - h x =
        -((1 - β) * discounted_cost P (P.expect h) β x) by ring,
    abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hβ₁), mul_comm K]
  exact mul_le_mul_of_nonneg_left (hb β hβ hβ₁ x) (sub_nonneg.mpr hβ₁.le)

/-- Math Workspace anchor: h-8cf7dbfd06be80db

After removing the gain pole the discounted values tend to the normalized bias. -/
theorem multichain_discount_bias_tendsto (P : Kernel S) {r h : S → ℝ}
    (hh : h - P.expect h = r - P.recurrentProjection r) (hπ : P.recurrentProjection h = 0) (x : S) :
    Tendsto (fun β => discounted_cost P r β x - P.recurrentProjection r x / (1 - β))
      (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 (h x)) := by
  obtain ⟨K, _, hb⟩ := multichain_discount_expansion P hh hπ
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun β : ℝ => K * (1 - β)) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    simpa only [Real.dist_eq] using hb β hβ.1.le hβ.2 x
  · have h : Tendsto (fun β : ℝ => K * (1 - β)) (𝓝 1) (𝓝 (K * (1 - 1))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id)
    simpa using h.mono_left nhdsWithin_le_nhds

/-- Math Workspace anchor: h-8cf7dbfd06be80db

The normalized discounted value converges to the gain. -/
theorem multichain_discount_gain_tendsto (P : Kernel S) (r : S → ℝ) (x : S) :
    Tendsto (fun β => (1 - β) * discounted_cost P r β x) (𝓝[Set.Ioo (0 : ℝ) 1] 1)
      (𝓝 (P.recurrentProjection r x)) := by
  obtain ⟨h, ⟨hh, hπ⟩, _⟩ := P.multichain_poisson r
  have hδ : Tendsto (fun β : ℝ => 1 - β) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hc : Tendsto (fun _ : ℝ => P.recurrentProjection r x) (𝓝[Set.Ioo (0 : ℝ) 1] 1)
      (𝓝 (P.recurrentProjection r x)) := tendsto_const_nhds
  have h := hc.add (hδ.mul (multichain_discount_bias_tendsto P hh hπ x))
  simp only [sub_self, zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioo (0 : ℝ) 1)] with β hβ
  have hne := (sub_pos.mpr hβ.2).ne'
  change P.recurrentProjection r x + (1 - β) *
      (discounted_cost P r β x - P.recurrentProjection r x / (1 - β)) =
    (1 - β) * discounted_cost P r β x
  rw [mul_sub, mul_comm (1 - β) (_ / _), div_mul_cancel₀ _ hne]
  ring

/-- Math Workspace anchor: h-147016f8ae56f04b

A strictly smaller gain eventually gives a smaller discounted cost. -/
theorem discounted_lt_of_gain_lt {P Q : Kernel S} {r c : S → ℝ} {x : S}
    (hg : P.recurrentProjection r x < Q.recurrentProjection c x) :
    ∀ᶠ β in 𝓝[Set.Ioo (0 : ℝ) 1] 1, discounted_cost P r β x < discounted_cost Q c β x := by
  have h := (multichain_discount_gain_tendsto P r x).eventually_lt
    (multichain_discount_gain_tendsto Q c x) hg
  filter_upwards [h, self_mem_nhdsWithin] with β hβ hd
  exact (mul_lt_mul_iff_of_pos_left (sub_pos.mpr hd.2)).mp hβ

/-- Math Workspace anchor: h-147016f8ae56f04b

At equal gain, a strictly smaller bias eventually gives a smaller discounted cost. -/
theorem discounted_lt_of_bias_lt {P Q : Kernel S} {r c h k : S → ℝ} {x : S}
    (hh : h - P.expect h = r - P.recurrentProjection r) (hπ : P.recurrentProjection h = 0)
    (hk : k - Q.expect k = c - Q.recurrentProjection c) (kπ : Q.recurrentProjection k = 0)
    (hg : P.recurrentProjection r x = Q.recurrentProjection c x) (hb : h x < k x) :
    ∀ᶠ β in 𝓝[Set.Ioo (0 : ℝ) 1] 1, discounted_cost P r β x < discounted_cost Q c β x := by
  refine ((multichain_discount_bias_tendsto P hh hπ x).eventually_lt
    (multichain_discount_bias_tendsto Q hk kπ x) hb).mono ?_
  intro β hβ
  rw [hg] at hβ
  exact (sub_lt_sub_iff_right _).mp hβ

end

end MathLibrary.StochasticControl.AverageCost
