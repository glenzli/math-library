import MathLibrary.StochasticControl.BeliefBellman
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Telescoping certificates for approximately minimizing belief policies. -/

open Filter
open scoped BigOperators Topology

namespace MathLibrary.StochasticControl.PartialObservation

open AverageCost (mean_add)
open Discounted (mean_mono)

noncomputable section

universe u v w
variable {S : Type u} {A : Type v} {O : Type w} [Fintype S] [Fintype A] [Fintype O]

/-- Math Workspace anchor: h-dadbcdc562be9321

The terminal bias is integrated over the actual finite history policy. -/
def expectedTerminalBelief (K : Kernel S A O) (fallback : Distribution S) (h : Distribution S → ℝ) :
    {n : ℕ} → Policy A O n → Distribution S → ℝ
  | 0, .stop, b => h b
  | _ + 1, .step μ next, b =>
    μ.mean fun a => (observationLaw K b a).mean fun o =>
      expectedTerminalBelief K fallback h (next a o) (posterior K fallback b a o)

def beliefAverageResidual (K : Kernel S A O) (fallback : Distribution S) (c : S → A → ℝ)
    (g : ℝ) (h : Distribution S → ℝ) (b : Distribution S) (a : A) : ℝ :=
  actionCost K c 1 fallback h b a - g - h b

/-- Math Workspace anchor: h-dadbcdc562be9321

The residual certificate follows every original positive-probability action and observation branch. -/
def Policy.boundedBeliefResidual (K : Kernel S A O) (fallback : Distribution S) (c : S → A → ℝ)
    (g : ℝ) (h : Distribution S → ℝ) (ε : ℕ → ℝ) :
    {n : ℕ} → Policy A O n → ℕ → Distribution S → Prop
  | 0, .stop, _, _ => True
  | _ + 1, .step μ next, t, b =>
    (∀ a, 0 < μ.weight a → 0 ≤ beliefAverageResidual K fallback c g h b a ∧
      beliefAverageResidual K fallback c g h b a ≤ ε t) ∧
    ∀ a o, 0 < μ.weight a → 0 < observationMass K b a o →
      (next a o).boundedBeliefResidual K fallback c g h ε (t + 1) (posterior K fallback b a o)

omit [Fintype A] in
/-- Math Workspace anchor: h-dadbcdc562be9321

An epsilon-minimizing action has residual between zero and the specified error under the equation. -/
theorem approximate_minimizer_belief_residual [Fintype A] [Nonempty A]
    (K : Kernel S A O) (fallback : Distribution S) (c : S → A → ℝ)
    (g : ℝ) (h : Distribution S → ℝ) (b : Distribution S) (a : A) (ε : ℝ)
    (hsolve : g + h b = finiteMin (actionCost K c 1 fallback h b))
    (hnear : actionCost K c 1 fallback h b a ≤ finiteMin (actionCost K c 1 fallback h b) + ε) :
    0 ≤ beliefAverageResidual K fallback c g h b a ∧
      beliefAverageResidual K fallback c g h b a ≤ ε := by
  have hl := finiteMin_le (actionCost K c 1 fallback h b) a
  unfold beliefAverageResidual
  exact ⟨by linarith only [hl, hsolve], by linarith only [hnear, hsolve]⟩

private theorem mean_le_of_positive_support {X : Type*} [Fintype X] (p : Distribution X) {f g : X → ℝ}
    (h : ∀ x, 0 < p.weight x → f x ≤ g x) : p.mean f ≤ p.mean g := by
  unfold Distribution.mean
  apply Finset.sum_le_sum
  intro x _
  rcases (p.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hx) hx.le

theorem expectedTerminalBelief_bounds (K : Kernel S A O) (fallback : Distribution S)
    (h : Distribution S → ℝ) {m M : ℝ} (hb : ∀ b, m ≤ h b ∧ h b ≤ M)
    {n : ℕ} (π : Policy A O n) (b : Distribution S) : m ≤ expectedTerminalBelief K fallback h π b ∧
      expectedTerminalBelief K fallback h π b ≤ M := by
  induction π generalizing b with
  | stop => exact hb b
  | step μ next ih =>
    simp only [expectedTerminalBelief]
    have hlow (a : A) : m ≤ (observationLaw K b a).mean
        (fun o => expectedTerminalBelief K fallback h (next a o) (posterior K fallback b a o)) := by
      simpa only [Distribution.mean_const] using mean_mono (observationLaw K b a) (f := fun _ => m)
        (fun o => (ih a o (posterior K fallback b a o)).1)
    have hupp (a : A) : (observationLaw K b a).mean
        (fun o => expectedTerminalBelief K fallback h (next a o) (posterior K fallback b a o)) ≤ M := by
      simpa only [Distribution.mean_const] using mean_mono (observationLaw K b a) (g := fun _ => M)
        (fun o => (ih a o (posterior K fallback b a o)).2)
    exact ⟨by simpa only [Distribution.mean_const] using mean_mono μ (f := fun _ => m) hlow,
      by simpa only [Distribution.mean_const] using mean_mono μ (g := fun _ => M) hupp⟩

private theorem adjusted_policy_cost_step (K : Kernel S A O) (fallback : Distribution S)
    (c : S → A → ℝ) (h : Distribution S → ℝ) (b : Distribution S) {n : ℕ}
    (μ : Distribution A) (next : A → O → Policy A O n) :
    expectedCost K c (fun _ => 0) 1 b (.step μ next) +
      expectedTerminalBelief K fallback h (.step μ next) b =
      μ.mean (fun a => b.mean (fun x => c x a) + (observationLaw K b a).mean (fun o =>
        expectedCost K c (fun _ => 0) 1 (posterior K fallback b a o) (next a o) +
        expectedTerminalBelief K fallback h (next a o) (posterior K fallback b a o))) := by
  rw [expectedCost_step K c (fun _ => 0) 1 b fallback]
  simp only [one_mul, expectedTerminalBelief, ← mean_add]
  congr 1
  funext a
  rw [add_assoc]
  congr 1
  change (observationLaw K b a).mean
      (fun o => expectedCost K c (fun _ => 0) 1 (posterior K fallback b a o) (next a o)) +
      (observationLaw K b a).mean
        (fun o => expectedTerminalBelief K fallback h (next a o) (posterior K fallback b a o)) = _
  exact (mean_add _ _ _).symm

/-- Math Workspace anchor: h-dadbcdc562be9321

The actual finite cost satisfies the exact telescope with expected terminal bias on both sides. -/
theorem finite_belief_cost_telescopes (K : Kernel S A O) (fallback : Distribution S)
    (c : S → A → ℝ) (g : ℝ) (h : Distribution S → ℝ) (ε : ℕ → ℝ)
    {n : ℕ} (π : Policy A O n) (t : ℕ) (b : Distribution S)
    (hn : π.boundedBeliefResidual K fallback c g h ε t b) :
    let C := expectedCost K c (fun _ => 0) 1 b π
    let H := expectedTerminalBelief K fallback h π b
    0 ≤ C - (n : ℝ) * g - h b + H ∧
      C - (n : ℝ) * g - h b + H ≤ ∑ i ∈ Finset.range n, ε (t + i) := by
  induction π generalizing t b with
  | stop => simp [expectedCost, stateCost, expectedTerminalBelief]
  | @step n μ next ih =>
    let R := ∑ i ∈ Finset.range n, ε (t + 1 + i)
    let W := (n : ℝ) * g
    let T (a : A) (o : O) :=
      expectedCost K c (fun _ => 0) 1 (posterior K fallback b a o) (next a o) +
        expectedTerminalBelief K fallback h (next a o) (posterior K fallback b a o)
    have ht (a : A) (o : O) (ha : 0 < μ.weight a) (ho : 0 < observationMass K b a o) :
        W + h (posterior K fallback b a o) ≤ T a o ∧
          T a o ≤ W + R + h (posterior K fallback b a o) := by
      have htail := ih a o (t + 1) (posterior K fallback b a o) (hn.2 a o ha ho)
      change 0 ≤ expectedCost K c (fun _ => 0) 1 (posterior K fallback b a o) (next a o) -
        W - h (posterior K fallback b a o) +
        expectedTerminalBelief K fallback h (next a o) (posterior K fallback b a o) ∧
        _ ≤ R at htail
      constructor <;> dsimp only [T] <;> linarith only [htail.1, htail.2]
    have hact (a : A) (ha : 0 < μ.weight a) :
        W + g + h b ≤ b.mean (fun x => c x a) + (observationLaw K b a).mean (T a) ∧
          b.mean (fun x => c x a) + (observationLaw K b a).mean (T a) ≤ W + g + h b + (ε t + R) := by
      have hl := mean_le_of_positive_support (observationLaw K b a)
        (f := fun o => W + h (posterior K fallback b a o)) (g := T a) (fun o ho => (ht a o ha ho).1)
      have hu := mean_le_of_positive_support (observationLaw K b a)
        (f := T a) (g := fun o => W + R + h (posterior K fallback b a o)) (fun o ho => (ht a o ha ho).2)
      rw [Distribution.mean_const_add] at hl hu
      have hr := hn.1 a ha
      change 0 ≤ b.mean (fun x => c x a) + 1 * (observationLaw K b a).mean
        (fun o => h (posterior K fallback b a o)) - g - h b ∧
        b.mean (fun x => c x a) + 1 * (observationLaw K b a).mean
          (fun o => h (posterior K fallback b a o)) - g - h b ≤ ε t at hr
      simp only [one_mul] at hr
      exact ⟨by linarith only [hl, hr.1], by linarith only [hu, hr.2]⟩
    have hc := adjusted_policy_cost_step K fallback c h b μ next
    change _ = μ.mean (fun a => b.mean (fun x => c x a) + (observationLaw K b a).mean (T a)) at hc
    have hl := mean_le_of_positive_support μ (f := fun _ => W + g + h b)
      (g := fun a => b.mean (fun x => c x a) + (observationLaw K b a).mean (T a))
      (fun a ha => (hact a ha).1)
    have hu := mean_le_of_positive_support μ (f := fun a => b.mean (fun x => c x a) + (observationLaw K b a).mean (T a))
      (g := fun _ => W + g + h b + (ε t + R)) (fun a ha => (hact a ha).2)
    rw [Distribution.mean_const, ← hc] at hl hu
    have he : (∑ i ∈ Finset.range (n + 1), ε (t + i)) = ε t + R := by
      rw [Finset.sum_range_succ', Nat.add_zero, add_comm (ε t)]
      congr 1
      unfold R
      exact Finset.sum_congr rfl fun i _ => congrArg ε (by omega)
    dsimp only
    rw [he, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    dsimp only [W] at hl hu
    exact ⟨by linarith only [hl], by linarith only [hu]⟩

/-- Math Workspace anchor: h-dadbcdc562be9321

The bias range bounds the two finite-horizon errors with the stated accumulated residual on the upper side. -/
theorem finite_belief_cost_span_bound (K : Kernel S A O) (fallback : Distribution S)
    (c : S → A → ℝ) (g : ℝ) (h : Distribution S → ℝ) (ε : ℕ → ℝ)
    {lo hi : ℝ} (hb : ∀ b, lo ≤ h b ∧ h b ≤ hi) {n : ℕ} (π : Policy A O n) (t : ℕ) (b : Distribution S)
    (hn : π.boundedBeliefResidual K fallback c g h ε t b) :
    (n : ℝ) * g - (hi - lo) ≤ expectedCost K c (fun _ => 0) 1 b π ∧
      expectedCost K c (fun _ => 0) 1 b π ≤ (n : ℝ) * g + (hi - lo) + ∑ i ∈ Finset.range n, ε (t + i) := by
  have hm := expectedTerminalBelief_bounds K fallback h hb π b
  have hs := finite_belief_cost_telescopes K fallback c g h ε π t b hn
  exact ⟨by linarith only [hm.2, hs.1, (hb b).1], by linarith only [hm.1, hs.2, (hb b).2]⟩

/-- Math Workspace anchor: h-dadbcdc562be9321

The actual expected average costs have the claimed lower and upper limits, interpreted in the extended reals. -/
theorem average_belief_cost_with_residual (K : Kernel S A O) (fallback b : Distribution S)
    (c : S → A → ℝ) (g : ℝ) (h : Distribution S → ℝ) (ε : ℕ → ℝ)
    {lo hi : ℝ} (hb : ∀ b, lo ≤ h b ∧ h b ≤ hi)
    (π : (n : ℕ) → Policy A O n)
    (hπ : ∀ n, (π n).boundedBeliefResidual K fallback c g h ε 0 b) :
    let averageCost (n : ℕ) : EReal := ↑(expectedCost K c (fun _ => 0) 1 b (π n) / (n : ℝ))
    let averageError (n : ℕ) : EReal := ↑((∑ i ∈ Finset.range n, ε i) / (n : ℝ))
    (g : EReal) ≤ liminf averageCost atTop ∧
      limsup averageCost atTop ≤ (g : EReal) + limsup averageError atTop := by
  let J (n : ℕ) : EReal := ↑(expectedCost K c (fun _ => 0) 1 b (π n) / (n : ℝ))
  let E (n : ℕ) : EReal := ↑((∑ i ∈ Finset.range n, ε i) / (n : ℝ))
  let L (n : ℕ) : EReal := ↑(g - (hi - lo) / (n : ℝ))
  let U (n : ℕ) : EReal := ↑(g + (hi - lo) / (n : ℝ))
  have he (n : ℕ) (hn : 0 < n) : L n ≤ J n ∧ J n ≤ U n + E n := by
    have hs := finite_belief_cost_span_bound K fallback c g h ε hb (π n) 0 b (hπ n)
    simp only [zero_add] at hs
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    constructor
    · change (↑(g - (hi - lo) / (n : ℝ)) : EReal) ≤ ↑(expectedCost K c (fun _ => 0) 1 b (π n) / (n : ℝ))
      apply EReal.coe_le_coe_iff.mpr
      apply (le_div_iff₀ hn').mpr
      rw [sub_mul, div_mul_cancel₀ _ hn'.ne', mul_comm g]
      exact hs.1
    · change (↑(expectedCost K c (fun _ => 0) 1 b (π n) / (n : ℝ)) : EReal) ≤
        ↑(g + (hi - lo) / (n : ℝ)) + ↑((∑ i ∈ Finset.range n, ε i) / (n : ℝ))
      rw [← EReal.coe_add]
      apply EReal.coe_le_coe_iff.mpr
      apply (div_le_iff₀ hn').mpr
      rw [add_mul, add_mul, div_mul_cancel₀ _ hn'.ne', div_mul_cancel₀ _ hn'.ne', mul_comm g]
      exact hs.2
  have hd : Tendsto (fun n : ℕ => (hi - lo) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto L atTop (𝓝 (g : EReal)) := by
    simpa only [sub_zero, Function.comp_apply, L] using
      (continuous_coe_real_ereal.tendsto (g - 0)).comp (tendsto_const_nhds.sub hd)
  have hu : Tendsto U atTop (𝓝 (g : EReal)) := by
    simpa only [add_zero, Function.comp_apply, U] using
      (continuous_coe_real_ereal.tendsto (g + 0)).comp (tendsto_const_nhds.add hd)
  have hLJ : L ≤ᶠ[atTop] J := (eventually_gt_atTop 0).mono fun n hn => (he n hn).1
  have hJU : J ≤ᶠ[atTop] U + E := (eventually_gt_atTop 0).mono fun n hn => (he n hn).2
  have h₁ := liminf_le_liminf hLJ
  rw [hl.liminf_eq] at h₁
  have h₂ := limsup_le_limsup hJU
  have huE : limsup (U + E) atTop ≤ (g : EReal) + limsup E atTop := by
    have hnBot : limsup U atTop ≠ ⊥ := by rw [hu.limsup_eq]; exact EReal.coe_ne_bot g
    have hnTop : limsup U atTop ≠ ⊤ := by rw [hu.limsup_eq]; exact EReal.coe_ne_top g
    have hh := EReal.limsup_add_le (v := E) (.inl hnBot) (.inl hnTop)
    rwa [hu.limsup_eq] at hh
  exact ⟨h₁, h₂.trans huE⟩

end

end MathLibrary.StochasticControl.PartialObservation
