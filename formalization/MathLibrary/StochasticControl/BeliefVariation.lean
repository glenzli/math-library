import MathLibrary.StochasticControl.BeliefAlphaExamples
import MathLibrary.StochasticProcesses.TotalVariation

/-! Total variation bounds for finite belief costs, and the value of a free observation. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation

open StochasticProcesses (tvDistance tvDistance_symm tvDistance_positive_negative_mass tvDistance_nonneg)
open AverageCost (mean_scale)

noncomputable section

variable {S A O : Type*}

structure CostBounds (c : S → A → ℝ) (terminal : S → ℝ) where
  stageLower : ℝ
  stageUpper : ℝ
  terminalLower : ℝ
  terminalUpper : ℝ
  stage_order : stageLower ≤ stageUpper
  terminal_order : terminalLower ≤ terminalUpper
  stage_mem : ∀ x a, c x a ∈ Set.Icc stageLower stageUpper
  terminal_mem : ∀ x, terminal x ∈ Set.Icc terminalLower terminalUpper

def extremalCostBounds [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (c : S → A → ℝ) (terminal : S → ℝ) : CostBounds c terminal where
  stageLower := finiteMin fun z : S × A => c z.1 z.2
  stageUpper := Finset.univ.sup' Finset.univ_nonempty fun z : S × A => c z.1 z.2
  terminalLower := finiteMin terminal
  terminalUpper := Finset.univ.sup' Finset.univ_nonempty terminal
  stage_order := by
    let z : S × A := Classical.choice inferInstance
    exact (finiteMin_le (fun w : S × A => c w.1 w.2) z).trans
      (Finset.le_sup' (fun w : S × A => c w.1 w.2) (Finset.mem_univ z))
  terminal_order := by
    let x : S := Classical.choice inferInstance
    exact (finiteMin_le terminal x).trans (Finset.le_sup' terminal (Finset.mem_univ x))
  stage_mem x a := ⟨finiteMin_le (fun z : S × A => c z.1 z.2) (x, a),
    Finset.le_sup' (fun z : S × A => c z.1 z.2) (Finset.mem_univ (x, a))⟩
  terminal_mem x := ⟨finiteMin_le terminal x, Finset.le_sup' terminal (Finset.mem_univ x)⟩

theorem extremalCosts_attained [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (c : S → A → ℝ) (terminal : S → ℝ) :
    let B := extremalCostBounds c terminal
    (∃ x a, c x a = B.stageLower) ∧ (∃ x a, c x a = B.stageUpper) ∧
      (∃ x, terminal x = B.terminalLower) ∧ (∃ x, terminal x = B.terminalUpper) := by
  obtain ⟨⟨i, a⟩, h₁⟩ := finiteMin_attained (fun z : S × A => c z.1 z.2)
  obtain ⟨⟨j, b⟩, _, h₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun z : S × A => c z.1 z.2)
  obtain ⟨x, h₃⟩ := finiteMin_attained terminal
  obtain ⟨y, _, h₄⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty terminal
  exact ⟨⟨i, a, h₁⟩, ⟨j, b, h₂.symm⟩, ⟨x, h₃⟩, ⟨y, h₄.symm⟩⟩

def discountWeight (γ : ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, γ ^ j

theorem discountWeight_succ (γ : ℝ) (n : ℕ) : discountWeight γ (n + 1) = 1 + γ * discountWeight γ n := by
  rw [discountWeight, Finset.sum_range_succ', pow_zero, discountWeight, Finset.mul_sum, add_comm]
  exact congrArg (fun x : ℝ => 1 + x) (Finset.sum_congr rfl fun j _ => by rw [pow_succ, mul_comm])

namespace CostBounds

variable {c : S → A → ℝ} {terminal : S → ℝ}

def horizonLower (B : CostBounds c terminal) (γ : ℝ) (n : ℕ) : ℝ :=
  B.stageLower * discountWeight γ n + γ ^ n * B.terminalLower

def horizonUpper (B : CostBounds c terminal) (γ : ℝ) (n : ℕ) : ℝ :=
  B.stageUpper * discountWeight γ n + γ ^ n * B.terminalUpper

/-- Math Workspace anchor: h-b4d3919edfc17c1a

The exact width of the common finite discounted cost interval. -/
def width (B : CostBounds c terminal) (γ : ℝ) (n : ℕ) : ℝ :=
  (B.stageUpper - B.stageLower) * discountWeight γ n + γ ^ n * (B.terminalUpper - B.terminalLower)

theorem horizonLower_succ (B : CostBounds c terminal) (γ : ℝ) (n : ℕ) :
    B.horizonLower γ (n + 1) = B.stageLower + γ * B.horizonLower γ n := by
  rw [horizonLower, horizonLower, discountWeight_succ, pow_succ]
  ring

theorem horizonUpper_succ (B : CostBounds c terminal) (γ : ℝ) (n : ℕ) :
    B.horizonUpper γ (n + 1) = B.stageUpper + γ * B.horizonUpper γ n := by
  rw [horizonUpper, horizonUpper, discountWeight_succ, pow_succ]
  ring

theorem horizon_width (B : CostBounds c terminal) (γ : ℝ) (n : ℕ) :
    B.horizonUpper γ n - B.horizonLower γ n = B.width γ n := by
  unfold horizonUpper horizonLower width
  ring

theorem width_nonneg (B : CostBounds c terminal) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) : 0 ≤ B.width γ n :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr B.stage_order) (Finset.sum_nonneg fun _ _ => pow_nonneg hγ _))
    (mul_nonneg (pow_nonneg hγ _) (sub_nonneg.mpr B.terminal_order))

theorem stateCost_mem [Fintype S] [Fintype A] [Fintype O] (B : CostBounds c terminal)
    (K : Kernel S A O) {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (π : Policy A O n) (x : S) :
    stateCost K c terminal γ π x ∈ Set.Icc (B.horizonLower γ n) (B.horizonUpper γ n) := by
  induction π generalizing x with
  | stop => simpa [stateCost, horizonLower, horizonUpper, discountWeight] using B.terminal_mem x
  | @step n μ next ih =>
      rw [stateCost, horizonLower_succ, horizonUpper_succ, ← μ.mean_const (B.stageLower + γ * B.horizonLower γ n),
        ← μ.mean_const (B.stageUpper + γ * B.horizonUpper γ n)]
      constructor
      · apply Discounted.mean_mono
        intro a
        refine add_le_add (B.stage_mem x a).1 (mul_le_mul_of_nonneg_left ?_ hγ)
        rw [← (K x a).mean_const (B.horizonLower γ n)]
        exact Discounted.mean_mono _ fun z => (ih a z.2 z.1).1
      · apply Discounted.mean_mono
        intro a
        refine add_le_add (B.stage_mem x a).2 (mul_le_mul_of_nonneg_left ?_ hγ)
        rw [← (K x a).mean_const (B.horizonUpper γ n)]
        exact Discounted.mean_mono _ fun z => (ih a z.2 z.1).2

end CostBounds

variable [Fintype S]

/-- Math Workspace anchor: h-c33d9df5f240d483

An interval bounds the difference of expectations by its width times total variation. -/
theorem abs_mean_sub_le_tv (b b' : Distribution S) (f : S → ℝ) {l u : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc l u) : |b.mean f - b'.mean f| ≤ (u - l) * tvDistance b.weight b'.weight := by
  obtain ⟨hpos, hneg⟩ := tvDistance_positive_negative_mass ⟨b.nonneg, b.sum_eq_one⟩ ⟨b'.nonneg, b'.sum_eq_one⟩
  let g (x : S) := f x - l
  have he : b.mean f - b'.mean f = ∑ x, (b.weight x - b'.weight x) * g x := by
    calc
      _ = b.mean g - b'.mean g := by
        change _ = b.mean (fun x => f x - l) - b'.mean (fun x => f x - l)
        rw [Distribution.mean_sub, Distribution.mean_sub, Distribution.mean_const, Distribution.mean_const]
        ring
      _ = _ := by simp only [Distribution.mean, sub_mul, Finset.sum_sub_distrib]
  have hbound (r : S → ℝ) : (∑ x, r x * g x) ≤ (∑ x, max (r x) 0) * (u - l) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ =>
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr (hf x).1)).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (hf x).2 l) (le_max_right _ _))
  have h₁ := hbound (fun x => b.weight x - b'.weight x)
  have h₂ := hbound (fun x => -(b.weight x - b'.weight x))
  simp only [hpos] at h₁
  simp only [hneg, neg_mul, Finset.sum_neg_distrib] at h₂
  rw [he, abs_le, mul_comm (u - l)]
  exact ⟨by linarith only [h₂], h₁⟩

namespace Alpha

theorem lowerEnvelope_difference_le {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) (b b' : Distribution S)
    {l u : ℝ} (h : ∀ f ∈ Γ, ∀ x, f x ∈ Set.Icc l u) :
    lowerEnvelope Γ hΓ b.weight - lowerEnvelope Γ hΓ b'.weight ≤ (u - l) * tvDistance b.weight b'.weight := by
  obtain ⟨α, hα, hh⟩ := lowerEnvelope_attained hΓ b'.weight
  have ha := (le_abs_self _).trans (abs_mean_sub_le_tv b b' α (h α hα))
  rw [hh, linearCost_mean]
  exact (sub_le_sub_right (lowerEnvelope_le hΓ b.weight hα) _).trans ha

theorem lowerEnvelope_abs_difference_le {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) (b b' : Distribution S)
    {l u : ℝ} (h : ∀ f ∈ Γ, ∀ x, f x ∈ Set.Icc l u) :
    |lowerEnvelope Γ hΓ b.weight - lowerEnvelope Γ hΓ b'.weight| ≤ (u - l) * tvDistance b.weight b'.weight := by
  have hh := lowerEnvelope_difference_le hΓ b' b h
  rw [tvDistance_symm b'.weight b.weight] at hh
  exact abs_sub_le_iff.mpr ⟨lowerEnvelope_difference_le hΓ b b' h, hh⟩

open Classical in
theorem costVectors_mem [Fintype A] [Fintype O] (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ)
    (B : CostBounds c terminal) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) {f : S → ℝ}
    (hf : f ∈ vectors K c terminal γ n) (x : S) : f x ∈ Set.Icc (B.horizonLower γ n) (B.horizonUpper γ n) := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf
  exact B.stateCost_mem K hγ (treePolicy t) x

/-- Math Workspace anchor: h-c33d9df5f240d483

Equation (6.5) for the actual finite-horizon belief value, with the precise interval width. -/
theorem beliefValue_tv_bound [Fintype A] [Fintype O] [Nonempty A] (K : Kernel S A O) (c : S → A → ℝ)
    (terminal : S → ℝ) (B : CostBounds c terminal) {γ : ℝ} (hγ : 0 ≤ γ) (d b b' : Distribution S) (n : ℕ) :
    |beliefValue K c terminal γ d n b - beliefValue K c terminal γ d n b'| ≤ B.width γ n * tvDistance b.weight b'.weight := by
  rw [beliefValue_eq_lowerEnvelope K c terminal γ d hγ n b, beliefValue_eq_lowerEnvelope K c terminal γ d hγ n b',
    ← B.horizon_width γ n]
  exact lowerEnvelope_abs_difference_le _ _ _ fun _ hf x => costVectors_mem K c terminal B hγ n hf x

variable [Fintype A] [Nonempty A] [Fintype O]

def observationGainBound {c : S → A → ℝ} {terminal : S → ℝ} (B : CostBounds c terminal) (γ : ℝ) (d b : Distribution S)
    (Q : S → Distribution O) (n : ℕ) : ℝ :=
  B.width γ n * (observationLaw (observeOnly Q) b PUnit.unit).mean
    (fun o => tvDistance (posterior (observeOnly Q) d b PUnit.unit o).weight b.weight)

/-- Math Workspace anchor: h-aeafc1289b0d8b1e

The gain from a free observation is bounded by the expected total variation of the updated belief. -/
theorem observed_gain_bounds (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (B : CostBounds c terminal)
    {γ : ℝ} (hγ : 0 ≤ γ) (d b : Distribution S) (Q : S → Distribution O) (n : ℕ) :
    0 ≤ beliefValue K c terminal γ d n b - observedValue K c terminal γ d b Q n ∧
      beliefValue K c terminal γ d n b - observedValue K c terminal γ d b Q n ≤ observationGainBound B γ d b Q n := by
  refine ⟨sub_nonneg.mpr (observedValue_le K c terminal γ hγ d b Q n), ?_⟩
  let w := observationLaw (observeOnly Q) b PUnit.unit
  let P := posterior (observeOnly Q) d b PUnit.unit
  have h := Discounted.mean_mono w (f := fun o => beliefValue K c terminal γ d n b - beliefValue K c terminal γ d n (P o))
    (g := fun o => B.width γ n * tvDistance (P o).weight b.weight) fun o => by
      have hb := (le_abs_self _).trans (beliefValue_tv_bound K c terminal B hγ d b (P o) n)
      rwa [tvDistance_symm b.weight (P o).weight] at hb
  rw [Distribution.mean_sub, Distribution.mean_const, mean_scale] at h
  exact h

theorem fee_above_bound_unprofitable (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ)
    (B : CostBounds c terminal) {γ : ℝ} (hγ : 0 ≤ γ) (d b : Distribution S) (Q : S → Distribution O) (n : ℕ)
    {fee : ℝ} (hfee : observationGainBound B γ d b Q n < fee) :
    beliefValue K c terminal γ d n b < fee + observedValue K c terminal γ d b Q n := by
  have h := (observed_gain_bounds K c terminal B hγ d b Q n).2
  linarith only [h, hfee]

theorem fee_above_bound_any_continuation (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ)
    (B : CostBounds c terminal) {γ : ℝ} (hγ : 0 ≤ γ) (d b : Distribution S) (Q : S → Distribution O) (n : ℕ)
    {fee : ℝ} (hfee : observationGainBound B γ d b Q n < fee) (π : O → Policy A O n) :
    beliefValue K c terminal γ d n b < fee + (observationLaw (observeOnly Q) b PUnit.unit).mean
      (fun o => expectedCost K c terminal γ (posterior (observeOnly Q) d b PUnit.unit o) (π o)) := by
  refine (fee_above_bound_unprofitable K c terminal B hγ d b Q n hfee).trans_le (add_le_add le_rfl ?_)
  exact Discounted.mean_mono _ fun o => beliefValue_le_expectedCost K c terminal γ d hγ (π o) _

end Alpha

end

end MathLibrary.StochasticControl.PartialObservation
