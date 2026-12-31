import MathLibrary.StochasticControl.BeliefVanishingDiscount
import MathLibrary.StochasticControl.BeliefAverageResidual
import MathLibrary.StochasticControl.BeliefVariation

/-! The average-cost equation and its optimality implications for actual positive posterior kernels. -/

open scoped BigOperators BoundedContinuousFunction
open Filter Set Topology

namespace MathLibrary.StochasticControl.PartialObservation

open AverageCost (le_upper_value lower_value_le span span_nonneg upper_value)
open StochasticProcesses (tvDistance_nonneg)

noncomputable section

universe u v w
variable {S : Type u} {A : Type v} {O : Type w}
variable [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]

/-- Math Workspace anchor: h-99fe3b9712a8c089

The stage cost coefficient is the largest hidden-state cost span over all actions. -/
def beliefStageCostSlope (c : S → A → ℝ) : ℝ :=
  upper_value (fun a => span (fun x => c x a))

omit [Fintype O] [Nonempty O] in
theorem beliefStageCostSlope_nonneg (c : S → A → ℝ) : 0 ≤ beliefStageCostSlope c := by
  let a := Classical.arbitrary A
  exact (span_nonneg (fun x => c x a)).trans (le_upper_value (fun a => span (fun x => c x a)) a)

omit [Fintype O] [Nonempty O] in
/-- Math Workspace anchor: h-99fe3b9712a8c089

The actual expected stage cost has the stated Hilbert Lipschitz bound. -/
theorem belief_stage_cost_hilbert_lipschitz (c : S → A → ℝ) (b d : Distribution S)
    (hb : ∀ x, 0 < b.weight x) (hd : ∀ x, 0 < d.weight x) (a : A) :
    |b.mean (fun x => c x a) - d.mean (fun x => c x a)| ≤
      beliefStageCostSlope c * hilbertDistance b.weight d.weight := by
  have hi := abs_mean_sub_le_tv b d (fun x => c x a) fun x =>
    ⟨lower_value_le (fun x => c x a) x, le_upper_value (fun x => c x a) x⟩
  refine hi.trans ((mul_le_mul_of_nonneg_left (tvDistance_le_hilbert b d hb hd) (span_nonneg _)).trans ?_)
  exact mul_le_mul_of_nonneg_right (le_upper_value (fun a => span (fun x => c x a)) a)
    (hilbertDistance_nonneg _ _)

variable (P : A → S → Distribution S) (G : A → S → Distribution O) (fallback : Distribution S)

/-- Math Workspace anchor: h-99fe3b9712a8c089

The source coefficient is the shared-observation contraction plus the diameter times total-variation row bound. -/
def beliefAverageContraction (ε M : ℝ) : ℝ :=
  (1 - ε / M) + 2 * Real.log (1 / (ε * observationLikelihoodFloor G)) * beliefMixingCoefficient P

section Core

variable {ε M ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ)
variable (rows : ∀ a x y, ε ≤ (P a x).weight y ∧ (P a x).weight y ≤ M)
variable (obs : ∀ a y o, ζ ≤ (G a y).weight o)

private def hilbertPosterior (b : Distribution S) (a : A) (o : O) :
    HilbertBeliefCore (S := S) (ε * ζ) :=
  ⟨⟨posterior (productObservationKernel P G) fallback b a o,
    productObservationKernel_posterior_mem_core P G fallback b a o hε hζ (rows a) (fun y => obs a y o)⟩⟩

omit [Fintype A] [Nonempty A] [Nonempty O] in
private theorem hilbertPosterior_continuous (a : A) (o : O) :
    letI := beliefCoreHilbertMetric (S := S) (mul_pos hε hζ)
    Continuous (fun b => hilbertPosterior P G fallback hε hζ rows obs b a o) := by
  letI := beliefCoreHilbertMetric (S := S) (mul_pos hε hζ)
  have hp : Continuous (fun b => posterior (productObservationKernel P G) fallback b a o) := by
    refine continuous_iff_continuousAt.mpr fun b => posterior_continuousAt_of_pos _ fallback b a o ?_
    exact productObservationKernel_observationMass_pos P G b a o hε (rows a) (fun y => hζ.trans_le (obs a y o))
  exact (beliefCore_toHilbert_continuous (mul_pos hε hζ)).comp (hp.subtype_mk _)

private def compactBeliefModel (c : S → A → ℝ) :
    letI := beliefCoreHilbertMetric (S := S) (mul_pos hε hζ)
    CompactBeliefControl (HilbertBeliefCore (S := S) (ε * ζ)) A O := by
  letI := beliefCoreHilbertMetric (S := S) (mul_pos hε hζ)
  let K := productObservationKernel P G
  have hb : Continuous (fun b : HilbertBeliefCore (S := S) (ε * ζ) => b.belief.val) :=
    continuous_subtype_val.comp (beliefCoreHilbertHomeomorph (S := S) (mul_pos hε hζ)).symm.continuous
  exact
    { cost := fun b a => b.belief.val.mean (fun x => c x a)
      law := fun b a => observationLaw K b.belief.val a
      next := fun b a o => hilbertPosterior P G fallback hε hζ rows obs b.belief.val a o
      cost_continuous := fun a => (continuous_mean (fun x => c x a)).comp hb
      weight_continuous := fun a o => (observationMass_continuous K a o).comp hb
      next_continuous := fun a o => (hilbertPosterior_continuous P G fallback hε hζ rows obs a o).comp hb }

end Core

set_option maxHeartbeats 800000 in
/-- Math Workspace anchor: h-99fe3b9712a8c089

The actual product observation kernel has the required equation and precise Hilbert slope. -/
theorem product_belief_average_equation (c : S → A → ℝ) {ε M : ℝ} (hε : 0 < ε)
    (rows : ∀ a x y, ε ≤ (P a x).weight y ∧ (P a x).weight y ≤ M)
    (hG : ∀ a y o, 0 < (G a y).weight o)
    (hη : beliefAverageContraction P G ε M < 1) :
    let K := productObservationKernel P G
    let δ := ε * observationLikelihoodFloor G
    ∃ g : ℝ, ∃ h : Distribution S →ᵇ ℝ,
      (∀ b, g + h b = finiteMin (actionCost K c 1 fallback h b)) ∧
      ∀ b ∈ beliefCore δ, ∀ d ∈ beliefCore δ,
        |h b - h d| ≤ (beliefStageCostSlope c / (1 - beliefAverageContraction P G ε M)) *
          hilbertDistance b.weight d.weight := by
  let K := productObservationKernel P G
  let ζ := observationLikelihoodFloor G
  let τ := beliefMixingCoefficient P
  let η := beliefAverageContraction P G ε M
  let δ := ε * ζ
  let D := 2 * Real.log (1 / δ)
  obtain ⟨hζ, -, obs⟩ := observationLikelihoodFloor_attained G hG
  have hδ : 0 < δ := mul_pos hε hζ
  letI := beliefCoreHilbertMetric (S := S) hδ
  letI := beliefCoreHilbertMetric_compact (S := S) hδ
  let m := compactBeliefModel P G fallback hε hζ rows obs c
  let a : A := Classical.arbitrary A
  let x : S := Classical.arbitrary S
  let o : O := Classical.arbitrary O
  let z := hilbertPosterior P G fallback hε hζ rows obs fallback a o
  have hm : ε ≤ M := (rows a x x).1.trans (rows a x x).2
  have hM : 0 < M := hε.trans_le hm
  have hτ := (beliefMixingCoefficient_attained P).2
  have hD (b d : HilbertBeliefCore (S := S) δ) : dist b d ≤ D :=
    beliefCore_hilbert_diameter hδ b.belief.2 d.belief.2
  have hη₀ : 0 ≤ η := add_nonneg (positive_belief_contraction_factor hε hm).1
    (mul_nonneg (dist_nonneg.trans (hD z z)) ((tvDistance_nonneg _ _).trans (hτ a x x)))
  have hcost (b d : HilbertBeliefCore (S := S) δ) (a : A) :
      |m.cost b a - m.cost d a| ≤ beliefStageCostSlope c * dist b d :=
    belief_stage_cost_hilbert_lipschitz c b.belief.val d.belief.val
      (fun x => hδ.trans_le (b.belief.2 x)) (fun x => hδ.trans_le (d.belief.2 x)) a
  have hstep (L : ℝ) (hL : 0 ≤ L) (h : HilbertBeliefCore (S := S) δ →ᵇ ℝ)
      (hh : ∀ b d, |h b - h d| ≤ L * dist b d) (b d : HilbertBeliefCore (S := S) δ) (a : A) :
      |m.future h b a - m.future h d a| ≤ (η * L) * dist b d := by
    classical
    let V (p : Distribution S) := if hp : p ∈ beliefCore δ then h ⟨⟨p, hp⟩⟩ else 0
    have hV (p : Distribution S) (hp : p ∈ beliefCore δ) (q : Distribution S) (hq : q ∈ beliefCore δ) :
        |V p - V q| ≤ L * hilbertDistance p.weight q.weight := by
      simpa only [V, dif_pos hp, dif_pos hq] using hh ⟨⟨p, hp⟩⟩ ⟨⟨q, hq⟩⟩
    have he (p : HilbertBeliefCore (S := S) δ) :
        nextBeliefAverage K fallback V a p.belief.val = m.future h p a := by
      change (observationLaw K p.belief.val a).mean _ = (observationLaw K p.belief.val a).mean _
      congr 1
      funext i
      have hp : posterior K fallback p.belief.val a i ∈ beliefCore δ :=
        productObservationKernel_posterior_mem_core P G fallback p.belief.val a i hε hζ
          (rows a) (fun j => obs a j i)
      change V (posterior K fallback p.belief.val a i) = h (m.next p a i)
      exact dif_pos hp
    have hs := productObservationKernel_nextBeliefAverage_lipschitz P G fallback b.belief.val d.belief.val V a
      hε hM hζ hL (rows a) (fun o y => obs a y o) (hτ a) b.belief.2 d.belief.2 hV
    change |nextBeliefAverage K fallback V a b.belief.val - nextBeliefAverage K fallback V a d.belief.val| ≤
      L * η * dist b d at hs
    rw [he b, he d, mul_comm L η] at hs
    exact hs
  obtain ⟨g, u, hu, hLip⟩ := m.average_equation (beliefStageCostSlope_nonneg c) hη₀ hη z hD hcost hstep
  let Q (b : Distribution S) (a : A) := b.mean (fun x => c x a) +
    (observationLaw K b a).mean (fun o => u (hilbertPosterior P G fallback hε hζ rows obs b a o))
  have hQ (a : A) : Continuous (fun b => Q b a) := by
    apply (continuous_mean (fun x => c x a)).add
    unfold Distribution.mean
    exact continuous_finset_sum _ fun o _ => (observationMass_continuous K a o).mul
      (u.continuous.comp (hilbertPosterior_continuous P G fallback hε hζ rows obs a o))
  let h : Distribution S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun b => finiteMin (Q b) - g, (finiteMin_continuous Q hQ).sub continuous_const⟩
  have hcore (b : beliefCore (S := S) δ) : h b.val = u ⟨b⟩ := by
    have he := hu ⟨b⟩
    change g + u ⟨b⟩ = finiteMin (Q b.val) at he
    change finiteMin (Q b.val) - g = u ⟨b⟩
    linarith only [he]
  have hactual (b : Distribution S) (a : A) : actionCost K c 1 fallback h b a = Q b a := by
    simp only [actionCost, one_mul, weightedContinuation, Q, Distribution.mean]
    congr 1
    apply Finset.sum_congr rfl
    intro o _
    have hp := productObservationKernel_posterior_mem_core P G fallback b a o hε hζ
      (rows a) (fun y => obs a y o)
    exact congrArg (fun r => observationMass K b a o * r) (hcore ⟨_, hp⟩)
  refine ⟨g, h, ?_, fun b hb d hd => ?_⟩
  · intro b
    rw [show actionCost K c 1 fallback h b = Q b from funext (hactual b)]
    change g + (finiteMin (Q b) - g) = _
    ring
  · rw [hcore ⟨b, hb⟩, hcore ⟨d, hd⟩]
    exact hLip ⟨⟨b, hb⟩⟩ ⟨⟨d, hd⟩⟩

section Policies

variable (K : Kernel S A O) (fallback : Distribution S) (c : S → A → ℝ)
variable (g : ℝ) (h : Distribution S →ᵇ ℝ)
variable (hEq : ∀ b, g + h b = finiteMin (actionCost K c 1 fallback h b))

/-- Math Workspace anchor: h-99fe3b9712a8c089

The stationary rule selects the first minimizing action. -/
def averageBeliefAction (b : Distribution S) : A :=
  firstMinAction (actionCost K c 1 fallback h b)

omit [Nonempty S] [Nonempty O] in
/-- Math Workspace anchor: h-99fe3b9712a8c089

The fixed tie-breaking selector is measurable on the original simplex. -/
theorem averageBeliefAction_measurable [MeasurableSpace A] :
    Measurable (averageBeliefAction K fallback c h) :=
  firstMinAction_measurable _ (actionCost_continuous K c 1 fallback h h.continuous)

/-- Math Workspace anchor: h-99fe3b9712a8c089

Starts with the prescribed first action and uses the stationary rule thereafter. -/
def firstThenAverageBeliefPolicy (b : Distribution S) (a : A) : (n : ℕ) → Policy A O n
  | 0 => .stop
  | n + 1 => .step (Distribution.dirac a) fun k o =>
      policyFromBelief K fallback (fun _ => averageBeliefAction K fallback c h) n (posterior K fallback b k o)

omit [Nonempty S] [Nonempty O] in
theorem firstThenAverageBeliefPolicy_minimizer (b : Distribution S) (n : ℕ) :
    firstThenAverageBeliefPolicy K fallback c h b (averageBeliefAction K fallback c h b) n =
      policyFromBelief K fallback (fun _ => averageBeliefAction K fallback c h) n b := by
  cases n <;> rfl

include hEq in
omit [Nonempty S] [Nonempty O] in
private theorem stationary_belief_residual (E : ℕ → ℝ) (hE : ∀ t, 0 ≤ E t) :
    ∀ n t b, (policyFromBelief K fallback (fun _ => averageBeliefAction K fallback c h) n b).boundedBeliefResidual
      K fallback c g h E t b := by
  classical
  intro n
  induction n with
  | zero => intro _ _; trivial
  | succ n ih =>
      intro t b
      refine ⟨?_, fun a o _ _ => ih (t + 1) (posterior K fallback b a o)⟩
      intro a ha
      have he : a = averageBeliefAction K fallback c h b := by
        by_contra hne
        simp [Distribution.dirac, hne] at ha
      subst a
      refine approximate_minimizer_belief_residual K fallback c g h b _ (E t) (hEq b) ?_
      change actionCost K c 1 fallback h b (firstMinAction (actionCost K c 1 fallback h b)) ≤ _
      rw [firstMinAction_minimizes (actionCost K c 1 fallback h b)]
      exact le_add_of_nonneg_right (hE t)

include hEq in
omit [Nonempty S] [Nonempty O] in
private theorem all_belief_policies_have_lower_cost (b : Distribution S) (π : (n : ℕ) → Policy A O n) :
    (g : EReal) ≤ liminf (fun n => (↑(expectedCost K c (fun _ => 0) 1 b (π n) / (n : ℝ)) : EReal)) atTop := by
  let r (a : A) : Distribution S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun p => beliefAverageResidual K fallback c g h p a,
      ((actionCost_continuous K c 1 fallback h h.continuous a).sub continuous_const).sub h.continuous⟩
  let R := ∑ a, ‖r a‖
  have hR (p : Distribution S) (a : A) : beliefAverageResidual K fallback c g h p a ≤ R := by
    calc
      _ = r a p := rfl
      _ ≤ |r a p| := le_abs_self _
      _ ≤ ‖r a‖ := by simpa only [Real.norm_eq_abs] using (r a).norm_coe_le_norm p
      _ ≤ R := Finset.single_le_sum (fun a _ => norm_nonneg (r a)) (Finset.mem_univ a)
  have hp : ∀ {n} (π : Policy A O n) t p,
      π.boundedBeliefResidual K fallback c g h (fun _ => R) t p := by
    intro n π
    induction π with
    | stop => intro _ _; trivial
    | step μ next ih =>
        intro t p
        refine ⟨fun a _ => ⟨?_, hR p a⟩, fun a o _ _ => ih a o (t + 1) (posterior K fallback p a o)⟩
        unfold beliefAverageResidual
        have he := (hEq p).trans_le (finiteMin_le (actionCost K c 1 fallback h p) a)
        linarith only [he]
  exact (average_belief_cost_with_residual K fallback b c g h (fun _ => R)
    (fun p => ⟨h.neg_norm_le_apply p, h.apply_le_norm p⟩) π (fun n => hp (π n) 0 b)).1

include hEq in
omit [Nonempty S] [Nonempty O] in
/-- Math Workspace anchor: h-99fe3b9712a8c089

Any first action leaves the limiting expected average unchanged. -/
theorem firstThenAverageBeliefPolicy_tendsto (b : Distribution S) (a : A) :
    Tendsto (fun n => expectedCost K c (fun _ => 0) 1 b
      (firstThenAverageBeliefPolicy K fallback c h b a n) / (n : ℝ)) atTop (𝓝 g) := by
  classical
  let R := beliefAverageResidual K fallback c g h b a
  let E (t : ℕ) := if t = 0 then R else 0
  let C := ‖h‖ - -‖h‖
  have hR : 0 ≤ R := by
    change 0 ≤ actionCost K c 1 fallback h b a - g - h b
    have he := (hEq b).trans_le (finiteMin_le (actionCost K c 1 fallback h b) a)
    linarith only [he]
  have hE (t : ℕ) : 0 ≤ E t := by
    by_cases ht : t = 0 <;> simp [E, ht, hR]
  have hp (n : ℕ) : (firstThenAverageBeliefPolicy K fallback c h b a n).boundedBeliefResidual
      K fallback c g h E 0 b := by
    cases n with
    | zero => trivial
    | succ n =>
        refine ⟨?_, fun k o _ _ => stationary_belief_residual K fallback c g h hEq E hE
          n 1 (posterior K fallback b k o)⟩
        intro k hk
        have he : k = a := by
          by_contra hne
          simp [Distribution.dirac, hne] at hk
        subst k
        exact ⟨hR, le_rfl⟩
  have hsum (n : ℕ) (hn : 0 < n) : ∑ i ∈ Finset.range n, E i = R := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Finset.sum_range_succ']
    simp [E]
  have hfin (n : ℕ) (hn : 0 < n) :
      g - C / (n : ℝ) ≤ expectedCost K c (fun _ => 0) 1 b
        (firstThenAverageBeliefPolicy K fallback c h b a n) / (n : ℝ) ∧
      expectedCost K c (fun _ => 0) 1 b (firstThenAverageBeliefPolicy K fallback c h b a n) / (n : ℝ) ≤
        g + (C + R) / (n : ℝ) := by
    have hf := finite_belief_cost_span_bound K fallback c g h E
      (fun p => ⟨h.neg_norm_le_apply p, h.apply_le_norm p⟩)
      (firstThenAverageBeliefPolicy K fallback c h b a n) 0 b (hp n)
    simp only [zero_add, hsum n hn] at hf
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    constructor
    · apply (le_div_iff₀ hn').mpr
      rw [sub_mul, div_mul_cancel₀ _ hn'.ne', mul_comm g]
      exact hf.1
    · apply (div_le_iff₀ hn').mpr
      rw [add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm g, ← add_assoc]
      exact hf.2
  have hslow : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsupp : Tendsto (fun n : ℕ => (C + R) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => g - C / (n : ℝ)) atTop (𝓝 g) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hslow
  have hu : Tendsto (fun n : ℕ => g + (C + R) / (n : ℝ)) atTop (𝓝 g) := by
    simpa only [add_zero] using tendsto_const_nhds.add hsupp
  exact hl.squeeze' hu ((eventually_gt_atTop 0).mono fun n hn => (hfin n hn).1)
    ((eventually_gt_atTop 0).mono fun n hn => (hfin n hn).2)

include hEq in
omit [Nonempty S] [Nonempty O] in
/-- Math Workspace anchor: h-99fe3b9712a8c089

The stationary selector attains the gain and bounds the lower average limit of every history policy. -/
theorem average_equation_optimality (b : Distribution S) :
    Tendsto (fun n => expectedCost K c (fun _ => 0) 1 b
      (policyFromBelief K fallback (fun _ => averageBeliefAction K fallback c h) n b) / (n : ℝ)) atTop (𝓝 g) ∧
      ∀ π : (n : ℕ) → Policy A O n, (g : EReal) ≤
        liminf (fun n => (↑(expectedCost K c (fun _ => 0) 1 b (π n) / (n : ℝ)) : EReal)) atTop := by
  refine ⟨?_, all_belief_policies_have_lower_cost K fallback c g h hEq b⟩
  simpa only [firstThenAverageBeliefPolicy_minimizer] using
    firstThenAverageBeliefPolicy_tendsto K fallback c g h hEq b (averageBeliefAction K fallback c h b)

end Policies

/-- Math Workspace anchor: h-99fe3b9712a8c089

The actual source model has a bounded bias and an optimal measurable stationary average-cost selector from every belief. -/
theorem product_belief_average_optimality [MeasurableSpace A] (c : S → A → ℝ) {ε M : ℝ} (hε : 0 < ε)
    (rows : ∀ a x y, ε ≤ (P a x).weight y ∧ (P a x).weight y ≤ M)
    (hG : ∀ a y o, 0 < (G a y).weight o)
    (hη : beliefAverageContraction P G ε M < 1) :
    let K := productObservationKernel P G
    let δ := ε * observationLikelihoodFloor G
    ∃ g : ℝ, ∃ h : Distribution S →ᵇ ℝ,
      (∀ b, g + h b = finiteMin (actionCost K c 1 fallback h b)) ∧
      (∀ b ∈ beliefCore δ, ∀ d ∈ beliefCore δ,
        |h b - h d| ≤ (beliefStageCostSlope c / (1 - beliefAverageContraction P G ε M)) *
          hilbertDistance b.weight d.weight) ∧
      Measurable (averageBeliefAction K fallback c h) ∧
      ∀ b, (Tendsto (fun n => expectedCost K c (fun _ => 0) 1 b
        (policyFromBelief K fallback (fun _ => averageBeliefAction K fallback c h) n b) / (n : ℝ)) atTop (𝓝 g)) ∧
        (∀ π : (n : ℕ) → Policy A O n, (g : EReal) ≤
          liminf (fun n => (↑(expectedCost K c (fun _ => 0) 1 b (π n) / (n : ℝ)) : EReal)) atTop) ∧
        ∀ a, Tendsto (fun n => expectedCost K c (fun _ => 0) 1 b
          (firstThenAverageBeliefPolicy K fallback c h b a n) / (n : ℝ)) atTop (𝓝 g) := by
  obtain ⟨g, h, hEq, hLip⟩ := product_belief_average_equation P G fallback c hε rows hG hη
  refine ⟨g, h, hEq, hLip, averageBeliefAction_measurable _ fallback c h, fun b => ?_⟩
  exact ⟨(average_equation_optimality _ fallback c g h hEq b).1,
    (average_equation_optimality _ fallback c g h hEq b).2,
    firstThenAverageBeliefPolicy_tendsto _ fallback c g h hEq b⟩

end

end MathLibrary.StochasticControl.PartialObservation
