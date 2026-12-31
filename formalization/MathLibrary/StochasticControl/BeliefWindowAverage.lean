import MathLibrary.StochasticControl.BeliefAverageOptimality

/-! The expected average cost of the actual finite-window belief rule. -/

open scoped BigOperators BoundedContinuousFunction Topology
open Filter

namespace MathLibrary.StochasticControl.PartialObservation

noncomputable section

universe u v w
variable {S : Type u} {A : Type v} {O : Type w}
variable [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]

/-- Math Workspace anchor: h-6dde16ee77820044

Retains the specified trailing entries of the actual record in chronological order. -/
def retainBeliefWindow {T : Type*} (k : ℕ) (record : List T) : List T :=
  record.drop (record.length - k)

private theorem retainBeliefWindow_length {T : Type*} (k : ℕ) (record : List T) :
    (retainBeliefWindow k record).length = min k record.length := by
  rw [retainBeliefWindow, List.length_drop]
  omega

private theorem retainBeliefWindow_append {T : Type*} {k : ℕ} (hk : 0 < k)
    (record : List T) (x : T) :
    retainBeliefWindow k (retainBeliefWindow k record ++ [x]) = retainBeliefWindow k (record ++ [x]) := by
  unfold retainBeliefWindow
  simp only [List.length_append, List.length_cons, List.length_nil, zero_add, List.length_drop]
  rw [List.drop_append_of_le_length (by simp only [List.length_drop]; omega),
    List.drop_append_of_le_length (l₁ := record) (by omega), List.drop_drop]
  congr 2
  omega

omit [Nonempty S] [Fintype A] [Nonempty A] [Nonempty O] in
private theorem replayBeliefFilter_append (K : Kernel S A O) (fallback : Distribution S)
    (xs ys : List (A × O)) (b : Distribution S) :
    replayBeliefFilter K fallback (xs ++ ys) b =
      replayBeliefFilter K fallback ys (replayBeliefFilter K fallback xs b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons z zs ih =>
      obtain ⟨a, o⟩ := z
      exact ih (posterior K fallback b a o)

variable (K : Kernel S A O) (fallback : Distribution S) (c : S → A → ℝ) (h : Distribution S →ᵇ ℝ)

/-- Math Workspace anchor: h-6dde16ee77820044

Replays the stored record from the chosen restart prior before minimizing the average action value. -/
def windowAverageBeliefAction (k : ℕ) (restart : Distribution S) (warm : List (A × O) → A)
    (record : List (A × O)) : A :=
  if record.length < k then warm record else
    averageBeliefAction K fallback c h (replayBeliefFilter K fallback record restart)

/-- Math Workspace anchor: h-6dde16ee77820044

The finite policy uses observed pairs to update the stored suffix and permits arbitrary actions before the window fills. -/
def windowAverageBeliefPolicy (k : ℕ) (restart : Distribution S) (warm : List (A × O) → A) :
    (n : ℕ) → List (A × O) → Policy A O n
  | 0, _ => .stop
  | n + 1, record =>
      .step (Distribution.dirac (windowAverageBeliefAction K fallback c h k restart warm record)) fun a o =>
        windowAverageBeliefPolicy k restart warm n (retainBeliefWindow k (record ++ [(a, o)]))

section PositiveKernel

variable (P : A → S → Distribution S) (G : A → S → Distribution O)

private theorem replay_nonempty_posterior_core {ε M : ℝ} (hε : 0 < ε)
    (rows : ∀ a x y, ε ≤ (P a x).weight y ∧ (P a x).weight y ≤ M)
    (hG : ∀ a y o, 0 < (G a y).weight o)
    (record : List (A × O)) (hrecord : 0 < record.length) (b : Distribution S) :
    replayBeliefFilter (productObservationKernel P G) fallback record b ∈
      beliefCore (ε * observationLikelihoodFloor G) := by
  obtain ⟨hζ, -, obs⟩ := observationLikelihoodFloor_attained G hG
  induction record generalizing b with
  | nil => simp at hrecord
  | cons z zs ih =>
      obtain ⟨a, o⟩ := z
      cases zs with
      | nil =>
          exact productObservationKernel_posterior_mem_core P G fallback b a o hε hζ
            (rows a) (fun y => obs a y o)
      | cons w ws =>
          exact ih (by simp) (posterior (productObservationKernel P G) fallback b a o)

/-- Math Workspace anchor: h-6dde16ee77820044

The actual average action values have the original Lipschitz slope on the positive core. -/
theorem belief_core_action_cost_lipschitz {ε M : ℝ} (hε : 0 < ε)
    (rows : ∀ a x y, ε ≤ (P a x).weight y ∧ (P a x).weight y ≤ M)
    (hG : ∀ a y o, 0 < (G a y).weight o) (hη : beliefAverageContraction P G ε M < 1)
    (hLip : ∀ b ∈ beliefCore (ε * observationLikelihoodFloor G),
      ∀ d ∈ beliefCore (ε * observationLikelihoodFloor G),
        |h b - h d| ≤ (beliefStageCostSlope c / (1 - beliefAverageContraction P G ε M)) *
          hilbertDistance b.weight d.weight)
    (b d : Distribution S) (hb : b ∈ beliefCore (ε * observationLikelihoodFloor G))
    (hd : d ∈ beliefCore (ε * observationLikelihoodFloor G)) (a : A) :
    let K := productObservationKernel P G
    |actionCost K c 1 fallback h b a - actionCost K c 1 fallback h d a| ≤
      (beliefStageCostSlope c / (1 - beliefAverageContraction P G ε M)) * hilbertDistance b.weight d.weight := by
  let K := productObservationKernel P G
  let η := beliefAverageContraction P G ε M
  let L := beliefStageCostSlope c / (1 - η)
  obtain ⟨hζ, -, obs⟩ := observationLikelihoodFloor_attained G hG
  let x := Classical.arbitrary S
  have hM : 0 < M := hε.trans_le ((rows a x x).1.trans (rows a x x).2)
  have hL : 0 ≤ L := div_nonneg (beliefStageCostSlope_nonneg c) (sub_nonneg.mpr hη.le)
  have hL_eq : L * (1 - η) = beliefStageCostSlope c := div_mul_cancel₀ _ (sub_ne_zero.mpr hη.ne')
  have hδ := mul_pos hε hζ
  have hc := belief_stage_cost_hilbert_lipschitz c b d
    (fun x => hδ.trans_le (hb x)) (fun x => hδ.trans_le (hd x)) a
  have hstep := productObservationKernel_nextBeliefAverage_lipschitz P G fallback b d h a hε hM hζ hL
    (rows a) (fun o x => obs a x o) ((beliefMixingCoefficient_attained P).2 a) hb hd hLip
  change |nextBeliefAverage K fallback h a b - nextBeliefAverage K fallback h a d| ≤
    L * η * hilbertDistance b.weight d.weight at hstep
  have he (p : Distribution S) : actionCost K c 1 fallback h p a =
      p.mean (fun x => c x a) + nextBeliefAverage K fallback h a p := by
    simp only [actionCost, weightedContinuation, nextBeliefAverage, Distribution.mean, one_mul]
    rfl
  change |actionCost K c 1 fallback h b a - actionCost K c 1 fallback h d a| ≤ _
  rw [he b, he d, add_sub_add_comm]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hc hstep
    _ = (beliefStageCostSlope c + L * η) * hilbertDistance b.weight d.weight := by ring
    _ = _ := by congr 1; nlinarith only [hL_eq]

private theorem average_window_error_bound (B R : ℝ) (k : ℕ) (hR : 0 ≤ R) :
    limsup (fun n : ℕ => (↑((∑ i ∈ Finset.range n, (B + if i < k then R else 0)) / (n : ℝ)) : EReal))
      atTop ≤ ↑B := by
  let U (n : ℕ) : EReal := ↑(B + (k : ℝ) * R / (n : ℝ))
  have hs (n : ℕ) : ∑ i ∈ Finset.range n, (if i < k then R else 0) ≤ (k : ℝ) * R := by
    rw [← Finset.sum_filter]
    have hsub : (Finset.range n).filter (fun i => i < k) ⊆ Finset.range k := by
      intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hR)).trans_eq (by simp)
  have he (n : ℕ) (hn : 0 < n) :
      (↑((∑ i ∈ Finset.range n, (B + if i < k then R else 0)) / (n : ℝ)) : EReal) ≤ U n := by
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    apply EReal.coe_le_coe_iff.mpr
    apply (div_le_iff₀ hn').mpr
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_mul,
      div_mul_cancel₀ _ hn'.ne', mul_comm (n : ℝ) B]
    exact add_le_add_right (hs n) _
  have h0 : Tendsto (fun n : ℕ => (k : ℝ) * R / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto U atTop (𝓝 (B : EReal)) := by
    simpa only [add_zero, Function.comp_apply, U] using
      (continuous_coe_real_ereal.tendsto (B + 0)).comp (tendsto_const_nhds.add h0)
  have hle := limsup_le_limsup ((eventually_gt_atTop 0).mono fun n hn => he n hn)
  rwa [hlim.limsup_eq] at hle

set_option maxHeartbeats 600000 in
/-- Math Workspace anchor: h-6dde16ee77820044

The actual finite-window rule has the source lower and upper bounds on its expected average-cost upper limit. -/
theorem finite_window_average_cost (g : ℝ) {ε M : ℝ} (hε : 0 < ε)
    (rows : ∀ a x y, ε ≤ (P a x).weight y ∧ (P a x).weight y ≤ M)
    (hG : ∀ a y o, 0 < (G a y).weight o) (hη : beliefAverageContraction P G ε M < 1)
    (hEq : ∀ b, g + h b = finiteMin (actionCost (productObservationKernel P G) c 1 fallback h b))
    (hLip : ∀ b ∈ beliefCore (ε * observationLikelihoodFloor G),
      ∀ d ∈ beliefCore (ε * observationLikelihoodFloor G),
        |h b - h d| ≤ (beliefStageCostSlope c / (1 - beliefAverageContraction P G ε M)) *
          hilbertDistance b.weight d.weight)
    {k : ℕ} (hk : 0 < k) (b restart : Distribution S) (warm : List (A × O) → A) :
    let K := productObservationKernel P G
    let π n := windowAverageBeliefPolicy K fallback c h k restart warm n []
    let J := limsup (fun n => (↑(expectedCost K c (fun _ => 0) 1 b (π n) / (n : ℝ)) : EReal)) atTop
    (g : EReal) ≤ J ∧ J ≤ (g : EReal) +
      ↑(2 * (beliefStageCostSlope c / (1 - beliefAverageContraction P G ε M)) *
        (2 * Real.log (M / ε)) * (1 - ε / M) ^ (k - 1)) := by
  classical
  let K := productObservationKernel P G
  let δ := ε * observationLikelihoodFloor G
  let η := beliefAverageContraction P G ε M
  let L := beliefStageCostSlope c / (1 - η)
  let C := (2 * Real.log (M / ε)) * (1 - ε / M) ^ (k - 1)
  let B := 2 * L * C
  let resid (a : A) : Distribution S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun p => beliefAverageResidual K fallback c g h p a,
      ((actionCost_continuous K c 1 fallback h h.continuous a).sub continuous_const).sub h.continuous⟩
  let R := ∑ a, ‖resid a‖
  let E (t : ℕ) := B + if t < k then R else 0
  let act := windowAverageBeliefAction K fallback c h k restart warm
  let pol := windowAverageBeliefPolicy K fallback c h k restart warm
  let a₀ := Classical.arbitrary A
  let x₀ := Classical.arbitrary S
  have hm : ε ≤ M := (rows a₀ x₀ x₀).1.trans (rows a₀ x₀ x₀).2
  have hM : 0 < M := hε.trans_le hm
  have hL : 0 ≤ L := div_nonneg (beliefStageCostSlope_nonneg c) (sub_nonneg.mpr hη.le)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg zero_le_two hL)
    (mul_nonneg (mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div₀ hε).mpr hm)))
      (pow_nonneg (positive_belief_contraction_factor hε hm).1 _))
  have hR : 0 ≤ R := Finset.sum_nonneg (fun a _ => norm_nonneg (resid a))
  have hRbound (p : Distribution S) (a : A) : 0 ≤ beliefAverageResidual K fallback c g h p a ∧
      beliefAverageResidual K fallback c g h p a ≤ R := by
    constructor
    · unfold beliefAverageResidual
      have he := (hEq p).trans_le (finiteMin_le (actionCost K c 1 fallback h p) a)
      linarith only [he]
    · calc
        _ = resid a p := rfl
        _ ≤ |resid a p| := le_abs_self _
        _ ≤ ‖resid a‖ := by simpa only [Real.norm_eq_abs] using (resid a).norm_coe_le_norm p
        _ ≤ R := Finset.single_le_sum (fun a _ => norm_nonneg (resid a)) (Finset.mem_univ a)
  have hlong (record : List (A × O)) (hklen : k ≤ record.length) :
      let p := replayBeliefFilter K fallback record b
      let a := act (retainBeliefWindow k record)
      0 ≤ beliefAverageResidual K fallback c g h p a ∧ beliefAverageResidual K fallback c g h p a ≤ B := by
    let w := retainBeliefWindow k record
    let early := record.take (record.length - k)
    let p := replayBeliefFilter K fallback record b
    let q := replayBeliefFilter K fallback w restart
    have hw : w.length = k := (retainBeliefWindow_length k record).trans (min_eq_left hklen)
    have hwpos : 0 < w.length := hw.symm ▸ hk
    have hp : p = replayBeliefFilter K fallback w (replayBeliefFilter K fallback early b) := by
      rw [← replayBeliefFilter_append]
      exact congrArg (fun l => replayBeliefFilter K fallback l b) (List.take_append_drop _ _).symm
    have hpCore : p ∈ beliefCore δ := by
      rw [hp]
      exact replay_nonempty_posterior_core fallback P G hε rows hG w hwpos (replayBeliefFilter K fallback early b)
    have hqCore : q ∈ beliefCore δ := replay_nonempty_posterior_core fallback P G hε rows hG w hwpos restart
    have hdist := (common_record_window_error P G fallback (replayBeliefFilter K fallback early b)
      restart w hwpos hε hM rows (fun a o x => hG a x o)).2.2.2
    change hilbertDistance (replayBeliefFilter K fallback w (replayBeliefFilter K fallback early b)).weight
      q.weight ≤ (2 * Real.log (M / ε)) * (1 - ε / M) ^ (w.length - 1) at hdist
    rw [← hp, hw] at hdist
    have hqCost (a : A) : |actionCost K c 1 fallback h p a - actionCost K c 1 fallback h q a| ≤ L * C :=
      (belief_core_action_cost_lipschitz fallback c h P G hε rows hG hη hLip p q hpCore hqCore a).trans
        (mul_le_mul_of_nonneg_left hdist hL)
    let chosen := act w
    let best := averageBeliefAction K fallback c h p
    have hchosen : chosen = averageBeliefAction K fallback c h q := by
      change (if w.length < k then warm w else _) = _
      rw [if_neg (not_lt.mpr (by rw [hw]))]
    have hbest : actionCost K c 1 fallback h p best = finiteMin (actionCost K c 1 fallback h p) :=
      firstMinAction_minimizes _
    have hcompare : actionCost K c 1 fallback h q chosen ≤ actionCost K c 1 fallback h q best := by
      rw [hchosen]
      let f := actionCost K c 1 fallback h q
      exact (firstMinAction_minimizes f).trans_le (finiteMin_le f best)
    apply approximate_minimizer_belief_residual K fallback c g h p chosen B (hEq p)
    dsimp only [B]
    linarith only [hbest, hcompare, (abs_le.mp (hqCost chosen)).2, (abs_le.mp (hqCost best)).1]
  have hpol (n : ℕ) (record : List (A × O)) :
      (pol n (retainBeliefWindow k record)).boundedBeliefResidual K fallback c g h E record.length
        (replayBeliefFilter K fallback record b) := by
    induction n generalizing record with
    | zero => trivial
    | succ n ih =>
        refine ⟨?_, ?_⟩
        · intro a ha
          have he : a = act (retainBeliefWindow k record) := by
            by_contra hne
            change 0 < (Distribution.dirac (act (retainBeliefWindow k record))).weight a at ha
            simp [Distribution.dirac, hne] at ha
          subst a
          by_cases hshort : record.length < k
          · have hh := hRbound (replayBeliefFilter K fallback record b) (act (retainBeliefWindow k record))
            exact ⟨hh.1, hh.2.trans (by simp only [E, if_pos hshort]; linarith only [hB])⟩
          · simpa only [E, if_neg hshort, add_zero] using hlong record (Nat.le_of_not_lt hshort)
        · intro a o _ _
          simpa only [retainBeliefWindow_append hk, replayBeliefFilter_append, replayBeliefFilter,
            List.length_append, List.length_cons, List.length_nil, zero_add] using ih (record ++ [(a, o)])
  have hc := average_belief_cost_with_residual K fallback b c g h E
    (fun p => ⟨h.neg_norm_le_apply p, h.apply_le_norm p⟩) (fun n => pol n [])
    (fun n => by simpa only [retainBeliefWindow, List.drop_nil, List.length_nil, replayBeliefFilter] using hpol n [])
  have herr := average_window_error_bound B R k hR
  have hbEq : B = 2 * (beliefStageCostSlope c / (1 - beliefAverageContraction P G ε M)) *
      (2 * Real.log (M / ε)) * (1 - ε / M) ^ (k - 1) := by simp only [B, L, C, η, mul_assoc]
  refine ⟨hc.1.trans liminf_le_limsup, ?_⟩
  rw [← hbEq]
  exact hc.2.trans (add_le_add_right herr _)

end PositiveKernel

end

end MathLibrary.StochasticControl.PartialObservation
