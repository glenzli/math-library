import MathLibrary.StochasticControl.PositiveBeliefContraction
import MathLibrary.StochasticProcesses.TotalVariation

/-! Uniform finite-window error for two filters driven by the same record. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation

open AverageCost (span_le_of_coordinate_bounds coordinate_diff_le_span)
open StochasticProcesses (tvDistance commonMass commonMass_eq_one_sub_tvDistance)

noncomputable section

universe u v w
variable {S : Type u} {A : Type v} {O : Type w} [Fintype S] [Nonempty S]

/-- Math Workspace anchor: h-0a61fb399f60b016

Positive probability laws have overlap at least the stated exponential of their Hilbert distance. -/
theorem tvDistance_le_one_sub_exp_hilbert (p q : Distribution S)
    (hp : ∀ x, 0 < p.weight x) (hq : ∀ x, 0 < q.weight x) :
    tvDistance p.weight q.weight ≤ 1 - Real.exp (-hilbertDistance p.weight q.weight) := by
  let δ := hilbertDistance p.weight q.weight
  let f (x : S) := Real.log (p.weight x / q.weight x)
  have hδ : 0 ≤ δ := hilbertDistance_nonneg _ _
  obtain ⟨z, hz⟩ : ∃ z, q.weight z ≤ p.weight z := by
    by_contra! hno
    have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => hno x)
    rw [p.sum_eq_one, q.sum_eq_one] at hs
    exact (lt_irrefl (1 : ℝ)) hs
  have hfz : 0 ≤ f z := Real.log_nonneg ((one_le_div₀ (hq z)).mpr hz)
  have hpq (x : S) : Real.exp (-δ) * q.weight x ≤ p.weight x := by
    have hr : -δ ≤ f x := by
      have hspan : f z - f x ≤ δ := coordinate_diff_le_span f z x
      linarith only [hspan, hfz]
    have he := Real.exp_le_exp.mpr hr
    change Real.exp (-δ) ≤ Real.exp (Real.log (p.weight x / q.weight x)) at he
    rw [Real.exp_log (div_pos (hp x) (hq x))] at he
    exact (le_div_iff₀ (hq x)).mp he
  have hexp : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ)
  have hmass : Real.exp (-δ) ≤ commonMass p.weight q.weight := by
    have hs : (∑ x, Real.exp (-δ) * q.weight x) ≤ commonMass p.weight q.weight :=
      Finset.sum_le_sum fun x _ => le_min (hpq x)
        ((mul_le_mul_of_nonneg_right hexp (q.nonneg x)).trans_eq (one_mul _))
    rwa [← Finset.mul_sum, q.sum_eq_one, mul_one] at hs
  rw [commonMass_eq_one_sub_tvDistance ⟨p.nonneg, p.sum_eq_one⟩ ⟨q.nonneg, q.sum_eq_one⟩] at hmass
  linarith only [hmass]

/-- Math Workspace anchor: h-0a61fb399f60b016

The actual finite total variation is bounded by Hilbert distance. -/
theorem tvDistance_le_hilbert (p q : Distribution S)
    (hp : ∀ x, 0 < p.weight x) (hq : ∀ x, 0 < q.weight x) :
    tvDistance p.weight q.weight ≤ hilbertDistance p.weight q.weight := by
  have h := Real.add_one_le_exp (-hilbertDistance p.weight q.weight)
  exact (tvDistance_le_one_sub_exp_hilbert p q hp hq).trans (by linarith only [h])

variable [Fintype O]

/-- Math Workspace anchor: h-0a61fb399f60b016

The original posterior update is applied chronologically to the complete common record. -/
def replayBeliefFilter (K : Kernel S A O) (fallback : Distribution S) :
    List (A × O) → Distribution S → Distribution S
  | [], b => b
  | (a, o) :: rest, b => replayBeliefFilter K fallback rest (posterior K fallback b a o)

/-- Math Workspace anchor: h-0a61fb399f60b016

The first updated pair has the chapter's exact initial bound, even from priors with zero coordinates. -/
theorem first_observation_hilbert_bound
    (P : A → S → Distribution S) (G : A → S → Distribution O) (fallback p q : Distribution S)
    (a : A) (o : O) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi)
    (hrows : ∀ x y, lo ≤ (P a x).weight y ∧ (P a x).weight y ≤ hi)
    (hobs : ∀ y, 0 < (G a y).weight o) :
    let K := productObservationKernel P G
    hilbertDistance (posterior K fallback p a o).weight (posterior K fallback q a o).weight ≤
      2 * Real.log (hi / lo) := by
  let K := productObservationKernel P G
  change hilbertDistance (posterior K fallback p a o).weight (posterior K fallback q a o).weight ≤ _
  rw [productObservationKernel_posteriorHilbert_eq_prediction P G fallback p q a o hlo hrows hobs]
  have h₁ (y : S) := productObservationKernel_prediction_bounds P G p a hrows y
  have h₂ (y : S) := productObservationKernel_prediction_bounds P G q a hrows y
  have hlow (y : S) : Real.log (lo / hi) ≤ Real.log ((prediction K p a).weight y / (prediction K q a).weight y) := by
    apply Real.log_le_log (div_pos hlo hhi)
    exact div_le_div₀ (hlo.trans_le (h₁ y).1).le (h₁ y).1 (hlo.trans_le (h₂ y).1) (h₂ y).2
  have hupp (y : S) : Real.log ((prediction K p a).weight y / (prediction K q a).weight y) ≤ Real.log (hi / lo) := by
    apply Real.log_le_log (div_pos (hlo.trans_le (h₁ y).1) (hlo.trans_le (h₂ y).1))
    exact div_le_div₀ hhi.le (h₁ y).2 hlo (h₂ y).1
  refine (span_le_of_coordinate_bounds hlow hupp).trans_eq ?_
  rw [Real.log_div hhi.ne' hlo.ne', Real.log_div hlo.ne' hhi.ne']
  ring

private theorem replay_hilbert_positive
    (P : A → S → Distribution S) (G : A → S → Distribution O) (fallback p q : Distribution S)
    (record : List (A × O)) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi)
    (hrows : ∀ a x y, lo ≤ (P a x).weight y ∧ (P a x).weight y ≤ hi)
    (hobs : ∀ a o y, 0 < (G a y).weight o)
    (hp : ∀ x, 0 < p.weight x) (hq : ∀ x, 0 < q.weight x) :
    let K := productObservationKernel P G
    (∀ x, 0 < (replayBeliefFilter K fallback record p).weight x) ∧
      (∀ x, 0 < (replayBeliefFilter K fallback record q).weight x) ∧
      hilbertDistance (replayBeliefFilter K fallback record p).weight
        (replayBeliefFilter K fallback record q).weight ≤
          (1 - lo / hi) ^ record.length * hilbertDistance p.weight q.weight := by
  induction record generalizing p q with
  | nil =>
    simp only [replayBeliefFilter, List.length_nil, pow_zero, one_mul]
    exact ⟨hp, hq, le_rfl⟩
  | cons step rest ih =>
    obtain ⟨a, o⟩ := step
    let K := productObservationKernel P G
    let p' := posterior K fallback p a o
    let q' := posterior K fallback q a o
    have hp' (x : S) : 0 < p'.weight x :=
      (productObservationKernel_posterior_formula P G fallback p a o hlo (hrows a) (hobs a o) x).2
    have hq' (x : S) : 0 < q'.weight x :=
      (productObservationKernel_posterior_formula P G fallback q a o hlo (hrows a) (hobs a o) x).2
    obtain ⟨hposP, hposQ, ht⟩ := ih p' q' hp' hq'
    have hc := shared_observation_hilbert_contraction P G fallback p q a o hlo hhi (hrows a) (hobs a o) hp hq
    let z := Classical.arbitrary S
    have hκ := (positive_belief_contraction_factor hlo ((hrows a z z).1.trans (hrows a z z).2)).1
    refine ⟨hposP, hposQ, ht.trans ((mul_le_mul_of_nonneg_left hc (pow_nonneg hκ _)).trans_eq ?_)⟩
    simp only [List.length_cons, pow_succ, mul_assoc]

/-- Math Workspace anchor: h-0a61fb399f60b016

For every nonempty common record the actual finite filter obeys the two source bounds. -/
theorem common_record_window_error (P : A → S → Distribution S) (G : A → S → Distribution O)
    (fallback p q : Distribution S) (record : List (A × O)) (hrecord : 0 < record.length)
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi)
    (hrows : ∀ a x y, lo ≤ (P a x).weight y ∧ (P a x).weight y ≤ hi)
    (hobs : ∀ a o y, 0 < (G a y).weight o) :
    let K := productObservationKernel P G
    let p' := replayBeliefFilter K fallback record p
    let q' := replayBeliefFilter K fallback record q
    (∀ x, 0 < p'.weight x) ∧ (∀ x, 0 < q'.weight x) ∧
      tvDistance p'.weight q'.weight ≤ hilbertDistance p'.weight q'.weight ∧
      hilbertDistance p'.weight q'.weight ≤
        2 * Real.log (hi / lo) * (1 - lo / hi) ^ (record.length - 1) := by
  cases record with
  | nil => simp at hrecord
  | cons step rest =>
    obtain ⟨a, o⟩ := step
    let K := productObservationKernel P G
    let p' := posterior K fallback p a o
    let q' := posterior K fallback q a o
    have hp' (x : S) : 0 < p'.weight x :=
      (productObservationKernel_posterior_formula P G fallback p a o hlo (hrows a) (hobs a o) x).2
    have hq' (x : S) : 0 < q'.weight x :=
      (productObservationKernel_posterior_formula P G fallback q a o hlo (hrows a) (hobs a o) x).2
    obtain ⟨hposP, hposQ, hD⟩ := replay_hilbert_positive P G fallback p' q' rest hlo hhi hrows hobs hp' hq'
    have hD₀ := first_observation_hilbert_bound P G fallback p q a o hlo hhi (hrows a) (hobs a o)
    let z := Classical.arbitrary S
    have hκ := (positive_belief_contraction_factor hlo ((hrows a z z).1.trans (hrows a z z).2)).1
    refine ⟨hposP, hposQ, tvDistance_le_hilbert _ _ hposP hposQ, hD.trans ?_⟩
    rw [List.length_cons, Nat.add_sub_cancel_right, mul_comm (2 * Real.log (hi / lo))]
    exact mul_le_mul_of_nonneg_left hD₀ (pow_nonneg hκ _)

end

end MathLibrary.StochasticControl.PartialObservation
