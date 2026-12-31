import MathLibrary.StochasticControl.BeliefObservationCoupling

/-! The one-step belief operator estimate accounting for both common and different observations. -/

open scoped BigOperators Matrix

namespace MathLibrary.StochasticControl.PartialObservation

open AverageCost (mean_scale span_le_of_coordinate_bounds)
open Discounted (mean_mono)
open StochasticProcesses (dobrushin dobrushin_le tvDistance tvDistance_nonneg tvDistance_vecMul_le_dobrushin)

noncomputable section

universe u v w
variable {S : Type u} {A : Type v} {O : Type w} [Fintype S] [Nonempty S] [Fintype O]

private theorem distribution_weight_le_one {T : Type*} [Fintype T] (p : Distribution T) (x : T) :
    p.weight x ≤ 1 := by
  rw [← p.sum_eq_one]
  exact Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_univ x)

/-- Math Workspace anchor: h-4dc8943032a85aae

The source core comprises the probability vectors with the specified coordinate floor. -/
def beliefCore (δ : ℝ) : Set (Distribution S) := {b | ∀ x, δ ≤ b.weight x}

/-- Math Workspace anchor: h-4dc8943032a85aae

Every actual posterior satisfies the product of the positive transition and likelihood bounds. -/
theorem productObservationKernel_posterior_mem_core
    (P : A → S → Distribution S) (G : A → S → Distribution O) (fallback b : Distribution S)
    (a : A) (o : O) {lo hi ζ : ℝ} (hlo : 0 < lo) (hζ : 0 < ζ)
    (hrows : ∀ x y, lo ≤ (P a x).weight y ∧ (P a x).weight y ≤ hi)
    (hobs : ∀ y, ζ ≤ (G a y).weight o) :
    posterior (productObservationKernel P G) fallback b a o ∈ beliefCore (lo * ζ) := by
  intro x
  let K := productObservationKernel P G
  have hop : 0 < observationMass K b a o :=
    productObservationKernel_observationMass_pos P G b a o hlo hrows (fun y => hζ.trans_le (hobs y))
  have hol : observationMass K b a o ≤ 1 := distribution_weight_le_one (observationLaw K b a) o
  have hp := (productObservationKernel_prediction_bounds P G b a hrows x).1
  rw [posterior_weight_of_pos _ fallback b a o hop, productObservationKernel_nextMass]
  refine (le_div_iff₀ hop).mpr ((mul_le_of_le_one_right (mul_nonneg hlo.le hζ.le) hol).trans ?_)
  exact mul_le_mul hp (hobs x) hζ.le ((prediction K b a).nonneg x)

/-- Math Workspace anchor: h-4dc8943032a85aae

The Hilbert diameter bound is twice the logarithm of the reciprocal coordinate floor. -/
theorem beliefCore_hilbert_diameter {δ : ℝ} (hδ : 0 < δ) {p q : Distribution S}
    (hp : p ∈ beliefCore δ) (hq : q ∈ beliefCore δ) :
    hilbertDistance p.weight q.weight ≤ 2 * Real.log (1 / δ) := by
  have hl (x : S) : Real.log δ ≤ Real.log (p.weight x / q.weight x) := by
    apply Real.log_le_log hδ
    exact (le_div_iff₀ (hδ.trans_le (hq x))).mpr
      ((mul_le_of_le_one_right hδ.le (distribution_weight_le_one q x)).trans (hp x))
  have hh (x : S) : Real.log (p.weight x / q.weight x) ≤ Real.log (1 / δ) := by
    apply Real.log_le_log (div_pos (hδ.trans_le (hp x)) (hδ.trans_le (hq x)))
    exact div_le_div₀ zero_le_one (distribution_weight_le_one p x) hδ (hq x)
  refine (span_le_of_coordinate_bounds hl hh).trans_eq ?_
  rw [Real.log_div one_ne_zero hδ.ne', Real.log_one]
  ring

/-- Math Workspace anchor: h-4dc8943032a85aae

The original predictor contracts total variation with the applicable row-diameter certificate. -/
theorem productObservationKernel_prediction_tv_le
    (P : A → S → Distribution S) (G : A → S → Distribution O) (p q : Distribution S) (a : A)
    {τ : ℝ} (hτ : ∀ x y, tvDistance (P a x).weight (P a y).weight ≤ τ) :
    tvDistance (prediction (productObservationKernel P G) p a).weight
      (prediction (productObservationKernel P G) q a).weight ≤ τ * tvDistance p.weight q.weight := by
  classical
  let M : Matrix S S ℝ := fun x y => (P a x).weight y
  have hs : M ∈ Matrix.rowStochastic ℝ S :=
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun x => (P a x).nonneg, fun x => (P a x).sum_eq_one⟩
  have he (b : Distribution S) : (prediction (productObservationKernel P G) b a).weight = b.weight ᵥ* M := by
    funext x
    rw [productObservationKernel_prediction]
    rfl
  rw [he p, he q]
  exact (tvDistance_vecMul_le_dobrushin hs ⟨p.nonneg, p.sum_eq_one⟩ ⟨q.nonneg, q.sum_eq_one⟩).trans
    (mul_le_mul_of_nonneg_right (dobrushin_le (P := M) hτ) (tvDistance_nonneg _ _))

omit [Nonempty S] in
private theorem probability_observation_tv_le (G : S → Distribution O) (p q : Distribution S) :
    tvDistance (fun o => p.mean fun x => (G x).weight o) (fun o => q.mean fun x => (G x).weight o) ≤
      tvDistance p.weight q.weight := by
  unfold tvDistance
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ o, ∑ x, |p.weight x - q.weight x| * (G x).weight o := by
      apply Finset.sum_le_sum
      intro o _
      unfold Distribution.mean
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg ((G x).nonneg o)]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, Distribution.sum_eq_one, mul_one]

/-- Math Workspace anchor: h-4dc8943032a85aae

The true observation laws retain the predictive total variation certificate. -/
theorem productObservationKernel_observation_tv_le
    (P : A → S → Distribution S) (G : A → S → Distribution O) (p q : Distribution S) (a : A)
    {τ : ℝ} (hτ : ∀ x y, tvDistance (P a x).weight (P a y).weight ≤ τ) :
    tvDistance (observationLaw (productObservationKernel P G) p a).weight
      (observationLaw (productObservationKernel P G) q a).weight ≤ τ * tvDistance p.weight q.weight := by
  let K := productObservationKernel P G
  have he (b : Distribution S) : (observationLaw K b a).weight =
      fun o => (prediction K b a).mean fun x => (G a x).weight o := by
    funext o
    change observationMass K b a o = _
    unfold observationMass Distribution.mean
    exact Finset.sum_congr rfl fun y _ => productObservationKernel_nextMass P G b a y o
  rw [he p, he q]
  exact (probability_observation_tv_le (G a) (prediction K p a) (prediction K q a)).trans
    (productObservationKernel_prediction_tv_le P G p q a hτ)

/-- Math Workspace anchor: h-4dc8943032a85aae

The one-step operator is the actual conditional expectation of the next posterior value. -/
def nextBeliefAverage (K : Kernel S A O) (fallback : Distribution S) (V : Distribution S → ℝ)
    (a : A) (b : Distribution S) : ℝ :=
  (observationLaw K b a).mean fun o => V (posterior K fallback b a o)

private theorem distribution_abs_mean_le (p : Distribution O) (f : O → ℝ) :
    |p.mean f| ≤ p.mean (fun x => |f x|) := by
  unfold Distribution.mean
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun x _ => by
    rw [abs_mul, abs_of_nonneg (p.nonneg x)])

/-- Math Workspace anchor: h-4dc8943032a85aae

The actual future-belief operator satisfies the source kappa-plus-diameter-times-row-mixing Lipschitz bound. -/
theorem productObservationKernel_nextBeliefAverage_lipschitz
    (P : A → S → Distribution S) (G : A → S → Distribution O)
    (fallback p q : Distribution S) (V : Distribution S → ℝ) (a : A)
    {lo hi ζ τ L : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hrows : ∀ x y, lo ≤ (P a x).weight y ∧ (P a x).weight y ≤ hi)
    (hobs : ∀ o y, ζ ≤ (G a y).weight o)
    (hτ : ∀ x y, tvDistance (P a x).weight (P a y).weight ≤ τ)
    (hp : p ∈ beliefCore (lo * ζ)) (hq : q ∈ beliefCore (lo * ζ))
    (hV : ∀ b ∈ beliefCore (lo * ζ), ∀ d ∈ beliefCore (lo * ζ),
      |V b - V d| ≤ L * hilbertDistance b.weight d.weight) :
    let K := productObservationKernel P G
    |nextBeliefAverage K fallback V a p - nextBeliefAverage K fallback V a q| ≤
      L * ((1 - lo / hi) + 2 * Real.log (1 / (lo * ζ)) * τ) * hilbertDistance p.weight q.weight := by
  classical
  let K := productObservationKernel P G
  let κ := 1 - lo / hi
  let D := 2 * Real.log (1 / (lo * ζ))
  let d := hilbertDistance p.weight q.weight
  let F := fun o => posterior K fallback p a o
  let H := fun o => posterior K fallback q a o
  let μ := observationLaw K p a
  let ν := observationLaw K q a
  let C := maximalObservationCoupling μ ν
  let z := Classical.arbitrary S
  have hκ : 0 ≤ κ := (positive_belief_contraction_factor hlo ((hrows z z).1.trans (hrows z z).2)).1
  have hd : 0 ≤ d := hilbertDistance_nonneg _ _
  have hτ₀ : 0 ≤ τ := (tvDistance_nonneg _ _).trans (hτ z z)
  have hF (o : O) : F o ∈ beliefCore (lo * ζ) :=
    productObservationKernel_posterior_mem_core P G fallback p a o hlo hζ hrows (hobs o)
  have hH (o : O) : H o ∈ beliefCore (lo * ζ) :=
    productObservationKernel_posterior_mem_core P G fallback q a o hlo hζ hrows (hobs o)
  obtain ⟨o⟩ := (show Nonempty O from by
    by_contra! h
    have hsum := μ.sum_eq_one
    simp [Finset.univ_eq_empty] at hsum)
  have hD : 0 ≤ D := (hilbertDistance_nonneg _ _).trans (beliefCore_hilbert_diameter (mul_pos hlo hζ) (hF o) (hH o))
  have hpair (ij : O × O) : |V (F ij.1) - V (H ij.2)| ≤
      L * (κ * d + D * observationDisagreement ij) := by
    refine (hV (F ij.1) (hF _) (H ij.2) (hH _)).trans (mul_le_mul_of_nonneg_left ?_ hL)
    by_cases hm : ij.1 = ij.2
    · rw [observationDisagreement, if_pos hm, mul_zero, add_zero, ← hm]
      exact shared_observation_hilbert_contraction P G fallback p q a ij.1 hlo hhi hrows
        (fun x => hζ.trans_le (hobs ij.1 x)) (fun x => (mul_pos hlo hζ).trans_le (hp x))
        (fun x => (mul_pos hlo hζ).trans_le (hq x))
    · rw [observationDisagreement, if_neg hm, mul_one]
      exact (beliefCore_hilbert_diameter (mul_pos hlo hζ) (hF _) (hH _)).trans
        (le_add_of_nonneg_left (mul_nonneg hκ hd))
  have htv : tvDistance μ.weight ν.weight ≤ τ * d := by
    exact (productObservationKernel_observation_tv_le P G p q a hτ).trans
      (mul_le_mul_of_nonneg_left (tvDistance_le_hilbert p q
        (fun x => (mul_pos hlo hζ).trans_le (hp x)) (fun x => (mul_pos hlo hζ).trans_le (hq x))) hτ₀)
  have hmarg := maximalObservationCoupling_marginal_means μ ν (fun o => V (F o)) (fun o => V (H o))
  change |μ.mean (fun o => V (F o)) - ν.mean (fun o => V (H o))| ≤ L * (κ + D * τ) * d
  rw [← hmarg.1, ← hmarg.2, ← Distribution.mean_sub]
  calc
    _ ≤ C.mean (fun ij => |V (F ij.1) - V (H ij.2)|) := distribution_abs_mean_le _ _
    _ ≤ C.mean (fun ij => L * (κ * d + D * observationDisagreement ij)) := mean_mono C hpair
    _ = L * (κ * d + D * tvDistance μ.weight ν.weight) := by
      rw [mean_scale, Distribution.mean_const_add, mean_scale]
      rw [maximalObservationCoupling_offDiagonal]
    _ ≤ L * (κ * d + D * (τ * d)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left htv hD)) hL
    _ = _ := by ring

end

end MathLibrary.StochasticControl.PartialObservation
