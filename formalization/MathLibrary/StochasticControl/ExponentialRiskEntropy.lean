import MathLibrary.StochasticControl.EntropyRegularizedBellman
import MathLibrary.StochasticControl.ExponentialCertaintyEquivalent

/-! Exponential risk as a maximization over distributions supported by the reference law. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.ExponentialRisk

open AverageCost Discounted.EntropyRegularized

noncomputable section

variable {S : Type*} [Fintype S]

abbrev LawSupport (p : Distribution S) := {x : S // 0 < p.weight x}

instance (p : Distribution S) : Fintype (LawSupport p) := by
  unfold LawSupport
  exact Fintype.ofFinite _

instance (p : Distribution S) : Nonempty (LawSupport p) := by
  by_contra h
  have hz (x : S) : p.weight x = 0 := le_antisymm
    (le_of_not_gt fun hx => h ⟨⟨x, hx⟩⟩) (p.nonneg x)
  have hs := p.sum_eq_one
  simp [hz] at hs

/-- The admissible competitors put mass only on the support of the reference law. -/
def SupportedLaw (p : Distribution S) :=
  {q : Distribution S // ∀ x, p.weight x = 0 → q.weight x = 0}

private theorem weight_zero_outside_support {p : Distribution S} (q : SupportedLaw p) {x : S}
    (hx : ¬ 0 < p.weight x) : q.val.weight x = 0 :=
  q.property x (le_antisymm (le_of_not_gt hx) (p.nonneg x))

private def restrictToSupport {p : Distribution S} (q : SupportedLaw p) : Distribution (LawSupport p) where
  weight x := q.val.weight x
  nonneg x := q.val.nonneg x
  sum_eq_one := by
    classical
    let A := Finset.univ.filter (fun x => 0 < p.weight x)
    rw [← Finset.sum_subtype A (fun x => by simp [A]) q.val.weight, ← q.val.sum_eq_one]
    exact Finset.sum_subset (fun _ _ => Finset.mem_univ _) (fun _ _ hx =>
      weight_zero_outside_support q (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))

private theorem support_mean {p : Distribution S} (q : SupportedLaw p) (f : S → ℝ) :
    (restrictToSupport q).mean (fun x : (LawSupport p) => f x) = q.val.mean f := by
  classical
  let A := Finset.univ.filter (fun x => 0 < p.weight x)
  change (∑ x : (LawSupport p), q.val.weight x * f x) = ∑ x, q.val.weight x * f x
  rw [← Finset.sum_subtype A (fun x => by simp [A]) (fun x => q.val.weight x * f x)]
  exact Finset.sum_subset (fun _ _ => Finset.mem_univ _) (fun _ _ hx => by
    rw [weight_zero_outside_support q (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)),
      zero_mul])

private def supportReference (p : Distribution S) : PositiveLaw (LawSupport p) where
  toDistribution := restrictToSupport (⟨p, fun _ hx => hx⟩ : SupportedLaw p)
  pos x := x.property

private def extendFromSupport {p : Distribution S} (q : Distribution (LawSupport p)) : SupportedLaw p := by
  classical
  let w (x : S) : ℝ := if hx : 0 < p.weight x then q.weight ⟨x, hx⟩ else 0
  refine ⟨⟨w, fun x => ?_, ?_⟩, ?_⟩
  · unfold w
    split
    · apply q.nonneg
    · exact le_rfl
  · let A := Finset.univ.filter (fun x => 0 < p.weight x)
    have he : (∑ z : (LawSupport p), w z) = ∑ z, q.weight z := by
      apply Finset.sum_congr rfl
      intro z _
      simp [w, z.property]
    rw [← Finset.sum_subtype A (fun x => by simp [A]) w] at he
    rw [← Finset.sum_subset (fun _ _ => Finset.mem_univ _) (fun z _ hz => by
      have h : ¬ 0 < p.weight z := fun hp => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      simp [w, h]), he, q.sum_eq_one]
  · intro x hx
    simp [w, hx]

private theorem restrict_extend_support {p : Distribution S} (q : Distribution (LawSupport p)) :
    restrictToSupport (extendFromSupport q) = q := by
  classical
  apply distribution_eq_of_weights
  intro x
  simp [restrictToSupport, extendFromSupport, x.property]

private theorem restrictToSupport_injective (p : Distribution S) :
    Function.Injective (restrictToSupport (p := p)) := by
  intro q r h
  apply Subtype.ext
  apply distribution_eq_of_weights
  intro x
  by_cases hx : 0 < p.weight x
  · exact congrFun (congrArg Distribution.weight h) ⟨x, hx⟩
  · rw [weight_zero_outside_support q hx, weight_zero_outside_support r hx]

/-- Finite KL divergence on the positive support. Reference-zero terms contribute zero. -/
def transitionEntropy (p : Distribution S) (q : SupportedLaw p) : ℝ :=
  relativeEntropy (restrictToSupport q) (supportReference p)

/-- Math Workspace anchor: h-58d19046d7952b06

The support-restricted KL equals the finite sum with zero-mass terms contributing zero. -/
theorem transitionEntropy_eq_sum (p : Distribution S) (q : SupportedLaw p) :
    transitionEntropy p q = ∑ x, q.val.weight x * Real.log (q.val.weight x / p.weight x) := by
  classical
  let A := Finset.univ.filter (fun x => 0 < p.weight x)
  let term (x : S) := q.val.weight x * Real.log (q.val.weight x / p.weight x)
  change (∑ x : LawSupport p, term x) = ∑ x, term x
  rw [← Finset.sum_subtype A (fun x => by simp [A]) term]
  exact Finset.sum_subset (fun _ _ => Finset.mem_univ _) (fun x _ hx => by
    have hw := weight_zero_outside_support q (x := x)
      (fun hp => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
    simp [term, hw])

private theorem transition_partition (p : Distribution S) {θ : ℝ} (hθ : 0 < θ) (f : S → ℝ) :
    partition (supportReference p) θ⁻¹ (fun x : (LawSupport p) => -f x) = exponentialMoment p θ f := by
  have he (x : (LawSupport p)) : -(-f x) / θ⁻¹ = θ * f x := by
    field_simp [hθ.ne']
  simp only [partition, he]
  exact support_mean (⟨p, fun _ hx => hx⟩ : SupportedLaw p) (fun x => Real.exp (θ * f x))

/-- The Gibbs law with positive risk tilt, extended by zero outside the reference support. -/
def transitionTilt (p : Distribution S) (θ : ℝ) (f : S → ℝ) : SupportedLaw p :=
  extendFromSupport (gibbs (supportReference p) θ⁻¹ (fun x : (LawSupport p) => -f x)).toDistribution

/-- Math Workspace anchor: h-58d19046d7952b06

The maximizing law has the stated normalized weights, including reference-zero states. -/
theorem transitionTilt_weight (p : Distribution S) {θ : ℝ} (hθ : 0 < θ) (f : S → ℝ) (x : S) :
    (transitionTilt p θ f).val.weight x = p.weight x * Real.exp (θ * f x) / exponentialMoment p θ f := by
  classical
  by_cases hx : 0 < p.weight x
  · change (if hx' : 0 < p.weight x then
      (gibbs (supportReference p) θ⁻¹ (fun y : (LawSupport p) => -f y)).weight ⟨x, hx'⟩ else 0) = _
    rw [dif_pos hx, gibbs_weight, transition_partition p hθ f]
    simp [supportReference, restrictToSupport, div_eq_mul_inv, mul_comm θ]
  · have hz : p.weight x = 0 := le_antisymm (le_of_not_gt hx) (p.nonneg x)
    rw [weight_zero_outside_support (transitionTilt p θ f) hx, hz, zero_mul, zero_div]

def transitionObjective (p : Distribution S) (θ : ℝ) (f : S → ℝ) (q : SupportedLaw p) : ℝ :=
  q.val.mean f - θ⁻¹ * transitionEntropy p q

/-- Math Workspace anchor: h-58d19046d7952b06

Certainty equivalence is the maximum over all dominated laws, uniquely attained by the transition tilt. -/
theorem transition_entropy_variational (p : Distribution S) {θ : ℝ} (hθ : 0 < θ) (f : S → ℝ) :
    IsGreatest (Set.range (transitionObjective p θ f)) (certaintyEquivalent p θ f) ∧
      ∀ q : SupportedLaw p, transitionObjective p θ f q = certaintyEquivalent p θ f ↔
        q = transitionTilt p θ f := by
  let r := supportReference p
  let c : (LawSupport p) → ℝ := fun x => -f x
  have hsoft : softValue r θ⁻¹ c = -certaintyEquivalent p θ f := by
    unfold softValue certaintyEquivalent
    rw [transition_partition p hθ f]
    ring
  have hobj (q : SupportedLaw p) :
      regularizedMean (restrictToSupport q) r θ⁻¹ c = -transitionObjective p θ f q := by
    have hm := mean_scale (restrictToSupport q) (-1) (fun x : (LawSupport p) => f x)
    simp only [neg_mul, one_mul] at hm
    change (restrictToSupport q).mean c + θ⁻¹ * transitionEntropy p q = _
    rw [show (restrictToSupport q).mean c = -q.val.mean f from hm.trans (congrArg Neg.neg (support_mean q f))]
    unfold transitionObjective
    ring
  have heq (q : SupportedLaw p) : transitionObjective p θ f q = certaintyEquivalent p θ f ↔
      q = transitionTilt p θ f := by
    have he := regularizedMean_eq_minimum_iff (restrictToSupport q) r (inv_pos.mpr hθ) c
    rw [hsoft, hobj, neg_inj, ← restrict_extend_support (gibbs r θ⁻¹ c).toDistribution] at he
    exact he.trans (restrictToSupport_injective p).eq_iff
  refine ⟨⟨⟨transitionTilt p θ f, (heq _).2 rfl⟩, ?_⟩, heq⟩
  rintro _ ⟨q, rfl⟩
  have h := (softValue_isLeast r (inv_pos.mpr hθ) c).2
    ⟨restrictToSupport q, rfl⟩
  change softValue r θ⁻¹ c ≤ regularizedMean (restrictToSupport q) r θ⁻¹ c at h
  rw [hsoft, hobj] at h
  exact neg_le_neg_iff.mp h

end

end MathLibrary.StochasticControl.ExponentialRisk
