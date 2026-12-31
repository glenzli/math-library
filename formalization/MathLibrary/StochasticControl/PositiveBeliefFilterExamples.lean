import MathLibrary.StochasticControl.PositiveBeliefWindow

/-! The three finite filter examples contrasting shared and distinct observations. -/

namespace MathLibrary.StochasticControl.PartialObservation

open AverageCost (coordinate_diff_le_span distribution_eq_of_weights span span_le_iff_pairwise)

noncomputable section

private theorem bool_span (f : Bool → ℝ) : span f = |f false - f true| := by
  apply le_antisymm
  · apply span_le_iff_pairwise.mpr
    intro x y
    cases x <;> cases y
    · simpa only [sub_self] using abs_nonneg (f false - f true)
    · exact le_abs_self _
    · simpa only [neg_sub] using neg_le_abs (f false - f true)
    · simpa only [sub_self] using abs_nonneg (f false - f true)
  · apply abs_le.mpr
    exact ⟨by linarith only [coordinate_diff_le_span f true false], coordinate_diff_le_span f false true⟩

private theorem bool_hilbert (f g : Bool → ℝ) :
    hilbertDistance f g = |Real.log (f false / g false) - Real.log (f true / g true)| :=
  bool_span _

def boundaryExampleTransition (_ : Unit) (x : Bool) : Distribution Bool :=
  if x then Distribution.bernoulli (7 / 10) (by norm_num) (by norm_num)
  else Distribution.bernoulli (1 / 5) (by norm_num) (by norm_num)

def boundaryExampleLikelihood (_ : Unit) (y : Bool) : Distribution Bool :=
  if y then Distribution.bernoulli (2 / 5) (by norm_num) (by norm_num)
  else Distribution.bernoulli (9 / 10) (by norm_num) (by norm_num)

/-- Math Workspace anchor: h-9d0aa5917445d797

The finite observation kernel uses exactly the two original transition rows and observation likelihoods. -/
def boundaryExampleKernel : Kernel Bool Unit Bool :=
  productObservationKernel boundaryExampleTransition boundaryExampleLikelihood

/-- Math Workspace anchor: h-9d0aa5917445d797

Both original point-mass initial laws have the two stated predictions. -/
theorem boundaryExample_prediction_weights (x y : Bool) :
    (prediction boundaryExampleKernel (Distribution.dirac x) ()).weight y =
      if x then (if y then 7 / 10 else 3 / 10) else (if y then 1 / 5 else 4 / 5) := by
  rw [boundaryExampleKernel, productObservationKernel_prediction, Distribution.mean_dirac]
  cases x <;> cases y <;> norm_num [boundaryExampleTransition, Distribution.bernoulli]

private theorem boundaryExample_formula (fallback : Distribution Bool) (x y : Bool) :
    (posterior boundaryExampleKernel fallback (Distribution.dirac x) () true).weight y =
      ((prediction boundaryExampleKernel (Distribution.dirac x) ()).weight y *
        (boundaryExampleLikelihood () y).weight true) /
        (∑ z, (prediction boundaryExampleKernel (Distribution.dirac x) ()).weight z *
          (boundaryExampleLikelihood () z).weight true) := by
  have hrows (x y : Bool) : (1 / 5 : ℝ) ≤ (boundaryExampleTransition () x).weight y ∧
      (boundaryExampleTransition () x).weight y ≤ 4 / 5 := by
    cases x <;> cases y <;> norm_num [boundaryExampleTransition, Distribution.bernoulli]
  have hobs (y : Bool) : 0 < (boundaryExampleLikelihood () y).weight true := by
    cases y <;> norm_num [boundaryExampleLikelihood, Distribution.bernoulli]
  exact (productObservationKernel_posterior_formula boundaryExampleTransition boundaryExampleLikelihood
    fallback (Distribution.dirac x) () true (by norm_num) hrows hobs y).1

/-- Math Workspace anchor: h-9d0aa5917445d797

Both normalized posterior vectors match the exercise answer coordinate by coordinate. -/
theorem boundaryExample_posterior_weights (fallback : Distribution Bool) (x y : Bool) :
    (posterior boundaryExampleKernel fallback (Distribution.dirac x) () true).weight y =
      if x then (if y then 28 / 55 else 27 / 55) else (if y then 1 / 10 else 9 / 10) := by
  rw [boundaryExample_formula, Fintype.sum_bool]
  cases x <;> cases y <;>
    norm_num [boundaryExample_prediction_weights, boundaryExampleLikelihood, Distribution.bernoulli]

/-- Math Workspace anchor: h-9d0aa5917445d797

The actual predicted and posterior Hilbert distances both equal log twenty-eight thirds. -/
theorem boundaryExample_Hilbert (fallback : Distribution Bool) :
    hilbertDistance (prediction boundaryExampleKernel (Distribution.dirac false) ()).weight
        (prediction boundaryExampleKernel (Distribution.dirac true) ()).weight = Real.log (28 / 3) ∧
      hilbertDistance (posterior boundaryExampleKernel fallback (Distribution.dirac false) () true).weight
        (posterior boundaryExampleKernel fallback (Distribution.dirac true) () true).weight =
          Real.log (28 / 3) := by
  have hrows (x y : Bool) : (1 / 5 : ℝ) ≤ (boundaryExampleTransition () x).weight y ∧
      (boundaryExampleTransition () x).weight y ≤ 4 / 5 := by
    cases x <;> cases y <;> norm_num [boundaryExampleTransition, Distribution.bernoulli]
  have hobs (y : Bool) : 0 < (boundaryExampleLikelihood () y).weight true := by
    cases y <;> norm_num [boundaryExampleLikelihood, Distribution.bernoulli]
  have hi := productObservationKernel_posteriorHilbert_eq_prediction
    boundaryExampleTransition boundaryExampleLikelihood fallback (Distribution.dirac false)
    (Distribution.dirac true) () true (by norm_num) hrows hobs
  have hpred : hilbertDistance (prediction boundaryExampleKernel (Distribution.dirac false) ()).weight
      (prediction boundaryExampleKernel (Distribution.dirac true) ()).weight = Real.log (28 / 3) := by
    rw [bool_hilbert]
    simp only [boundaryExample_prediction_weights, Bool.false_eq_true, ↓reduceIte]
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
    exact Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 28 / 3)
  exact ⟨hpred, hi.trans hpred⟩

def uniformExampleTransition (_ : Unit) (_ : Bool) : Distribution Bool :=
  Distribution.bernoulli (1 / 2) (by norm_num) (by norm_num)

def oppositeExampleLikelihood (_ : Unit) (y : Bool) : Distribution Bool :=
  if y then Distribution.bernoulli (1 / 10) (by norm_num) (by norm_num)
  else Distribution.bernoulli (9 / 10) (by norm_num) (by norm_num)

/-- Math Workspace anchor: h-0e03e6c398d14b57

The kernel uses uniform transition probabilities and the two original opposite observation likelihoods. -/
def oppositeExampleKernel : Kernel Bool Unit Bool :=
  productObservationKernel uniformExampleTransition oppositeExampleLikelihood

/-- Math Workspace anchor: h-0e03e6c398d14b57

The actual predictions from every initial law are uniform. -/
theorem oppositeExample_prediction (p : Distribution Bool) (y : Bool) :
    (prediction oppositeExampleKernel p ()).weight y = 1 / 2 := by
  rw [oppositeExampleKernel, productObservationKernel_prediction]
  have h (x : Bool) : (uniformExampleTransition () x).weight y = 1 / 2 := by
    cases y <;> norm_num [uniformExampleTransition, Distribution.bernoulli]
  simp only [h, Distribution.mean_const]

/-- Math Workspace anchor: h-0e03e6c398d14b57

The two distinct observations yield exactly the two stated posterior vectors. -/
theorem oppositeExample_posterior (fallback p : Distribution Bool) (o y : Bool) :
    (posterior oppositeExampleKernel fallback p () o).weight y =
      if o = y then 1 / 10 else 9 / 10 := by
  have hrows (x y : Bool) : (1 / 2 : ℝ) ≤ (uniformExampleTransition () x).weight y ∧
      (uniformExampleTransition () x).weight y ≤ 1 / 2 := by
    cases y <;> norm_num [uniformExampleTransition, Distribution.bernoulli]
  have hobs (y : Bool) : 0 < (oppositeExampleLikelihood () y).weight o := by
    cases y <;> cases o <;> norm_num [oppositeExampleLikelihood, Distribution.bernoulli]
  have h := (productObservationKernel_posterior_formula uniformExampleTransition oppositeExampleLikelihood
    fallback p () o (by norm_num) hrows hobs y).1
  change (posterior oppositeExampleKernel fallback p () o).weight y =
    ((prediction oppositeExampleKernel p ()).weight y * (oppositeExampleLikelihood () y).weight o) /
      (∑ z, (prediction oppositeExampleKernel p ()).weight z * (oppositeExampleLikelihood () z).weight o) at h
  rw [h, Fintype.sum_bool]
  cases o <;> cases y <;>
    norm_num [oppositeExample_prediction, oppositeExampleLikelihood, Distribution.bernoulli]

/-- Math Workspace anchor: h-0e03e6c398d14b57

The distance between the actual opposite-observation posteriors is log eighty-one. -/
theorem oppositeExample_Hilbert (fallback p : Distribution Bool) :
    hilbertDistance (posterior oppositeExampleKernel fallback p () true).weight
        (posterior oppositeExampleKernel fallback p () false).weight = Real.log 81 ∧
      0 < Real.log 81 := by
  refine ⟨?_, Real.log_pos (by norm_num)⟩
  rw [bool_hilbert]
  simp only [oppositeExample_posterior, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [← Real.log_div (by norm_num) (by norm_num)]
  norm_num
  exact Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 81)

def identityExampleTransition (_ : Unit) (x : Bool) : Distribution Bool := Distribution.dirac x

/-- Math Workspace anchor: h-82b647497ec1e0fc

The original identity transition and uniform two-outcome observation law are defined on real finite probability rows. -/
def identityExampleKernel : Kernel Bool Unit Bool :=
  productObservationKernel identityExampleTransition uniformExampleTransition

/-- Math Workspace anchor: h-82b647497ec1e0fc

Identity prediction retains each initial coordinate. -/
theorem identityExample_prediction (b : Distribution Bool) (y : Bool) :
    (prediction identityExampleKernel b ()).weight y = b.weight y := by
  classical
  rw [identityExampleKernel, productObservationKernel_prediction, Distribution.mean]
  simp [identityExampleTransition, Distribution.dirac, mul_ite, eq_comm]

/-- Math Workspace anchor: h-82b647497ec1e0fc

The actual posterior leaves an arbitrary initial law fixed. -/
theorem identityExample_posterior (fallback b : Distribution Bool) (o : Bool) :
    posterior identityExampleKernel fallback b () o = b := by
  have hobs (x : Bool) : (uniformExampleTransition () x).weight o = 1 / 2 := by
    cases o <;> norm_num [uniformExampleTransition, Distribution.bernoulli]
  have hn (y : Bool) : nextMass identityExampleKernel b () y o = b.weight y * (1 / 2) := by
    rw [identityExampleKernel, productObservationKernel_nextMass, hobs]
    exact congrArg (· * (1 / 2 : ℝ)) (identityExample_prediction b y)
  have ho : observationMass identityExampleKernel b () o = 1 / 2 := by
    simp only [observationMass, hn, ← Finset.sum_mul, b.sum_eq_one, one_mul]
  apply distribution_eq_of_weights
  intro y
  rw [posterior_weight_of_pos _ _ _ _ _ (by rw [ho]; norm_num), hn, ho]
  norm_num

/-- Math Workspace anchor: h-82b647497ec1e0fc

Every finite observation record preserves the entire original law. -/
theorem identityExample_stays_equal (fallback b : Distribution Bool) (record : List (Unit × Bool)) :
    replayBeliefFilter identityExampleKernel fallback record b = b := by
  induction record with
  | nil => rfl
  | cons step xs ih =>
    obtain ⟨⟨⟩, o⟩ := step
    rw [replayBeliefFilter, identityExample_posterior, ih]

/-- Math Workspace anchor: h-82b647497ec1e0fc

The distance of distinct positive priors stays unchanged and positive. -/
theorem identityExample_no_forgetting (fallback p q : Distribution Bool)
    (hp : ∀ x, 0 < p.weight x) (hq : ∀ x, 0 < q.weight x) (hne : p ≠ q)
    (record : List (Unit × Bool)) :
    hilbertDistance (replayBeliefFilter identityExampleKernel fallback record p).weight
      (replayBeliefFilter identityExampleKernel fallback record q).weight = hilbertDistance p.weight q.weight ∧
    0 < hilbertDistance p.weight q.weight := by
  rw [identityExample_stays_equal, identityExample_stays_equal]
  exact ⟨rfl, lt_of_le_of_ne (hilbertDistance_nonneg _ _) (fun hz =>
    hne ((hilbertDistance_eq_zero_iff p q hp hq).mp hz.symm))⟩

/-- Math Workspace anchor: h-82b647497ec1e0fc

All observation likelihoods are positive and both off-diagonal transition weights vanish. -/
theorem identityExample_positive_observation_zero_transition :
    (∀ (y o : Bool), 0 < (uniformExampleTransition () y).weight o) ∧
      (identityExampleTransition () false).weight true = 0 ∧
      (identityExampleTransition () true).weight false = 0 := by
  refine ⟨fun _ o => ?_, ?_, ?_⟩
  · cases o <;> norm_num [uniformExampleTransition, Distribution.bernoulli]
  · change (Distribution.dirac false).weight true = 0
    norm_num [Distribution.dirac]
  · change (Distribution.dirac true).weight false = 0
    norm_num [Distribution.dirac]

/-- Math Workspace anchor: h-82b647497ec1e0fc

Two explicit distinct positive initial distributions are available for the counterexample. -/
theorem identityExample_distinct_positive_priors :
    ∃ p q : Distribution Bool, (∀ x, 0 < p.weight x) ∧ (∀ x, 0 < q.weight x) ∧ p ≠ q := by
  let p := Distribution.bernoulli (1 / 4) (by norm_num) (by norm_num)
  let q := Distribution.bernoulli (3 / 4) (by norm_num) (by norm_num)
  refine ⟨p, q, ?_, ?_, ?_⟩
  · intro x
    cases x <;> norm_num [p, Distribution.bernoulli]
  · intro x
    cases x <;> norm_num [q, Distribution.bernoulli]
  · intro he
    have hw := congrArg (fun b : Distribution Bool => b.weight true) he
    norm_num [p, q, Distribution.bernoulli] at hw

end

end MathLibrary.StochasticControl.PartialObservation
