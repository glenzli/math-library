import MathLibrary.StochasticControl.BeliefPolicyCost
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Finite-horizon optimality and a measurable first-minimizer rule on the belief simplex. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation

noncomputable section

variable {S A O : Type*} [Fintype S] [Fintype O] [Fintype A] [Nonempty A]

def finiteMin (f : A → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty f

theorem finiteMin_le (f : A → ℝ) (a : A) : finiteMin f ≤ f a :=
  Finset.inf'_le _ (Finset.mem_univ a)

theorem le_finiteMin (f : A → ℝ) {r : ℝ} (h : ∀ a, r ≤ f a) : r ≤ finiteMin f :=
  Finset.le_inf' _ _ fun a _ => h a

theorem finiteMin_attained (f : A → ℝ) : ∃ a, f a = finiteMin f := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact ⟨a, ha.symm⟩

theorem finiteMin_continuous {X : Type*} [TopologicalSpace X] (q : X → A → ℝ)
    (hq : ∀ a, Continuous fun x => q x a) : Continuous fun x => finiteMin (q x) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun a _ => hq a

private def minimizingIndices (f : A → ℝ) : Finset (Fin (Fintype.card A)) :=
  Finset.univ.filter fun i => f ((Fintype.equivFin A).symm i) = finiteMin f

private theorem minimizingIndices_nonempty (f : A → ℝ) : (minimizingIndices f).Nonempty := by
  obtain ⟨a, ha⟩ := finiteMin_attained f
  refine ⟨Fintype.equivFin A a, ?_⟩
  simp [minimizingIndices, ha]

def firstMinIndex (f : A → ℝ) : Fin (Fintype.card A) :=
  (minimizingIndices f).min' (minimizingIndices_nonempty f)

def firstMinAction (f : A → ℝ) : A := (Fintype.equivFin A).symm (firstMinIndex f)

theorem firstMinAction_minimizes (f : A → ℝ) : f (firstMinAction f) = finiteMin f :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (minimizingIndices_nonempty f))).2

theorem firstMinIndex_eq_iff (f : A → ℝ) (i : Fin (Fintype.card A)) :
    firstMinIndex f = i ↔ f ((Fintype.equivFin A).symm i) = finiteMin f ∧
      ∀ j, j < i → finiteMin f < f ((Fintype.equivFin A).symm j) := by
  constructor
  · rintro rfl
    refine ⟨firstMinAction_minimizes f, fun j hj => ?_⟩
    apply lt_of_le_of_ne (finiteMin_le f _)
    intro he
    have hm : j ∈ minimizingIndices f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩
    exact (not_le_of_gt hj) (Finset.min'_le _ _ hm)
  · rintro ⟨hi, hj⟩
    have hm : i ∈ minimizingIndices f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    refine le_antisymm (Finset.min'_le _ i hm) ?_
    exact le_of_not_gt fun h => (ne_of_lt (hj _ h)) (firstMinAction_minimizes f).symm

instance beliefMeasurableSpace : MeasurableSpace (Distribution S) := borel _

instance beliefBorelSpace : BorelSpace (Distribution S) := ⟨rfl⟩

theorem firstMinAction_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace A] (q : X → A → ℝ) (hq : ∀ a, Continuous fun x => q x a) :
    Measurable fun x => firstMinAction (q x) := by
  classical
  apply measurable_to_countable'
  intro a
  let e := Fintype.equivFin A
  let earlier := Finset.univ.filter fun j : Fin (Fintype.card A) => j < e a
  have he : (fun x => firstMinAction (q x)) ⁻¹' {a} =
      {x | q x a = finiteMin (q x)} ∩ ⋂ j ∈ earlier, {x | finiteMin (q x) < q x (e.symm j)} := by
    ext x
    change firstMinAction (q x) = a ↔ _
    have hm : firstMinAction (q x) = a ↔ firstMinIndex (q x) = e a := by
      rw [← e.injective.eq_iff]
      simp [e, firstMinAction]
    rw [hm, firstMinIndex_eq_iff]
    simp [e, earlier]
  rw [he]
  exact (isClosed_eq (hq a) (finiteMin_continuous q hq)).measurableSet.inter
    (earlier.measurableSet_biInter fun j _ => (isOpen_lt (finiteMin_continuous q hq) (hq (e.symm j))).measurableSet)

/-- Math Workspace anchor: h-31ee3cf794e03ccf

The finite-horizon Bellman value, with the discount measured from the current time. -/
def beliefValue (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ)
    (fallback : Distribution S) : ℕ → Distribution S → ℝ
  | 0, b => b.mean terminal
  | n + 1, b => finiteMin (actionCost K c γ fallback (beliefValue K c terminal γ fallback n) b)

variable (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ) (fallback : Distribution S)

theorem beliefValue_zero (b : Distribution S) : beliefValue K c terminal γ fallback 0 b = b.mean terminal := rfl

theorem beliefValue_succ (n : ℕ) (b : Distribution S) : beliefValue K c terminal γ fallback (n + 1) b =
    Finset.univ.inf' Finset.univ_nonempty (fun a => b.mean (fun x => c x a) + γ *
      ∑ o, observationMass K b a o * beliefValue K c terminal γ fallback n (posterior K fallback b a o)) := rfl

omit [Fintype A] [Nonempty A] in
theorem actionCost_continuous (V : Distribution S → ℝ) (hV : Continuous V) (a : A) :
    Continuous fun b => actionCost K c γ fallback V b a := by
  exact (continuous_mean (fun x => c x a)).add (continuous_const.mul
    (continuous_finset_sum _ fun o _ => weightedContinuation_continuous K fallback V hV a o))

theorem beliefValue_continuous (n : ℕ) : Continuous (beliefValue K c terminal γ fallback n) := by
  induction n with
  | zero => exact continuous_mean terminal
  | succ n ih =>
      exact finiteMin_continuous _ fun a => actionCost_continuous K c γ fallback _ ih a

def optimalAction (n : ℕ) (b : Distribution S) : A :=
  firstMinAction (actionCost K c γ fallback (beliefValue K c terminal γ fallback n) b)

theorem optimalAction_measurable [MeasurableSpace A] (n : ℕ) :
    Measurable (optimalAction K c terminal γ fallback n) :=
  firstMinAction_measurable _ fun a => actionCost_continuous K c γ fallback _
    (beliefValue_continuous K c terminal γ fallback n) a

omit [Nonempty A] in
/-- A selector at index `n` supplies the action with `n` further steps after it. -/
def policyFromBelief (choose : ℕ → Distribution S → A) : (n : ℕ) → Distribution S → Policy A O n
  | 0, _ => .stop
  | n + 1, b => .step (Distribution.dirac (choose n b)) fun a o =>
      policyFromBelief choose n (posterior K fallback b a o)

def optimalPolicy (n : ℕ) (b : Distribution S) : Policy A O n :=
  policyFromBelief K fallback (optimalAction K c terminal γ fallback) n b

theorem beliefValue_le_expectedCost (hγ : 0 ≤ γ) {n : ℕ} (π : Policy A O n) (b : Distribution S) :
    beliefValue K c terminal γ fallback n b ≤ expectedCost K c terminal γ b π := by
  induction π generalizing b with
  | stop => exact le_rfl
  | @step n μ next ih =>
      rw [expectedCost_step K c terminal γ b fallback μ next,
        ← μ.mean_const (beliefValue K c terminal γ fallback (n + 1) b)]
      apply Discounted.mean_mono
      intro a
      exact (finiteMin_le _ a).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih a o (posterior K fallback b a o))
          (observationMass_nonneg K b a o)) hγ))

theorem optimalPolicy_cost (n : ℕ) (b : Distribution S) :
    expectedCost K c terminal γ b (optimalPolicy K c terminal γ fallback n b) =
      beliefValue K c terminal γ fallback n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
      let a := optimalAction K c terminal γ fallback n b
      change expectedCost K c terminal γ b (.step (Distribution.dirac a) fun k o =>
        optimalPolicy K c terminal γ fallback n (posterior K fallback b k o)) = _
      rw [expectedCost_step K c terminal γ b fallback, Distribution.mean_dirac]
      simp only [weightedContinuation, ih]
      exact firstMinAction_minimizes (actionCost K c γ fallback (beliefValue K c terminal γ fallback n) b)

/-- Math Workspace anchor: h-e27d9845c47e61f0

The recursive value is attained over all finite randomized observation-history policies. -/
theorem beliefValue_isLeast (hγ : 0 ≤ γ) (n : ℕ) (b : Distribution S) :
    IsLeast (Set.range fun π : Policy A O n => expectedCost K c terminal γ b π)
      (beliefValue K c terminal γ fallback n b) := by
  refine ⟨⟨optimalPolicy K c terminal γ fallback n b, optimalPolicy_cost K c terminal γ fallback n b⟩, ?_⟩
  rintro _ ⟨π, rfl⟩
  exact beliefValue_le_expectedCost K c terminal γ fallback hγ π b

omit [Nonempty A] in
def conditionalCost (b : Distribution S) (π : Rule A O) (t : ℕ) (h : History A O t) {n : ℕ}
    (next : Policy A O n) : ℝ :=
  (∑ x, (historyJoint K b π t).weight (x, h) * stateCost K c terminal γ next x) /
    historyMass K b π t h

omit [Nonempty A] in
theorem conditionalCost_eq_expected (b : Distribution S) (π : Rule A O) (t : ℕ) (h : History A O t)
    (hp : 0 < historyMass K b π t h) {n : ℕ} (next : Policy A O n) :
    conditionalCost K c terminal γ b π t h next =
      expectedCost K c terminal γ (historyBelief K b fallback π t h) next := by
  simp only [conditionalCost, historyJoint, expectedCost, Distribution.mean,
    historyBelief_of_pos K b fallback π t h hp, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Math Workspace anchor: h-e27d9845c47e61f0

At every attainable public history the current conditional belief determines the least future cost. -/
theorem conditionalValue_isLeast (hγ : 0 ≤ γ) (b : Distribution S) (π : Rule A O) (t : ℕ) (h : History A O t)
    (hp : 0 < historyMass K b π t h) (n : ℕ) :
    IsLeast (Set.range fun next : Policy A O n => conditionalCost K c terminal γ b π t h next)
      (beliefValue K c terminal γ fallback n (historyBelief K b fallback π t h)) := by
  simp only [conditionalCost_eq_expected K c terminal γ fallback b π t h hp]
  exact beliefValue_isLeast K c terminal γ fallback hγ n (historyBelief K b fallback π t h)

theorem conditionalValue_attained (b : Distribution S) (π : Rule A O) (t : ℕ) (h : History A O t)
    (hp : 0 < historyMass K b π t h) (n : ℕ) :
    conditionalCost K c terminal γ b π t h
      (optimalPolicy K c terminal γ fallback n (historyBelief K b fallback π t h)) =
        beliefValue K c terminal γ fallback n (historyBelief K b fallback π t h) := by
  rw [conditionalCost_eq_expected K c terminal γ fallback b π t h hp, optimalPolicy_cost]

omit [Nonempty A] in
theorem stageExpectedCost_lower {P : Type*} (tail : P → S → ℝ) (V : Distribution S → ℝ)
    (hV : ∀ b p, V b ≤ b.mean (tail p)) (hγ : 0 ≤ γ) (b : Distribution S) (μ : Distribution A)
    (next : A → O → P) :
    (μ.mean fun a => actionCost K c γ fallback V b a) ≤
      stageExpectedCost K c γ b μ (fun a o => tail (next a o)) := by
  rw [stageExpectedCost_eq K c γ b fallback]
  apply Discounted.mean_mono
  intro a
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hV _ _) (observationMass_nonneg K b a o)) hγ)

omit [Nonempty A] in
theorem stageActionValue_isLeast {P : Type*} (tail : P → S → ℝ) (V : Distribution S → ℝ)
    (hV : ∀ b, IsLeast (Set.range fun p : P => b.mean (tail p)) (V b)) (hγ : 0 ≤ γ) (b : Distribution S) (a : A) :
    IsLeast (Set.range fun next : O → P => stageExpectedCost K c γ b (Distribution.dirac a)
      (fun _ o => tail (next o))) (actionCost K c γ fallback V b a) := by
  let next (o : O) := ((hV (posterior K fallback b a o)).1).choose
  have hn (o : O) : (posterior K fallback b a o).mean (tail (next o)) = V (posterior K fallback b a o) :=
    ((hV (posterior K fallback b a o)).1).choose_spec
  refine ⟨⟨next, ?_⟩, ?_⟩
  · change stageExpectedCost K c γ b (Distribution.dirac a) (fun _ o => tail (next o)) = _
    rw [stageExpectedCost_eq K c γ b fallback, Distribution.mean_dirac]
    simp only [actionCost, weightedContinuation, hn]
  · rintro _ ⟨q, rfl⟩
    have hh := stageExpectedCost_lower K c γ fallback tail V (fun b p => (hV b).2 ⟨p, rfl⟩)
      hγ b (Distribution.dirac a) (fun _ o => q o)
    simpa only [Distribution.mean_dirac] using hh

/-- An added stage can use its own kernel, costs and action set, with arbitrary continuation policies. -/
theorem stageValue_isLeast {P : Type*} (tail : P → S → ℝ) (V : Distribution S → ℝ)
    (hV : ∀ b, IsLeast (Set.range fun p : P => b.mean (tail p)) (V b)) (hγ : 0 ≤ γ) (b : Distribution S) :
    IsLeast (Set.range fun plan : Distribution A × (A → O → P) =>
      stageExpectedCost K c γ b plan.1 (fun a o => tail (plan.2 a o)))
      (finiteMin (actionCost K c γ fallback V b)) := by
  obtain ⟨a, ha⟩ := finiteMin_attained (actionCost K c γ fallback V b)
  obtain ⟨next, hn⟩ := (stageActionValue_isLeast K c γ fallback tail V hV hγ b a).1
  refine ⟨⟨(Distribution.dirac a, fun _ o => next o), hn.trans ha⟩, ?_⟩
  rintro _ ⟨⟨μ, p⟩, rfl⟩
  have hh := stageExpectedCost_lower K c γ fallback tail V (fun b p => (hV b).2 ⟨p, rfl⟩) hγ b μ p
  apply le_trans _ hh
  rw [← μ.mean_const (finiteMin (actionCost K c γ fallback V b))]
  exact Discounted.mean_mono μ (fun a => finiteMin_le _ a)

end

end MathLibrary.StochasticControl.PartialObservation
