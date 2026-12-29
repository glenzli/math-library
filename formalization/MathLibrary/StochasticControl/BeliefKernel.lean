import MathLibrary.StochasticControl.FiniteChain

/-! Finite hidden-state kernels and posterior probabilities on observable histories. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation

open AverageCost (distribution_eq_of_weights mix)

universe u v w

noncomputable section

variable {S : Type u} {A : Type v} {O : Type w} [Fintype S] [Fintype O]

/-- Math Workspace anchor: h-71b2227152e93a9e

Each row gives the joint probability of the next hidden state and observation after an action. -/
abbrev Kernel (S : Type u) (A : Type v) (O : Type w) [Fintype S] [Fintype O] :=
  S → A → Distribution (S × O)

def nextMass (K : Kernel S A O) (b : Distribution S) (a : A) (y : S) (o : O) : ℝ :=
  b.mean fun x => (K x a).weight (y, o)

theorem nextMass_nonneg (K : Kernel S A O) (b : Distribution S) (a : A) (y : S) (o : O) :
    0 ≤ nextMass K b a y o :=
  b.mean_nonneg fun x => (K x a).nonneg (y, o)

def observationMass (K : Kernel S A O) (b : Distribution S) (a : A) (o : O) : ℝ :=
  ∑ y, nextMass K b a y o

theorem observationMass_nonneg (K : Kernel S A O) (b : Distribution S) (a : A) (o : O) :
    0 ≤ observationMass K b a o :=
  Finset.sum_nonneg fun y _ => nextMass_nonneg K b a y o

def observationLaw (K : Kernel S A O) (b : Distribution S) (a : A) : Distribution O where
  weight := observationMass K b a
  nonneg := observationMass_nonneg K b a
  sum_eq_one := by
    change (∑ o, ∑ y, (mix b (fun x => K x a)).weight (y, o)) = 1
    rw [← Fintype.sum_prod_type_right]
    exact (mix b (fun x => K x a)).sum_eq_one

def stateRow (K : Kernel S A O) (x : S) (a : A) : Distribution S where
  weight y := ∑ o, (K x a).weight (y, o)
  nonneg y := Finset.sum_nonneg fun o _ => (K x a).nonneg (y, o)
  sum_eq_one := by
    rw [← Fintype.sum_prod_type]
    exact (K x a).sum_eq_one

def prediction (K : Kernel S A O) (b : Distribution S) (a : A) : Distribution S :=
  mix b fun x => stateRow K x a

private def normalizedMass {T : Type*} [Fintype T] (f : T → ℝ) (hf : ∀ x, 0 ≤ f x)
    (fallback : Distribution T) : Distribution T :=
  if h : 0 < ∑ x, f x then
    { weight x := f x / ∑ z, f z
      nonneg x := div_nonneg (hf x) h.le
      sum_eq_one := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ h.ne' }
  else fallback

private theorem normalizedMass_of_pos {T : Type*} [Fintype T] {f : T → ℝ} (hf : ∀ x, 0 ≤ f x)
    (fallback : Distribution T) (h : 0 < ∑ x, f x) (x : T) :
    (normalizedMass f hf fallback).weight x = f x / ∑ z, f z := by
  rw [normalizedMass, dif_pos h]

private theorem sum_mul_normalizedMass {T : Type*} [Fintype T] {f : T → ℝ} (hf : ∀ x, 0 ≤ f x)
    (fallback : Distribution T) (x : T) : (∑ z, f z) * (normalizedMass f hf fallback).weight x = f x := by
  rcases (Finset.sum_nonneg (fun z (_ : z ∈ Finset.univ) => hf z)).eq_or_lt with he | hp
  · rw [← he, zero_mul]
    exact le_antisymm (Finset.single_le_sum (fun z _ => hf z) (Finset.mem_univ x) |>.trans_eq he.symm) (hf x)
      |>.symm
  · rw [normalizedMass_of_pos hf fallback hp, mul_div_cancel₀ _ hp.ne']

/-- Math Workspace anchor: h-71b2227152e93a9e

At zero observation mass the update uses an arbitrary fixed probability vector. -/
def posterior (K : Kernel S A O) (fallback : Distribution S) (b : Distribution S) (a : A) (o : O) :
    Distribution S :=
  normalizedMass (fun y => nextMass K b a y o) (fun y => nextMass_nonneg K b a y o) fallback

theorem posterior_weight_of_pos (K : Kernel S A O) (fallback b : Distribution S) (a : A) (o : O)
    (h : 0 < observationMass K b a o) (y : S) :
    (posterior K fallback b a o).weight y = nextMass K b a y o / observationMass K b a o :=
  normalizedMass_of_pos _ fallback h y

theorem posterior_of_zero (K : Kernel S A O) (fallback b : Distribution S) (a : A) (o : O)
    (h : observationMass K b a o = 0) : posterior K fallback b a o = fallback := by
  unfold posterior normalizedMass
  exact dif_neg fun hp => (ne_of_gt hp) h

theorem mass_mul_posterior (K : Kernel S A O) (fallback b : Distribution S) (a : A) (o : O) (y : S) :
    observationMass K b a o * (posterior K fallback b a o).weight y = nextMass K b a y o :=
  sum_mul_normalizedMass _ fallback y

/-- Math Workspace anchor: h-7c109aa76c160854

Averaging the posterior over the observation law gives the predicted hidden-state marginal. -/
theorem average_posterior (K : Kernel S A O) (fallback b : Distribution S) (a : A) (y : S) :
    (∑ o, observationMass K b a o * (posterior K fallback b a o).weight y) =
      (prediction K b a).weight y := by
  simp only [mass_mul_posterior, nextMass, prediction, mix, stateRow, Distribution.mean, Finset.mul_sum]
  exact Finset.sum_comm

/-- A finite public history, represented with its most recent action and observation first. -/
def History (A : Type v) (O : Type w) : ℕ → Type (max v w)
  | 0 => PUnit
  | n + 1 => (A × O) × History A O n

variable [Fintype A]

instance historyFintype (n : ℕ) : Fintype (History A O n) := by
  induction n with
  | zero => change Fintype PUnit; infer_instance
  | succ n ih => change Fintype ((A × O) × History A O n); infer_instance

/-- A randomized action law reads only the public history, independently of the hidden state. -/
abbrev Rule (A : Type v) (O : Type w) [Fintype A] :=
  (n : ℕ) → History A O n → Distribution A

/-- Finite path mass marginalized over all previous hidden states. -/
def historyStateMass (K : Kernel S A O) (b : Distribution S) (π : Rule A O) :
    (n : ℕ) → History A O n → S → ℝ
  | 0, _, x => b.weight x
  | n + 1, ((a, o), h), y =>
      ∑ x, historyStateMass K b π n h x * (π n h).weight a * (K x a).weight (y, o)

theorem historyStateMass_nonneg (K : Kernel S A O) (b : Distribution S) (π : Rule A O) :
    ∀ n h y, 0 ≤ historyStateMass K b π n h y := by
  intro n
  induction n with
  | zero => exact fun _ y => b.nonneg y
  | succ n ih =>
      rintro ⟨⟨a, o⟩, h⟩ y
      exact Finset.sum_nonneg fun x _ =>
        mul_nonneg (mul_nonneg (ih h x) ((π n h).nonneg a)) ((K x a).nonneg (y, o))

def historyMass (K : Kernel S A O) (b : Distribution S) (π : Rule A O)
    (n : ℕ) (h : History A O n) : ℝ :=
  ∑ x, historyStateMass K b π n h x

theorem history_action_mass (K : Kernel S A O) (b : Distribution S) (π : Rule A O)
    (n : ℕ) (h : History A O n) (a : A) :
    (∑ o, historyMass K b π (n + 1) ((a, o), h)) = historyMass K b π n h * (π n h).weight a := by
  let f (x y : S) (o : O) :=
    historyStateMass K b π n h x * (π n h).weight a * (K x a).weight (y, o)
  change (∑ o, ∑ y, ∑ x, f x y o) = (∑ x, historyStateMass K b π n h x) * (π n h).weight a
  have hrow (x : S) : (∑ o, ∑ y, (K x a).weight (y, o)) = 1 := by
    rw [← Fintype.sum_prod_type_right]
    exact (K x a).sum_eq_one
  calc
    (∑ o, ∑ y, ∑ x, f x y o) = ∑ o, ∑ x, ∑ y, f x y o :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ o, ∑ y, f x y o := Finset.sum_comm
    _ = _ := by simp only [f, ← Finset.mul_sum, hrow, mul_one, Finset.sum_mul]

theorem historyMass_sum (K : Kernel S A O) (b : Distribution S) (π : Rule A O) (n : ℕ) :
    ∑ h, historyMass K b π n h = 1 := by
  induction n with
  | zero =>
      change (∑ _ : PUnit, ∑ x, b.weight x) = 1
      simp [b.sum_eq_one]
  | succ n ih =>
      change (∑ z : (A × O) × History A O n, historyMass K b π (n + 1) z) = 1
      rw [Fintype.sum_prod_type_right]
      simp only [Fintype.sum_prod_type, history_action_mass, ← Finset.mul_sum, Distribution.sum_eq_one,
        mul_one]
      exact ih

def historyJoint (K : Kernel S A O) (b : Distribution S) (π : Rule A O) (n : ℕ) :
    Distribution (S × History A O n) where
  weight z := historyStateMass K b π n z.2 z.1
  nonneg z := historyStateMass_nonneg K b π n z.2 z.1
  sum_eq_one := by
    rw [Fintype.sum_prod_type_right]
    exact historyMass_sum K b π n

/-- Math Workspace anchor: h-71b2227152e93a9e

The hidden-state conditional law at a positive-probability public history. -/
def historyBelief (K : Kernel S A O) (b fallback : Distribution S) (π : Rule A O)
    (n : ℕ) (h : History A O n) : Distribution S :=
  normalizedMass (historyStateMass K b π n h) (historyStateMass_nonneg K b π n h) fallback

theorem historyBelief_of_pos (K : Kernel S A O) (b fallback : Distribution S) (π : Rule A O)
    (n : ℕ) (h : History A O n) (hh : 0 < historyMass K b π n h) (x : S) :
    (historyBelief K b fallback π n h).weight x = historyStateMass K b π n h x / historyMass K b π n h :=
  normalizedMass_of_pos _ fallback hh x

theorem historyBelief_initial (K : Kernel S A O) (b fallback : Distribution S) (π : Rule A O)
    (h : History A O 0) : historyBelief K b fallback π 0 h = b := by
  have hmass : historyMass K b π 0 h = 1 := b.sum_eq_one
  apply distribution_eq_of_weights
  intro x
  rw [historyBelief_of_pos K b fallback π 0 h (hmass ▸ zero_lt_one) x, hmass, div_one]
  rfl

theorem historyMass_mul_belief (K : Kernel S A O) (b fallback : Distribution S) (π : Rule A O)
    (n : ℕ) (h : History A O n) (x : S) :
    historyMass K b π n h * (historyBelief K b fallback π n h).weight x = historyStateMass K b π n h x :=
  sum_mul_normalizedMass _ fallback x

theorem historyBelief_after_action (K : Kernel S A O) (b fallback : Distribution S) (π : Rule A O)
    (n : ℕ) (h : History A O n) (hh : 0 < historyMass K b π n h) (a : A) (ha : 0 < (π n h).weight a)
    (x : S) :
    historyStateMass K b π n h x * (π n h).weight a /
        (∑ o, historyMass K b π (n + 1) ((a, o), h)) = (historyBelief K b fallback π n h).weight x := by
  rw [history_action_mass, historyBelief_of_pos K b fallback π n h hh, mul_div_mul_right _ _ ha.ne']

theorem history_step_state_mass (K : Kernel S A O) (b fallback : Distribution S) (π : Rule A O)
    (n : ℕ) (h : History A O n) (a : A) (o : O) (y : S) :
    historyStateMass K b π (n + 1) ((a, o), h) y =
      (historyMass K b π n h * (π n h).weight a) * nextMass K (historyBelief K b fallback π n h) a y o := by
  change (∑ x, historyStateMass K b π n h x * (π n h).weight a * (K x a).weight (y, o)) = _
  simp only [nextMass, Distribution.mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← historyMass_mul_belief K b fallback π n h x]
  ring

theorem history_step_mass (K : Kernel S A O) (b fallback : Distribution S) (π : Rule A O)
    (n : ℕ) (h : History A O n) (a : A) (o : O) :
    historyMass K b π (n + 1) ((a, o), h) =
      (historyMass K b π n h * (π n h).weight a) * observationMass K (historyBelief K b fallback π n h) a o := by
  simp only [historyMass, history_step_state_mass K b fallback π, ← Finset.mul_sum, observationMass]

/-- Math Workspace anchor: h-7c109aa76c160854

The next observation conditioned on a positive public-history and action event has the asserted mass. -/
theorem history_observation_conditional (K : Kernel S A O) (b fallback : Distribution S) (π : Rule A O)
    (n : ℕ) (h : History A O n) (hh : 0 < historyMass K b π n h) (a : A) (ha : 0 < (π n h).weight a)
    (o : O) :
    historyMass K b π (n + 1) ((a, o), h) / (∑ o', historyMass K b π (n + 1) ((a, o'), h)) =
      observationMass K (historyBelief K b fallback π n h) a o := by
  rw [history_action_mass, history_step_mass K b fallback π, mul_div_cancel_left₀ _ (mul_pos hh ha).ne']

/-- Math Workspace anchor: h-7c109aa76c160854

On a supported extension the actual conditional law is the Bayes update. -/
theorem history_belief_update (K : Kernel S A O) (b fallback : Distribution S) (π : Rule A O)
    (n : ℕ) (h : History A O n) (hh : 0 < historyMass K b π n h) (a : A) (ha : 0 < (π n h).weight a)
    (o : O) (ho : 0 < observationMass K (historyBelief K b fallback π n h) a o) :
    historyBelief K b fallback π (n + 1) ((a, o), h) =
      posterior K fallback (historyBelief K b fallback π n h) a o := by
  have he := history_step_mass K b fallback π n h a o
  have hp : 0 < historyMass K b π (n + 1) ((a, o), h) := he ▸ mul_pos (mul_pos hh ha) ho
  apply distribution_eq_of_weights
  intro y
  rw [historyBelief_of_pos K b fallback π _ _ hp, posterior_weight_of_pos _ _ _ _ _ ho,
    history_step_state_mass K b fallback π, he, mul_div_mul_left _ _ (mul_pos hh ha).ne']

end

end MathLibrary.StochasticControl.PartialObservation
