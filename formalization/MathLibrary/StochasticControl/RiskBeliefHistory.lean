import MathLibrary.StochasticControl.BeliefKernel
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Mul

/-! Actual joint hidden-path and observation-history laws for risk-weighted filtering. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation

noncomputable section

universe u v w
variable {S : Type u} {A : Type v} {O : Type w} [Fintype S] [Fintype A] [Fintype O]

/-- Math Workspace anchor: h-b633eb4cc9cda16a

The finite hidden prefix keeps each actual hidden state in reverse chronological order. -/
def HiddenPath (S : Type u) : ℕ → Type u
  | 0 => S
  | t + 1 => S × HiddenPath S t

instance hiddenPathFintype (t : ℕ) : Fintype (HiddenPath S t) := by
  induction t with
  | zero => change Fintype S; infer_instance
  | succ t ih => change Fintype (S × HiddenPath S t); infer_instance

/-- Math Workspace anchor: h-b633eb4cc9cda16a

Returns the true current state of the hidden prefix. -/
def HiddenPath.current : (t : ℕ) → HiddenPath S t → S
  | 0, i => i
  | _ + 1, (i, _) => i

abbrev JointHistory (S : Type u) (A : Type v) (O : Type w) (t : ℕ) :=
  HiddenPath S t × History A O t

variable (K : ℕ → Kernel S A O) (b : Distribution S) (π : Rule A O)

/-- Math Workspace anchor: h-b633eb4cc9cda16a

The full joint prefix probability uses the original prior, policy and joint kernel. -/
def jointHistoryMass : (t : ℕ) → JointHistory S A O t → ℝ
  | 0, (i, _) => b.weight i
  | t + 1, ((j, p), ((a, o), h)) =>
      jointHistoryMass t (p, h) * (π t h).weight a * (K t (HiddenPath.current t p) a).weight (j, o)

/-- Math Workspace anchor: h-b633eb4cc9cda16a

Every original joint prefix probability is nonnegative. -/
theorem jointHistoryMass_nonneg (t : ℕ) (z : JointHistory S A O t) : 0 ≤ jointHistoryMass K b π t z := by
  induction t with
  | zero => exact b.nonneg z.1
  | succ t ih =>
      obtain ⟨⟨j, p⟩, ⟨⟨a, o⟩, h⟩⟩ := z
      exact mul_nonneg (mul_nonneg (ih (p, h)) ((π t h).nonneg a))
        ((K t (HiddenPath.current t p) a).nonneg (j, o))

/-- Math Workspace anchor: h-b633eb4cc9cda16a

The full hidden and public prefix masses sum to one. -/
theorem jointHistoryMass_sum (t : ℕ) : ∑ z, jointHistoryMass K b π t z = 1 := by
  induction t with
  | zero =>
      change (∑ z : S × PUnit, b.weight z.1) = 1
      simpa only [Fintype.sum_prod_type, Fintype.sum_unique] using b.sum_eq_one
  | succ t ih =>
      let e : JointHistory S A O (t + 1) ≃ JointHistory S A O t × (A × (S × O)) :=
        { toFun := fun z => ((z.1.2, z.2.2), (z.2.1.1, (z.1.1, z.2.1.2)))
          invFun := fun z => ((z.2.2.1, z.1.1), ((z.2.1, z.2.2.2), z.1.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let mass (z : JointHistory S A O t × (A × (S × O))) :=
        jointHistoryMass K b π t z.1 * (π t z.1.2).weight z.2.1 *
          (K t (HiddenPath.current t z.1.1) z.2.1).weight z.2.2
      calc
        _ = ∑ z, mass z := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ z, jointHistoryMass K b π t z := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro z _
          rw [Fintype.sum_prod_type]
          calc
            _ = ∑ a, jointHistoryMass K b π t z * (π t z.2).weight a := by
              apply Finset.sum_congr rfl
              intro a _
              change (∑ jo, jointHistoryMass K b π t z * (π t z.2).weight a *
                (K t (HiddenPath.current t z.1) a).weight jo) = _
              rw [← Finset.mul_sum, (K t (HiddenPath.current t z.1) a).sum_eq_one, mul_one]
            _ = _ := by rw [← Finset.mul_sum, (π t z.2).sum_eq_one, mul_one]
        _ = 1 := ih

/-- Math Workspace anchor: h-b633eb4cc9cda16a

The full finite hidden and public prefix has its actual probability law. -/
def jointHistoryLaw (t : ℕ) : Distribution (JointHistory S A O t) where
  weight := jointHistoryMass K b π t
  nonneg := jointHistoryMass_nonneg K b π t
  sum_eq_one := jointHistoryMass_sum K b π t

/-- Math Workspace anchor: h-b633eb4cc9cda16a

The original cumulative cost is evaluated along the actual hidden prefix. -/
def jointHistoryRunningCost (c : ℕ → S → A → ℝ) : (t : ℕ) → JointHistory S A O t → ℝ
  | 0, _ => 0
  | t + 1, ((_, p), ((a, _), h)) =>
      jointHistoryRunningCost c t (p, h) + c t (HiddenPath.current t p) a

/-- Math Workspace anchor: h-b633eb4cc9cda16a

Each actual prefix mass is multiplied by the exponential past cost. -/
def riskWeightedHistoryMass (c : ℕ → S → A → ℝ) (θ : ℝ) (t : ℕ) (z : JointHistory S A O t) : ℝ :=
  jointHistoryMass K b π t z * Real.exp (θ * jointHistoryRunningCost c t z)

private theorem riskWeightedHistoryMass_step (c : ℕ → S → A → ℝ) (θ : ℝ) (t : ℕ)
    (p : HiddenPath S t) (h : History A O t) (a : A) (o : O) (j : S) :
    riskWeightedHistoryMass K b π c θ (t + 1) ((j, p), ((a, o), h)) =
      (π t h).weight a *
        (riskWeightedHistoryMass K b π c θ t (p, h) * Real.exp (θ * c t (HiddenPath.current t p) a) *
          (K t (HiddenPath.current t p) a).weight (j, o)) := by
  simp only [riskWeightedHistoryMass, jointHistoryMass, jointHistoryRunningCost, mul_add, Real.exp_add]
  ring

open Classical in
/-- Math Workspace anchor: h-b633eb4cc9cda16a

The unnormalized source risk state sums over the actual hidden prefixes at the specified history. -/
def riskInformation (c : ℕ → S → A → ℝ) (θ : ℝ) (t : ℕ) (h : History A O t) (i : S) : ℝ :=
  ∑ p : HiddenPath S t, if HiddenPath.current t p = i then riskWeightedHistoryMass K b π c θ t (p, h) else 0

open Classical in
/-- Math Workspace anchor: h-b633eb4cc9cda16a

The state coordinate equals the original exponential-cost expectation with its event indicator. -/
theorem riskInformation_eq_expected_indicator (c : ℕ → S → A → ℝ) (θ : ℝ)
    (t : ℕ) (h : History A O t) (i : S) :
    riskInformation K b π c θ t h i =
      (jointHistoryLaw K b π t).mean
        (fun z => if HiddenPath.current t z.1 = i ∧ z.2 = h then
          Real.exp (θ * jointHistoryRunningCost c t z) else 0) := by
  classical
  rw [Distribution.mean, Fintype.sum_prod_type, riskInformation]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : HiddenPath.current t p = i
  · simp only [hp, true_and, if_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      riskWeightedHistoryMass, jointHistoryLaw]
  · simp [hp]

/-- Math Workspace anchor: h-b633eb4cc9cda16a

The empty-history risk state is the actual initial probability row. -/
theorem riskInformation_initial (c : ℕ → S → A → ℝ) (θ : ℝ) (h : History A O 0) (i : S) :
    riskInformation K b π c θ 0 h i = b.weight i := by
  classical
  simp only [riskInformation, HiddenPath.current, riskWeightedHistoryMass, jointHistoryMass, jointHistoryRunningCost,
    mul_zero, Real.exp_zero, mul_one]
  change (∑ x : S, if x = i then b.weight x else 0) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hn
    exact (hn (Finset.mem_univ i)).elim

private theorem riskInformation_sum_mul (c : ℕ → S → A → ℝ) (θ : ℝ)
    (t : ℕ) (h : History A O t) (f : S → ℝ) :
    (∑ i, riskInformation K b π c θ t h i * f i) =
      ∑ p, riskWeightedHistoryMass K b π c θ t (p, h) * f (HiddenPath.current t p) := by
  classical
  simp only [riskInformation, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (HiddenPath.current t p)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · intro hn
    exact (hn (Finset.mem_univ (HiddenPath.current t p))).elim

/-- Math Workspace anchor: h-873e8ce066748dce

The positive linear update uses the true joint transition and observation probabilities. -/
def riskInformationUpdate (c : ℕ → S → A → ℝ) (θ : ℝ) (t : ℕ) (a : A) (o : O)
    (w : S → ℝ) (j : S) : ℝ :=
  ∑ i, w i * Real.exp (θ * c t i a) * (K t i a).weight (j, o)

open Classical in
/-- Math Workspace anchor: h-873e8ce066748dce

The source matrix is the original exponential-cost diagonal times the joint observation kernel. -/
def riskObservationMatrix (c : ℕ → S → A → ℝ) (θ : ℝ) (t : ℕ) (a : A) (o : O) :
    Matrix S S ℝ :=
  Matrix.diagonal (fun i => Real.exp (θ * c t i a)) *
    Matrix.of (fun i j => (K t i a).weight (j, o))

omit [Fintype A] in
/-- Math Workspace anchor: h-873e8ce066748dce

The finite update equals row-vector multiplication by the actual source matrix. -/
theorem riskInformationUpdate_eq_vecMul (c : ℕ → S → A → ℝ) (θ : ℝ) (t : ℕ) (a : A) (o : O)
    (w : S → ℝ) :
    riskInformationUpdate K c θ t a o w = Matrix.vecMul w (riskObservationMatrix K c θ t a o) := by
  classical
  funext j
  simp only [riskInformationUpdate, Matrix.vecMul, dotProduct, riskObservationMatrix, Matrix.diagonal_mul,
    Matrix.of_apply, mul_assoc]

/-- Math Workspace anchor: h-873e8ce066748dce

For any history action law the true branch also records the action probability. -/
theorem riskInformation_update_randomized (c : ℕ → S → A → ℝ) (θ : ℝ) (t : ℕ)
    (h : History A O t) (a : A) (o : O) :
    riskInformation K b π c θ (t + 1) ((a, o), h) =
      fun j => (π t h).weight a * riskInformationUpdate K c θ t a o (riskInformation K b π c θ t h) j := by
  classical
  funext j
  unfold riskInformationUpdate
  simp only [mul_assoc]
  rw [riskInformation_sum_mul, Finset.mul_sum]
  rw [riskInformation]
  change (∑ p : S × HiddenPath S t, if p.1 = j then
    riskWeightedHistoryMass K b π c θ (t + 1) (p, ((a, o), h)) else 0) = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp [riskWeightedHistoryMass_step, mul_assoc]
  · intro i _ hi
    simp [hi]
  · intro hn
    exact (hn (Finset.mem_univ j)).elim

/-- Math Workspace anchor: h-873e8ce066748dce

A deterministic selected action gives the original unnormalized update. -/
theorem riskInformation_update (c : ℕ → S → A → ℝ) (θ : ℝ) (t : ℕ)
    (h : History A O t) (a : A) (o : O) (ha : (π t h).weight a = 1) :
    riskInformation K b π c θ (t + 1) ((a, o), h) =
      riskInformationUpdate K c θ t a o (riskInformation K b π c θ t h) := by
  rw [riskInformation_update_randomized, ha]
  funext j
  exact one_mul _

/-- Math Workspace anchor: h-873e8ce066748dce

In particular the original actual successor history satisfies the exact source matrix equation. -/
theorem riskInformation_update_matrix (c : ℕ → S → A → ℝ) (θ : ℝ) (t : ℕ)
    (h : History A O t) (a : A) (o : O) (ha : (π t h).weight a = 1) :
    riskInformation K b π c θ (t + 1) ((a, o), h) =
      Matrix.vecMul (riskInformation K b π c θ t h) (riskObservationMatrix K c θ t a o) :=
  (riskInformation_update K b π c θ t h a o ha).trans (riskInformationUpdate_eq_vecMul K c θ t a o _)

/-- Math Workspace anchor: h-873e8ce066748dce

The source terminal contribution integrates exponentiated terminal costs against the actual risk mass. -/
def riskTerminalContribution (θ : ℝ) (g : S → ℝ) (w : S → ℝ) : ℝ :=
  ∑ i, w i * Real.exp (θ * g i)

open Classical in
/-- Math Workspace anchor: h-873e8ce066748dce

Each source terminal contribution uses the actual history indicator in the exponential expectation. -/
theorem riskTerminalContribution_eq_expected_indicator (c : ℕ → S → A → ℝ) (θ : ℝ)
    (g : S → ℝ) (t : ℕ) (h : History A O t) :
    riskTerminalContribution θ g (riskInformation K b π c θ t h) =
      (jointHistoryLaw K b π t).mean
        (fun z => if z.2 = h then Real.exp (θ * (jointHistoryRunningCost c t z + g (HiddenPath.current t z.1)))
          else 0) := by
  classical
  rw [riskTerminalContribution, riskInformation_sum_mul, Distribution.mean, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, riskWeightedHistoryMass,
    jointHistoryLaw, mul_add, Real.exp_add, mul_assoc]

/-- Math Workspace anchor: h-873e8ce066748dce

Summing the original terminal branches gives the full exponential expectation. -/
theorem riskTerminalContribution_sum (c : ℕ → S → A → ℝ) (θ : ℝ) (g : S → ℝ) (t : ℕ) :
    (∑ h, riskTerminalContribution θ g (riskInformation K b π c θ t h)) =
      (jointHistoryLaw K b π t).mean
        (fun z => Real.exp (θ * (jointHistoryRunningCost c t z + g (HiddenPath.current t z.1)))) := by
  simp only [riskTerminalContribution, riskInformation_sum_mul, Distribution.mean, Fintype.sum_prod_type,
    riskWeightedHistoryMass, jointHistoryLaw, mul_add, Real.exp_add, mul_assoc]
  exact Finset.sum_comm

open Classical in
/-- Math Workspace anchor: h-873e8ce066748dce

At zero risk parameter the actual risk state becomes the ordinary joint state-history probability. -/
theorem riskInformation_zero (c : ℕ → S → A → ℝ) (t : ℕ) (h : History A O t) (i : S) :
    riskInformation K b π c 0 t h i =
      (jointHistoryLaw K b π t).mean (fun z => if HiddenPath.current t z.1 = i ∧ z.2 = h then 1 else 0) := by
  simp only [riskInformation_eq_expected_indicator, zero_mul, Real.exp_zero]

end

end MathLibrary.StochasticControl.PartialObservation
