import MathLibrary.StochasticControl.MarkovPath
import MathLibrary.StochasticControl.MultichainPoisson
import Mathlib.Probability.Process.HittingTime

/-! Identify the finite-chain projection and ledger with the original path probabilities. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace MathLibrary.StochasticControl.AverageCost.MarkovPath

noncomputable section

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

omit [Nonempty S] in
theorem integral_coordinate_eq_power (P : Kernel S) (x : S) (n : ℕ) (f : S → ℝ) :
    ∫ ω, f (ω n) ∂path_law P x = (P.power n).expect f x := by
  induction n generalizing f with
  | zero =>
    rw [integral_congr_ae ((path_law_initial P x).mono fun ω hω => congrArg f hω),
      integral_const, probReal_univ, one_smul, Kernel.power_zero_expect]
  | succ n ih =>
    rw [← integral_condExp (Filtration.piLE.le n), integral_congr_ae (conditional_next P x f n),
      ih (P.expect f), show n + 1 = n + (0 + 1) by rfl, P.power_expect_add,
      P.power_succ_expect, P.power_zero_expect]

theorem integral_path_total_eq_ledger (P : Kernel S) (r : S → ℝ) (x : S) (N : ℕ) :
    ∫ ω, path_total r N ω ∂path_law P x = P.ledger r N x := by
  unfold path_total running_sum Kernel.ledger
  rw [integral_finset_sum _ (fun n _ => integrable_coordinate (path_law P x) r n)]
  exact Finset.sum_congr rfl fun n _ => integral_coordinate_eq_power P x n r

private def stateEvent (A : Finset S) (n : ℕ) : Set (ℕ → S) :=
  {ω | ω n ∈ A}

omit [Nonempty S] in
private theorem measurable_stateEvent (A : Finset S) (n : ℕ) :
    MeasurableSet (stateEvent A n) :=
  measurable_pi_apply n ((Set.to_countable (A : Set S)).measurableSet)

omit [Nonempty S] in
theorem real_stateEvent_eq_entryMass (P : Kernel S) (A : Finset S) (n : ℕ) (x : S) :
    (path_law P x).real {ω | ω n ∈ A} = P.entryMass A n x := by
  have hi : (fun ω : ℕ → S => Kernel.stateIndicator A (ω n)) =
      (stateEvent A n).indicator (fun _ => (1 : ℝ)) := by
    classical
    funext ω
    by_cases h : ω n ∈ A <;> simp [Kernel.stateIndicator, stateEvent, Set.indicator, h]
  have h := integral_coordinate_eq_power P x n (Kernel.stateIndicator A)
  rw [hi, integral_indicator_const _ (measurable_stateEvent A n), smul_eq_mul, mul_one] at h
  exact h

private theorem real_exit_step_eq_zero {P : Kernel S} {A : Finset S} (hA : P.IsClosed A)
    (x : S) (n : ℕ) :
    (path_law P x).real (stateEvent A n ∩ (stateEvent A (n + 1))ᶜ) = 0 := by
  let outside : S → ℝ := fun z => 1 - Kernel.stateIndicator A z
  have hi : (fun ω : ℕ → S => outside (ω (n + 1))) =
      ((stateEvent A (n + 1))ᶜ).indicator (fun _ => (1 : ℝ)) := by
    classical
    funext ω
    by_cases h : ω (n + 1) ∈ A <;>
      simp [outside, Kernel.stateIndicator, stateEvent, Set.indicator, h]
  have hm : MeasurableSet[Filtration.piLE n] (stateEvent A n) :=
    measurable_coordinate_of_le le_rfl ((Set.to_countable (A : Set S)).measurableSet)
  have hz (z : S) (hz : z ∈ A) : P.expect outside z = 0 := by
    change P.expect ((fun _ => 1) - Kernel.stateIndicator A) z = 0
    rw [P.expect_sub, P.expect_const]
    have he := hA.entryMass_eq_one hz 1
    unfold Kernel.entryMass at he
    rw [P.power_succ_expect, P.power_zero_expect] at he
    simp [he]
  calc
    _ = ∫ ω in stateEvent A n, outside (ω (n + 1)) ∂path_law P x := by
      rw [hi, setIntegral_indicator (measurable_stateEvent A (n + 1)).compl, setIntegral_const,
        smul_eq_mul, mul_one]
    _ = ∫ ω in stateEvent A n, (0 : ℝ) ∂path_law P x := by
      rw [← setIntegral_condExp (Filtration.piLE.le n)
        (integrable_coordinate (path_law P x) outside (n + 1)) hm]
      exact setIntegral_congr_ae (measurable_stateEvent A n)
        ((conditional_next P x outside n).mono fun ω he hω => he.trans (hz (ω n) hω))
    _ = 0 := integral_zero _ _

/-- Almost every trajectory that enters a closed set stays in it. -/
theorem ae_closed_set_persists {P : Kernel S} {A : Finset S} (hA : P.IsClosed A) (x : S) :
    ∀ᵐ ω ∂path_law P x, Monotone (fun n => ω n ∈ A) := by
  have h (n : ℕ) : ∀ᵐ ω ∂path_law P x, ω n ∈ A → ω (n + 1) ∈ A := by
    apply ae_iff.mpr
    simpa [Classical.not_imp, stateEvent] using (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (real_exit_step_eq_zero hA x n)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact monotone_nat_of_le_succ hω

private def enteredBy (A : Finset S) (n : ℕ) : Set (ℕ → S) :=
  {ω | ∃ k ≤ n, ω k ∈ A}

private theorem enteredBy_eq_stateEvent_ae {P : Kernel S} {A : Finset S} (hA : P.IsClosed A)
    (x : S) (n : ℕ) : enteredBy A n =ᵐ[path_law P x] stateEvent A n := by
  filter_upwards [ae_closed_set_persists hA x] with ω hω
  exact propext ⟨fun ⟨k, hk, hkA⟩ => hω hk hkA, fun hn => ⟨n, le_rfl, hn⟩⟩

/-- The algebraic entry probability is the probability of actually hitting the set. -/
theorem entryProbability_eq_hitting {P : Kernel S} {A : Finset S} (hA : P.IsClosed A) (x : S) :
    P.entryProbability A x = (path_law P x).real {ω | ∃ k, ω k ∈ A} := by
  let μ := path_law P x
  have hmono : Monotone (enteredBy A) := fun m n hmn _ ⟨k, hk, h⟩ => ⟨k, hk.trans hmn, h⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim
  have hunion : (⋃ n, enteredBy A n) = {ω | ∃ k, ω k ∈ A} := by
    ext ω
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k, k, le_rfl, hk⟩⟩
  have he (n : ℕ) : μ.real (enteredBy A n) = P.entryMass A n x :=
    (measureReal_congr (enteredBy_eq_stateEvent_ae hA x n)).trans
      (real_stateEvent_eq_entryMass P A n x)
  change Tendsto (fun n => μ.real (enteredBy A n)) atTop (𝓝 (μ.real (⋃ n, enteredBy A n))) at hreal
  simp only [he, hunion] at hreal
  exact tendsto_nhds_unique (hA.tendsto_entryMass x) hreal

/-- The first time the path enters any closed communicating class. -/
def firstRecurrentTime (P : Kernel S) (ω : ℕ → S) : WithTop ℕ :=
  hittingAfter (fun n (z : ℕ → S) => z n) (P.recurrentStates : Set S) 0 ω

/-- Math Workspace anchor: h-28bae21641ef9850

The first recurrent entry is almost surely finite. -/
theorem firstRecurrentTime_ae_finite (P : Kernel S) (x : S) :
    ∀ᵐ ω ∂path_law P x, firstRecurrentTime P ω ≠ ⊤ := by
  have he := entryProbability_eq_hitting P.isClosed_recurrentStates x
  rw [congrFun P.entryProbability_recurrent x] at he
  let E : Set (ℕ → S) := {ω | ∃ k, ω k ∈ P.recurrentStates}
  have hm : MeasurableSet E := by
    have h : E = ⋃ n, stateEvent P.recurrentStates n := by
      ext ω
      simp [E, stateEvent]
    rw [h]
    exact MeasurableSet.iUnion fun n => measurable_stateEvent P.recurrentStates n
  have hae : ∀ᵐ ω ∂path_law P x, ω ∈ E := by
    apply ae_iff.mpr
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    change (path_law P x).real Eᶜ = 0
    rw [measureReal_compl hm, probReal_univ, ← he, sub_self]
  filter_upwards [hae] with ω hω
  obtain ⟨k, hk⟩ := hω
  have hle : firstRecurrentTime P ω ≤ (k : WithTop ℕ) :=
    hittingAfter_le_of_mem (Nat.zero_le k) hk
  exact ne_of_lt (hle.trans_lt (WithTop.coe_lt_top k))

private theorem hit_class_iff_first_ae (P : Kernel S) (C : P.ClosedClass) (x : S) :
    ∀ᵐ ω ∂path_law P x, (∃ n, ω n ∈ C.val) ↔
      firstRecurrentTime P ω ≠ ⊤ ∧ ω (firstRecurrentTime P ω).untopA ∈ C.val := by
  have hclasses : ∀ᵐ ω ∂path_law P x, ∀ D : P.ClosedClass, Monotone (fun n => ω n ∈ D.val) :=
    ae_all_iff.mpr fun D => ae_closed_set_persists D.property.2.1 x
  filter_upwards [firstRecurrentTime_ae_finite P x, hclasses] with
    ω hf hp
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨hf, ?_⟩
    have hC : ω (firstRecurrentTime P ω).untopA ∈ P.recurrentStates :=
      hittingAfter_mem_set_of_ne_top hf
    have hle : firstRecurrentTime P ω ≤ (n : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le n) (Kernel.mem_recurrentStates.mpr ⟨C, hn⟩)
    have hnat : (firstRecurrentTime P ω).untopA ≤ n :=
      (WithTop.untopA_le_iff hf).mpr hle
    obtain ⟨D, hD⟩ := Kernel.mem_recurrentStates.mp hC
    have hCD : C = D := Kernel.ClosedClass.eq_of_mem hn (hp D hnat hD)
    exact hCD ▸ hD
  · rintro ⟨_, h⟩
    exact ⟨_, h⟩

/-- Math Workspace anchor: h-28bae21641ef9850

The class weight is the true first-entry probability. -/
theorem class_entryProbability_eq_first (P : Kernel S) (C : P.ClosedClass) (x : S) :
    P.entryProbability C.val x =
      (path_law P x).real {ω | firstRecurrentTime P ω ≠ ⊤ ∧ ω (firstRecurrentTime P ω).untopA ∈ C.val} := by
  rw [entryProbability_eq_hitting C.property.2.1]
  exact measureReal_congr ((hit_class_iff_first_ae P C x).mono fun _ h => propext h)

/-- Math Workspace anchor: h-a2f6bd49132bdd8f

Class occupancy equals the probability of entry into that class by the specified time. -/
theorem class_entryMass_eq_first_by (P : Kernel S) (C : P.ClosedClass) (x : S) (n : ℕ) :
    P.entryMass C.val n x = (path_law P x).real
      {ω | firstRecurrentTime P ω ≤ (n : WithTop ℕ) ∧ ω (firstRecurrentTime P ω).untopA ∈ C.val} := by
  rw [← real_stateEvent_eq_entryMass]
  apply measureReal_congr
  filter_upwards [hit_class_iff_first_ae P C x, ae_closed_set_persists C.property.2.1 x,
    firstRecurrentTime_ae_finite P x] with ω hf hp hfin
  apply propext
  constructor
  · intro h
    exact ⟨hittingAfter_le_of_mem (Nat.zero_le n) (Kernel.mem_recurrentStates.mpr ⟨C, h⟩),
      (hf.mp ⟨n, h⟩).2⟩
  · rintro ⟨hle, h⟩
    exact hp ((WithTop.untopA_le_iff hfin).mpr hle) h

/-- Math Workspace anchor: h-a2f6bd49132bdd8f

The expected average along the path converges to the absorption-weighted gain. -/
theorem multichain_path_expected_average (P : Kernel S) (r : S → ℝ) (x : S) :
    Tendsto (fun N : ℕ => (∫ ω, path_total r N ω ∂path_law P x) / N)
      atTop (𝓝 (P.recurrentProjection r x)) := by
  simpa only [integral_path_total_eq_ledger] using P.multichain_expected_average r x

/-- Math Workspace anchor: h-e81efa73dcd42342

The path expectation realizes the exact vector-gain Poisson ledger. -/
theorem multichain_path_poisson_ledger (P : Kernel S) {r h : S → ℝ}
    (hh : h - P.expect h = r - P.recurrentProjection r) (N : ℕ) (x : S) :
    ∫ ω, path_total r N ω ∂path_law P x =
      (N : ℝ) * P.recurrentProjection r x + h x - (P.power N).expect h x := by
  rw [integral_path_total_eq_ledger, P.multichain_poisson_ledger hh]

end

end MathLibrary.StochasticControl.AverageCost.MarkovPath
