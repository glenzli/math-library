import Mathlib.Probability.ProbabilityMassFunction.Binomial
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Independent Bernoulli counts

The finite product law on Boolean records pushes forward to Mathlib's binomial
PMF. Its integral moments then follow from the coordinate laws.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace MathLibrary.Probability.DiscreteDistributions

/-- The number of successful positions in a finite Boolean record. -/
def successCount {n : ℕ} (record : Fin n → Bool) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i ↦ record i = true).card,
    Nat.lt_succ_iff.mpr (by
      simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ record i = true)))⟩

private def recordOfPositions (n : ℕ) : Finset (Fin n) ↪ (Fin n → Bool) where
  toFun positions i := decide (i ∈ positions)
  inj' := by
    intro s t he
    ext i
    have h : decide (i ∈ s) = decide (i ∈ t) := congrFun he i
    simpa only [decide_eq_decide] using h

private theorem recordOfPositions_count (n : ℕ) (s : Finset (Fin n)) :
    (successCount (recordOfPositions n s) : ℕ) = s.card := by
  change (Finset.univ.filter fun i ↦ decide (i ∈ s) = true).card = s.card
  simp

private theorem recordOfPositions_support (n : ℕ) (w : Fin n → Bool) :
    recordOfPositions n (Finset.univ.filter fun i ↦ w i = true) = w := by
  funext i
  have hi : decide (i ∈ Finset.univ.filter (fun j ↦ w j = true)) = w i := by
    cases h : w i <;> simp [h]
  exact hi

private theorem bernoulli_record_probability {p : ℝ≥0} (hp : p ≤ 1) {n : ℕ}
    (w : Fin n → Bool) :
    (Measure.pi (fun _ : Fin n ↦ (PMF.bernoulli p hp).toMeasure)) {w} =
      (p : ℝ≥0∞) ^ (successCount w : ℕ) * (1 - (p : ℝ≥0∞)) ^ (n - (successCount w : ℕ)) := by
  have hcard : (Finset.univ.filter fun i ↦ w i = true).card +
      (Finset.univ.filter fun i ↦ w i ≠ true).card = n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i ↦ w i = true))
  have hfailed :
      (Finset.univ.filter fun i ↦ w i ≠ true).card = n - (successCount w : ℕ) := by
    change _ = n - (Finset.univ.filter fun i ↦ w i = true).card
    omega
  have hcond : ∀ i, (PMF.bernoulli p hp) (w i) =
      if w i = true then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞) := by
    intro i
    cases w i <;> simp
  rw [Measure.pi_singleton]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hcond]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hfailed]
  rfl

/-- Counting successful positions in the independent product gives the binomial PMF. -/
theorem bernoulli_product_map_successCount {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) :
    (Measure.pi (fun _ : Fin n ↦ (PMF.bernoulli p hp).toMeasure)).map
      (successCount (n := n)) = (PMF.binomial p hp n).toMeasure := by
  classical
  let μ := Measure.pi (fun _ : Fin n ↦ (PMF.bernoulli p hp).toMeasure)
  change μ.map (successCount (n := n)) = _
  apply Measure.ext_of_singleton
  intro k
  let positions := (Finset.univ : Finset (Fin n)).powersetCard k
  have hfiber :
      successCount ⁻¹' ({k} : Set (Fin (n + 1))) =
        ⋃ s ∈ positions, ({recordOfPositions n s} : Set (Fin n → Bool)) := by
    ext w
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion]
    constructor
    · intro hw
      refine ⟨Finset.univ.filter (fun i ↦ w i = true), ?_, (recordOfPositions_support n w).symm⟩
      simp only [positions, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact congrArg Fin.val hw
    · rintro ⟨s, hs, rfl⟩
      apply Fin.ext
      rw [recordOfPositions_count]
      exact (Finset.mem_powersetCard.mp hs).2
  have hdisjoint : (positions : Set (Finset (Fin n))).PairwiseDisjoint
      (fun s ↦ ({recordOfPositions n s} : Set (Fin n → Bool))) := by
    intro s _ t _ hst
    exact disjoint_singleton.mpr (fun h ↦ hst ((recordOfPositions n).injective h))
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hfiber,
    measure_biUnion_finset hdisjoint (fun _ _ ↦ measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.binomial_apply, Fin.val_last]
  calc
    (∑ s ∈ positions, μ {recordOfPositions n s}) =
        ∑ _s ∈ positions, (p : ℝ≥0∞) ^ (k : ℕ) * (1 - (p : ℝ≥0∞)) ^ (n - (k : ℕ)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      change (Measure.pi (fun _ : Fin n ↦ (PMF.bernoulli p hp).toMeasure))
        {recordOfPositions n s} = _
      rw [bernoulli_record_probability hp, recordOfPositions_count,
        (Finset.mem_powersetCard.mp hs).2]
    _ = (p : ℝ≥0∞) ^ (k : ℕ) * (1 - (p : ℝ≥0∞)) ^ (n - (k : ℕ)) *
        (n.choose k : ℕ) := by
      simp [positions, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

/-- The independent-trial theorem holds on any underlying probability space. -/
theorem independent_bernoulli_map_successCount {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : p ≤ 1)
    {n : ℕ} (X : Fin n → Ω → Bool) (hm : ∀ i, AEMeasurable (X i) μ)
    (hInd : iIndepFun X μ) (hLaw : ∀ i, μ.map (X i) = (PMF.bernoulli p hp).toMeasure) :
    μ.map (fun ω ↦ successCount (fun i ↦ X i ω)) = (PMF.binomial p hp n).toMeasure := by
  have h := (iIndepFun_iff_map_fun_eq_pi_map hm).mp hInd
  simp only [hLaw] at h
  have hm' := aemeasurable_pi_lambda (fun ω i ↦ X i ω) hm
  rw [show (fun ω ↦ successCount (fun i ↦ X i ω)) =
      successCount ∘ (fun ω i ↦ X i ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (Measurable.of_discrete.aemeasurable) hm',
    h, bernoulli_product_map_successCount hp]

/-- The variance of the real-valued Bernoulli record is `p(1-p)`. -/
theorem bernoulli_indicator_variance {p : ℝ≥0} (hp : p ≤ 1) :
    Var[fun b : Bool ↦ cond b (1 : ℝ) 0; (PMF.bernoulli p hp).toMeasure] =
      (p : ℝ) * (1 - (p : ℝ)) := by
  let B : Bool → ℝ := fun b ↦ cond b 1 0
  have hB : B ^ (2 : ℕ) = B := by
    funext b
    cases b <;> simp [B, Pi.pow_apply]
  change Var[B; _] = _
  rw [variance_eq_sub MemLp.of_discrete, hB, PMF.bernoulli_expectation hp]
  ring

private theorem successCount_eq_sum {n : ℕ} (w : Fin n → Bool) :
    ((successCount w : ℕ) : ℝ) = ∑ i, cond (w i) (1 : ℝ) 0 := by
  change ((Finset.univ.filter fun i ↦ w i = true).card : ℝ) = _
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases w i <;> simp

/-- The binomial PMF has expectation `np` and variance `np(1-p)`. -/
theorem binomial_count_moments {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) :
    let ν := (PMF.binomial p hp n).toMeasure
    let C : Fin (n + 1) → ℝ := fun k ↦ (k : ℕ)
    (∫ k, C k ∂ν) = n * (p : ℝ) ∧ Var[C; ν] = n * (p : ℝ) * (1 - (p : ℝ)) := by
  dsimp only
  let trial := (PMF.bernoulli p hp).toMeasure
  let μ := Measure.pi (fun _ : Fin n ↦ trial)
  let B : Bool → ℝ := fun b ↦ cond b 1 0
  let C : Fin (n + 1) → ℝ := fun k ↦ (k : ℕ)
  have hmap : μ.map successCount = (PMF.binomial p hp n).toMeasure :=
    bernoulli_product_map_successCount hp n
  have hC : Measurable C := Measurable.of_discrete
  have hc : Measurable (successCount (n := n)) := Measurable.of_discrete
  have hsum : C ∘ successCount = ∑ i : Fin n, (fun w ↦ B (w i)) := by
    funext w
    simpa [C, B, Finset.sum_apply] using successCount_eq_sum w
  change (∫ k, C k ∂(PMF.binomial p hp n).toMeasure) = _ ∧
    Var[C; (PMF.binomial p hp n).toMeasure] = _
  rw [← hmap, integral_map hc.aemeasurable hC.aestronglyMeasurable,
    variance_map hC.aemeasurable hc.aemeasurable]
  change (∫ w, (C ∘ successCount) w ∂μ) = _ ∧ Var[C ∘ successCount; μ] = _
  rw [hsum]
  constructor
  · simp only [Finset.sum_apply]
    rw [integral_finset_sum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    have hi (i : Fin n) : ∫ w, B (w i) ∂μ = (p : ℝ) := by
      let hEval := measurePreserving_eval (fun _ : Fin n ↦ trial) i
      change (∫ w, B (Function.eval i w) ∂μ) = (p : ℝ)
      rw [← integral_map hEval.measurable.aemeasurable
        (Measurable.of_discrete (f := B)).aestronglyMeasurable, hEval.map_eq]
      exact PMF.bernoulli_expectation hp
    simp [hi]
  · rw [variance_sum_pi (μ := fun _ : Fin n ↦ trial) (X := fun _ ↦ B)
      (fun _ ↦ MemLp.of_discrete)]
    simp [B, trial, bernoulli_indicator_variance hp]
    ring

/-- The parameters `p = 0`, `p = 1` and `n = 0` give point masses at the stated counts. -/
theorem binomial_degenerate_counts (n : ℕ) :
    (PMF.binomial 0 (by norm_num) n).toMeasure {0} = 1 ∧
      (PMF.binomial 1 le_rfl n).toMeasure {Fin.last n} = 1 ∧
      ∀ (p : ℝ≥0) (hp : p ≤ 1), (PMF.binomial p hp 0).toMeasure {0} = 1 := by
  refine ⟨?_, ?_, fun p hp ↦ ?_⟩
  · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.binomial_apply_zero]
    simp
  · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.binomial_apply_last]
    simp
  · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.binomial_apply_zero]
    simp

end MathLibrary.Probability.DiscreteDistributions
