import MathLibrary.Probability.DiscreteDistributions.BernoulliBinomial
import MathLibrary.Probability.DiscreteDistributions.GeometricWaiting
import Mathlib.Probability.ConditionalProbability

/-!
# Selected exercises on countable weights and finite trial records
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace MathLibrary.Probability.DiscreteDistributions

/-- The exercise's weight at the positive integer `n + 1`. -/
noncomputable def threeFactorWeight (c : ℝ) (n : ℕ) : ℝ :=
  c / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3))

private noncomputable def reciprocalPair (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))

private theorem threeFactorWeight_nonneg {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ threeFactorWeight c n := by
  unfold threeFactorWeight
  positivity

private theorem threeFactorWeight_sub (c : ℝ) (n : ℕ) :
    threeFactorWeight c n = c / 2 * (reciprocalPair n - reciprocalPair (n + 1)) := by
  simp only [threeFactorWeight, reciprocalPair, Nat.cast_add, Nat.cast_one]
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring, show (n : ℝ) + 1 + 2 = n + 3 by ring]
  field_simp
  ring

private theorem reciprocalPair_tendsto (m : ℕ) :
    Tendsto (fun n ↦ reciprocalPair (n + m)) atTop (𝓝 0) := by
  have h (s : ℕ) : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + s + 1)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ 1 / (((n + s : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat s)
    simpa only [Nat.cast_add] using ht
  convert (h m).mul (h (m + 1)) using 1
  · ext n
    simp only [reciprocalPair, Nat.cast_add, Nat.cast_one]
    rw [show (n : ℝ) + (m + 1) + 1 = n + m + 2 by ring, div_mul_div_comm, one_mul]
  · simp

private theorem threeFactorWeight_prefix (c : ℝ) (m : ℕ) :
    (∑ n ∈ Finset.range m, threeFactorWeight c n) =
      c / 2 * (reciprocalPair 0 - reciprocalPair m) := by
  simp_rw [threeFactorWeight_sub]
  rw [← Finset.mul_sum, Finset.sum_range_sub']

private theorem threeFactorWeight_hasSum {c : ℝ} (hc : 0 ≤ c) :
    HasSum (threeFactorWeight c) (c / 4) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (threeFactorWeight_nonneg hc) _).mpr
  simp_rw [threeFactorWeight_prefix]
  have hzero := reciprocalPair_tendsto 0
  simp only [Nat.add_zero] at hzero
  convert ((tendsto_const_nhds (x := reciprocalPair 0)).sub hzero).const_mul (c / 2) using 1
  norm_num [reciprocalPair]
  ring

/-- Only the constant four normalizes the exercise's positive-integer weights. -/
theorem threeFactorWeight_normalizes_iff {c : ℝ} (hc : 0 ≤ c) :
    (∑' n : ℕ, threeFactorWeight c n) = 1 ↔ c = 4 := by
  rw [(threeFactorWeight_hasSum hc).tsum_eq]
  constructor <;> intro h <;> linarith

private noncomputable def threeFactorBase : PMF ℕ := by
  let f : ℕ → ℝ := threeFactorWeight 4
  have hf : ∀ n, 0 ≤ f n := threeFactorWeight_nonneg (by norm_num)
  have hs : HasSum f 1 := by
    simpa using threeFactorWeight_hasSum (c := 4) (by norm_num)
  refine ⟨fun n ↦ ENNReal.ofReal (f n), ?_⟩
  apply ENNReal.hasSum_coe.mpr
  simpa using hs.toNNReal hf

/-- The normalized law, shifted to the positive integers of the exercise. -/
noncomputable def threeFactorWaitingLaw : Measure ℕ :=
  threeFactorBase.toMeasure.map Nat.succ

private instance : IsProbabilityMeasure threeFactorWaitingLaw :=
  Measure.isProbabilityMeasure_map (Measurable.of_discrete (f := Nat.succ)).aemeasurable

/-- Zero has zero mass; the mass at every positive integer is the normalized weight. -/
theorem threeFactorWaitingLaw_points :
    threeFactorWaitingLaw.real {0} = 0 ∧
      ∀ n : ℕ, threeFactorWaitingLaw.real {n + 1} = threeFactorWeight 4 n := by
  constructor
  · have hzero : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by ext n; simp
    rw [measureReal_def, threeFactorWaitingLaw, Measure.map_apply Measurable.of_discrete
      (measurableSet_singleton _), hzero]
    simp
  · intro n
    have hpoint : Nat.succ ⁻¹' ({n + 1} : Set ℕ) = {n} := by ext k; simp
    rw [measureReal_def, threeFactorWaitingLaw, Measure.map_apply Measurable.of_discrete
      (measurableSet_singleton _), hpoint, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (threeFactorWeight_nonneg (by norm_num) n)

/-- The exact strict tail, also at zero. -/
theorem threeFactorWaitingLaw_tail (m : ℕ) :
    threeFactorWaitingLaw.real {k | m < k} = 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  have hpre : Nat.succ ⁻¹' {k | m < k} = (Finset.range m : Set ℕ)ᶜ := by
    ext k
    simp only [mem_preimage, mem_setOf_eq, mem_compl_iff, Finset.mem_coe, Finset.mem_range]
    omega
  rw [measureReal_def, threeFactorWaitingLaw,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre, ← measureReal_def,
    measureReal_compl MeasurableSet.of_discrete, probReal_univ, measureReal_def,
    PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun n _ ↦ threeFactorBase.apply_ne_top n)]
  change 1 - ∑ n ∈ Finset.range m, (ENNReal.ofReal (threeFactorWeight 4 n)).toReal = _
  have hReal (n : ℕ) : (ENNReal.ofReal (threeFactorWeight 4 n)).toReal = threeFactorWeight 4 n :=
    ENNReal.toReal_ofReal (threeFactorWeight_nonneg (by norm_num) n)
  simp_rw [hReal]
  rw [threeFactorWeight_prefix]
  have hZero : reciprocalPair 0 = (1 / 2 : ℝ) := by norm_num [reciprocalPair]
  rw [hZero, show (4 : ℝ) / 2 = 2 by norm_num]
  have hTail : 1 - 2 * (1 / 2 - reciprocalPair m) = 2 * reciprocalPair m := by ring
  rw [hTail, reciprocalPair, mul_one_div]

private theorem reciprocalPair_hasSum : HasSum reciprocalPair 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by unfold reciprocalPair; positivity) _).mpr
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hdiff (n : ℕ) : reciprocalPair n = r n - r (n + 1) := by
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    simp only [r, reciprocalPair, Nat.cast_add, Nat.cast_one]
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    field_simp
    ring
  simp_rw [hdiff, Finset.sum_range_sub']
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero : r 0 = 1 := by norm_num [r]
  rw [hzero]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr

/-- The first positive atom has mass two thirds, and the zero strict tail has full mass. -/
theorem threeFactorWaitingLaw_boundary :
    threeFactorWaitingLaw.real {1} = 2 / 3 ∧ threeFactorWaitingLaw.real {k : ℕ | 0 < k} = 1 := by
  constructor
  · convert threeFactorWaitingLaw_points.2 0 using 1
    norm_num [threeFactorWeight]
  · simpa using threeFactorWaitingLaw_tail 0

/-- This positive-integer law has a finite absolute first moment and mean two. -/
theorem threeFactorWaitingLaw_mean :
    Integrable (fun k : ℕ ↦ (k : ℝ)) threeFactorWaitingLaw ∧
      (∫ k : ℕ, (k : ℝ) ∂threeFactorWaitingLaw) = 2 := by
  have he (m : ℕ) : threeFactorWaitingLaw {k | m < k} = ENNReal.ofReal (2 * reciprocalPair m) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top threeFactorWaitingLaw _), ← measureReal_def,
      threeFactorWaitingLaw_tail]
    simp [reciprocalPair, div_eq_mul_inv]
  have hs : HasSum (fun m ↦ 2 * reciprocalPair m) 2 := by
    simpa using reciprocalPair_hasSum.mul_left (2 : ℝ)
  have hlin : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂threeFactorWaitingLaw) = 2 := by
    simp_rw [nat_lintegral_eq_tsum_strict_tail, he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by unfold reciprocalPair; positivity) hs.summable,
      hs.tsum_eq]
    norm_num
  refine ⟨⟨.of_discrete, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast, hlin]
    norm_num
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun k ↦ Nat.cast_nonneg k)) .of_discrete]
    simp [hlin]

private def splitFirstTwoRecords : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun w ↦ successCount w = (2 : Fin 7) ∧ w 0 ≠ w 1)

private theorem splitFirstTwoRecords_card : splitFirstTwoRecords.card = 8 := by
  decide

private theorem six_record_probability_of_two {p : ℝ≥0} (hp : p ≤ 1)
    (w : Fin 6 → Bool) (h : successCount w = (2 : Fin 7)) :
    (Measure.pi (fun _ : Fin 6 ↦ (PMF.bernoulli p hp).toMeasure)).real {w} =
      (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 4 := by
  have hgood : (Finset.univ.filter fun i ↦ w i = true).card = 2 := congrArg Fin.val h
  have hcard : (Finset.univ.filter fun i ↦ w i = true).card +
      (Finset.univ.filter fun i ↦ w i ≠ true).card = 6 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
        (p := fun i ↦ w i = true))
  have hbad : (Finset.univ.filter fun i ↦ w i ≠ true).card = 4 := by omega
  have hcell (i : Fin 6) : ((PMF.bernoulli p hp) (w i)).toReal =
      if w i = true then (p : ℝ) else 1 - (p : ℝ) := by
    have hp' : (p : ℝ≥0∞) ≤ 1 := by exact_mod_cast hp
    cases w i <;> simp [ENNReal.toReal_sub_of_le hp' ENNReal.one_ne_top]
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hcell]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hgood, hbad]

/-- Six independent trials give the unique interior parameter and the guarded split probability. -/
theorem equal_two_three_and_two_trial_split {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ≥0} (hp₀ : 0 < p) (hp₁ : p < 1)
    (X : Fin 6 → Ω → Bool) (hm : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ)
    (hLaw : ∀ i, μ.map (X i) = (PMF.bernoulli p hp₁.le).toMeasure)
    (hEq : μ.real {ω | successCount (fun i ↦ X i ω) = (2 : Fin 7)} =
      μ.real {ω | successCount (fun i ↦ X i ω) = (3 : Fin 7)}) :
    let D : Set Ω := {ω | successCount (fun i ↦ X i ω) = (2 : Fin 7)}
    let S : Set Ω := {ω | X 0 ω ≠ X 1 ω}
    (p : ℝ) = 3 / 7 ∧ 0 < μ.real D ∧ (μ[|D]).real S = 8 / 15 := by
  let R : Ω → Fin 6 → Bool := fun ω i ↦ X i ω
  let K : Ω → Fin 7 := successCount ∘ R
  let D : Set Ω := {ω | K ω = 2}
  let S : Set Ω := {ω | X 0 ω ≠ X 1 ω}
  let ν := Measure.pi (fun _ : Fin 6 ↦ (PMF.bernoulli p hp₁.le).toMeasure)
  have hR : Measurable R := measurable_pi_lambda _ hm
  have hK : Measurable K := Measurable.of_discrete.comp hR
  have hD : MeasurableSet D := measurableSet_eq_fun hK measurable_const
  have hRec : μ.map R = ν := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hm i).aemeasurable)).mp hInd
    simpa [R, ν, hLaw] using h
  have hBin : μ.map K = (PMF.binomial p hp₁.le 6).toMeasure :=
    independent_bernoulli_map_successCount μ hp₁.le X (fun i ↦ (hm i).aemeasurable) hInd hLaw
  have hp : 0 < (p : ℝ) := by exact_mod_cast hp₀
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr (by exact_mod_cast hp₁)
  have hCount (k : ℕ) (hk : k ≤ 6) :
      μ.real {ω | K ω = Fin.ofNat 7 k} =
        (Nat.choose 6 k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (6 - k) := by
    change μ.real (K ⁻¹' {Fin.ofNat 7 k}) = _
    rw [measureReal_def, ← Measure.map_apply hK (measurableSet_singleton _), hBin,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ← PMF.binomial_apply_of_le hk hp₁.le,
      ENNReal.toReal_ofReal (by positivity)]
  have hTwo : μ.real D = 15 * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 4 := by
    simpa [D, show Nat.choose 6 2 = 15 by decide] using hCount 2 (by decide)
  have hThree : μ.real {ω | K ω = 3} = 20 * (p : ℝ) ^ 3 * (1 - (p : ℝ)) ^ 3 := by
    simpa [show Nat.choose 6 3 = 20 by decide] using hCount 3 (by decide)
  have hParameter : (p : ℝ) = 3 / 7 := by
    change μ.real D = μ.real {ω | K ω = 3} at hEq
    rw [hTwo, hThree] at hEq
    have he : (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 3 * (15 * (1 - (p : ℝ)) - 20 * (p : ℝ)) = 0 := by
      linear_combination hEq
    have ha := (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (pow_ne_zero _ hp.ne') (pow_ne_zero _ hq.ne'))
    linarith
  have hPositive : 0 < μ.real D := by
    rw [hTwo]
    positivity
  have hJoint : μ.real (D ∩ S) = 8 * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 4 := by
    have hPre : D ∩ S = R ⁻¹' (splitFirstTwoRecords : Set (Fin 6 → Bool)) := by
      ext ω
      simp [D, S, R, K, splitFirstTwoRecords]
    have hUnion : (splitFirstTwoRecords : Set (Fin 6 → Bool)) =
        ⋃ w ∈ splitFirstTwoRecords, ({w} : Set (Fin 6 → Bool)) := by
      ext w
      simp
    have hDisj : (splitFirstTwoRecords : Set (Fin 6 → Bool)).PairwiseDisjoint
        (fun w ↦ ({w} : Set (Fin 6 → Bool))) := fun _ _ _ _ h ↦ disjoint_singleton.mpr h
    rw [hPre, measureReal_def, ← Measure.map_apply hR MeasurableSet.of_discrete, hRec,
      ← measureReal_def, hUnion, measureReal_biUnion_finset hDisj (fun _ _ ↦ measurableSet_singleton _)]
    calc
      (∑ w ∈ splitFirstTwoRecords, ν.real {w}) =
          ∑ _w ∈ splitFirstTwoRecords, (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 4 := by
        refine Finset.sum_congr rfl (fun w hw ↦ ?_)
        exact six_record_probability_of_two hp₁.le w (Finset.mem_filter.mp hw).2.1
      _ = _ := by
        simp only [Finset.sum_const, splitFirstTwoRecords_card, nsmul_eq_mul, Nat.cast_ofNat]
        ring
  refine ⟨hParameter, hPositive, ?_⟩
  change (μ[|D]).real S = 8 / 15
  have hRatio : (μ[|D]).real S = μ.real (D ∩ S) / μ.real D := by
    simp only [measureReal_def, cond_apply hD, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_mul_inv, mul_comm]
  rw [hRatio, div_eq_iff hPositive.ne', hJoint, hTwo]
  ring

end MathLibrary.Probability.DiscreteDistributions
