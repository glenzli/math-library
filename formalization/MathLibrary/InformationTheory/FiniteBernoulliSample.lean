import MathLibrary.InformationTheory.BernoulliTilt
import Mathlib.Probability.Moments.Basic

/-! A product sample for independent Bernoulli trials and its finite exponential moment. -/

namespace MathLibrary.InformationTheory

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section

local instance finiteBernoulliSampleDiscreteSpace (α : Type*) : MeasurableSpace α := ⊤
local instance finiteBernoulliSampleSingletons (α : Type*) : MeasurableSingletonClass α :=
  ⟨fun _ => trivial⟩

/-- The law of a record of `n` independent Bernoulli trials with success parameter `p`. -/
def independentBernoulliLaw (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun x => ∏ i, PMF.bernoulli p hp (x i)) (by
    have h : (∑ b, PMF.bernoulli p hp b) = 1 := by
      simpa only [tsum_fintype] using (PMF.bernoulli p hp).tsum_coe
    rw [← Fintype.sum_pow, h, one_pow])

theorem independentBernoulliLaw_mass (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (x : Fin n → Bool) :
    independentBernoulliLaw n p hp x = ∏ i, PMF.bernoulli p hp (x i) := rfl

/-- Any family of independent Bernoulli variables on one probability space has this joint law. -/
theorem map_independentBernoulliLaw {Ω : Type*} (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (μ : PMF Ω) (X : Fin n → Ω → Bool) (hi : iIndepFun X μ.toMeasure)
    (hX : ∀ i, μ.map (X i) = PMF.bernoulli p hp) :
    μ.map (fun ω i => X i ω) = independentBernoulliLaw n p hp := by
  classical
  apply PMF.ext
  intro x
  let records : Ω → (Fin n → Bool) := fun ω i => X i ω
  have hset : records ⁻¹' {x} = ⋂ i ∈ Finset.univ, X i ⁻¹' {x i} := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, Finset.mem_univ, true_implies]
    exact funext_iff
  have hprod := hi.measure_inter_preimage_eq_mul Finset.univ (sets := fun i => {x i}) (fun _ _ => trivial)
  rw [← hset] at hprod
  have hcoordinate (i : Fin n) : μ.toMeasure (X i ⁻¹' {x i}) = PMF.bernoulli p hp (x i) := by
    rw [← PMF.toMeasure_map_apply (X i) μ {x i} (fun _ _ => trivial) (by trivial), hX i,
      PMF.toMeasure_apply_singleton _ _ (by trivial)]
  change μ.map records x = independentBernoulliLaw n p hp x
  rw [← PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton x),
    PMF.toMeasure_map_apply records μ {x} (fun _ _ => trivial) (MeasurableSet.singleton x), hprod,
    independentBernoulliLaw_mass]
  exact Finset.prod_congr rfl fun i _ => hcoordinate i

theorem bernoulliSuccesses_cast (n : ℕ) (x : Fin n → Bool) :
    (bernoulliSuccesses x : ℝ) = ∑ i, (if x i then 1 else 0 : ℝ) := by
  simp only [bernoulliSuccesses, Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero]

/-- Common Bernoulli marginals give the mean count without any independence assumption. -/
theorem bernoulliSuccesses_mean {Ω : Type*} [Fintype Ω] (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (μ : PMF Ω) (X : Fin n → Ω → Bool) (hX : ∀ i, μ.map (X i) = PMF.bernoulli p hp) :
    (∫ ω, (bernoulliSuccesses (fun i => X i ω) : ℝ) ∂μ.toMeasure) = (n : ℝ) * (p : ℝ) := by
  let f (i : Fin n) (ω : Ω) : ℝ := if X i ω then 1 else 0
  have hcoord (i : Fin n) : (∫ ω, f i ω ∂μ.toMeasure) = (p : ℝ) := by
    have hm : Measurable (X i) := fun _ _ => trivial
    have hi : Integrable (fun b : Bool => if b then (1 : ℝ) else 0) (μ.toMeasure.map (X i)) :=
      Integrable.of_finite
    calc
      _ = ∫ b, (if b then (1 : ℝ) else 0) ∂(μ.toMeasure.map (X i)) :=
        (integral_map hm.aemeasurable hi.aestronglyMeasurable).symm
      _ = _ := by
        rw [PMF.toMeasure_map (X i) μ hm, hX i, PMF.integral_eq_sum, Fintype.sum_bool]
        simp
  calc
    _ = ∫ ω, ∑ i, f i ω ∂μ.toMeasure := by
      congr 1
      funext ω
      exact bernoulliSuccesses_cast n _
    _ = ∑ i, ∫ ω, f i ω ∂μ.toMeasure :=
      integral_finset_sum Finset.univ (f := f) fun _ _ => Integrable.of_finite
    _ = _ := by simp [hcoord, nsmul_eq_mul]

/-- The preliminary Markov bound in §4.2 uses only the mean and Bernoulli marginals. -/
theorem bernoulliFrequency_mean_bound {Ω : Type*} [Fintype Ω] (n : ℕ) (hn : 0 < n)
    (p : ℝ≥0) (hp : p ≤ 1) (μ : PMF Ω) (X : Fin n → Ω → Bool)
    (hX : ∀ i, μ.map (X i) = PMF.bernoulli p hp) {q : ℝ} (hq : 0 < q) :
    (μ.toOuterMeasure {ω | q ≤ bernoulliFrequency (fun i => X i ω)}).toReal ≤ (p : ℝ) / q := by
  let Y (ω : Ω) := (bernoulliSuccesses (fun i => X i ω) : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb := mul_meas_ge_le_integral_of_nonneg (μ := μ.toMeasure) (f := Y)
    (ae_of_all _ fun ω => Nat.cast_nonneg (bernoulliSuccesses (fun i => X i ω)))
    Integrable.of_finite ((n : ℝ) * q)
  have hm : (∫ ω, Y ω ∂μ.toMeasure) = (n : ℝ) * (p : ℝ) := bernoulliSuccesses_mean n p hp μ X hX
  have hset : {ω | (n : ℝ) * q ≤ Y ω} = {ω | q ≤ bernoulliFrequency (fun i => X i ω)} := by
    ext ω
    change (n : ℝ) * q ≤ Y ω ↔ q ≤ bernoulliFrequency (fun i => X i ω)
    rw [bernoulliFrequency, Fintype.card_fin, le_div_iff₀ hn', mul_comm q]
  rw [hm, measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (by trivial), hset] at hb
  calc
    _ ≤ ((n : ℝ) * (p : ℝ)) / ((n : ℝ) * q) := (le_div_iff₀' (mul_pos hn' hq)).2 hb
    _ = _ := by field_simp [hn'.ne', hq.ne']

/-- Formula (4.1) uses the product of the one-trial exponential moments. -/
theorem independentBernoulliLaw_mgf (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (t : ℝ) :
    mgf (fun x => (bernoulliSuccesses x : ℝ)) (independentBernoulliLaw n p hp).toMeasure t =
      bernoulliMoment p t ^ n := by
  have h (x : Fin n → Bool) : Real.exp (t * (bernoulliSuccesses x : ℝ)) =
      ∏ i, Real.exp (t * (if x i then 1 else 0)) := by
    rw [bernoulliSuccesses_cast, Finset.mul_sum, Real.exp_sum]
  rw [mgf, PMF.integral_eq_sum]
  simp_rw [independentBernoulliLaw_mass, ENNReal.toReal_prod, smul_eq_mul, h, ← Finset.prod_mul_distrib]
  rw [← Fintype.sum_pow (fun b : Bool => (PMF.bernoulli p hp b).toReal *
    Real.exp (t * (if b then 1 else 0))) n]
  congr 1
  simp only [Fintype.sum_bool, PMF.bernoulli_apply, Bool.cond_true, Bool.cond_false, if_true,
    Bool.false_eq_true, if_false, mul_one, mul_zero, Real.exp_zero, ENNReal.coe_toReal, NNReal.coe_sub hp,
    NNReal.coe_one, bernoulliMoment]
  ring

/-- The pre-optimization bound on the empirical frequency, with natural exponential units. -/
theorem independentBernoulliLaw_exponential_bound (n : ℕ) (hn : 0 < n) (p : ℝ≥0) (hp : p ≤ 1)
    (q t : ℝ) (ht : 0 ≤ t) :
    ((independentBernoulliLaw n p hp).toOuterMeasure {x | q ≤ bernoulliFrequency x}).toReal ≤
      Real.exp ((n : ℝ) * bernoulliTailExponent p q t) := by
  let P := independentBernoulliLaw n p hp
  have hset : {x : Fin n → Bool | (n : ℝ) * q ≤ (bernoulliSuccesses x : ℝ)} =
      {x : Fin n → Bool | q ≤ bernoulliFrequency x} := by
    ext x
    change (n : ℝ) * q ≤ (bernoulliSuccesses x : ℝ) ↔ q ≤ bernoulliFrequency x
    rw [bernoulliFrequency, Fintype.card_fin, le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm q]
  have hb := measure_ge_le_exp_mul_mgf (μ := P.toMeasure) (X := fun x => (bernoulliSuccesses x : ℝ))
    ((n : ℝ) * q) ht (Integrable.of_finite)
  have hm : MeasurableSet {x : Fin n → Bool | (n : ℝ) * q ≤ (bernoulliSuccesses x : ℝ)} :=
    (Set.toFinite _).measurableSet
  rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hm, hset] at hb
  change _ ≤ Real.exp (-t * ((n : ℝ) * q)) *
    mgf (fun x => (bernoulliSuccesses x : ℝ)) (independentBernoulliLaw n p hp).toMeasure t at hb
  rw [independentBernoulliLaw_mgf] at hb
  have hpos : 0 < bernoulliMoment p t := bernoulliMoment_pos ⟨NNReal.coe_nonneg _, by exact_mod_cast hp⟩ t
  refine hb.trans_eq ?_
  rw [← Real.exp_log hpos, ← Real.exp_nat_mul, ← Real.exp_add]
  simp only [bernoulliTailExponent]
  congr 1
  ring

/-- Frequency one means that every observed trial was a success. -/
theorem bernoulliFrequency_ge_one_iff (n : ℕ) (hn : 0 < n) (x : Fin n → Bool) :
    1 ≤ bernoulliFrequency x ↔ ∀ i, x i = true := by
  classical
  rw [bernoulliFrequency, Fintype.card_fin, le_div_iff₀ (Nat.cast_pos.mpr hn), one_mul, Nat.cast_le]
  constructor
  · intro h i
    by_contra hne
    have hsum : bernoulliSuccesses x < (∑ _ : Fin n, (1 : ℕ)) := by
      unfold bernoulliSuccesses
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · split <;> norm_num
      · simp [hne]
    exact (not_lt_of_ge h) (by simpa using hsum)
  · intro hx
    simp [bernoulliSuccesses, hx]

/-- The all-success event has exactly the probability obtained by multiplying the success masses. -/
theorem independentBernoulliLaw_frequency_one (n : ℕ) (hn : 0 < n) (p : ℝ≥0) (hp : p ≤ 1) :
    ((independentBernoulliLaw n p hp).toOuterMeasure {x | 1 ≤ bernoulliFrequency x}).toReal = (p : ℝ) ^ n := by
  have hs : {x : Fin n → Bool | 1 ≤ bernoulliFrequency x} = {fun _ => true} := by
    ext x
    simp only [mem_setOf_eq, bernoulliFrequency_ge_one_iff n hn, mem_singleton_iff]
    exact funext_iff.symm
  rw [hs, PMF.toOuterMeasure_apply_singleton, independentBernoulliLaw_mass]
  simp only [PMF.bernoulli_apply, Bool.cond_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.coe_toReal]

/-- If the reference success rate is zero, every positive empirical threshold has zero mass. -/
theorem independentBernoulliLaw_zero_reference (n : ℕ) {q : ℝ} (hq : 0 < q) :
    (independentBernoulliLaw n 0 (by norm_num)).toOuterMeasure {x | q ≤ bernoulliFrequency x} = 0 := by
  apply (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr
  apply Set.disjoint_left.mpr
  intro x hx h
  have hzero (i : Fin n) : x i = false := by
    cases he : x i
    · rfl
    · refine False.elim ((PMF.mem_support_iff _ _).mp hx ?_)
      rw [independentBernoulliLaw_mass]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [he])
  have hf : bernoulliFrequency x = 0 := by simp [bernoulliFrequency, bernoulliSuccesses, hzero]
  change q ≤ bernoulliFrequency x at h
  exact (not_le_of_gt hq) (hf ▸ h)

end

end MathLibrary.InformationTheory
