import MathLibrary.Probability.Estimation.SampleMoments
import MathLibrary.Probability.JointDistributions.JointTables

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace MathLibrary.Probability.Estimation

open MathLibrary.Probability.JointDistributions

noncomputable section

/-- The two-equal-marginal table in exercise 5.3. -/
def coupledBernoulliWeight (p r : ℝ) (z : Bool × Bool) : ℝ :=
  if z.1 then (if z.2 then r else p-r) else (if z.2 then p-r else 1-2*p+r)

private theorem coupledBernoulliWeight_sum (p r : ℝ) : ∑ z, coupledBernoulliWeight p r z = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, coupledBernoulliWeight]
  norm_num
  ring

theorem coupledBernoulliWeight_valid_iff (p r : ℝ) :
    ((∀ z, 0 ≤ coupledBernoulliWeight p r z) ∧ ∑ z, coupledBernoulliWeight p r z = 1) ↔
      max 0 (2*p-1) ≤ r ∧ r ≤ p := by
  constructor
  · rintro ⟨h,_⟩
    have h11 : 0 ≤ r := h (true,true)
    have h01 : 0 ≤ p-r := h (false,true)
    have h00 : 0 ≤ 1-2*p+r := h (false,false)
    exact ⟨max_le h11 (by linarith),by linarith⟩
  · rintro ⟨hlo,hhi⟩
    obtain ⟨h0,h1⟩ := max_le_iff.mp hlo
    refine ⟨?_,coupledBernoulliWeight_sum p r⟩
    rintro ⟨a,b⟩
    cases a <;> cases b <;> simp [coupledBernoulliWeight] <;> linarith

/-- The actual finite joint law under the sharp feasibility condition. -/
def coupledBernoulliPMF {p r : ℝ} (hlo : max 0 (2*p-1) ≤ r) (hhi : r ≤ p) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun z => ENNReal.ofReal (coupledBernoulliWeight p r z)) (by
    have h := (coupledBernoulliWeight_valid_iff p r).mpr ⟨hlo,hhi⟩
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => h.1 i), h.2, ENNReal.ofReal_one])

theorem coupledBernoulli_cell {p r : ℝ} (hlo : max 0 (2*p-1) ≤ r) (hhi : r ≤ p) (z : Bool × Bool) :
    (coupledBernoulliPMF hlo hhi z).toReal = coupledBernoulliWeight p r z := by
  rw [coupledBernoulliPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal ((coupledBernoulliWeight_valid_iff p r).mpr ⟨hlo,hhi⟩ |>.1 z)]

/-- Both single-coordinate distributions are the same. -/
theorem coupledBernoulli_marginals {p r : ℝ} (hlo : max 0 (2*p-1) ≤ r) (hhi : r ≤ p) :
    let law := coupledBernoulliPMF hlo hhi
    (∀ a, (law.map Prod.fst a).toReal = if a then p else 1-p) ∧
      ∀ b, (law.map Prod.snd b).toReal = if b then p else 1-p := by
  dsimp only
  constructor
  · intro a
    rw [joint_fst_mass, tsum_fintype, Fintype.sum_bool,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), coupledBernoulli_cell, coupledBernoulli_cell]
    cases a <;> simp [coupledBernoulliWeight]
    all_goals ring
  · intro b
    rw [joint_snd_mass, tsum_fintype, Fintype.sum_bool,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), coupledBernoulli_cell, coupledBernoulli_cell]
    cases b <;> simp [coupledBernoulliWeight]
    all_goals ring

/-- Independence is equivalent to setting the simultaneous success mass equal to `p²`. -/
theorem coupledBernoulli_independent_iff {p r : ℝ} (hlo : max 0 (2*p-1) ≤ r) (hhi : r ≤ p) :
    IndepFun Prod.fst Prod.snd (coupledBernoulliPMF hlo hhi).toMeasure ↔ r = p ^ 2 := by
  let law := coupledBernoulliPMF hlo hhi
  have hm := coupledBernoulli_marginals hlo hhi
  rw [joint_independent_iff_cells]
  constructor
  · intro h
    have hr := congrArg ENNReal.toReal (h true true)
    rw [coupledBernoulli_cell, ENNReal.toReal_mul, hm.1, hm.2] at hr
    simpa [coupledBernoulliWeight, pow_two] using hr
  · intro hr a b
    apply (ENNReal.toReal_eq_toReal_iff' (law.apply_ne_top _)
      (ENNReal.mul_ne_top ((law.map Prod.fst).apply_ne_top _) ((law.map Prod.snd).apply_ne_top _))).mp
    rw [coupledBernoulli_cell, ENNReal.toReal_mul, hm.1, hm.2, hr]
    cases a <;> cases b <;> simp [coupledBernoulliWeight] <;> ring

def coupledBinaryAverage (z : Bool × Bool) : ℝ :=
  ((if z.1 then 1 else 0) + (if z.2 then 1 else 0)) / 2

/-- The displayed average has three possible values and the corresponding actual probabilities. -/
theorem coupledBinaryAverage_distribution {p r : ℝ} (hlo : max 0 (2*p-1) ≤ r) (hhi : r ≤ p) :
    let μ := (coupledBernoulliPMF hlo hhi).toMeasure
    μ.real {z | coupledBinaryAverage z = 0} = 1-2*p+r ∧
      μ.real {z | coupledBinaryAverage z = 1/2} = 2*(p-r) ∧
      μ.real {z | coupledBinaryAverage z = 1} = r := by
  let μ := (coupledBernoulliPMF hlo hhi).toMeasure
  have h₀ : {z | coupledBinaryAverage z = (0 : ℝ)} = {(false,false)} := by
    ext ⟨a,b⟩
    cases a <;> cases b <;> norm_num [coupledBinaryAverage]
  have h₁ : {z | coupledBinaryAverage z = (1 : ℝ)} = {(true,true)} := by
    ext ⟨a,b⟩
    cases a <;> cases b <;> norm_num [coupledBinaryAverage]
  have hhalf : {z | coupledBinaryAverage z = (1/2 : ℝ)} = {(true,false)} ∪ {(false,true)} := by
    ext ⟨a,b⟩
    cases a <;> cases b <;> norm_num [coupledBinaryAverage]
  have hpoint (z : Bool × Bool) : μ.real {z} = coupledBernoulliWeight p r z := by
    rw [measureReal_def, show μ = (coupledBernoulliPMF hlo hhi).toMeasure from rfl,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), coupledBernoulli_cell]
  dsimp only
  rw [h₀,h₁,hhalf, measureReal_union (disjoint_singleton.mpr (by decide)) (measurableSet_singleton _),
    hpoint,hpoint,hpoint,hpoint]
  simp [coupledBernoulliWeight]
  ring

/-- All allowed couplings are unbiased; the squared-error risk depends on the simultaneous success mass. -/
theorem coupledBinaryAverage_risk {p r : ℝ} (hlo : max 0 (2*p-1) ≤ r) (hhi : r ≤ p) :
    let μ := (coupledBernoulliPMF hlo hhi).toMeasure
    estimatorBias μ coupledBinaryAverage p = 0 ∧
      (∫ z, coupledBinaryAverage z ^ 2 ∂μ) = (p+r)/2 ∧
      estimatorMSE μ coupledBinaryAverage p = (p+r)/2 - p ^ 2 := by
  dsimp only
  have hm : (∫ z, coupledBinaryAverage z ∂(coupledBernoulliPMF hlo hhi).toMeasure) = p := by
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, smul_eq_mul, coupledBernoulli_cell]
    simp [coupledBernoulliWeight, coupledBinaryAverage]
    ring
  have hs : (∫ z, coupledBinaryAverage z ^ 2 ∂(coupledBernoulliPMF hlo hhi).toMeasure) = (p+r)/2 := by
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, smul_eq_mul, coupledBernoulli_cell]
    norm_num [coupledBernoulliWeight, coupledBinaryAverage]
    ring
  refine ⟨by simp [estimatorBias,hm], hs,?_⟩
  rw [estimatorMSE_eq_variance_add_bias_sq _ _ _ MemLp.of_discrete, estimatorBias, hm,
    variance_eq_sub MemLp.of_discrete, hm]
  simp only [Pi.pow_apply, sub_self, zero_pow two_ne_zero, add_zero]
  rw [hs]

/-- At fair margins the small, independent and large cases have risks `0`, `1/8`, `1/4`. -/
theorem coupledFairAverage_risks :
    let small := (coupledBernoulliPMF (p := 1/2) (r := 0) (by norm_num) (by norm_num)).toMeasure
    let independent := (coupledBernoulliPMF (p := 1/2) (r := 1/4) (by norm_num) (by norm_num)).toMeasure
    let large := (coupledBernoulliPMF (p := 1/2) (r := 1/2) (by norm_num) (by norm_num)).toMeasure
    estimatorMSE small coupledBinaryAverage (1/2) = 0 ∧
      estimatorMSE independent coupledBinaryAverage (1/2) = 1/8 ∧
      estimatorMSE large coupledBinaryAverage (1/2) = 1/4 := by
  refine ⟨(coupledBinaryAverage_risk (p := 1/2) (r := 0) (by norm_num) (by norm_num)).2.2.trans ?_,
    (coupledBinaryAverage_risk (p := 1/2) (r := 1/4) (by norm_num) (by norm_num)).2.2.trans ?_,
    (coupledBinaryAverage_risk (p := 1/2) (r := 1/2) (by norm_num) (by norm_num)).2.2.trans ?_⟩ <;> norm_num

end

end MathLibrary.Probability.Estimation
