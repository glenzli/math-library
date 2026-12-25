import MathLibrary.InformationTheory.BernoulliChernoff

/-! Complemented Bernoulli trials and the dependence counterexample. -/

namespace MathLibrary.InformationTheory

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section

local instance bernoulliTailBoundariesDiscreteSpace (α : Type*) : MeasurableSpace α := ⊤
local instance bernoulliTailBoundariesSingletons (α : Type*) : MeasurableSingletonClass α :=
  ⟨fun _ => trivial⟩

private theorem nnreal_complement_eq_zero (a : ℝ≥0) (ha : a ≤ 1) : (1 - a : ℝ≥0) = 0 ↔ a = 1 := by
  rw [tsub_eq_zero_iff_le]
  exact ⟨fun h => le_antisymm ha h, fun h => h.ge⟩

private theorem nnreal_complement_eq_one (a : ℝ≥0) (ha : a ≤ 1) : (1 - a : ℝ≥0) = 1 ↔ a = 0 := by
  rw [← NNReal.coe_inj, NNReal.coe_sub ha, NNReal.coe_one, ← NNReal.coe_inj, NNReal.coe_zero]
  constructor <;> intro h <;> linarith

/-- Complementing both success parameters exchanges the two KL terms and preserves infinity. -/
theorem bernoulliRelativeEntropy_complement (q p : ℝ≥0) (hq : q ≤ 1) (hp : p ≤ 1) :
    bernoulliRelativeEntropy (1 - q) (1 - p) tsub_le_self tsub_le_self =
      bernoulliRelativeEntropy q p hq hp := by
  have he : bernoulliRelativeEntropy (1 - q) (1 - p) tsub_le_self tsub_le_self ≠ ∞ ↔
      bernoulliRelativeEntropy q p hq hp ≠ ∞ := by
    rw [bernoulliRelativeEntropy_ne_top_iff, bernoulliRelativeEntropy_ne_top_iff]
    simp only [ne_eq, nnreal_complement_eq_zero q hq, nnreal_complement_eq_zero p hp,
      nnreal_complement_eq_one q hq, nnreal_complement_eq_one p hp, and_comm]
  by_cases h : bernoulliRelativeEntropy q p hq hp = ∞
  · rw [h]
    by_contra hn
    exact (he.mp hn) h
  · apply (ENNReal.toReal_eq_toReal_iff' (he.mpr h) h).mp
    rw [bernoulliRelativeEntropy_toReal _ _ _ _ (he.mpr h), bernoulliRelativeEntropy_toReal _ _ _ _ h,
      NNReal.coe_sub hq, NNReal.coe_sub hp, NNReal.coe_one, bernoulliLogRatio, bernoulliLogRatio,
      show (1 - (1 - (q : ℝ))) = (q : ℝ) by ring, show (1 - (1 - (p : ℝ))) = (p : ℝ) by ring, add_comm]

/-- Flipping a Bernoulli variable complements its success parameter. -/
theorem bernoulli_map_not (p : ℝ≥0) (hp : p ≤ 1) :
    (PMF.bernoulli p hp).map Bool.not = PMF.bernoulli (1 - p) tsub_le_self := by
  apply PMF.ext
  intro b
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases b <;> simp [tsub_tsub_cancel_of_le hp]

/-- Complementing every bit complements its empirical frequency when the sample is nonempty. -/
theorem bernoulliFrequency_complement (n : ℕ) (hn : 0 < n) (x : Fin n → Bool) :
    bernoulliFrequency (fun i => !(x i)) = 1 - bernoulliFrequency x := by
  classical
  have hi (b : Bool) : (if !b then (1 : ℝ) else 0) = 1 - (if b then 1 else 0) := by
    cases b <;> norm_num
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  simp only [bernoulliFrequency, Fintype.card_fin, bernoulliSuccesses_cast, hi,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, mul_one]
  field_simp [hn'.ne']

/-- The lower tail follows by applying the upper bound to the complemented independent sample.
At zero the bound and actual probability both equal the probability of all failures. -/
theorem bernoulli_chernoff_lower {Ω : Type*} (n : ℕ) (hn : 0 < n) (p q : ℝ≥0)
    (hp₁ : p < 1) (hqp : q < p) (μ : PMF Ω) (X : Fin n → Ω → Bool)
    (hi : iIndepFun X μ.toMeasure) (hX : ∀ i, μ.map (X i) = PMF.bernoulli p hp₁.le) :
    (μ.toOuterMeasure {ω | bernoulliFrequency (fun i => X i ω) ≤ (q : ℝ)}).toReal ≤
      bernoulliChernoffBound n q p (hqp.trans hp₁).le hp₁.le ∧
      (q = 0 →
        (μ.toOuterMeasure {ω | bernoulliFrequency (fun i => X i ω) ≤ 0}).toReal = (1 - (p : ℝ)) ^ n ∧
        bernoulliChernoffBound n 0 p (by norm_num) hp₁.le = (1 - (p : ℝ)) ^ n) := by
  let Y (i : Fin n) (ω : Ω) := !(X i ω)
  have hYi : iIndepFun Y μ.toMeasure := hi.comp (fun _ => Bool.not) (fun _ _ _ => trivial)
  have hY (i : Fin n) : μ.map (Y i) = PMF.bernoulli (1 - p) tsub_le_self := by
    have hm := PMF.map_comp (X i) μ Bool.not
    change (μ.map (X i)).map Bool.not = μ.map (Y i) at hm
    rw [← hm, hX i, bernoulli_map_not]
  have hq : q ≤ 1 := (hqp.trans hp₁).le
  have hset : {ω | ((1 - q : ℝ≥0) : ℝ) ≤ bernoulliFrequency (fun i => Y i ω)} =
      {ω | bernoulliFrequency (fun i => X i ω) ≤ (q : ℝ)} := by
    ext ω
    change ((1 - q : ℝ≥0) : ℝ) ≤ bernoulliFrequency (fun i => !(X i ω)) ↔
      bernoulliFrequency (fun i => X i ω) ≤ (q : ℝ)
    rw [NNReal.coe_sub hq, NNReal.coe_one, bernoulliFrequency_complement n hn]
    exact sub_le_sub_iff_left _
  have hb := bernoulli_chernoff_upper n hn (1 - p) (1 - q) tsub_le_self tsub_le_self
    (tsub_le_tsub_left hqp.le 1) μ Y hYi hY
  rw [hset] at hb
  unfold bernoulliChernoffBound at hb
  rw [bernoulliRelativeEntropy_complement q p hq hp₁.le] at hb
  refine ⟨hb, ?_⟩
  intro hzero
  subst q
  have hA := bernoulli_chernoff_frequency_one n hn (1 - p) tsub_le_self μ Y hYi hY
  have hset' : {ω | 1 ≤ bernoulliFrequency (fun i => Y i ω)} =
      {ω | bernoulliFrequency (fun i => X i ω) ≤ 0} := by
    simpa only [tsub_zero, NNReal.coe_one, NNReal.coe_zero] using hset
  rw [hset', NNReal.coe_sub hp₁.le, NNReal.coe_one] at hA
  refine ⟨hA.1, ?_⟩
  have he := hA.2
  unfold bernoulliChernoffBound at he
  have hd : bernoulliRelativeEntropy 1 (1 - p) le_rfl tsub_le_self =
      bernoulliRelativeEntropy 0 p (by norm_num) hp₁.le := by
    simpa only [tsub_zero] using bernoulliRelativeEntropy_complement 0 p (by norm_num) hp₁.le
  rw [hd] at he
  exact he

/-- Replicate the same Bernoulli variable in every coordinate. -/
def copiedBernoulliLaw (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : PMF (Fin n → Bool) :=
  (PMF.bernoulli p hp).map (fun b _ => b)

/-- Every coordinate of the copied sample has the prescribed marginal. -/
theorem copiedBernoulliLaw_marginal (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (i : Fin n) :
    (copiedBernoulliLaw n p hp).map (fun x => x i) = PMF.bernoulli p hp := by
  rw [copiedBernoulliLaw, PMF.map_comp]
  exact PMF.map_id _

private theorem bernoulliFrequency_const (n : ℕ) (hn : 0 < n) (b : Bool) :
    bernoulliFrequency (fun _ : Fin n => b) = if b then 1 else 0 := by
  have h : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne'
  cases b <;> simp [bernoulliFrequency, bernoulliSuccesses, h]

/-- An interior empirical threshold has probability `p` under repeated copies of one draw. -/
theorem copiedBernoulliLaw_upper_mass (n : ℕ) (hn : 0 < n) (p : ℝ≥0) (hp : p ≤ 1)
    (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1) :
    ((copiedBernoulliLaw n p hp).toOuterMeasure {x | q ≤ bernoulliFrequency x}).toReal = (p : ℝ) := by
  rw [copiedBernoulliLaw, PMF.toOuterMeasure_map_apply]
  have hset : (fun (b : Bool) (_ : Fin n) => b) ⁻¹' {x | q ≤ bernoulliFrequency x} = {true} := by
    ext b
    change q ≤ bernoulliFrequency (fun _ : Fin n => b) ↔ b = true
    rw [bernoulliFrequency_const n hn]
    cases b <;> simp [not_le.mpr hq.1, hq.2.le]
  rw [hset, PMF.toOuterMeasure_apply_singleton, PMF.bernoulli_apply, Bool.cond_true, ENNReal.coe_toReal]

/-- The copied experiment gives no mass to a mixed pair, although its marginal product is positive. -/
theorem copiedBernoulliLaw_mixed_pair (n : ℕ) (p : ℝ≥0) (hp₀ : 0 < p) (hp₁ : p < 1) (i j : Fin n) :
    (copiedBernoulliLaw n p hp₁.le).toOuterMeasure {x | x i = false ∧ x j = true} = 0 ∧
      0 < ((copiedBernoulliLaw n p hp₁.le).toOuterMeasure {x | x i = false}).toReal *
        ((copiedBernoulliLaw n p hp₁.le).toOuterMeasure {x | x j = true}).toReal := by
  constructor
  · rw [copiedBernoulliLaw, PMF.toOuterMeasure_map_apply]
    have he : (fun (b : Bool) (_ : Fin n) => b) ⁻¹' {x | x i = false ∧ x j = true} = ∅ := by
      ext b
      cases b <;> simp
    simp [he]
  · have h (i : Fin n) (b : Bool) :
        (copiedBernoulliLaw n p hp₁.le).toOuterMeasure {x | x i = b} = PMF.bernoulli p hp₁.le b := by
      have hm := PMF.toOuterMeasure_map_apply (fun x : Fin n → Bool => x i) (copiedBernoulliLaw n p hp₁.le) {b}
      rw [copiedBernoulliLaw_marginal, PMF.toOuterMeasure_apply_singleton] at hm
      exact hm.symm
    rw [h i false, h j true]
    simp only [PMF.bernoulli_apply, Bool.cond_false, Bool.cond_true, ENNReal.coe_toReal, NNReal.coe_sub hp₁.le,
      NNReal.coe_one]
    exact mul_pos (sub_pos.mpr (by exact_mod_cast hp₁)) (by exact_mod_cast hp₀)

/-- With at least two coordinates, the copied Bernoulli family fails joint independence. -/
theorem copiedBernoulliLaw_not_iIndepFun (n : ℕ) (hn : 2 ≤ n) (p : ℝ≥0) (hp₀ : 0 < p) (hp₁ : p < 1) :
    ¬ iIndepFun (fun (i : Fin n) (x : Fin n → Bool) => x i) (copiedBernoulliLaw n p hp₁.le).toMeasure := by
  let P := copiedBernoulliLaw n p hp₁.le
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro he
    have h : (0 : ℕ) = 1 := congrArg Fin.val he
    omega
  intro hi
  have h := (hi.indepFun hij).measure_inter_preimage_eq_mul {false} {true}
    (MeasurableSet.singleton _) (MeasurableSet.singleton _)
  change P.toMeasure {x | x i = false ∧ x j = true} =
    P.toMeasure {x | x i = false} * P.toMeasure {x | x j = true} at h
  have hm (A : Set (Fin n → Bool)) : P.toMeasure A = P.toOuterMeasure A :=
    P.toMeasure_apply_eq_toOuterMeasure_apply (Set.toFinite A).measurableSet
  obtain ⟨hzero, hpos⟩ := copiedBernoulliLaw_mixed_pair n p hp₀ hp₁ i j
  rw [hm, hm, hm, hzero] at h
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_zero, ENNReal.toReal_mul] at hr
  exact hpos.ne' hr.symm

/-- The copied count is zero or `n`, so it has the indicated two-point exponential moment. -/
theorem copiedBernoulliLaw_mgf (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (t : ℝ) :
    mgf (fun x => (bernoulliSuccesses x : ℝ)) (copiedBernoulliLaw n p hp).toMeasure t =
      1 - (p : ℝ) + (p : ℝ) * Real.exp ((n : ℝ) * t) := by
  let c : Bool → (Fin n → Bool) := fun b _ => b
  have hc : Measurable c := fun _ _ => trivial
  have ha : Integrable (fun x => Real.exp (t * (bernoulliSuccesses x : ℝ)))
      ((PMF.bernoulli p hp).toMeasure.map c) := Integrable.of_finite
  unfold mgf copiedBernoulliLaw
  change (∫ x, Real.exp (t * (bernoulliSuccesses x : ℝ)) ∂((PMF.bernoulli p hp).map c).toMeasure) = _
  rw [← PMF.toMeasure_map c (PMF.bernoulli p hp) hc, integral_map hc.aemeasurable ha.aestronglyMeasurable,
    PMF.integral_eq_sum, Fintype.sum_bool]
  simp only [c, bernoulliSuccesses, if_true, Bool.false_eq_true, if_false, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, mul_one, mul_zero, Nat.cast_zero, Real.exp_zero,
    PMF.bernoulli_apply, Bool.cond_true, Bool.cond_false, ENNReal.coe_toReal, NNReal.coe_sub hp,
    NNReal.coe_one, smul_eq_mul]
  rw [mul_comm t (n : ℝ)]
  ring

/-- The copied Bernoulli sample exceeds the independent estimate once `n` passes the stated
positive-rate threshold. -/
theorem copiedBernoulliLaw_exceeds_bound (n : ℕ) (hn : 0 < n) (p q : ℝ≥0)
    (hp₀ : 0 < p) (hpq : p < q) (hq₁ : q < 1)
    (hsize : Real.log (1 / (p : ℝ)) / bernoulliLogRatio q p < (n : ℝ)) :
    bernoulliChernoffBound n q p hq₁.le (hpq.trans hq₁).le <
      ((copiedBernoulliLaw n p (hpq.trans hq₁).le).toOuterMeasure
        {x | (q : ℝ) ≤ bernoulliFrequency x}).toReal := by
  have hp₁ := hpq.trans hq₁
  have hf := bernoulliRelativeEntropy_finite_of_interior q p hq₁.le hp₁ hp₀
  have hd := bernoulliRelativeEntropy_toReal q p hq₁.le hp₁.le hf
  have hpos : 0 < bernoulliLogRatio q p := by
    rw [← hd]
    exact ENNReal.toReal_pos
      (fun hz => hpq.ne ((bernoulliRelativeEntropy_eq_zero_iff q p hq₁.le hp₁.le).mp hz).symm) hf
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp₀
  have hq' : (q : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hp₀.trans hpq, by exact_mod_cast hq₁⟩
  rw [copiedBernoulliLaw_upper_mass n hn p hp₁.le (q : ℝ) hq']
  unfold bernoulliChernoffBound
  rw [if_neg hf, hd]
  have he := (div_lt_iff₀ hpos).mp hsize
  rw [Real.log_div one_ne_zero hp'.ne', Real.log_one, zero_sub] at he
  calc
    _ < Real.exp (Real.log (p : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
    _ = _ := Real.exp_log hp'

/-- For every pair of interior unequal rates an eventually fixed sample-size threshold suffices. -/
theorem copiedBernoulliLaw_eventually_exceeds_bound (p q : ℝ≥0) (hp₀ : 0 < p) (hpq : p < q)
    (hq₁ : q < 1) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      bernoulliChernoffBound n q p hq₁.le (hpq.trans hq₁).le <
        ((copiedBernoulliLaw n p (hpq.trans hq₁).le).toOuterMeasure
          {x | (q : ℝ) ≤ bernoulliFrequency x}).toReal := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (Real.log (1 / (p : ℝ)) / bernoulliLogRatio q p))
  have h₂ : (2 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
  have h₂N : 2 ≤ N := by exact_mod_cast h₂
  refine ⟨N, h₂N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact copiedBernoulliLaw_exceeds_bound n (by omega) p q hp₀ hpq hq₁
    ((le_max_right _ _).trans_lt (hN.trans_le hn'))

end

end MathLibrary.InformationTheory
