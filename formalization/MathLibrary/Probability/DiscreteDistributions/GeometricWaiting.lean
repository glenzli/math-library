import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-!
# Positive-integer geometric waiting time

Mathlib's geometric law counts failures. The textbook counts the trial on which
success occurs, so its law is the pushforward by `Nat.succ`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal ProbabilityTheory

namespace MathLibrary.Probability.DiscreteDistributions

/-- The positive-integer waiting law has zero mass at zero and the shifted geometric masses. -/
theorem geometric_waiting_mass {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) :
    let law := (geometricMeasure hp hp₁).map Nat.succ
    law.real {0} = 0 ∧ ∀ k : ℕ, law.real {k + 1} = (1 - p) ^ k * p := by
  dsimp only
  have hmap : Measurable Nat.succ := Measurable.of_discrete
  constructor
  · have hzero : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by
      ext x
      simp
    rw [measureReal_def, Measure.map_apply hmap (measurableSet_singleton _), hzero]
    simp
  · intro k
    rw [measureReal_def, Measure.map_apply hmap (measurableSet_singleton _)]
    have hpoint : Nat.succ ⁻¹' ({k + 1} : Set ℕ) = {k} := by
      ext x
      simp
    rw [hpoint, geometricMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (geometricPMFReal_nonneg hp hp₁)

private theorem geometric_prefix {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (m : ℕ) :
    (geometricMeasure hp hp₁).real (Finset.range m : Set ℕ) = 1 - (1 - p) ^ m := by
  rw [measureReal_def, geometricMeasure, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun n _ ↦ (geometricPMF hp hp₁).apply_ne_top n)]
  change (∑ n ∈ Finset.range m, (ENNReal.ofReal (geometricPMFReal p n)).toReal) = _
  simp only [ENNReal.toReal_ofReal (geometricPMFReal_nonneg hp hp₁)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, geometricPMFReal, pow_succ]
    ring

/-- The survival probability after `m` trials is the `m`th power of the failure probability. -/
theorem geometric_waiting_tail {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (m : ℕ) :
    ((geometricMeasure hp hp₁).map Nat.succ).real {k | m < k} = (1 - p) ^ m := by
  haveI : IsProbabilityMeasure (geometricMeasure hp hp₁) :=
    isProbabilityMeasure_geometricMeasure hp hp₁
  have hpre : Nat.succ ⁻¹' {k | m < k} = (Finset.range m : Set ℕ)ᶜ := by
    ext k
    simp only [mem_preimage, mem_setOf_eq, mem_compl_iff, Finset.mem_coe, Finset.mem_range]
    omega
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre,
    ← measureReal_def, measureReal_compl MeasurableSet.of_discrete, probReal_univ, geometric_prefix]
  ring

/-- The tail can be used as a conditioning event precisely in the stated parameter range. -/
theorem geometric_waiting_tail_positive_iff {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (m : ℕ) :
    0 < ((geometricMeasure hp hp₁).map Nat.succ).real {k | m < k} ↔ p < 1 ∨ m = 0 := by
  rw [geometric_waiting_tail]
  rcases lt_or_eq_of_le hp₁ with hlt | heq
  · simp [hlt, pow_pos (sub_pos.mpr hlt) m]
  · cases m <;> simp [heq]

/-- Memorylessness for positive-probability survival events, including the initial event. -/
theorem geometric_waiting_memoryless {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (m r : ℕ)
    (hpos : 0 < ((geometricMeasure hp hp₁).map Nat.succ).real {k | m < k}) :
    (((geometricMeasure hp hp₁).map Nat.succ)[|{k | m < k}]).real {k | m + r < k} =
      ((geometricMeasure hp hp₁).map Nat.succ).real {k | r < k} := by
  let law := (geometricMeasure hp hp₁).map Nat.succ
  have hi : {k : ℕ | m < k} ∩ {k | m + r < k} = {k | m + r < k} := by
    ext k
    simp
    omega
  have hratio : (law[|{k | m < k}]).real {k | m + r < k} =
      law.real {k | m + r < k} / law.real {k | m < k} := by
    simp only [measureReal_def, cond_apply MeasurableSet.of_discrete, hi, ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  change (law[|{k | m < k}]).real {k | m + r < k} = law.real {k | r < k}
  rw [hratio, div_eq_iff (ne_of_gt hpos)]
  simp only [law, geometric_waiting_tail, pow_add, mul_comm]

private theorem nat_probability_eq_of_strict_tails (μ ν : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (heq : ∀ r : ℕ, μ.real {k | r < k} = ν.real {k | r < k}) : μ = ν := by
  refine Measure.ext_of_singleton (fun k ↦ ?_)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
  change μ.real {k} = ν.real {k}
  cases k with
  | zero =>
    have hzero : {(0 : ℕ)} = {k : ℕ | 0 < k}ᶜ := by
      ext k
      simp
    rw [hzero, measureReal_compl MeasurableSet.of_discrete,
      measureReal_compl MeasurableSet.of_discrete, probReal_univ, probReal_univ, heq 0]
  | succ k =>
    let left : Set ℕ := {j | k < j}
    let right : Set ℕ := {j | k + 1 < j}
    have hdiff : {k + 1} = left \ right := by
      ext j
      simp only [left, right, mem_diff, mem_setOf_eq, mem_singleton_iff]
      omega
    have hsub : right ⊆ left := fun _ h ↦ (Nat.lt_succ_self k).trans h
    rw [hdiff, measureReal_diff hsub MeasurableSet.of_discrete,
      measureReal_diff hsub MeasurableSet.of_discrete]
    exact congrArg₂ Sub.sub (heq k) (heq (k + 1))

/-- After a positive-probability wait of `m` trials, the residual waiting time has its original law. -/
theorem geometric_waiting_residual_law {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (m : ℕ)
    (hpos : 0 < ((geometricMeasure hp hp₁).map Nat.succ).real {k | m < k}) :
    let law := (geometricMeasure hp hp₁).map Nat.succ
    (law[|{k | m < k}]).map (fun k ↦ k - m) = law := by
  let law := (geometricMeasure hp hp₁).map Nat.succ
  haveI : IsProbabilityMeasure (geometricMeasure hp hp₁) :=
    isProbabilityMeasure_geometricMeasure hp hp₁
  haveI : IsProbabilityMeasure law := Measure.isProbabilityMeasure_map
    (Measurable.of_discrete (f := Nat.succ)).aemeasurable
  have hn : law {k | m < k} ≠ 0 := by
    intro h
    have hpos' : 0 < law.real {k | m < k} := hpos
    simp [measureReal_def, h] at hpos'
  haveI : IsProbabilityMeasure (law[|{k | m < k}]) := cond_isProbabilityMeasure hn
  haveI : IsProbabilityMeasure ((law[|{k | m < k}]).map (fun k ↦ k - m)) :=
    Measure.isProbabilityMeasure_map (Measurable.of_discrete (f := fun k : ℕ ↦ k - m)).aemeasurable
  change (law[|{k | m < k}]).map (fun k ↦ k - m) = law
  refine nat_probability_eq_of_strict_tails _ _ (fun r ↦ ?_)
  have hpre : (fun k : ℕ ↦ k - m) ⁻¹' {k | r < k} = {k | m + r < k} := by
    ext k
    simp only [mem_preimage, mem_setOf_eq]
    omega
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre,
    ← measureReal_def]
  exact geometric_waiting_memoryless hp hp₁ m r hpos

/-- The nonnegative mean of a natural-valued law is the sum of its strict tail masses. -/
theorem nat_lintegral_eq_tsum_strict_tail (μ : Measure ℕ) :
    (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) = ∑' m : ℕ, μ {k | m < k} := by
  let f : ℕ → ℕ → ℝ≥0∞ := fun m ↦ {k : ℕ | m < k}.indicator (fun _ ↦ 1)
  have hsum (k : ℕ) : (∑' m, f m k) = (k : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := Finset.range k)]
    · calc
        (∑ m ∈ Finset.range k, f m k) = ∑ _m ∈ Finset.range k, (1 : ℝ≥0∞) := by
          refine Finset.sum_congr rfl (fun m hm ↦ ?_)
          exact indicator_of_mem (Finset.mem_range.mp hm) _
        _ = k := by simp
    · intro m hm
      exact indicator_of_notMem (fun hm' ↦ hm (Finset.mem_range.mpr hm')) _
  calc
    (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) = ∫⁻ k, ∑' m, f m k ∂μ :=
      lintegral_congr (fun k ↦ (hsum k).symm)
    _ = ∑' m, (∫⁻ k, f m k ∂μ) := lintegral_tsum (fun _ ↦ .of_discrete)
    _ = ∑' m, μ {k | m < k} := by
      congr with m
      exact lintegral_indicator_one MeasurableSet.of_discrete

/-- The shifted geometric waiting law is integrable and has mean `1 / p`. -/
theorem geometric_waiting_mean {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) :
    let law := (geometricMeasure hp hp₁).map Nat.succ
    Integrable (fun k : ℕ ↦ (k : ℝ)) law ∧ (∫ k : ℕ, (k : ℝ) ∂law) = 1 / p := by
  dsimp only
  let law := (geometricMeasure hp hp₁).map Nat.succ
  change Integrable (fun k : ℕ ↦ (k : ℝ)) law ∧ (∫ k : ℕ, (k : ℝ) ∂law) = 1 / p
  haveI : IsProbabilityMeasure (geometricMeasure hp hp₁) :=
    isProbabilityMeasure_geometricMeasure hp hp₁
  haveI : IsProbabilityMeasure law := Measure.isProbabilityMeasure_map
    (Measurable.of_discrete (f := Nat.succ)).aemeasurable
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have htail (m : ℕ) : law {k | m < k} = ENNReal.ofReal (1 - p) ^ m := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top law _), ← measureReal_def, geometric_waiting_tail,
      ENNReal.ofReal_pow hq]
  have hsub : 1 - ENNReal.ofReal (1 - p) = ENNReal.ofReal p := by
    nth_rewrite 1 [← ENNReal.ofReal_one]
    rw [← ENNReal.ofReal_sub _ hq]
    ring_nf
  have hl : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂law) = (ENNReal.ofReal p)⁻¹ := by
    simp_rw [nat_lintegral_eq_tsum_strict_tail, htail, ENNReal.tsum_geometric, hsub]
  refine ⟨⟨.of_discrete, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast, hl, ENNReal.inv_lt_top,
      ENNReal.ofReal_pos] using hp
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun k ↦ Nat.cast_nonneg k)) .of_discrete]
    simp only [ENNReal.ofReal_natCast, hl, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, one_div]

private def firstHit {Ω : Type*} (X : ℕ → Ω → Bool) (n : ℕ) : Set Ω :=
  {ω | X n ω = true ∧ ∀ j < n, X j ω = false}

/-- Independent Bernoulli trials give the shifted masses, and a success occurs almost surely. -/
theorem first_success_of_independent_trials {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (X : ℕ → Ω → Bool) (hm : ∀ j, Measurable (X j))
    (hInd : iIndepFun X μ) (hSuccess : ∀ j, μ.real {ω | X j ω = true} = p) :
    (∀ n, μ.real {ω | X n ω = true ∧ ∀ j < n, X j ω = false} = (1 - p) ^ n * p) ∧
      (∀ᵐ ω ∂μ, ∃ j, X j ω = true) := by
  have hFailure (j : ℕ) : μ.real {ω | X j ω = false} = 1 - p := by
    have hCompl : {ω | X j ω = false} = {ω | X j ω = true}ᶜ := by
      ext ω
      cases X j ω <;> simp
    rw [hCompl, measureReal_compl (measurableSet_eq_fun (hm j) measurable_const),
      probReal_univ, hSuccess]
  have hHit (n : ℕ) : firstHit X n =
      ⋂ j ∈ Finset.range (n + 1), X j ⁻¹' ({if j = n then true else false} : Set Bool) := by
    ext ω
    simp only [firstHit, mem_setOf_eq, mem_iInter, mem_preimage, mem_singleton_iff,
      Finset.mem_range]
    constructor
    · rintro ⟨h, hf⟩ j hj
      by_cases he : j = n
      · simpa [he] using h
      · simpa [he] using hf j (by omega)
    · intro h
      refine ⟨by simpa using h n (Nat.lt_succ_self n), fun j hj ↦ ?_⟩
      simpa [ne_of_lt hj] using h j (Nat.lt_succ_of_lt hj)
  have hmass (n : ℕ) : μ.real (firstHit X n) = (1 - p) ^ n * p := by
    rw [measureReal_def, hHit,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hInd) (Finset.range (n + 1))
        (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_prod]
    simp only [← measureReal_def, Finset.prod_range_succ]
    simp only [if_true]
    have hWin : μ.real (X n ⁻¹' {true}) = p := hSuccess n
    rw [hWin]
    congr 1
    calc
      (∏ j ∈ Finset.range n, μ.real (X j ⁻¹' {if j = n then true else false})) =
          ∏ _j ∈ Finset.range n, (1 - p) := by
        refine Finset.prod_congr rfl (fun j hj ↦ ?_)
        rw [if_neg (Finset.mem_range.mp hj).ne]
        exact hFailure j
      _ = (1 - p) ^ n := by simp
  have hM (n : ℕ) : MeasurableSet (firstHit X n) := by
    rw [hHit]
    exact .biInter (Finset.range (n + 1)).countable_toSet
      (fun j _ ↦ (measurableSet_singleton _).preimage (hm j))
  have hDisj : Pairwise (fun i j ↦ Disjoint (firstHit X i) (firstHit X j)) := by
    intro i j hij
    refine disjoint_left.mpr (fun ω hi hj ↦ ?_)
    change X i ω = true ∧ (∀ a < i, X a ω = false) at hi
    change X j ω = true ∧ (∀ a < j, X a ω = false) at hj
    rcases lt_or_gt_of_ne hij with h | h
    · cases hi.1.symm.trans (hj.2 i h)
    · cases hj.1.symm.trans (hi.2 j h)
  have hExists : {ω | ∃ j, X j ω = true} = ⋃ j, firstHit X j := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, firstHit]
    constructor
    · intro hex
      refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi ↦ ?_⟩
      have h := Nat.find_min hex hi
      cases hxi : X i ω
      · rfl
      · exact (h hxi).elim
    · rintro ⟨j, h, _⟩
      exact ⟨j, h⟩
  refine ⟨hmass, ?_⟩
  change {ω | ∃ j, X j ω = true} ∈ ae μ
  rw [hExists, mem_ae_iff_prob_eq_one (.iUnion hM), measure_iUnion hDisj hM]
  have hMassENN (n : ℕ) : μ (firstHit X n) = geometricPMF hp hp₁ n := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, hmass]
    rfl
  simp_rw [hMassENN]
  exact (geometricPMF hp hp₁).tsum_coe

/-- A positive-integer law with the guarded memorylessness property is shifted geometric. -/
theorem geometric_waiting_of_memoryless (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hsupport : ∀ᵐ k ∂μ, 0 < k)
    (hMemory : ∀ m r : ℕ, 0 < μ.real {k | m < k} →
      (μ[|{k | m < k}]).real {k | m + r < k} = μ.real {k | r < k}) :
    ∃ (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1),
      p = μ.real {1} ∧ μ = (geometricMeasure hp hp₁).map Nat.succ := by
  let T : ℕ → Set ℕ := fun m ↦ {k | m < k}
  let q := μ.real (T 1)
  have hq₀ : 0 ≤ q := measureReal_nonneg
  have hq₁ : q ≤ 1 := measureReal_le_one
  have hbase : μ.real (T 0) = 1 := by
    rw [measureReal_def, (ae_iff_prob_eq_one Measurable.of_discrete).mp hsupport]
    simp
  have hsub (m : ℕ) : T (m + 1) ⊆ T m := by
    intro k hk
    exact (Nat.lt_succ_self m).trans hk
  have hrec (m : ℕ) : μ.real (T (m + 1)) = q * μ.real (T m) := by
    by_cases hpos : 0 < μ.real (T m)
    · have hm := hMemory m 1 hpos
      change (μ[|T m]).real (T (m + 1)) = q at hm
      rw [measureReal_def, cond_apply MeasurableSet.of_discrete, inter_eq_right.mpr (hsub m),
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
        mul_comm, ← div_eq_mul_inv] at hm
      exact (div_eq_iff hpos.ne').mp hm
    · have hz : μ.real (T m) = 0 := le_antisymm (le_of_not_gt hpos) measureReal_nonneg
      rw [hz, mul_zero]
      exact measureReal_mono_null (hsub m) hz
  have hpow (m : ℕ) : μ.real (T m) = q ^ m := by
    induction m with
    | zero => simpa using hbase
    | succ m ih => rw [hrec, ih, pow_succ, mul_comm]
  have hmass (m : ℕ) : μ.real {m + 1} = q ^ m * (1 - q) := by
    have hevent : T m \ T (m + 1) = {m + 1} := by
      ext k
      simp only [T, mem_diff, mem_setOf_eq, mem_singleton_iff]
      omega
    rw [← hevent, measureReal_diff (hsub m) MeasurableSet.of_discrete, hpow, hpow, pow_succ]
    ring
  have hzero : μ.real {(0 : ℕ)} = 0 := by
    have hset : {(0 : ℕ)} = (T 0)ᶜ := by
      ext k
      simp [T]
    rw [hset, measureReal_compl MeasurableSet.of_discrete, probReal_univ, hbase, sub_self]
  have hq_lt : q < 1 := by
    by_contra h
    have hq : q = 1 := le_antisymm hq₁ (le_of_not_gt h)
    have hnull (k : ℕ) : μ {k} = 0 := by
      have hz : μ.real {k} = 0 := by
        cases k with
        | zero => exact hzero
        | succ k => simp [hmass, hq]
      exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hz
    have hall : μ (⋃ k : ℕ, ({k} : Set ℕ)) = 0 := measure_iUnion_null_iff.mpr hnull
    have hu : (⋃ k : ℕ, ({k} : Set ℕ)) = univ := by ext k; simp
    rw [hu, measure_univ] at hall
    exact one_ne_zero hall
  let p := 1 - q
  have hp : 0 < p := sub_pos.mpr hq_lt
  have hp₁ : p ≤ 1 := sub_le_self 1 hq₀
  have hcomp : 1 - p = q := by dsimp [p]; ring
  haveI : IsProbabilityMeasure (geometricMeasure hp hp₁) :=
    isProbabilityMeasure_geometricMeasure hp hp₁
  let law := (geometricMeasure hp hp₁).map Nat.succ
  haveI : IsProbabilityMeasure law := Measure.isProbabilityMeasure_map
    (Measurable.of_discrete (f := Nat.succ)).aemeasurable
  have hpoints := geometric_waiting_mass hp hp₁
  refine ⟨p, hp, hp₁, ?_, Measure.ext_of_singleton ?_⟩
  · simpa [p] using (hmass 0).symm
  · intro k
    change μ {k} = law {k}
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top law _)).mp
    change μ.real {k} = law.real {k}
    cases k with
    | zero => exact hzero.trans hpoints.1.symm
    | succ k => rw [hpoints.2, hcomp, hmass]

end MathLibrary.Probability.DiscreteDistributions
