import MathLibrary.Probability.DiscreteDistributions.BernoulliBinomial
import MathLibrary.Probability.DiscreteDistributions.GeometricWaiting

/-!
# Numerical examples and capped waiting from chapter 3

The two examples instantiate the count and waiting laws. The capped trial model
uses exactly the finite record provided and includes a final failure probability.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace MathLibrary.Probability.DiscreteDistributions

private noncomputable def paperGameP : ℝ≥0 := ⟨1 / 3, by norm_num⟩

private theorem paperGameP_le_one : paperGameP ≤ 1 := by
  change (1 / 3 : ℝ) ≤ 1
  norm_num

theorem five_trial_game :
    let p : ℝ≥0 := ⟨1 / 3, by norm_num⟩
    let ν := (PMF.binomial p (by change (1 / 3 : ℝ) ≤ 1; norm_num) 5).toMeasure
    let C : Fin 6 → ℝ := fun k ↦ (k : ℕ)
    ν.real {2} = 80 / 243 ∧ (∫ k, C k ∂ν) = 5 / 3 ∧ Var[C; ν] = 10 / 9 := by
  dsimp only
  change (PMF.binomial paperGameP paperGameP_le_one 5).toMeasure.real {2} = 80 / 243 ∧
    (∫ k : Fin 6, ((k : ℕ) : ℝ) ∂(PMF.binomial paperGameP paperGameP_le_one 5).toMeasure) = 5 / 3 ∧
      Var[fun k : Fin 6 ↦ ((k : ℕ) : ℝ); (PMF.binomial paperGameP paperGameP_le_one 5).toMeasure] =
        10 / 9
  constructor
  · rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have h := PMF.binomial_apply_of_le (k := 2) (b := 5) (by decide)
      (x := paperGameP) paperGameP_le_one
    have hNonneg : 0 ≤ (Nat.choose 5 2 : ℝ) * (paperGameP : ℝ) ^ 2 *
        (1 - (paperGameP : ℝ)) ^ (5 - 2 : ℕ) := by
      norm_num [paperGameP, show Nat.choose 5 2 = 10 by decide]
    rw [show (2 : Fin 6) = Fin.ofNat 6 2 by decide, ← h, ENNReal.toReal_ofReal hNonneg]
    norm_num [paperGameP, show Nat.choose 5 2 = 10 by decide]
  · convert binomial_count_moments paperGameP_le_one 5 using 1 <;> norm_num [paperGameP]

private theorem geometric_conditional_total_mean {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (m : ℕ)
    (hpos : 0 < ((geometricMeasure hp hp₁).map Nat.succ).real {k | m < k}) :
    let law := (geometricMeasure hp hp₁).map Nat.succ
    (∫ k : ℕ, (k : ℝ) ∂(law[|{k | m < k}])) = (m : ℝ) + 1 / p := by
  let law := (geometricMeasure hp hp₁).map Nat.succ
  let event : Set ℕ := {k | m < k}
  let ν := law[|event]
  haveI : IsProbabilityMeasure (geometricMeasure hp hp₁) :=
    isProbabilityMeasure_geometricMeasure hp hp₁
  haveI : IsProbabilityMeasure law := Measure.isProbabilityMeasure_map
    (Measurable.of_discrete (f := Nat.succ)).aemeasurable
  have hne : law event ≠ 0 := by
    intro h
    have hpos' : 0 < law.real event := hpos
    simp [measureReal_def, h] at hpos'
  haveI : IsProbabilityMeasure ν := cond_isProbabilityMeasure hne
  have hmem : ∀ᵐ k ∂ν, k ∈ event :=
    (mem_ae_iff_prob_eq_one MeasurableSet.of_discrete).mpr
      (cond_apply_self hne (measure_ne_top law _))
  let shift : ℕ → ℕ := fun k ↦ k - m
  let R : ℕ → ℝ := fun k ↦ (k : ℝ)
  have hmap : ν.map shift = law := geometric_waiting_residual_law hp hp₁ m hpos
  have hshift : Measurable shift := Measurable.of_discrete
  have hR : Measurable R := Measurable.of_discrete
  have hi : Integrable R (ν.map shift) := hmap.symm ▸ (geometric_waiting_mean hp hp₁).1
  have hi' : Integrable (fun k ↦ R (shift k)) ν :=
    (integrable_map_measure hR.aestronglyMeasurable hshift.aemeasurable).mp hi
  have hadd : R =ᵐ[ν] fun k ↦ R (shift k) + (m : ℝ) := by
    filter_upwards [hmem] with k hk
    have hk' : m ≤ k := (show m < k from hk).le
    change (k : ℝ) = ((k - m : ℕ) : ℝ) + (m : ℝ)
    exact_mod_cast (Nat.sub_add_cancel hk').symm
  change (∫ k, R k ∂ν) = _
  rw [integral_congr_ae hadd, integral_add hi' (integrable_const _), integral_const,
    ← integral_map hshift.aemeasurable hR.aestronglyMeasurable, hmap]
  have hmean : (∫ k, R k ∂law) = 1 / p := (geometric_waiting_mean hp hp₁).2
  rw [hmean]
  simp [add_comm]

theorem four_failed_trials_game :
    let p : ℝ := 1 / 3
    let law := (geometricMeasure (p := p) (by norm_num [p]) (by norm_num [p])).map Nat.succ
    let ν := law[|{k | 4 < k}]
    0 < law.real {k | 4 < k} ∧ ν.real {k | k ≤ 6} = 5 / 9 ∧
      (∫ k : ℕ, (k : ℝ) ∂ν) = 7 := by
  dsimp only
  let p : ℝ := 1 / 3
  have hp : 0 < p := by norm_num [p]
  have hp₁ : p ≤ 1 := by norm_num [p]
  let law := (geometricMeasure hp hp₁).map Nat.succ
  let ν := law[|{k | 4 < k}]
  change 0 < law.real {k | 4 < k} ∧ ν.real {k | k ≤ 6} = 5 / 9 ∧ (∫ k : ℕ, (k : ℝ) ∂ν) = 7
  have hpos : 0 < law.real {k | 4 < k} := by
    change 0 < ((geometricMeasure hp hp₁).map Nat.succ).real {k | 4 < k}
    rw [geometric_waiting_tail]
    norm_num [p]
  haveI : IsProbabilityMeasure (geometricMeasure hp hp₁) :=
    isProbabilityMeasure_geometricMeasure hp hp₁
  haveI : IsProbabilityMeasure law := Measure.isProbabilityMeasure_map
    (Measurable.of_discrete (f := Nat.succ)).aemeasurable
  have hne : law {k | 4 < k} ≠ 0 := by
    intro h
    simp [measureReal_def, h] at hpos
  haveI : IsProbabilityMeasure ν := cond_isProbabilityMeasure hne
  refine ⟨hpos, ?_, ?_⟩
  · have hc : {k : ℕ | k ≤ 6} = {k | 6 < k}ᶜ := by ext k; simp
    have hTail : ν.real {k | 6 < k} = (1 - p) ^ 2 := by
      rw [geometric_waiting_memoryless hp hp₁ 4 2 hpos, geometric_waiting_tail]
    rw [hc, measureReal_compl MeasurableSet.of_discrete, probReal_univ, hTail]
    norm_num [p]
  · convert geometric_conditional_total_mean hp hp₁ 4 hpos using 1
    norm_num [p]


private def successfulPosition {N : ℕ} (record : Fin N → Bool) (j : ℕ) : Prop :=
  ∃ hj : j < N, record ⟨j, hj⟩ = true

/-- Stop at the first success in the given record, or after the last trial if all fail. -/
noncomputable def cappedTrialCount {N : ℕ} (record : Fin N → Bool) : ℕ := by
  classical
  exact if h : ∃ j, successfulPosition record j then Nat.find h + 1 else N

private theorem cappedTrialCount_le {N : ℕ} (record : Fin N → Bool) :
    cappedTrialCount record ≤ N := by
  classical
  unfold cappedTrialCount
  split_ifs with h
  · exact (Nat.find_spec h).choose
  · exact le_rfl

private theorem lt_cappedTrialCount_iff {N : ℕ} (record : Fin N → Bool) (m : ℕ) :
    m < cappedTrialCount record ↔ m < N ∧ ∀ i : Fin N, (i : ℕ) < m → record i = false := by
  classical
  unfold cappedTrialCount
  split_ifs with h
  · rcases Nat.find_spec h with ⟨hjN, hj⟩
    constructor
    · intro hlt
      refine ⟨by omega, fun i hi ↦ ?_⟩
      have hmin := Nat.find_min h (show (i : ℕ) < Nat.find h by omega)
      cases hs : record i
      · rfl
      · exact (hmin ⟨i.isLt, hs⟩).elim
    · rintro ⟨_, hfail⟩
      by_contra hn
      have hbefore : Nat.find h < m := by omega
      have hf := hfail ⟨Nat.find h, hjN⟩ hbefore
      simp [hj] at hf
  · refine ⟨fun hm ↦ ⟨hm, fun i _ ↦ ?_⟩, fun hh ↦ hh.1⟩
    cases hs : record i
    · rfl
    · exact (h ⟨i, i.isLt, hs⟩).elim

private def failurePrefix {Ω : Type*} {N : ℕ} (X : Fin N → Ω → Bool) (m : ℕ) : Set Ω :=
  {ω | ∀ i : Fin N, (i : ℕ) < m → X i ω = false}

private theorem failurePrefix_mass {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) {q : ℝ} (X : Fin N → Ω → Bool) (hInd : iIndepFun X μ)
    (hFail : ∀ i, μ.real {ω | X i ω = false} = q) (m : ℕ) (hmN : m ≤ N) :
    μ.real (failurePrefix X m) = q ^ m := by
  let S := (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hmN)
  have hS (i : Fin N) : i ∈ S ↔ (i : ℕ) < m := by
    constructor
    · intro hi
      rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩
      exact j.isLt
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hEvent : failurePrefix X m = ⋂ i ∈ S, X i ⁻¹' ({false} : Set Bool) := by
    ext ω
    simp only [failurePrefix, mem_setOf_eq, mem_iInter, mem_preimage, mem_singleton_iff, hS]
  rw [measureReal_def, hEvent, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hInd)
    S (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_prod]
  change (∏ i ∈ S, μ.real {ω | X i ω = false}) = _
  simp [hFail, S]

/-- Distribution, bounded mean, and conditional failure for the capped independent trials. -/
theorem capped_waiting_law {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ) (X : Fin N → Ω → Bool)
    (hm : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ)
    (hSuccess : ∀ i, μ.real {ω | X i ω = true} = p) :
    let K : Ω → ℕ := fun ω ↦ cappedTrialCount (fun i ↦ X i ω)
    let F := {ω | ∀ i, X i ω = false}
    let B := {ω | K ω = N}
    let q := 1 - p
    (∀ k : ℕ, 1 ≤ k → k < N → μ.real {ω | K ω = k} = q ^ (k - 1) * p) ∧
      μ.real B = q ^ (N - 1) ∧
      (∀ m : ℕ, μ.real {ω | m < K ω} = if m < N then q ^ m else 0) ∧
      (∫ ω, (K ω : ℝ) ∂μ) = (if p = 0 then (N : ℝ) else (1 - q ^ N) / p) ∧
      μ.real F = q ^ N ∧
      (0 < μ.real B → (μ[|B]).real F = q) := by
  let K : Ω → ℕ := fun ω ↦ cappedTrialCount (fun i ↦ X i ω)
  let F : Set Ω := {ω | ∀ i, X i ω = false}
  let B : Set Ω := {ω | K ω = N}
  let q := 1 - p
  let T : ℕ → Set Ω := fun m ↦ {ω | m < K ω}
  have hK : Measurable K := (Measurable.of_discrete (f := cappedTrialCount (N := N))).comp
    (measurable_pi_lambda (fun ω i ↦ X i ω) hm)
  have hB : MeasurableSet B := measurableSet_eq_fun hK measurable_const
  have hFail (i : Fin N) : μ.real {ω | X i ω = false} = q := by
    have hComp : {ω | X i ω = false} = {ω | X i ω = true}ᶜ := by
      ext ω
      cases X i ω <;> simp
    rw [hComp, measureReal_compl (measurableSet_eq_fun (hm i) measurable_const),
      probReal_univ, hSuccess]
  have hT (m : ℕ) : MeasurableSet (T m) := measurableSet_lt measurable_const hK
  have hTail (m : ℕ) : μ.real (T m) = if m < N then q ^ m else 0 := by
    by_cases hmN : m < N
    · have hE : T m = failurePrefix X m := by
        ext ω
        change m < cappedTrialCount (fun i ↦ X i ω) ↔ _
        simpa [failurePrefix, hmN] using lt_cappedTrialCount_iff (fun i ↦ X i ω) m
      rw [if_pos hmN, hE]
      exact failurePrefix_mass μ X hInd hFail m hmN.le
    · have hE : T m = ∅ := by
        ext ω
        change (m < cappedTrialCount (fun i ↦ X i ω)) ↔ False
        simp [lt_cappedTrialCount_iff, hmN]
      simp [hE, hmN]
  have hMass (k : ℕ) (hk : 1 ≤ k) (hkN : k < N) :
      μ.real {ω | K ω = k} = q ^ (k - 1) * p := by
    have hE : {ω | K ω = k} = T (k - 1) \ T k := by
      ext ω
      simp only [T, mem_setOf_eq, mem_diff]
      omega
    have hsub : T k ⊆ T (k - 1) := fun _ h ↦ (Nat.sub_le _ _).trans_lt h
    have hleft : k - 1 < N := (Nat.sub_le _ _).trans_lt hkN
    have hpwr : q ^ k = q ^ (k - 1) * q := by
      conv_lhs => rw [← Nat.sub_add_cancel hk]
      rw [pow_succ]
    rw [hE, measureReal_diff hsub (hT k), hTail, hTail, if_pos hleft, if_pos hkN, hpwr]
    dsimp [q]
    ring
  have hFull : μ.real B = q ^ (N - 1) := by
    have hE : B = T (N - 1) := by
      ext ω
      change K ω = N ↔ N - 1 < K ω
      have hb := cappedTrialCount_le (fun i ↦ X i ω)
      change K ω ≤ N at hb
      omega
    rw [hE, hTail, if_pos (by omega)]
  have hEntireFailure : μ.real F = q ^ N := by
    have hE : F = failurePrefix X N := by
      ext ω
      simp only [F, failurePrefix, mem_setOf_eq]
      exact ⟨fun h i _ ↦ h i, fun h i ↦ h i i.isLt⟩
    rw [hE]
    exact failurePrefix_mass μ X hInd hFail N le_rfl
  have hConditional (hb : 0 < μ.real B) : (μ[|B]).real F = q := by
    have hsub : F ⊆ B := by
      intro ω hω
      change ∀ i, X i ω = false at hω
      change cappedTrialCount (fun i ↦ X i ω) = N
      classical
      unfold cappedTrialCount
      split_ifs with h
      · rcases h with ⟨j, hj, hs⟩
        have hf := hω ⟨j, hj⟩
        simp [hs] at hf
      · rfl
    have hRatio : (μ[|B]).real F = μ.real F / μ.real B := by
      simp only [measureReal_def, cond_apply hB, inter_eq_right.mpr hsub,
        ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
    rw [hRatio, div_eq_iff hb.ne', hEntireFailure, hFull]
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ N by omega)]
    rw [pow_succ, mul_comm]
  have hMean : (∫ ω, (K ω : ℝ) ∂μ) = (if p = 0 then (N : ℝ) else (1 - q ^ N) / p) := by
    let ν := μ.map K
    haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hK.aemeasurable
    have hCast : Measurable (fun k : ℕ ↦ (k : ℝ)) := Measurable.of_discrete
    have hv (m : ℕ) : ν {k | m < k} = ENNReal.ofReal (if m < N then q ^ m else 0) := by
      rw [Measure.map_apply hK MeasurableSet.of_discrete,
        ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
      exact congrArg ENNReal.ofReal (hTail m)
    have hNonneg : 0 ≤ q := by
      have h := hFail ⟨0, hN⟩
      rw [← h]
      exact measureReal_nonneg
    have hSum : (∫ ω, (K ω : ℝ) ∂μ) = ∑ m ∈ Finset.range N, q ^ m := by
      rw [← integral_map hK.aemeasurable hCast.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun k ↦ Nat.cast_nonneg k))
          hCast.aestronglyMeasurable]
      simp only [ENNReal.ofReal_natCast, nat_lintegral_eq_tsum_strict_tail]
      change (∑' m : ℕ, ν {k | m < k}).toReal = _
      simp only [hv]
      rw [tsum_eq_sum (s := Finset.range N), ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
      · refine Finset.sum_congr rfl fun m hm' ↦ ?_
        rw [if_pos (Finset.mem_range.mp hm'), ENNReal.toReal_ofReal (pow_nonneg hNonneg _)]
      · intro m hm'
        have hN' : ¬ m < N := fun h ↦ hm' (Finset.mem_range.mpr h)
        simp [hN']
    rw [hSum]
    by_cases h : p = 0
    · simp [h, q]
    · rw [if_neg h, eq_div_iff h]
      have he (m : ℕ) : (∑ j ∈ Finset.range m, q ^ j) * p = 1 - q ^ m := by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; dsimp [q]; ring
      exact he N
  exact ⟨hMass, hFull, hTail, hMean, hEntireFailure, hConditional⟩

/-- A positive cap bounds all the possible trial counts. -/
theorem cappedTrialCount_range {N : ℕ} (hN : 0 < N) (record : Fin N → Bool) :
    1 ≤ cappedTrialCount record ∧ cappedTrialCount record ≤ N := by
  refine ⟨?_, cappedTrialCount_le record⟩
  classical
  unfold cappedTrialCount
  split_ifs <;> omega

/-- The two success-probability endpoints and the one-trial cap in exercise 3.4. -/
theorem capped_waiting_endpoints {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ) (X : Fin N → Ω → Bool)
    (hm : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ)
    (hSuccess : ∀ i, μ.real {ω | X i ω = true} = p) :
    let K : Ω → ℕ := fun ω ↦ cappedTrialCount (fun i ↦ X i ω)
    let F := {ω | ∀ i, X i ω = false}
    let B := {ω | K ω = N}
    (p = 0 → μ.real B = 1 ∧ μ.real F = 1) ∧
      (p = 1 → μ.real {ω | K ω = 1} = 1 ∧ (0 < μ.real B ↔ N = 1) ∧
        (0 < μ.real B → (μ[|B]).real F = 0)) ∧
      (N = 1 → μ.real {ω | K ω = 1} = 1 ∧ μ.real F = 1 - p) := by
  let K : Ω → ℕ := fun ω ↦ cappedTrialCount (fun i ↦ X i ω)
  let F : Set Ω := {ω | ∀ i, X i ω = false}
  let B : Set Ω := {ω | K ω = N}
  have h := capped_waiting_law hN μ p X hm hInd hSuccess
  have hBefore (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k < N) :
      μ.real {ω | K ω = k} = (1 - p) ^ (k - 1) * p := h.1 k h₁ h₂
  have hFull : μ.real B = (1 - p) ^ (N - 1) := h.2.1
  have hFailure : μ.real F = (1 - p) ^ N := h.2.2.2.2.1
  have hCond : 0 < μ.real B → (μ[|B]).real F = 1 - p := h.2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    change μ.real B = 1 ∧ μ.real F = 1
    simp [hFull, hFailure, hp]
  · intro hp
    have hPos : 0 < μ.real B ↔ N = 1 := by
      rw [hFull, hp, sub_self]
      by_cases he : N = 1
      · simp [he]
      · have hpow : N - 1 ≠ 0 := by omega
        simp [zero_pow hpow, he]
    refine ⟨?_, hPos, fun hpB ↦ ?_⟩
    · by_cases hOne : N = 1
      · simpa [B, hOne] using hFull
      · rw [hBefore 1 le_rfl (by omega), hp]
        norm_num
    · rw [hCond hpB, hp, sub_self]
  · intro hOne
    refine ⟨?_, ?_⟩
    · simpa [B, hOne] using hFull
    · simpa [hOne] using hFailure

end MathLibrary.Probability.DiscreteDistributions
