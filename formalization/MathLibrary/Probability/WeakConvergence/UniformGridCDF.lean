import MathLibrary.Probability.WeakConvergence.CdfLimits
import MathLibrary.Probability.EventConditioning
import MathLibrary.Probability.ContinuousDistributions.UniformExamples

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace MathLibrary.Probability.WeakConvergence

open MathLibrary.Probability.ContinuousDistributions

private noncomputable def uniformGridReadout (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  ((i.val : ℝ) + 1) / ((n : ℝ) + 1)

/-- The law of the uniform grid with `n+1` distinct nonzero locations on the unit interval. -/
noncomputable def uniformGridLaw (n : ℕ) : ProbabilityMeasure ℝ := by
  let μ := (PMF.uniformOfFintype (Fin (n+1))).toMeasure
  exact ⟨μ.map (uniformGridReadout n), Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable⟩

private theorem card_fin_prefix {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter (fun i : Fin N => i.val < k)).card = k := by
  classical
  calc
    _ = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val,(Finset.mem_filter.mp hi).2⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro i hi j hj he
        exact Fin.ext (congrArg (fun x : Fin k => x.val) he)
      · intro j _
        let i : Fin N := ⟨j.val,j.isLt.trans_le hk⟩
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩,Fin.ext rfl⟩
    _ = k := by simp

private theorem grid_threshold_iff {n : ℕ} (i : Fin (n+1)) (t : ℝ) :
    uniformGridReadout n i ≤ t ↔ i.val < min (n+1) ⌊((n : ℝ)+1)*t⌋₊ := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  have hi := i.isLt
  rw [uniformGridReadout, div_le_iff₀ hn, mul_comm t]
  by_cases ht : 0 ≤ t
  · have h := (Nat.le_floor_iff (mul_nonneg hn.le ht) (n := i.val+1)).symm
    push_cast at h
    rw [h]
    omega
  · have hprod : ((n : ℝ)+1)*t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn.le (le_of_not_ge ht)
    rw [Nat.floor_of_nonpos hprod, min_eq_right (Nat.zero_le _)]
    have hleft : (0 : ℝ) < ↑i.val + 1 := by positivity
    exact ⟨fun h => (not_lt_of_ge (h.trans hprod) hleft).elim,fun h => (Nat.not_lt_zero _ h).elim⟩

/-- The actual grid CDF is the fraction of grid points not exceeding the threshold. -/
theorem uniformGridLaw_cdf_count (n : ℕ) (t : ℝ) :
    cdf (uniformGridLaw n : Measure ℝ) t =
      ((min (n+1) ⌊((n : ℝ)+1)*t⌋₊ : ℕ) : ℝ) / ((n : ℝ)+1) := by
  classical
  rw [cdf_eq_real]
  change ((PMF.uniformOfFintype (Fin (n+1))).toMeasure.map (uniformGridReadout n)).real (Iic t) = _
  rw [map_measureReal_apply Measurable.of_discrete measurableSet_Iic]
  have hs : uniformGridReadout n ⁻¹' Iic t = {i : Fin (n+1) | i.val < min (n+1) ⌊((n : ℝ)+1)*t⌋₊} :=
    Set.ext fun i => grid_threshold_iff i t
  rw [hs, uniform_real_event_of_card _ (card_fin_prefix (min_le_left _ _)), Fintype.card_fin, Nat.cast_add, Nat.cast_one]

/-- Below the support the CDF is zero, in the interior it is the rounded fraction, and at
one and above it is one. -/
theorem uniformGridLaw_cdf (n : ℕ) (t : ℝ) :
    cdf (uniformGridLaw n : Measure ℝ) t =
      if t < 0 then 0 else if t < 1 then (⌊((n : ℝ)+1)*t⌋₊ : ℝ)/((n : ℝ)+1) else 1 := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  rw [uniformGridLaw_cdf_count]
  split_ifs with ht h1
  · rw [Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn.le ht.le),
      min_eq_right (Nat.zero_le _), Nat.cast_zero, zero_div]
  · have hF : ⌊((n : ℝ)+1)*t⌋₊ ≤ n+1 := by
      apply Nat.floor_le_of_le
      push_cast
      nlinarith
    rw [min_eq_right hF]
  · have hF : n+1 ≤ ⌊((n : ℝ)+1)*t⌋₊ := by
      apply (Nat.le_floor_iff (mul_nonneg hn.le (by linarith : 0 ≤ t))).mpr
      push_cast
      nlinarith
    rw [min_eq_left hF, Nat.cast_add, Nat.cast_one, div_self hn.ne']

/-- The textbook's continuous comparison law on `[0,1]`, with endpoint choice fixed by density. -/
noncomputable def unitUniformLaw : ProbabilityMeasure ℝ := by
  let μ := ProbabilityTheory.cond (volume : Measure ℝ) (Ioo 0 1)
  refine ⟨μ,cond_isProbabilityMeasure_of_finite ?_ ?_⟩
  · rw [Real.volume_Ioo]; norm_num
  · rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top

/-- Grid rounding creates an exact one-sided error bound that is uniform over all thresholds. -/
theorem uniformGridLaw_cdf_error (n : ℕ) (t : ℝ) :
    let d := cdf (unitUniformLaw : Measure ℝ) t - cdf (uniformGridLaw n : Measure ℝ) t
    0 ≤ d ∧ d < 1 / ((n : ℝ)+1) := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  have hMesh : 0 < (1 : ℝ) / ((n : ℝ)+1) := by positivity
  change 0 ≤ cdf (ProbabilityTheory.cond (volume : Measure ℝ) (Ioo 0 1)) t - cdf (uniformGridLaw n : Measure ℝ) t ∧
    cdf (ProbabilityTheory.cond (volume : Measure ℝ) (Ioo 0 1)) t - cdf (uniformGridLaw n : Measure ℝ) t < 1 / ((n : ℝ)+1)
  simp only [uniformInterval_cdf (by norm_num : (0 : ℝ) < 1), uniformGridLaw_cdf]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [ht, ht.le, hn]
  · simpa using hMesh
  · by_cases h1 : t < 1
    · simp only [if_neg ht.not_ge, if_neg ht.not_gt, if_pos h1, sub_zero, div_one]
      have hF := Nat.floor_le (mul_nonneg hn.le ht.le)
      have hUpper := Nat.lt_floor_add_one (((n : ℝ)+1)*t)
      constructor
      · rw [sub_nonneg, div_le_iff₀ hn, mul_comm t]
        exact hF
      · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn, mul_comm t]
        linarith
    · simp [ht.not_ge, ht.not_gt, h1, hn]

/-- The empirical grid law converges to the continuous uniform law in the textbook sense. -/
theorem uniformGridLaw_cdfConverges : CdfConverges uniformGridLaw atTop unitUniformLaw := by
  intro t _
  let F := cdf (unitUniformLaw : Measure ℝ) t
  have hMesh : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hLow : Tendsto (fun n : ℕ => F - 1 / ((n : ℝ)+1)) atTop (𝓝 F) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hMesh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLow tendsto_const_nhds ?_ ?_
  · intro n
    have h := (uniformGridLaw_cdf_error n t).2
    linarith
  · exact fun n => sub_nonneg.mp (uniformGridLaw_cdf_error n t).1

end MathLibrary.Probability.WeakConvergence
