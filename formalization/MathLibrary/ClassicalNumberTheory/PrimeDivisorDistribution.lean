import MathLibrary.ClassicalNumberTheory.PrimeDivisorSampling
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Empirical laws and distribution functions for the uniform integer sample -/

namespace MathLibrary.ClassicalNumberTheory

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

noncomputable section

private def uniformNatPMF (N : ℕ) : PMF ℕ :=
  PMF.uniformOfFinset (Finset.Ioc 0 (max 1 N)) ⟨1, Finset.mem_Ioc.mpr ⟨by decide, le_max_left _ _⟩⟩

/-- The law of a real statistic on the uniform integer sample.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
def uniformNatLaw (N : ℕ) (f : ℕ → ℝ) : ProbabilityMeasure ℝ :=
  ⟨(uniformNatPMF N).toMeasure.map f,
    Measure.isProbabilityMeasure_map (Measurable.of_discrete : Measurable f).aemeasurable⟩

/-- Integration against the empirical law agrees with the arithmetic mean for a nonempty sample.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
theorem uniformNatLaw_integral {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) (g : ℝ → ℝ)
    (hg : Measurable g) :
    (∫ x, g x ∂((uniformNatLaw N f : ProbabilityMeasure ℝ) : Measure ℝ)) =
      uniformNatMean N (fun n => g (f n)) := by
  classical
  have hf : Measurable f := Measurable.of_discrete
  let P := uniformNatPMF N
  change (∫ x, g x ∂P.toMeasure.map f) = _
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable, ← PMF.restrict_toMeasure_support P]
  have hsupport : P.support = (Finset.Ioc 0 N : Set ℕ) := by
    simp [P, uniformNatPMF, max_eq_right (Nat.succ_le_of_lt hN)]
  rw [hsupport, setIntegral_finset _ IntegrableOn.finset, uniformNatMean_eq_sum_div]
  simp only [MeasureTheory.measureReal_def, smul_eq_mul]
  have hmass (n : ℕ) (hn : n ∈ Finset.Ioc 0 N) : (P.toMeasure {n}).toReal = (N : ℝ)⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    simp [P, uniformNatPMF, max_eq_right (Nat.succ_le_of_lt hN), hn]
  calc
    _ = ∑ n ∈ Finset.Ioc 0 N, (N : ℝ)⁻¹ * g (f n) :=
      Finset.sum_congr rfl fun n hn => by rw [hmass n hn]
    _ = _ := by rw [← Finset.mul_sum, div_eq_inv_mul]

/-- All finite moments of the empirical law exist.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
theorem uniformNatLaw_memLp (N : ℕ) (f : ℕ → ℝ) (p : ℝ≥0∞) :
    MemLp id p ((uniformNatLaw N f : ProbabilityMeasure ℝ) : Measure ℝ) := by
  let P := uniformNatPMF N
  have hf : Measurable f := Measurable.of_discrete
  change MemLp id p (P.toMeasure.map f)
  rw [memLp_map_measure_iff (by fun_prop) hf.aemeasurable]
  let C := ∑ n ∈ Finset.Ioc 0 (max 1 N), ‖f n‖
  apply MemLp.of_bound hf.aestronglyMeasurable C
  have hsupport : ∀ᵐ n ∂P.toMeasure, n ∈ P.support := by
    rw [← PMF.restrict_toMeasure_support P]
    exact ae_restrict_mem P.support_countable.measurableSet
  filter_upwards [hsupport] with n hn
  have hn' : n ∈ Finset.Ioc 0 (max 1 N) := by simpa [P, uniformNatPMF] using hn
  exact Finset.single_le_sum (fun i _ => norm_nonneg (f i)) hn'

/-- The empirical cumulative distribution function is the sampled event proportion.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
theorem uniformNatLaw_Iic {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) (x : ℝ) :
    ((uniformNatLaw N f : ProbabilityMeasure ℝ) : Measure ℝ).real (Set.Iic x) =
      uniformNatProportion N (fun n => f n ≤ x) := by
  classical
  change ((uniformNatPMF N).toMeasure.map f).real (Set.Iic x) = _
  rw [measureReal_def, Measure.map_apply (Measurable.of_discrete : Measurable f) measurableSet_Iic]
  rw [uniformNatPMF, PMF.toMeasure_uniformOfFinset_apply]
  · simp [uniformNatProportion, max_eq_right (Nat.succ_le_of_lt hN), Set.mem_preimage, Set.mem_Iic]
  · exact (Measurable.of_discrete : Measurable f) measurableSet_Iic

/-- The cumulative distribution function of the standard normal probability measure.
Math Workspace anchor: h-029aa39082eca996 -/
def standardNormalCDF : ℝ → ℝ := cdf (gaussianReal 0 1)

private theorem standardNormal_noAtoms : NoAtoms (gaussianReal 0 1) :=
  noAtoms_gaussianReal (by norm_num)

/-- The standard normal cumulative distribution function is continuous.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
theorem continuous_standardNormalCDF : Continuous standardNormalCDF := by
  let μ := gaussianReal 0 1
  letI : NoAtoms μ := standardNormal_noAtoms
  let F := cdf μ
  change Continuous (F : ℝ → ℝ)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [F.mono.continuousAt_iff_leftLim_eq_rightLim, F.rightLim_eq]
  have h₀ : F.measure {x} = 0 := by
    change (cdf μ).measure {x} = _
    rw [measure_cdf, measure_singleton]
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h₀
  exact (F.mono.leftLim_le le_rfl).antisymm (sub_nonpos.mp h₀)

/-- Reflection of the standard normal measure reflects its cumulative distribution function.
Math Workspace anchor: h-6521e71348a24f5b -/
theorem standardNormalCDF_neg (x : ℝ) : standardNormalCDF (-x) = 1 - standardNormalCDF x := by
  let μ := gaussianReal 0 1
  letI : NoAtoms μ := standardNormal_noAtoms
  have hm : μ.map (fun u : ℝ => -u) = μ := by simp [μ, gaussianReal_map_neg]
  have hs : (fun u : ℝ => -u) ⁻¹' (Set.Iic (-x)) = Set.Ici x := by
    ext u
    simp
  change cdf μ (-x) = 1 - cdf μ x
  have hleft : μ.real (Set.Iic (-x)) = μ.real (Set.Ici x) := by
    simp only [measureReal_def]
    conv_lhs => rw [← hm, Measure.map_apply (by fun_prop) measurableSet_Iic, hs]
  have hI : μ.real (Set.Ici x) = μ.real (Set.Ioi x) := by
    simp only [measureReal_def]
    rw [← Set.Ioi_union_left, measure_union (Set.disjoint_singleton_right.mpr (by simp))
      (MeasurableSet.singleton _), measure_singleton, add_zero]
  rw [cdf_eq_real, cdf_eq_real, hleft, hI, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]

/-- Weak convergence to the standard normal law implies convergence at every real threshold.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
theorem uniformNatProportion_tendsto_of_normalLaw (f : ℕ → ℕ → ℝ)
    (h : Tendsto (fun N => uniformNatLaw N (f N)) atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))) (x : ℝ) :
    Tendsto (fun N => uniformNatProportion N (fun n => f N n ≤ x)) atTop
      (𝓝 (standardNormalCDF x)) := by
  letI : NoAtoms (gaussianReal 0 1) := standardNormal_noAtoms
  have hbd : (gaussianReal 0 1) (frontier (Set.Iic x)) = 0 := by
    rw [frontier_Iic, measure_singleton]
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hbd
  have ht' := (ENNReal.continuousAt_toReal (measure_ne_top (gaussianReal 0 1) (Set.Iic x))).tendsto.comp ht
  rw [show ((gaussianReal 0 1) (Set.Iic x)).toReal = standardNormalCDF x by
    rw [standardNormalCDF, cdf_eq_real, measureReal_def]] at ht'
  exact ht'.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun N hN => uniformNatLaw_Iic hN (f N) x)

private theorem uniformNatProportion_Ioc (N : ℕ) (f : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    uniformNatProportion N (fun n => a < f n ∧ f n ≤ b) =
      uniformNatProportion N (fun n => f n ≤ b) - uniformNatProportion N (fun n => f n ≤ a) := by
  classical
  simp only [uniformNatProportion_eq_mean, ← UniformNatMean.sub]
  refine UniformNatMean.congr fun n _ => ?_
  by_cases ha : f n ≤ a <;> by_cases hb : f n ≤ b
  · simp [ha, hb, not_lt_of_ge ha]
  · exact (hb (ha.trans hab)).elim
  · simp [ha, hb, lt_of_not_ge ha]
  · simp [ha, hb]

/-- If the location of a sampled statistic changes by a quantity tending to zero in probability,
its limiting distribution function is preserved at every point of continuity.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
theorem uniformNatProportion_tendsto_of_small_perturbation {f g : ℕ → ℕ → ℝ} {F : ℝ → ℝ}
    (hc : Continuous F)
    (hf : ∀ x : ℝ, Tendsto (fun N => uniformNatProportion N (fun n => f N n ≤ x)) atTop (𝓝 (F x)))
    (hg : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N => uniformNatProportion N (fun n => δ < |g N n - f N n|)) atTop (𝓝 0))
    (x : ℝ) :
    Tendsto (fun N => uniformNatProportion N (fun n => g N n ≤ x)) atTop (𝓝 (F x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hF⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) (ε / 3) (by positivity)
  let η := δ / 2
  have hη : 0 < η := by positivity
  have hb₁ : |F (x - η) - F x| < ε / 3 := by
    rw [← Real.dist_eq]
    apply hF
    rw [Real.dist_eq]
    simpa [abs_neg, abs_of_pos hη] using (show η < δ by dsimp [η]; linarith)
  have hb₂ : |F (x + η) - F x| < ε / 3 := by
    rw [← Real.dist_eq]
    apply hF
    rw [Real.dist_eq]
    simpa [abs_of_pos hη] using (show η < δ by dsimp [η]; linarith)
  filter_upwards [Metric.tendsto_nhds.mp (hf (x - η)) (ε / 3) (by positivity),
    Metric.tendsto_nhds.mp (hf (x + η)) (ε / 3) (by positivity),
    Metric.tendsto_nhds.mp (hg η hη) (ε / 3) (by positivity)] with N hN₁ hN₂ hN₃
  have hl : uniformNatProportion N (fun n => f N n ≤ x - η) ≤
      uniformNatProportion N (fun n => g N n ≤ x) +
        uniformNatProportion N (fun n => η < |g N n - f N n|) := by
    apply uniformNatProportion_le_add
    intro n _ hn
    by_cases he : |g N n - f N n| ≤ η
    · exact Or.inl (by linarith [(abs_le.mp he).2])
    · exact Or.inr (lt_of_not_ge he)
  have hu : uniformNatProportion N (fun n => g N n ≤ x) ≤
      uniformNatProportion N (fun n => f N n ≤ x + η) +
        uniformNatProportion N (fun n => η < |g N n - f N n|) := by
    apply uniformNatProportion_le_add
    intro n _ hn
    by_cases he : |g N n - f N n| ≤ η
    · exact Or.inl (by linarith [(abs_le.mp he).1])
    · exact Or.inr (lt_of_not_ge he)
  simp only [Real.dist_eq, abs_lt, sub_zero] at hN₁ hN₂ hN₃ ⊢
  exact ⟨by linarith [hN₁.1, hN₃.2, (abs_lt.mp hb₁).1],
    by linarith [hN₂.2, hN₃.2, (abs_lt.mp hb₂).2]⟩

/-- An individual endpoint has vanishing mass when the limiting CDF is continuous.
Math Workspace anchor: h-6521e71348a24f5b -/
theorem uniformNatProportion_singleton_tendsto {f : ℕ → ℕ → ℝ} {F : ℝ → ℝ}
    (hc : Continuous F)
    (hf : ∀ x : ℝ, Tendsto (fun N => uniformNatProportion N (fun n => f N n ≤ x)) atTop (𝓝 (F x)))
    (x : ℝ) :
    Tendsto (fun N => uniformNatProportion N (fun n => f N n = x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hF⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) (ε / 2) (by positivity)
  let η := δ / 2
  have hη : 0 < η := by positivity
  have hdist : dist (x - η) x < δ := by
    rw [Real.dist_eq]
    simpa [abs_neg, abs_of_pos hη] using (show η < δ by dsimp [η]; linarith)
  have hlim : F x - F (x - η) < ε / 2 := by
    have h := hF hdist
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1]
  have ht := (hf x).sub (hf (x - η))
  filter_upwards [ht.eventually (gt_mem_nhds (show F x - F (x - η) < ε by linarith))]
    with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (uniformNatProportion_nonneg N _)]
  have h : uniformNatProportion N (fun n => f N n = x) ≤
      uniformNatProportion N (fun n => x - η < f N n ∧ f N n ≤ x) := by
    exact uniformNatProportion_mono fun n _ hn => by
      rw [hn]
      exact ⟨by linarith, le_rfl⟩
  exact (h.trans_eq (uniformNatProportion_Ioc N (f N) (by linarith))).trans_lt hN

/-- Half-open intervals have limiting probability equal to the difference of the CDF values.
Math Workspace anchor: h-d7cb30ad703ccf70 -/
theorem uniformNatProportion_Ioc_tendsto {f : ℕ → ℕ → ℝ} {F : ℝ → ℝ}
    (hf : ∀ x : ℝ, Tendsto (fun N => uniformNatProportion N (fun n => f N n ≤ x)) atTop (𝓝 (F x)))
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N => uniformNatProportion N (fun n => a < f N n ∧ f N n ≤ b))
      atTop (𝓝 (F b - F a)) := by
  simpa only [uniformNatProportion_Ioc _ _ hab] using (hf b).sub (hf a)

private theorem uniformNatProportion_Icc (N : ℕ) (f : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    uniformNatProportion N (fun n => a ≤ f n ∧ f n ≤ b) =
      uniformNatProportion N (fun n => a < f n ∧ f n ≤ b) +
        uniformNatProportion N (fun n => f n = a) := by
  classical
  simp only [uniformNatProportion_eq_mean, ← UniformNatMean.add]
  refine UniformNatMean.congr fun n _ => ?_
  rcases lt_trichotomy (f n) a with h | h | h
  · simp [h.ne, not_le_of_gt h, not_lt_of_gt h]
  · simp [h, hab]
  · simp [h, h.le, h.ne']

/-- Closing both ends does not change the limiting probability for a continuous CDF.
Math Workspace anchor: h-6521e71348a24f5b -/
theorem uniformNatProportion_Icc_tendsto {f : ℕ → ℕ → ℝ} {F : ℝ → ℝ}
    (hc : Continuous F)
    (hf : ∀ x : ℝ, Tendsto (fun N => uniformNatProportion N (fun n => f N n ≤ x)) atTop (𝓝 (F x)))
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N => uniformNatProportion N (fun n => a ≤ f N n ∧ f N n ≤ b))
      atTop (𝓝 (F b - F a)) := by
  simpa only [uniformNatProportion_Icc _ _ hab, add_zero] using
    (uniformNatProportion_Ioc_tendsto hf hab).add (uniformNatProportion_singleton_tendsto hc hf a)

private theorem uniformNatProportion_Ioo (N : ℕ) (f : ℕ → ℝ) {a b : ℝ} (hab : a < b) :
    uniformNatProportion N (fun n => a < f n ∧ f n < b) =
      uniformNatProportion N (fun n => a < f n ∧ f n ≤ b) -
        uniformNatProportion N (fun n => f n = b) := by
  classical
  simp only [uniformNatProportion_eq_mean, ← UniformNatMean.sub]
  refine UniformNatMean.congr fun n _ => ?_
  rcases lt_trichotomy (f n) b with h | h | h
  · simp [h, h.ne, h.le]
  · simp [h, hab]
  · simp [not_lt_of_gt h, not_le_of_gt h, h.ne']

/-- Opening both ends also leaves the limiting interval probability unchanged.
Math Workspace anchor: h-6521e71348a24f5b -/
theorem uniformNatProportion_Ioo_tendsto {f : ℕ → ℕ → ℝ} {F : ℝ → ℝ}
    (hc : Continuous F)
    (hf : ∀ x : ℝ, Tendsto (fun N => uniformNatProportion N (fun n => f N n ≤ x)) atTop (𝓝 (F x)))
    {a b : ℝ} (hab : a < b) :
    Tendsto (fun N => uniformNatProportion N (fun n => a < f N n ∧ f N n < b))
      atTop (𝓝 (F b - F a)) := by
  simpa only [uniformNatProportion_Ioo _ _ hab, sub_zero] using
    (uniformNatProportion_Ioc_tendsto hf hab.le).sub (uniformNatProportion_singleton_tendsto hc hf b)

end

end MathLibrary.ClassicalNumberTheory
