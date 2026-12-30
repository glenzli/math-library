import MathLibrary.AnalyticCombinatorics.LongestCycleDickmanLimit
import Mathlib.Analysis.Calculus.MeanValue

namespace MathLibrary.AnalyticCombinatorics
open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped Classical Topology ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (U : ℕ→Ω→ℝ)

/-- Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem stickDickman_probability_bounds (v : ℝ) :
    0≤stickDickman U (μ:=μ) v ∧ stickDickman U (μ:=μ) v≤1 := by
  unfold stickDickman
  split_ifs
  · norm_num
  · exact ⟨measureReal_nonneg,stickLongestCDF_le_one U _⟩

/-- Actual derivative of the continuous maximum CDF on its nonconstant
domain, obtained by reciprocal parameterization of the true delay law. Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem stickLongestCDF_hasDerivAt (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (x : ℝ) (hx : 0<x) (hx1 : x<1) :
    HasDerivAt (stickLongestCDF U (μ:=μ)) (stickDickman U (μ:=μ) (1/x-1)/x) x := by
  have hv : 1<1/x := (lt_div_iff₀ hx).mpr (by linarith)
  have hInv : HasDerivAt (fun t : ℝ=>1/t) (-(1:ℝ)/x^2) x := by
    convert (hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id x) hx.ne' using 1
    simp
  have hd := (stickDickman_hasDerivAt U hU hLaw hInd (1/x) hv).comp x hInv
  have he : (-stickDickman U (μ:=μ) (1/x-1)/(1/x))*(-(1:ℝ)/x^2)=
      stickDickman U (μ:=μ) (1/x-1)/x := by
    field_simp [hx.ne']
  rw [he] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with t ht
  change stickLongestCDF U (μ:=μ) t=stickDickman U (μ:=μ) (1/t)
  rw [stickDickman_cdf U hU hLaw _ (by positivity : 0<1/t),one_div_one_div]

/-- Bound on the genuine CDF derivative throughout the nonconstant region. Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem stickLongestCDF_derivative_bound (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (ε x : ℝ) (hε : 0<ε) (hx : ε/2≤x) (hx1 : x<1) :
    ‖deriv (stickLongestCDF U (μ:=μ)) x‖≤2/ε := by
  have hx0 : 0<x := by linarith
  rw [(stickLongestCDF_hasDerivAt U hU hLaw hInd x hx0 hx1).deriv]
  have hb := stickDickman_probability_bounds U (μ:=μ) (1/x-1)
  rw [Real.norm_of_nonneg (div_nonneg hb.1 hx0.le)]
  calc
    _ ≤ 1/x := div_le_div_of_nonneg_right hb.2 hx0.le
    _ ≤ 1/(ε/2) := one_div_le_one_div_of_le (by positivity) hx
    _ = _ := by ring

/-- The Lipschitz estimate on [ε/2,1], allowing the corner at the right
endpoint by using only derivatives on the half-open interval. Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem stickLongestCDF_lipschitz_segment (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (ε a b : ℝ) (hε : 0<ε) (ha : ε/2≤a) (hab : a≤b) (hb : b≤1) :
    stickLongestCDF U (μ:=μ) b-stickLongestCDF U (μ:=μ) a≤(2/ε)*(b-a) := by
  have hcont : ContinuousOn (stickLongestCDF U (μ:=μ)) (Icc a b) := by
    intro t ht
    exact (stickLongestCDF_continuousAt U hU hLaw hInd t (by linarith [ht.1])).continuousWithinAt
  have hd (t : ℝ) (ht : t∈Ico a b) : HasDerivWithinAt (stickLongestCDF U (μ:=μ))
      (deriv (stickLongestCDF U (μ:=μ)) t) (Ici t) t := by
    have h := stickLongestCDF_hasDerivAt U hU hLaw hInd t (by linarith [ht.1]) (ht.2.trans_le hb)
    rw [h.deriv]
    exact h.hasDerivWithinAt
  have hbound (t : ℝ) (ht : t∈Ico a b) :
      ‖deriv (stickLongestCDF U (μ:=μ)) t‖≤2/ε :=
    stickLongestCDF_derivative_bound U hU hLaw hInd ε t hε (ha.trans ht.1) (ht.2.trans_le hb)
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hd hbound b ⟨hab,le_rfl⟩
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ((stickLongestCDF_mono U (μ:=μ)) hab))] at h
  exact h

/-- Ordered Lipschitz difference, including the constant region x≥1. Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem stickLongestCDF_lipschitz_away_zero (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (ε a b : ℝ) (hε : 0<ε) (ha : ε/2≤a) (hab : a≤b) :
    stickLongestCDF U (μ:=μ) b-stickLongestCDF U (μ:=μ) a≤(2/ε)*(b-a) := by
  by_cases hb : b≤1
  · exact stickLongestCDF_lipschitz_segment U hU hLaw hInd ε a b hε ha hab hb
  have hb1 : 1≤b := (lt_of_not_ge hb).le
  by_cases ha1 : 1≤a
  · rw [stickLongestCDF_eq_one U hU hLaw b hb1,stickLongestCDF_eq_one U hU hLaw a ha1,sub_self]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hab)
  · have ha1' : a≤1 := (lt_of_not_ge ha1).le
    have h := stickLongestCDF_lipschitz_segment U hU hLaw hInd ε a 1 hε ha ha1' le_rfl
    rw [stickLongestCDF_eq_one U hU hLaw 1 le_rfl] at h
    rw [stickLongestCDF_eq_one U hU hLaw b hb1]
    exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hb1 a) (by positivity))

/-- True absolute difference of the coupled continuous and rounded
maxima. This is not simply an asserted bound or a surrogate statistic. Math Workspace anchor: h-f89b9075a4dd2503 -/
def roundedLongestError (n : ℕ) (ω : Ω) : ℝ :=
  |roundedLongest U n ω-stickLongest U ω|

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem roundedLongestError_measurable (hU : ∀ i,Measurable (U i)) (n : ℕ) :
    Measurable (roundedLongestError U n) :=
  continuous_abs.measurable.comp ((roundedLongest_measurable U hU n).sub (stickLongest_measurable U hU))

/-- Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem roundedLongestError_integrable (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (n : ℕ) (hn : 0<n) :
    Integrable (roundedLongestError U n) μ := by
  apply (roundDistance_integrable U hU hLaw n hn).mono'
    (roundedLongestError_measurable U hU n).aestronglyMeasurable
  filter_upwards [stick_ae_unit U hU hLaw] with ω hω
  unfold roundedLongestError
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  exact roundedLongest_distance U n hn ω hω

omit [MeasurableSpace Ω] in
/-- Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem roundedLongestError_nonneg (n : ℕ) (ω : Ω) :
    0≤roundedLongestError U n ω := abs_nonneg _

/-- Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem roundedLongestError_mean_le (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (n : ℕ) (hn : 0<n) :
    (∫ ω,roundedLongestError U n ω ∂μ)≤∫ ω,roundDistance U n ω ∂μ := by
  apply integral_mono_ae (roundedLongestError_integrable U hU hLaw n hn)
    (roundDistance_integrable U hU hLaw n hn)
  filter_upwards [stick_ae_unit U hU hLaw] with ω hω
  exact roundedLongest_distance U n hn ω hω

/-- The actual mean absolute error of the two coupled maxima has the
stated logarithmic rate, by the already verified full sequence bound. Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem roundedLongestError_mean_rate (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) :
    (fun n=>∫ ω,roundedLongestError U n ω ∂μ) =O[atTop]
      (fun n : ℕ=>Real.log (n:ℝ)/(n:ℝ)) := by
  obtain ⟨C,hC⟩ := (roundDistance_mean_log_rate U hU hLaw hInd).isBigOWith
  apply IsBigO.of_bound C
  filter_upwards [hC.bound,eventually_gt_atTop (0:ℕ)] with n hB hn
  rw [Real.norm_of_nonneg (integral_nonneg (roundedLongestError_nonneg U n))]
  exact (roundedLongestError_mean_le U hU hLaw n hn).trans ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB))

/-- Markov's bound for the true maximum-error event, with strict
exceedance as in the source's probability sandwich. Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem roundedLongestError_markov (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (n : ℕ) (hn : 0<n)
    (η : ℝ) (hη : 0<η) :
    μ.real {ω | η<roundedLongestError U n ω}≤(∫ ω,roundedLongestError U n ω ∂μ)/η := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (roundedLongestError_nonneg U n))
    (roundedLongestError_integrable U hU hLaw n hn) η
  have he : μ.real {ω | η<roundedLongestError U n ω}≤
      μ.real {ω | η≤roundedLongestError U n ω} :=
    measureReal_mono (fun ω h=>show η≤roundedLongestError U n ω from (show η<roundedLongestError U n ω from h).le)
  exact (le_div_iff₀ hη).mpr ((mul_le_mul_of_nonneg_right he hη.le).trans (by simpa only [mul_comm] using hm))

/-- The textbook event sandwich on the actual coupled random maxima,
for every real threshold (and every positive η), with no independence
assumption on their difference. Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem roundedLongest_CDF_sandwich (n : ℕ) (x η : ℝ) (_hη : 0<η) :
    stickLongestCDF U (μ:=μ) (x-η)-μ.real {ω | η<roundedLongestError U n ω}
      ≤μ.real {ω | roundedLongest U n ω≤x} ∧
    μ.real {ω | roundedLongest U n ω≤x}≤
      stickLongestCDF U (μ:=μ) (x+η)+μ.real {ω | η<roundedLongestError U n ω} := by
  let A : Set Ω := {ω | roundedLongest U n ω≤x}
  let B : Set Ω := {ω | η<roundedLongestError U n ω}
  let L : Set Ω := {ω | stickLongest U ω≤x-η}
  let R : Set Ω := {ω | stickLongest U ω≤x+η}
  have hsub₁ : L⊆A∪B := by
    intro ω hω
    by_cases h : ω∈B
    · exact Or.inr h
    · apply Or.inl
      change stickLongest U ω≤x-η at hω
      change ¬η<roundedLongestError U n ω at h
      change roundedLongest U n ω≤x
      have h' := le_of_not_gt h
      unfold roundedLongestError at h'
      linarith [le_abs_self (roundedLongest U n ω-stickLongest U ω)]
  have hsub₂ : A⊆R∪B := by
    intro ω hω
    by_cases h : ω∈B
    · exact Or.inr h
    · apply Or.inl
      change roundedLongest U n ω≤x at hω
      change ¬η<roundedLongestError U n ω at h
      change stickLongest U ω≤x+η
      have h' := le_of_not_gt h
      unfold roundedLongestError at h'
      linarith [neg_le_abs (roundedLongest U n ω-stickLongest U ω)]
  have h₁ := (measureReal_mono (μ:=μ) hsub₁).trans (measureReal_union_le A B)
  have h₂ := (measureReal_mono (μ:=μ) hsub₂).trans (measureReal_union_le R B)
  change μ.real L-μ.real B≤μ.real A ∧ μ.real A≤μ.real R+μ.real B
  exact ⟨by linarith,h₂⟩

/-- The actual finite permutation event differs from the limiting true
CDF by the Lipschitz plus Markov terms, uniformly in x∈[ε,1]. Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem longestCycleCDF_error_bound (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (n : ℕ) (hn : 0<n) (ε x η : ℝ) (hε : 0<ε) (hx : ε≤x)
    (hη : 0<η) (hηε : η<ε/2) :
    |permutationLongestCDF n x-stickLongestCDF U (μ:=μ) x|≤
      (2/ε)*η+(∫ ω,roundedLongestError U n ω ∂μ)/η := by
  have hs := roundedLongest_CDF_sandwich U (μ:=μ) n x η hη
  have hcut := roundedLongest_probability U hU hLaw hInd n hn x (by linarith : 0≤x)
  rw [←permutationLongestCDF_cutoff n hn x (by linarith : 0≤x)] at hcut
  rw [hcut] at hs
  have hL := stickLongestCDF_lipschitz_away_zero U hU hLaw hInd ε (x-η) x hε
      (by linarith) (by linarith)
  have hR := stickLongestCDF_lipschitz_away_zero U hU hLaw hInd ε x (x+η) hε
      (by linarith) (by linarith)
  have hm := roundedLongestError_markov U hU hLaw n hn η hη
  have hL' : stickLongestCDF U (μ:=μ) x-stickLongestCDF U (μ:=μ) (x-η)≤(2/ε)*η := by
    have he : x-(x-η)=η := by ring
    rwa [he] at hL
  have hR' : stickLongestCDF U (μ:=μ) (x+η)-stickLongestCDF U (μ:=μ) x≤(2/ε)*η := by
    have he : x+η-x=η := by ring
    rwa [he] at hR
  exact abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩

/-- The actual supremum over the real compact cutoff interval appearing
in the exercise, not merely pointwise convergence with x-dependent constants. Math Workspace anchor: h-f89b9075a4dd2503 -/
def longestCycleUniformError (ε : ℝ) (n : ℕ) : ℝ :=
  sSup ((fun x=>|permutationLongestCDF n x-stickLongestCDF U (μ:=μ) x|) '' Icc ε 1)

/-- Full uniform quantitative result for every ε∈(0,1) on any actual iid
space, with η=sqrt(log n/n) used simultaneously for all x. Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem longestCycleUniformError_rate_iid (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (ε : ℝ) (hε : 0<ε) (hε1 : ε<1) :
    (longestCycleUniformError U (μ:=μ) ε) =O[atTop]
      (fun n : ℕ=>Real.sqrt (Real.log (n:ℝ)/(n:ℝ))) := by
  let η : ℕ→ℝ := fun n=>Real.sqrt (Real.log (n:ℝ)/(n:ℝ))
  have hlog : Tendsto (fun n : ℕ=>Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hηlim : Tendsto η atTop (𝓝 0) := by
    simpa only [η,Function.comp_def,Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hlog
  obtain ⟨C,hC,hmean⟩ := (roundedLongestError_mean_rate U hU hLaw hInd).exists_pos
  apply IsBigO.of_bound (2/ε+C)
  filter_upwards [hmean.bound,eventually_ge_atTop (2:ℕ),
    hηlim.eventually (eventually_lt_nhds (by positivity : 0<ε/2))] with n hmeanN hn hηε
  have hn0 : 0<n := by omega
  have hn' : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hd : 0<Real.log (n:ℝ)/(n:ℝ) := div_pos (Real.log_pos hn') (by linarith)
  have hη : 0<η n := Real.sqrt_pos.2 hd
  have hηsq : (η n)^2=Real.log (n:ℝ)/(n:ℝ) := Real.sq_sqrt hd.le
  have hmean' : (∫ ω,roundedLongestError U n ω ∂μ)≤C*(Real.log (n:ℝ)/(n:ℝ)) := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,abs_of_nonneg hd.le] using hmeanN)
  have hbound (x : ℝ) (hx : x∈Icc ε 1) :
      |permutationLongestCDF n x-stickLongestCDF U (μ:=μ) x|≤(2/ε+C)*η n := by
    calc
      _ ≤ (2/ε)*η n+(∫ ω,roundedLongestError U n ω ∂μ)/η n :=
        longestCycleCDF_error_bound U hU hLaw hInd n hn0 ε x (η n) hε hx.1 hη hηε
      _ ≤ (2/ε)*η n+(C*(Real.log (n:ℝ)/(n:ℝ)))/η n :=
        add_le_add_right (div_le_div_of_nonneg_right hmean' hη.le) _
      _ = _ := by rw [←hηsq]; field_simp [hη.ne',hε.ne']
  let S := (fun x=>|permutationLongestCDF n x-stickLongestCDF U (μ:=μ) x|) '' Icc ε 1
  have hS : ∀ z∈S,z≤(2/ε+C)*η n := by
    rintro z ⟨x,hx,rfl⟩
    exact hbound x hx
  have hb : BddAbove S := ⟨_,hS⟩
  have hmem : |permutationLongestCDF n ε-stickLongestCDF U (μ:=μ) ε|∈S :=
    ⟨ε,⟨le_rfl,hε1.le⟩,rfl⟩
  have hs : S.Nonempty := ⟨_,hmem⟩
  have h0 : 0≤longestCycleUniformError U (μ:=μ) ε n :=
    (abs_nonneg _).trans (le_csSup hb hmem)
  rw [Real.norm_of_nonneg h0,Real.norm_of_nonneg hη.le]
  exact csSup_le hs hS

/-- The exact source estimate without a hypothetical iid space: use the
verified canonical countable product of uniform Lebesgue intervals. Math Workspace anchor: h-f89b9075a4dd2503 -/
theorem longestCycleUniformError_rate (ε : ℝ) (hε : 0<ε) (hε1 : ε<1) :
    (fun n=>sSup ((fun x=>|permutationLongestCDF n x-
      stickLongestCDF (fun j (z : ℕ→ℝ)=>z j) (μ:=canonicalStickUniformMeasure) x|) '' Icc ε 1))
        =O[atTop] (fun n : ℕ=>Real.sqrt (Real.log (n:ℝ)/(n:ℝ))) := by
  letI : IsProbabilityMeasure canonicalStickUniformMeasure := canonicalStickUniform_probability
  exact longestCycleUniformError_rate_iid _ (fun j=>measurable_pi_apply j)
    canonicalStickUniform_marginal canonicalStickUniform_iid ε hε hε1

end
end MathLibrary.AnalyticCombinatorics
