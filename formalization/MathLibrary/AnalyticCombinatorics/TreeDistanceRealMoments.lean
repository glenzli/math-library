import MathLibrary.AnalyticCombinatorics.TreeDistanceRayleigh
import Mathlib.MeasureTheory.Integral.Gamma

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter MeasureTheory Set
open scoped Classical Topology ENNReal
noncomputable section
attribute [local instance] pruferFintype

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
def normalizedDistanceRealMoment (n : ℕ) (r : ℝ) : ℝ :=
  if hn : 2≤n then realUniformTreeMean n (fun T =>
    normalizedTreeDistance n (distanceFirstLabel n hn) (distanceSecondLabel n hn) T^r) else 0

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem normalizedDistanceRealMoment_actual (n : ℕ) (r : ℝ) (hn : 2≤n) (a b : Fin n) (hab : a≠b) :
    normalizedDistanceRealMoment n r=realUniformTreeMean n (fun T => normalizedTreeDistance n a b T^r) := by
  obtain ⟨e,ha,hb⟩ := degreePair_relabel_exists (distanceLabels_ne n hn) hab
  rw [normalizedDistanceRealMoment,dif_pos hn,realUniformTreeMean,realUniformTreeMean]
  congr 1
  apply Fintype.sum_equiv (labelledTree_relabel e)
  intro T
  simp only [normalizedTreeDistance]
  rw [←ha,←hb,actualTreeDistance_relabel]

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem real_rpow_tail_integrable (r : ℝ) (hr : 0<r) {y : ℝ} (hy : 0≤y) :
    Integrable (fun x : ℝ => r*x^(r-1)*(if x<y then 1 else 0)) (volume.restrict (Ioi 0)) := by
  let f := fun x : ℝ => r*x^(r-1)
  have hi : IntegrableOn (fun x : ℝ => x^(r-1)) (Ioo 0 y) volume := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=y) (r:=r-1) (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hy).1 h
  have hif : Integrable (Set.indicator (Ioo 0 y) f) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact hi.const_mul r
  apply hif.restrict.congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  have hx0 : 0<x := hx
  by_cases h : x<y
  · simp [f,h,not_le.mpr hx0]
  · simp [f,h]

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem real_rpow_tail_integral (r : ℝ) (hr : 0<r) {y : ℝ} (hy : 0≤y) :
    (∫ x in Ioi (0:ℝ), r*x^(r-1)*(if x<y then 1 else 0))=y^r := by
  let f := fun x : ℝ => r*x^(r-1)
  have hh : (fun x : ℝ => r*x^(r-1)*(if x<y then 1 else 0))=(Iio y).indicator f := by
    funext x
    by_cases h : x<y <;> simp [f,h,Set.indicator]
  rw [hh,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
  have he : Iio y ∩ Ioi 0=Ioo 0 y := by ext x; simp [and_comm]
  rw [he,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hy]
  unfold f
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1<r-1)),
    sub_add_cancel,Real.zero_rpow hr.ne',sub_zero]
  field_simp

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem normalizedDistanceRealMoment_layer_cake (n : ℕ) (r : ℝ) (hr : 0<r) :
    normalizedDistanceRealMoment n r=∫ x in Ioi (0:ℝ), r*x^(r-1)*normalizedDistanceTail n x := by
  by_cases hn : 2≤n
  · rw [normalizedDistanceRealMoment,dif_pos hn,realUniformTreeMean]
    let f := fun (T : LabelledTree (Fin n)) (x : ℝ) =>
      r*x^(r-1)*(if x<normalizedTreeDistance n (distanceFirstLabel n hn)
        (distanceSecondLabel n hn) T then 1 else 0)
    have he : (fun x : ℝ => r*x^(r-1)*normalizedDistanceTail n x)=
        (fun x : ℝ => (∑ T,f T x)/(labelledTreeCount n:ℝ)) := by
      funext x
      rw [normalizedDistanceTail_sum n hn,←mul_div_assoc,mul_sum]
    rw [he,integral_div,integral_finset_sum univ (fun T _ =>
      real_rpow_tail_integrable r hr (normalizedTreeDistance_nonneg n _ _ T))]
    congr 1
    apply sum_congr rfl
    intro T hT
    exact (real_rpow_tail_integral r hr (normalizedTreeDistance_nonneg n _ _ T)).symm
  · simp [normalizedDistanceRealMoment,normalizedDistanceTail,hn]

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem normalizedDistanceRealMoment_integrand_measurable (n : ℕ) (r : ℝ) :
    AEStronglyMeasurable (fun x : ℝ => r*x^(r-1)*normalizedDistanceTail n x)
      (volume.restrict (Ioi 0)) := by
  have hp : ContinuousOn (fun x : ℝ => x^(r-1)) (Ioi 0) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (show 0<x from hx))
  have htail : Measurable (normalizedDistanceTail n) := by
    simpa using normalizedDistanceMoment_integrand_measurable n 0
  exact ((hp.aestronglyMeasurable measurableSet_Ioi).const_mul r).mul htail.aestronglyMeasurable

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem rayleighRealMoment_integrable (r : ℝ) (hr : 0<r) :
    Integrable (fun x : ℝ => r*x^(r-1)*Real.exp (-x^2/2)) (volume.restrict (Ioi 0)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=2) (s:=r-1) (b:=1/2)
    (by linarith : -1<r-1) (by norm_num) (by norm_num)
  have he : (fun x : ℝ => x^(r-1)*Real.exp (-(1/2)*x^(2:ℝ)))=
      (fun x : ℝ => x^(r-1)*Real.exp (-x^2/2)) := by
    funext x
    rw [Real.rpow_two]
    congr 2
    ring
  rw [he] at h
  convert h.const_mul r using 1
  ext x
  ring

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem normalizedDistanceRealMoment_tendsto_integral (r : ℝ) (hr : 0<r) :
    Tendsto (fun n : ℕ => normalizedDistanceRealMoment n r) atTop
      (𝓝 (∫ x in Ioi (0:ℝ), r*x^(r-1)*Real.exp (-x^2/2))) := by
  simp_rw [normalizedDistanceRealMoment_layer_cake _ r hr]
  let bound := fun x : ℝ => Real.exp 1*(r*x^(r-1)*Real.exp (-x^2/2))
  apply tendsto_integral_of_dominated_convergence bound
  · exact fun n => normalizedDistanceRealMoment_integrand_measurable n r
  · exact (rayleighRealMoment_integrable r hr).const_mul _
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hx0 : 0<x := hx
    have hpow := Real.rpow_nonneg hx0.le (r-1)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hr.le hpow) (normalizedDistanceTail_nonneg n x))]
    dsimp [bound]
    calc
      _ ≤ r*x^(r-1)*(Real.exp 1*Real.exp (-x^2/2)) :=
        mul_le_mul_of_nonneg_left (normalizedDistanceTail_gaussian_bound n x hx0.le) (mul_nonneg hr.le hpow)
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact (normalizedDistanceTail_tendsto x (le_of_lt hx)).const_mul _

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem rayleighRealMoment_gamma (r : ℝ) (hr : 0<r) :
    (∫ x in Ioi (0:ℝ), r*x^(r-1)*Real.exp (-x^2/2))=
      2^(r/2)*Real.Gamma (1+r/2) := by
  have he : (fun x : ℝ => r*x^(r-1)*Real.exp (-x^2/2))=
      (fun x : ℝ => r*(x^(r-1)*Real.exp (-(1/2)*x^(2:ℝ)))) := by
    funext x
    rw [Real.rpow_two]
    rw [←mul_assoc,show -(1/2:ℝ)*x^2= -x^2/2 by ring]
  rw [he,integral_const_mul,integral_rpow_mul_exp_neg_mul_rpow
    (p:=2) (q:=r-1) (b:=1/2) (by norm_num) (by linarith) (by norm_num),
    sub_add_cancel,add_comm 1,Real.Gamma_add_one (by positivity : r/2≠0)]
  rw [show -r/(2:ℝ)= -(r/2) by ring,show (1/2:ℝ)=2⁻¹ by norm_num,
    Real.inv_rpow (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),inv_inv]
  ring

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem normalizedDistanceRealMoment_gamma_limit (r : ℝ) (hr : 0<r) :
    Tendsto (fun n : ℕ => normalizedDistanceRealMoment n r) atTop (𝓝 (2^(r/2)*Real.Gamma (1+r/2))) := by
  have h := normalizedDistanceRealMoment_tendsto_integral r hr
  rw [rayleighRealMoment_gamma r hr] at h
  exact h

/- A genuine finite uniform counterexample: one exceptionally large value among n+1 equally
   likely labels has constant positive r-th moment, although its mass vanishes and its law
   converges to the point mass at zero. -/
/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
def rareMomentVariable (n : ℕ) (r : ℝ) (i : Fin (n+1)) : ℝ :=
  if i=0 then ((n+1:ℕ):ℝ)^(1/r) else 0

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
def rareMomentCDF (n : ℕ) (r x : ℝ) : ℝ :=
  (∑ i : Fin (n+1), if rareMomentVariable n r i≤x then 1 else 0)/((n+1:ℕ):ℝ)

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
def rareMomentRealMean (n : ℕ) (r : ℝ) : ℝ :=
  (∑ i : Fin (n+1), (rareMomentVariable n r i)^r)/((n+1:ℕ):ℝ)

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem rareMomentVariable_nonnegative (n : ℕ) (r : ℝ) (i : Fin (n+1)) : 0≤rareMomentVariable n r i := by
  unfold rareMomentVariable
  split <;> positivity

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem rareMomentRealMean_one (n : ℕ) (r : ℝ) (hr : 0<r) :
    rareMomentRealMean n r=1 := by
  unfold rareMomentRealMean
  rw [Fintype.sum_eq_single (0 : Fin (n+1)) (fun i hi => by simp [rareMomentVariable,hi,Real.zero_rpow hr.ne'])]
  simp only [rareMomentVariable,if_true]
  rw [←Real.rpow_mul (by positivity : 0≤((n+1:ℕ):ℝ)),one_div,inv_mul_cancel₀ hr.ne']
  rw [Real.rpow_one,div_self (by positivity)]

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem rareMomentCDF_negative (n : ℕ) (r x : ℝ) (hx : x<0) :
    rareMomentCDF n r x=0 := by
  unfold rareMomentCDF
  have he (i : Fin (n+1)) : ¬rareMomentVariable n r i≤x :=
    not_le.mpr (hx.trans_le (rareMomentVariable_nonnegative n r i))
  simp [he]

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem rareMomentCDF_nonnegative (n : ℕ) (r x : ℝ) (hx : 0≤x) :
    rareMomentCDF n r x=
      1 - (if x<((n+1:ℕ):ℝ)^(1/r) then 1 else 0)/((n+1:ℕ):ℝ) := by
  unfold rareMomentCDF
  have he (i : Fin (n+1)) :
      (if rareMomentVariable n r i≤x then (1:ℝ) else 0) =
        1-(if i=0 ∧ x<((n+1:ℕ):ℝ)^(1/r) then 1 else 0) := by
    by_cases hi : i=0
    · subst i
      rw [rareMomentVariable,if_pos rfl]
      by_cases h : x<((n+1:ℕ):ℝ)^(1/r)
      · rw [if_neg (not_le.mpr h),if_pos ⟨rfl,h⟩]; norm_num
      · rw [if_pos (le_of_not_gt h),if_neg (fun hh => h hh.2)]; norm_num
    · simp [rareMomentVariable,hi,hx]
  simp_rw [he,sum_sub_distrib]
  have hsum :
      (∑ i : Fin (n+1), if i=0 ∧ x<((n+1:ℕ):ℝ)^(1/r) then (1:ℝ) else 0)=
      if x<((n+1:ℕ):ℝ)^(1/r) then 1 else 0 := by
    rw [Fintype.sum_eq_single (0 : Fin (n+1)) (fun i hi => by simp [hi])]
    simp
  rw [hsum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_div]
  have hn0 : ((n+1:ℕ):ℝ)≠0 := by positivity
  rw [div_self hn0]

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem rareMomentCDF_tendsto_zero_law (r x : ℝ) :
    Tendsto (fun n : ℕ => rareMomentCDF n r x) atTop (𝓝 (if x<0 then 0 else 1)) := by
  by_cases hx : x<0
  · rw [if_pos hx]
    simp_rw [rareMomentCDF_negative _ r x hx]
    exact tendsto_const_nhds
  · rw [if_neg hx]
    have htop : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop := by
      exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hi : Tendsto (fun n : ℕ => (((n+1:ℕ):ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp htop
    have hsmall : Tendsto (fun n : ℕ =>
      (if x<((n+1:ℕ):ℝ)^(1/r) then (1:ℝ) else 0)/((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
      apply squeeze_zero _ _ hi
      · intro n
        split <;> positivity
      · intro n
        split
        · rw [one_div]
        · rw [zero_div]
          positivity
    simp_rw [rareMomentCDF_nonnegative _ r x (le_of_not_gt hx)]
    simpa using tendsto_const_nhds.sub hsmall

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem rareMoment_does_not_converge_to_zero (r : ℝ) (hr : 0<r) :
    ¬Tendsto (fun n : ℕ => rareMomentRealMean n r) atTop (𝓝 0) := by
  intro h
  simp_rw [rareMomentRealMean_one _ r hr] at h
  have hone : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have he := tendsto_nhds_unique hone h
  norm_num at he


/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem rareMoment_dirac_cdf (x : ℝ) :
    ProbabilityTheory.cdf (Measure.dirac (0:ℝ)) x=(if x<0 then 0 else 1) := by
  rw [ProbabilityTheory.cdf_eq_real,Measure.real,Measure.dirac_apply]
  by_cases hx : x<0
  · simp [hx,not_le.mpr hx]
  · simp [hx,le_of_not_gt hx]

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem rareMomentCDF_tendsto_dirac (r x : ℝ) :
    Tendsto (fun n : ℕ => rareMomentCDF n r x) atTop (𝓝 (ProbabilityTheory.cdf (Measure.dirac (0:ℝ)) x)) := by
  rw [rareMoment_dirac_cdf]
  exact rareMomentCDF_tendsto_zero_law r x

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem rareMoment_dirac_moment_zero (r : ℝ) (hr : 0<r) :
    (∫ x : ℝ, x^r ∂Measure.dirac 0)=0 := by
  rw [integral_dirac,Real.zero_rpow hr.ne']

/-- Math Workspace anchor: h-594a6b6fb319fc1a -/
theorem rareMoment_not_moment_convergence_to_dirac (r : ℝ) (hr : 0<r) :
    ¬Tendsto (fun n : ℕ => rareMomentRealMean n r) atTop
      (𝓝 (∫ x : ℝ, x^r ∂Measure.dirac 0)) := by
  rw [rareMoment_dirac_moment_zero r hr]
  exact rareMoment_does_not_converge_to_zero r hr

end
end MathLibrary.AnalyticCombinatorics
