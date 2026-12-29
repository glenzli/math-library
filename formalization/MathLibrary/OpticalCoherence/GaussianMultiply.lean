import MathLibrary.OpticalCoherence.GaussianSpectrum

open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

-- This is a scalar Gaussian multiplication identity for a random L² function.
def gaussianProductScale (s t : ℝ) := Real.sqrt (1/(1/s^2+1/t^2))

def gaussianWeightedField (s t I0 : ℝ) (p : ℝ×ℝ) : ℂ :=
  (Real.exp (-(p.2^2)/(4*t^2)) : ℝ) * gaussianCoherenceField s I0 p

theorem gaussian_product_scale_pos (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    0 < gaussianProductScale s t := by
  unfold gaussianProductScale
  positivity

theorem gaussian_product_scale_sq (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (gaussianProductScale s t)^2 = 1/(1/s^2+1/t^2) := by
  unfold gaussianProductScale
  rw [Real.sq_sqrt (by positivity)]

theorem gaussian_product_scale_inverse_sq (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    1/(gaussianProductScale s t)^2 = 1/s^2+1/t^2 := by
  rw [gaussian_product_scale_sq s t hs ht,one_div_one_div]

theorem gaussian_product_scale_lt (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    gaussianProductScale s t < s := by
  have hS := gaussian_product_scale_pos s t hs ht
  have hsq : (gaussianProductScale s t)^2 < s^2 := by
    rw [gaussian_product_scale_sq s t hs ht]
    apply (div_lt_iff₀ (by positivity : 0 < 1/s^2+1/t^2)).2
    have h : s^2*(1/s^2+1/t^2) = 1+s^2/t^2 := by field_simp [hs.ne',ht.ne']
    rw [h]
    have hp : 0 < s^2/t^2 := by positivity
    linarith
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hS.le hs.le)]

/-- Math Workspace anchor: h-c47c51635424e7d6。实际随机函数的 Gaussian 乘法恒等式。 -/
theorem gaussian_weighted_field_identity (s t I0 : ℝ) (hs : 0 < s) (ht : 0 < t) :
    gaussianWeightedField s t I0 = gaussianCoherenceField (gaussianProductScale s t) I0 := by
  funext p
  unfold gaussianWeightedField gaussianCoherenceField
  have h : -(p.2^2)/(4*t^2) + -(p.2^2)/(4*s^2) =
      -(p.2^2)/(4*(gaussianProductScale s t)^2) := by
    calc
      _ = -(p.2^2)/4 * (1/s^2+1/t^2) := by ring_nf
      _ = _ := by rw [← gaussian_product_scale_inverse_sq s t hs ht]; ring_nf
  rw [← mul_assoc,← Complex.ofReal_mul]
  congr 1
  rw [← h,Real.exp_add]
  ring_nf

/-- Math Workspace anchor: h-c47c51635424e7d6。实际加权随机函数的核及点强度。 -/
theorem gaussian_weighted_kernel_actual (s l t I0 : ℝ) (hs : 0 < s) (ht : 0 < t) (hI : 0 ≤ I0) :
    let S := gaussianProductScale s t
    let μ := gaussianCoherenceMeasure l
    let F := gaussianWeightedField s t I0
    Measurable F ∧ MemLp F 2 (μ.prod volume) ∧
      (∀ p, continuousKernel μ F p = (gaussianCoherenceKernel S l I0 p : ℂ)) ∧
      (∀ x, pointIntensity μ F x = gaussianCoherenceIntensity S I0 x) := by
  dsimp only
  rw [gaussian_weighted_field_identity s t I0 hs ht]
  let S := gaussianProductScale s t
  have hS := gaussian_product_scale_pos s t hs ht
  exact ⟨gaussian_coherence_field_measurable S I0,
    gaussian_coherence_field_memLp S l I0 hS hI,
    gaussian_coherence_kernel_exact S l I0 hI,
    fun x => gaussian_coherence_intensity_exact S l I0 x hI⟩

theorem gaussian_product_trace_ratio (s t I0 : ℝ) (hs : 0 < s) (_ht : 0 < t) (hI : 0 < I0) :
    gaussianCoherenceTrace (gaussianProductScale s t) I0 / gaussianCoherenceTrace s I0 =
      gaussianProductScale s t/s := by
  unfold gaussianCoherenceTrace
  have hpi : 0 < Real.sqrt (2*Real.pi) := by positivity
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hI.ne' hpi.ne') hs.ne') hs.ne').2
  ring_nf

theorem gaussian_product_trace_ratio_lt (s t I0 : ℝ) (hs : 0 < s) (ht : 0 < t) (hI : 0 < I0) :
    gaussianCoherenceTrace (gaussianProductScale s t) I0 / gaussianCoherenceTrace s I0 < 1 := by
  rw [gaussian_product_trace_ratio s t I0 hs ht hI,div_lt_one hs]
  exact gaussian_product_scale_lt s t hs ht

/-- Math Workspace anchor: h-c47c51635424e7d6。真实归一化最大谱份额严格增加。 -/
theorem gaussian_product_share_increases (s l t I0 : ℝ) (hs : 0 < s) (hl : 0 < l)
    (ht : 0 < t) (hI : 0 < I0) :
    gaussianModeLambda s l I0 / gaussianCoherenceTrace s I0 <
      gaussianModeLambda (gaussianProductScale s t) l I0 /
        gaussianCoherenceTrace (gaussianProductScale s t) I0 := by
  let S := gaussianProductScale s t
  have hS : 0 < S := gaussian_product_scale_pos s t hs ht
  have hlt : S < s := gaussian_product_scale_lt s t hs ht
  have hD : gaussianCoherenceD S l < gaussianCoherenceD s l := by
    unfold gaussianCoherenceD
    apply Real.sqrt_lt_sqrt (by positivity)
    have hh : 4*S^2/l^2 < 4*s^2/l^2 := by
      apply div_lt_div_of_pos_right _ (by positivity)
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hS.le (by norm_num)) (by norm_num)
    linarith
  rw [gaussian_mode_lambda_fraction s l I0 hs hl hI,gaussian_mode_lambda_fraction S l I0 hS hl hI]
  have hpos1 : 0 < 1+gaussianCoherenceD S l := by unfold gaussianCoherenceD; positivity
  have hpos2 : 0 < 1+gaussianCoherenceD s l := by unfold gaussianCoherenceD; positivity
  apply (div_lt_div_iff₀ hpos2 hpos1).2
  linarith

theorem gaussian_product_equal_scale (s : ℝ) (hs : 0 < s) :
    gaussianProductScale s s = s/Real.sqrt 2 := by
  have hS := gaussian_product_scale_pos s s hs hs
  have hs2 := gaussian_product_scale_sq s s hs hs
  have hsq : (s/Real.sqrt 2)^2 = (gaussianProductScale s s)^2 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)),hs2]
    field_simp [hs.ne']
    ring_nf
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
  · exact h.symm
  · have hp : 0 < s/Real.sqrt 2 := by positivity
    linarith

/-- Math Workspace anchor: h-c47c51635424e7d6。原题等尺度的具体解析份额与总能量。 -/
theorem gaussian_product_special_case (s I0 : ℝ) (hs : 0 < s) (hI : 0 < I0) :
    let S := gaussianProductScale s s
    gaussianModeLambda s s I0 / gaussianCoherenceTrace s I0 = 2/(1+Real.sqrt 5) ∧
    gaussianModeLambda S s I0 / gaussianCoherenceTrace S I0 = 2/(1+Real.sqrt 3) ∧
    gaussianCoherenceTrace S I0/gaussianCoherenceTrace s I0 = 1/Real.sqrt 2 := by
  dsimp only
  let S := gaussianProductScale s s
  have hS := gaussian_product_scale_pos s s hs hs
  have hD1 : gaussianCoherenceD s s = Real.sqrt 5 := by
    unfold gaussianCoherenceD
    congr 1
    field_simp [hs.ne']
    ring_nf
  have hD2 : gaussianCoherenceD S s = Real.sqrt 3 := by
    unfold gaussianCoherenceD
    congr 1
    rw [gaussian_product_scale_sq s s hs hs]
    field_simp [hs.ne']
    ring_nf
  refine ⟨?_,?_,?_⟩
  · rw [gaussian_mode_lambda_fraction s s I0 hs hs hI,hD1]
  · rw [gaussian_mode_lambda_fraction S s I0 hS hs hI,hD2]
  · rw [gaussian_product_trace_ratio s s I0 hs hs hI,gaussian_product_equal_scale s hs]
    field_simp [hs.ne']

/-- Math Workspace anchor: h-c47c51635424e7d6。源数学 Gaussian 乘法结论全体。 -/
theorem gaussian_product_source (s l t I0 : ℝ) (hs : 0 < s) (hl : 0 < l) (ht : 0 < t) (hI : 0 < I0) :
    let S := gaussianProductScale s t
    let μ := gaussianCoherenceMeasure l
    let F := gaussianWeightedField s t I0
    0 < S ∧ S < s ∧ 1/S^2 = 1/s^2+1/t^2 ∧
      (∀ p, continuousKernel μ F p = (gaussianCoherenceKernel S l I0 p : ℂ)) ∧
      (∀ x, pointIntensity μ F x = gaussianCoherenceIntensity S I0 x) ∧
      gaussianCoherenceTrace S I0 / gaussianCoherenceTrace s I0 = S/s ∧
      gaussianCoherenceTrace S I0 / gaussianCoherenceTrace s I0 < 1 ∧
      gaussianModeLambda s l I0 / gaussianCoherenceTrace s I0 <
        gaussianModeLambda S l I0 / gaussianCoherenceTrace S I0 := by
  dsimp only
  have hK := gaussian_weighted_kernel_actual s l t I0 hs ht hI.le
  exact ⟨gaussian_product_scale_pos s t hs ht, gaussian_product_scale_lt s t hs ht,
    gaussian_product_scale_inverse_sq s t hs ht,hK.2.2.1,hK.2.2.2,
    gaussian_product_trace_ratio s t I0 hs ht hI,gaussian_product_trace_ratio_lt s t I0 hs ht hI,
    gaussian_product_share_increases s l t I0 hs hl ht hI⟩


/-- Math Workspace anchor: h-c47c51635424e7d6。真实加权场协方差算子与新尺度的一致性。 -/
theorem gaussian_weighted_covariance_actual (s l t I0 : ℝ) (hs : 0 < s) (ht : 0 < t) :
    covariance (gaussianCoherenceMeasure l)
      (sectionField (volume : Measure ℝ) (gaussianWeightedField s t I0)) =
      gaussianCovariance (gaussianProductScale s t) l I0 := by
  rw [gaussian_weighted_field_identity s t I0 hs ht]
  rfl

/-- Math Workspace anchor: h-c47c51635424e7d6。实际 L² 随机场的平均平方能量比。 -/
theorem gaussian_weighted_actual_energy_ratio (s l t I0 : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hI : 0 < I0) :
    let μ := gaussianCoherenceMeasure l
    let F := gaussianWeightedField s t I0
    meanEnergy μ (sectionField (volume : Measure ℝ) F) /
      meanEnergy μ (sectionField (volume : Measure ℝ) (gaussianCoherenceField s I0)) =
      gaussianProductScale s t/s := by
  dsimp only
  rw [gaussian_weighted_field_identity s t I0 hs ht]
  have hS := gaussian_product_scale_pos s t hs ht
  rw [sectionField_meanEnergy (gaussian_coherence_field_memLp (gaussianProductScale s t) l I0 hS hI.le),
      sectionField_meanEnergy (gaussian_coherence_field_memLp s l I0 hs hI.le)]
  simp_rw [gaussian_coherence_intensity_exact _ l I0 _ hI.le]
  rw [gaussian_trace_integral (gaussianProductScale s t) I0 hS,
    gaussian_trace_integral s I0 hs]
  exact gaussian_product_trace_ratio s t I0 hs ht hI

end MathLibrary.OpticalCoherence
