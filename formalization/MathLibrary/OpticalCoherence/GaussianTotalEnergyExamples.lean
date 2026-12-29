import MathLibrary.OpticalCoherence.GaussianDegeneratePair

open MeasureTheory ProbabilityTheory InnerProductSpace Matrix Filter
open scoped Matrix ComplexConjugate ComplexOrder InnerProductSpace ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
def totalExampleK1 : Matrix (Fin 2) (Fin 2) ℂ := !![3,0;0,1]
/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
def totalExampleK2 : Matrix (Fin 2) (Fin 2) ℂ := !![2,1;1,2]
/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
def totalExampleQ : ℂ := ((1/Real.sqrt 2:ℝ):ℂ)
/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
def totalExampleU : Matrix (Fin 2) (Fin 2) ℂ := !![totalExampleQ,totalExampleQ;totalExampleQ,-totalExampleQ]

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem total_example_q_sq : totalExampleQ*totalExampleQ=(1/2:ℂ) := by
  have hs:Real.sqrt 2*Real.sqrt 2=2:=Real.mul_self_sqrt (by norm_num)
  have hn:Real.sqrt 2≠0:=Real.sqrt_ne_zero'.mpr (by norm_num)
  unfold totalExampleQ
  rw [←Complex.ofReal_mul]
  have he:(1/Real.sqrt 2)*(1/Real.sqrt 2)=1/2 := by
    field_simp
    nlinarith
  rw [he];norm_num

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem total_example_U_hermitian : totalExampleUᴴ=totalExampleU := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [totalExampleU,totalExampleQ]

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem total_example_U_unitary : totalExampleU*totalExampleUᴴ=1 ∧ totalExampleUᴴ*totalExampleU=1 := by
  rw [total_example_U_hermitian]
  have he:totalExampleU*totalExampleU=1:=by
    unfold totalExampleU
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [total_example_q_sq]
  exact ⟨he,he⟩

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem total_example_spectrum :
    totalExampleK1=Matrix.diagonal ![(3:ℂ),1] ∧
      totalExampleK2=totalExampleU*totalExampleK1*totalExampleUᴴ := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [totalExampleK1]
  · have he:totalExampleK2*totalExampleU=totalExampleU*totalExampleK1:=by
      unfold totalExampleK2 totalExampleK1 totalExampleU
      rw [Matrix.mul_fin_two,Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    calc
      _=totalExampleK2*(totalExampleU*totalExampleUᴴ):=by rw [total_example_U_unitary.1,mul_one]
      _=_:=by rw [←Matrix.mul_assoc,he]

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem total_example_det : totalExampleK1.det=3 ∧ totalExampleK2.det=3 := by
  norm_num [totalExampleK1,totalExampleK2,Matrix.det_fin_two]

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
def normAsOneCoordinate {ι:Type*} [Fintype ι] (x:EuclideanSpace ℂ ι) : EuclideanSpace ℂ (Fin 1) :=
  WithLp.toLp 2 (fun _=>(‖x‖:ℂ))

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem norm_as_one_continuous {ι:Type*} [Fintype ι] :
    Continuous (normAsOneCoordinate : EuclideanSpace ℂ ι→EuclideanSpace ℂ (Fin 1)) := by
  apply (PiLp.continuous_toLp 2 (fun _ :Fin 1=>ℂ)).comp
  apply continuous_pi
  intro i
  exact Complex.continuous_ofReal.comp continuous_norm

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem norm_as_one_norm {ι:Type*} [Fintype ι] (x:EuclideanSpace ℂ ι) :
    ‖normAsOneCoordinate x‖=‖x‖ := by
  have he:‖normAsOneCoordinate x‖^2=‖x‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_one]
    simp [normAsOneCoordinate]
  nlinarith [norm_nonneg (normAsOneCoordinate x),norm_nonneg x]

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem norm_as_one_memLp {ι Ω:Type*} [Fintype ι] [MeasurableSpace Ω] {μ:Measure Ω}
    (A:Ω→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ) : MemLp (normAsOneCoordinate ∘ A) 2 μ :=
  hA.of_le (norm_as_one_continuous.comp_aestronglyMeasurable hA.aestronglyMeasurable)
    (Eventually.of_forall fun p=>le_of_eq (norm_as_one_norm (A p)))

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
def totalEnergyLaw {ι Ω:Type*} [Fintype ι] [MeasurableSpace Ω] (μ:Measure Ω) (A:Ω→EuclideanSpace ℂ ι) : Measure ℝ :=
  Measure.map (fun p=>∑ i,‖(A p).ofLp i‖^2) μ

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem total_energy_map_one {ι Ω:Type*} [Fintype ι] [MeasurableSpace Ω] {μ:Measure Ω}
    (A:Ω→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ) :
    Measure.map (fun y:Fin 1→ℝ=>y 0) (finiteIntensityLaw μ (normAsOneCoordinate ∘ A))=totalEnergyLaw μ A := by
  unfold finiteIntensityLaw totalEnergyLaw
  have hf:AEMeasurable (finiteIntensityVector ∘ normAsOneCoordinate ∘ A) μ:=
    finite_intensity_vector_continuous.measurable.comp_aemeasurable
      (norm_as_one_continuous.measurable.comp_aemeasurable hA.aemeasurable)
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable hf]
  congr 1
  funext p
  change ‖(normAsOneCoordinate (A p)).ofLp 0‖^2=∑ i,‖(A p).ofLp i‖^2
  rw [←EuclideanSpace.norm_sq_eq]
  simp [normAsOneCoordinate]

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem total_energy_laplace_determine {ι Ω Ω':Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ:Measure Ω} {ν:Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A:Ω→EuclideanSpace ℂ ι) (B:Ω'→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ) (hB:MemLp B 2 ν)
    (hl:∀ t:ℝ,0≤t→(∫ p,Real.exp (-t*‖A p‖^2) ∂μ)=∫ p,Real.exp (-t*‖B p‖^2) ∂ν) :
    totalEnergyLaw μ A=totalEnergyLaw ν B := by
  have he:finiteIntensityLaw μ (normAsOneCoordinate ∘ A)=finiteIntensityLaw ν (normAsOneCoordinate ∘ B):=by
    apply finite_intensity_laplace_determine _ _ (norm_as_one_memLp A hA) (norm_as_one_memLp B hB)
    intro t ht
    unfold finiteJointLaplace
    simp only [Fin.sum_univ_one,Function.comp_apply,normAsOneCoordinate,WithLp.ofLp_toLp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),←neg_mul]
    exact hl (t 0) (ht 0)
  rw [←total_energy_map_one A hA,←total_energy_map_one B hB,he]

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem finite_two_equal_weights_norm (Ω:Type*) [MeasurableSpace Ω] {μ:Measure Ω}
    (A:Ω→EuclideanSpace ℂ (Fin 2)) (t:ℝ) :
    finiteJointLaplace μ A ![t,t]=∫ p,Real.exp (-t*‖A p‖^2) ∂μ := by
  unfold finiteJointLaplace
  apply integral_congr_ae
  exact Eventually.of_forall fun p=>by
    change Real.exp (-∑ i:Fin 2,(![t,t]:Fin 2→ℝ) i*‖(A p).ofLp i‖^2)=Real.exp (-t*‖A p‖^2)
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
    congr 1
    simp
    ring

/-- Math Workspace anchor: h-c0521057bd9cddc8。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem finite_two_total_energy_ex04 {Ω Ω':Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ:Measure Ω} {ν:Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A:Ω→EuclideanSpace ℂ (Fin 2)) (B:Ω'→EuclideanSpace ℂ (Fin 2))
    (hA:ProperHilbertGaussian μ A) (hB:ProperHilbertGaussian ν B)
    (hKA:finiteRowCovariance μ A=totalExampleK1) (hKB:finiteRowCovariance ν B=totalExampleK2) :
    totalEnergyLaw μ A=totalEnergyLaw ν B ∧
    (∀ t:ℝ,0≤t→(finiteJointLaplace μ A ![t,t]:ℂ)=((1+3*(t:ℂ))*(1+(t:ℂ)))⁻¹ ∧
                  (finiteJointLaplace ν B ![t,t]:ℂ)=((1+3*(t:ℂ))*(1+(t:ℂ)))⁻¹) ∧
    (∫ p,‖(A p).ofLp 0‖^2 ∂μ)=3 ∧ (∫ p,‖(B p).ofLp 0‖^2 ∂ν)=2 ∧
    finiteIntensityLaw μ A≠finiteIntensityLaw ν B := by
  have hl(t:ℝ) (ht:0≤t):
      (finiteJointLaplace μ A ![t,t]:ℂ)=((1+3*(t:ℂ))*(1+(t:ℂ)))⁻¹ ∧
      (finiteJointLaplace ν B ![t,t]:ℂ)=((1+3*(t:ℂ))*(1+(t:ℂ)))⁻¹ := by
    have ha:=finite_two_laplace_inverse A hA t t ht ht
    have hb:=finite_two_laplace_inverse B hB t t ht ht
    rw [hKA,total_example_det.1] at ha
    rw [hKB,total_example_det.2] at hb
    have heA:(finiteJointLaplace μ A ![t,t]:ℂ)⁻¹=(1+3*(t:ℂ))*(1+(t:ℂ)):=by
      rw [ha]
      simp [totalExampleK1]
      ring
    have heB:(finiteJointLaplace ν B ![t,t]:ℂ)⁻¹=(1+3*(t:ℂ))*(1+(t:ℂ)):=by
      rw [hb]
      simp [totalExampleK2]
      ring
    exact ⟨by rw [←heA,inv_inv],by rw [←heB,inv_inv]⟩
  refine ⟨?_,hl,?_,?_,?_⟩
  · apply total_energy_laplace_determine A B hA.memLp hB.memLp
    intro t ht
    rw [←finite_two_equal_weights_norm Ω A t,←finite_two_equal_weights_norm Ω' B t]
    exact Complex.ofReal_inj.mp ((hl t ht).1.trans (hl t ht).2.symm)
  · apply Complex.ofReal_inj.mp
    rw [←finite_row_cov_mean A 0,hKA]
    norm_num [totalExampleK1]
  · apply Complex.ofReal_inj.mp
    rw [←finite_row_cov_mean B 0,hKB]
    norm_num [totalExampleK2]
  · intro h
    have hp:=(finite_joint_gaussian_law_iff_minors A B hA hB).mp h ({0}:Finset (Fin 2))
    rw [principal_minor_singleton,principal_minor_singleton,hKA,hKB] at hp
    norm_num [totalExampleK1,totalExampleK2] at hp

end MathLibrary.OpticalCoherence
