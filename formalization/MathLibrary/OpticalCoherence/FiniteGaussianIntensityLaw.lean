import MathLibrary.OpticalCoherence.FiniteCubeMomentUniqueness

open MeasureTheory ProbabilityTheory InnerProductSpace Set Matrix Filter
open scoped Topology Matrix ComplexConjugate ComplexOrder
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

section Transform
variable {ι:Type*} [Fintype ι]

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
def finiteIntensityVector (x:EuclideanSpace ℂ ι) : ι→ℝ :=
  fun i=>‖x.ofLp i‖^2

omit [Fintype ι] in
/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_intensity_vector_continuous :
    Continuous (finiteIntensityVector : EuclideanSpace ℂ ι→(ι→ℝ)) := by
  apply continuous_pi
  intro i
  exact ((PiLp.continuous_apply 2 (fun _ :ι=>ℂ) i).norm.pow 2)

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
def finiteIntensityCubeVector (x:EuclideanSpace ℂ ι) : FiniteIntensityCube ι :=
  fun i=>⟨Real.exp (-finiteIntensityVector x i),⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩⟩

omit [Fintype ι] in
/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_intensity_cube_continuous :
    Continuous (finiteIntensityCubeVector : EuclideanSpace ℂ ι→FiniteIntensityCube ι) := by
  apply continuous_pi
  intro i
  exact ((Real.continuous_exp.comp ((continuous_apply i).comp finite_intensity_vector_continuous).neg).subtype_mk _)

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
def finiteCubeLog (y:FiniteIntensityCube ι) : ι→ℝ := fun i=>-Real.log (y i:ℝ)

omit [Fintype ι] in
/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_cube_log_measurable : Measurable (finiteCubeLog : FiniteIntensityCube ι→(ι→ℝ)) :=
  measurable_pi_lambda _ fun i=>(Real.measurable_log.comp (measurable_pi_apply i).subtype_coe).neg

omit [Fintype ι] in
/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_cube_log_inverse (x:EuclideanSpace ℂ ι) :
    finiteCubeLog (finiteIntensityCubeVector x)=finiteIntensityVector x := by
  funext i
  simp [finiteCubeLog,finiteIntensityCubeVector]

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_cube_monomial_laplace (a:ι→ℕ) (x:EuclideanSpace ℂ ι) :
    (∏ i,((finiteIntensityCubeVector x i: Set.Icc (0:ℝ) 1):ℝ)^a i) =
      Real.exp (-∑ i,(a i:ℝ)*finiteIntensityVector x i) := by
  rw [←Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  change (Real.exp (-finiteIntensityVector x i))^a i=Real.exp (-((a i:ℝ)*finiteIntensityVector x i))
  rw [←Real.exp_nat_mul,mul_neg]

end Transform

section Probability
variable {ι Ω Ω':Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ:Measure Ω} {ν:Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
def finiteIntensityLaw (μ:Measure Ω) (A:Ω→EuclideanSpace ℂ ι) : Measure (ι→ℝ) :=
  Measure.map (finiteIntensityVector ∘ A) μ

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
def finiteIntensityCubeLaw (μ:Measure Ω) (A:Ω→EuclideanSpace ℂ ι) : Measure (FiniteIntensityCube ι) :=
  Measure.map (finiteIntensityCubeVector ∘ A) μ

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_intensity_log_map (A:Ω→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ) :
    Measure.map finiteCubeLog (finiteIntensityCubeLaw μ A)=finiteIntensityLaw μ A := by
  unfold finiteIntensityCubeLaw finiteIntensityLaw
  rw [AEMeasurable.map_map_of_aemeasurable finite_cube_log_measurable.aemeasurable
    (finite_intensity_cube_continuous.measurable.comp_aemeasurable hA.aemeasurable)]
  congr 1
  funext p
  exact finite_cube_log_inverse (A p)

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_intensity_cube_moment (A:Ω→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ) (a:ι→ℕ) :
    (∫ y,∏ i,(y i:ℝ)^a i ∂finiteIntensityCubeLaw μ A)=finiteJointLaplace μ A (fun i=>(a i:ℝ)) := by
  have hf:(fun y:FiniteIntensityCube ι=>∏ i,(y i:ℝ)^a i)=cubeMonomial a:=by
    funext y
    exact (cube_monomial_apply a y).symm
  rw [hf]
  unfold finiteIntensityCubeLaw finiteJointLaplace
  rw [integral_map (finite_intensity_cube_continuous.measurable.comp_aemeasurable hA.aemeasurable)
    (cubeMonomial a).continuous.aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall fun p=>by
    change cubeMonomial a (finiteIntensityCubeVector (A p))=Real.exp (-∑ i,(a i:ℝ)*finiteIntensityVector (A p) i)
    rw [cube_monomial_apply]
    exact finite_cube_monomial_laplace a (A p)

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_intensity_laplace_map (A:Ω→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ) (t:ι→ℝ) :
    finiteJointLaplace μ A t=∫ y,Real.exp (-∑ i,t i*y i) ∂finiteIntensityLaw μ A := by
  unfold finiteJointLaplace finiteIntensityLaw
  have hc:Continuous (fun y:ι→ℝ=>Real.exp (-∑ i,t i*y i)):=by fun_prop
  rw [integral_map (finite_intensity_vector_continuous.measurable.comp_aemeasurable hA.aemeasurable)
    hc.aestronglyMeasurable]
  rfl

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_intensity_laplace_determine (A:Ω→EuclideanSpace ℂ ι) (B:Ω'→EuclideanSpace ℂ ι)
    (hA:MemLp A 2 μ) (hB:MemLp B 2 ν)
    (hl:∀ t:ι→ℝ,(∀ i,0≤t i)→finiteJointLaplace μ A t=finiteJointLaplace ν B t) :
    finiteIntensityLaw μ A=finiteIntensityLaw ν B := by
  letI:IsProbabilityMeasure (finiteIntensityCubeLaw μ A):=
    Measure.isProbabilityMeasure_map (finite_intensity_cube_continuous.measurable.comp_aemeasurable hA.aemeasurable)
  letI:IsProbabilityMeasure (finiteIntensityCubeLaw ν B):=
    Measure.isProbabilityMeasure_map (finite_intensity_cube_continuous.measurable.comp_aemeasurable hB.aemeasurable)
  have hc:finiteIntensityCubeLaw μ A=finiteIntensityCubeLaw ν B:=by
    apply finite_cube_moments_determine
    intro a
    rw [finite_intensity_cube_moment A hA a,finite_intensity_cube_moment B hB a]
    exact hl _ fun i=>Nat.cast_nonneg (a i)
  rw [←finite_intensity_log_map A hA,←finite_intensity_log_map B hB,hc]

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_joint_gaussian_law_iff_minors (A:Ω→EuclideanSpace ℂ ι) (B:Ω'→EuclideanSpace ℂ ι)
    (hA:ProperHilbertGaussian μ A) (hB:ProperHilbertGaussian ν B) :
    finiteIntensityLaw μ A=finiteIntensityLaw ν B ↔
      ∀ C:Finset ι,principalMinor (finiteRowCovariance μ A) C=principalMinor (finiteRowCovariance ν B) C := by
  constructor
  · intro h C
    have hl (t:ι→ℝ):finiteJointLaplace μ A t=finiteJointLaplace ν B t:=by
      rw [finite_intensity_laplace_map A hA.memLp,finite_intensity_laplace_map B hB.memLp,h]
    rw [finite_joint_laplace_minor_recovery A hA C,finite_joint_laplace_minor_recovery B hB C]
    simp_rw [hl]
  · intro hm
    apply finite_intensity_laplace_determine A B hA.memLp hB.memLp
    intro t ht
    apply Complex.ofReal_inj.mp
    have hd:principalDetPolynomial (finiteRowCovariance μ A) (fun i=>(t i:ℂ))=
        principalDetPolynomial (finiteRowCovariance ν B) (fun i=>(t i:ℂ)):=
      (principal_det_equal_iff_minors _ _).mpr hm _
    rw [finite_joint_gaussian_laplace A hA t ht,finite_joint_gaussian_laplace B hB t ht]
    exact congrArg Inv.inv hd

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_joint_gaussian_law_iff_minors_of_source (A:Ω→EuclideanSpace ℂ ι) (B:Ω'→EuclideanSpace ℂ ι)
    (hgA:HasGaussianLaw A μ) (hmA:∀ i,(∫ p,(A p).ofLp i ∂μ)=0)
    (hpA:∀ i j,(∫ p,(A p).ofLp i*(A p).ofLp j ∂μ)=0)
    (hgB:HasGaussianLaw B ν) (hmB:∀ i,(∫ p,(B p).ofLp i ∂ν)=0)
    (hpB:∀ i j,(∫ p,(B p).ofLp i*(B p).ofLp j ∂ν)=0) :
    finiteIntensityLaw μ A=finiteIntensityLaw ν B ↔
      ∀ C:Finset ι,principalMinor (finiteRowCovariance μ A) C=principalMinor (finiteRowCovariance ν B) C :=
  finite_joint_gaussian_law_iff_minors A B (finite_gaussian_source_hypotheses A hgA hmA hpA)
    (finite_gaussian_source_hypotheses B hgB hmB hpB)

end Probability
section TwoChannel
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-f7710d025923e99e。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_row_cov_mean {ι:Type*} (A:Ω→EuclideanSpace ℂ ι) (i:ι) :
    finiteRowCovariance μ A i i=((∫ p,‖(A p).ofLp i‖^2 ∂μ:ℝ):ℂ) := by
  change (∫ p,conj ((A p).ofLp i)*(A p).ofLp i ∂μ)=_
  calc
    _=∫ p,((‖(A p).ofLp i‖^2:ℝ):ℂ) ∂μ:=by
      apply integral_congr_ae
      exact Eventually.of_forall fun p=>by
        change conj ((A p).ofLp i)*(A p).ofLp i=_
        rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    _=_:=integral_ofReal

/-- Math Workspace anchor: h-f7710d025923e99e。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_two_laplace_inverse (A:Ω→EuclideanSpace ℂ (Fin 2)) (hA:ProperHilbertGaussian μ A)
    (t u:ℝ) (ht:0≤t) (hu:0≤u) :
    (finiteJointLaplace μ A ![t,u]:ℂ)⁻¹ =
      1+finiteRowCovariance μ A 0 0*(t:ℂ)+finiteRowCovariance μ A 1 1*(u:ℂ)+
        (finiteRowCovariance μ A).det*(t:ℂ)*(u:ℂ) := by
  have hw:∀ i:Fin 2,0≤(![t,u]:Fin 2→ℝ) i:=by intro i;fin_cases i <;> simp_all
  rw [finite_joint_gaussian_laplace A hA _ hw,inv_inv,Matrix.det_fin_two,Matrix.det_fin_two]
  simp [Matrix.add_apply,Matrix.mul_diagonal]
  ring

/-- Math Workspace anchor: h-f7710d025923e99e。真实有限联合强度概率 measure、主子式和精确读取。 -/
def twoSignFlip : EuclideanSpace ℂ (Fin 2)→L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (Matrix.diagonal ![(1:ℂ),-1]))

/-- Math Workspace anchor: h-f7710d025923e99e。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem two_sign_flip_coord (x:EuclideanSpace ℂ (Fin 2)) (i:Fin 2) :
    (twoSignFlip x).ofLp i=(![(1:ℂ),-1]:Fin 2→ℂ) i*x.ofLp i := by
  change ((Matrix.toLpLin 2 2 (Matrix.diagonal ![(1:ℂ),-1])) x).ofLp i=_
  rw [Matrix.toLpLin_apply]
  exact Matrix.mulVec_diagonal (![(1:ℂ),-1]:Fin 2→ℂ) x.ofLp i

/-- Math Workspace anchor: h-f7710d025923e99e。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem two_sign_flip_intensity (x:EuclideanSpace ℂ (Fin 2)) :
    finiteIntensityVector (twoSignFlip x)=finiteIntensityVector x := by
  funext i
  unfold finiteIntensityVector
  rw [two_sign_flip_coord]
  fin_cases i <;> simp

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-f7710d025923e99e。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem two_sign_flip_edge (A:Ω→EuclideanSpace ℂ (Fin 2)) :
    finiteRowCovariance μ (fun p=>twoSignFlip (A p)) 0 1 = -finiteRowCovariance μ A 0 1 := by
  change (∫ p,conj ((twoSignFlip (A p)).ofLp 0)*(twoSignFlip (A p)).ofLp 1 ∂μ)=_
  simp only [two_sign_flip_coord,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,neg_one_mul,mul_neg,integral_neg]
  rfl

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-f7710d025923e99e。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem two_sign_flip_laplace (A:Ω→EuclideanSpace ℂ (Fin 2)) (t:Fin 2→ℝ) :
    finiteJointLaplace μ (fun p=>twoSignFlip (A p)) t=finiteJointLaplace μ A t := by
  unfold finiteJointLaplace
  apply integral_congr_ae
  exact Eventually.of_forall fun p=>by
    change Real.exp (-∑ i,t i*finiteIntensityVector (twoSignFlip (A p)) i)=
      Real.exp (-∑ i,t i*finiteIntensityVector (A p) i)
    rw [two_sign_flip_intensity]

set_option maxHeartbeats 600000 in
/-- Math Workspace anchor: h-f7710d025923e99e。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_two_readings_ex03 (A:Ω→EuclideanSpace ℂ (Fin 2)) (hA:ProperHilbertGaussian μ A)
    (h10:(finiteJointLaplace μ A ![1,0]:ℂ)⁻¹=3)
    (h01:(finiteJointLaplace μ A ![0,1]:ℂ)⁻¹=4)
    (h11:(finiteJointLaplace μ A ![1,1]:ℂ)⁻¹=9)
    (h00:(finiteJointLaplace μ A ![0,0]:ℂ)⁻¹=1) :
    (∫ p,‖(A p).ofLp 0‖^2 ∂μ)=2 ∧ (∫ p,‖(A p).ofLp 1‖^2 ∂μ)=3 ∧
    (finiteRowCovariance μ A).det=3 ∧ ‖finiteRowCovariance μ A 0 1‖=Real.sqrt 3 ∧
    ‖finiteRowCovariance μ A 0 1‖/Real.sqrt ((∫ p,‖(A p).ofLp 0‖^2 ∂μ)*(∫ p,‖(A p).ofLp 1‖^2 ∂μ))=1/Real.sqrt 2 ∧
    (∃ B:Ω→EuclideanSpace ℂ (Fin 2),ProperHilbertGaussian μ B ∧
      (∀ t,finiteJointLaplace μ B t=finiteJointLaplace μ A t) ∧
      finiteRowCovariance μ B 0 1≠finiteRowCovariance μ A 0 1) := by
  let K:=finiteRowCovariance μ A
  rw [finite_two_laplace_inverse A hA 1 0 (by norm_num) (by norm_num)] at h10
  rw [finite_two_laplace_inverse A hA 0 1 (by norm_num) (by norm_num)] at h01
  rw [finite_two_laplace_inverse A hA 1 1 (by norm_num) (by norm_num)] at h11
  rw [finite_two_laplace_inverse A hA 0 0 (by norm_num) (by norm_num)] at h00
  have k0:K 0 0=2:=by push_cast at h10;linear_combination h10
  have k1:K 1 1=3:=by push_cast at h01;linear_combination h01
  have kd:K.det=3:=by
    push_cast at h10 h01 h11 h00
    linear_combination h11-h10-h01+h00
  have hm0:(∫ p,‖(A p).ofLp 0‖^2 ∂μ)=2:=by
    apply Complex.ofReal_inj.mp
    rw [←finite_row_cov_mean A 0];exact k0
  have hm1:(∫ p,‖(A p).ofLp 1‖^2 ∂μ)=3:=by
    apply Complex.ofReal_inj.mp
    rw [←finite_row_cov_mean A 1];exact k1
  have hsym:K 1 0=conj (K 0 1):=((finite_row_cov_psd A hA.memLp).isHermitian.apply 1 0).symm
  have hs:‖K 0 1‖^2=3:=by
    have he:=kd
    rw [Matrix.det_fin_two,k0,k1,hsym,Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
    have hr:=congrArg Complex.re he
    simp only [Complex.sub_re,Complex.ofReal_re] at hr
    norm_num at hr
    linarith
  have hn:‖K 0 1‖=Real.sqrt 3:= (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hs)
  have hr:‖K 0 1‖/Real.sqrt ((∫ p,‖(A p).ofLp 0‖^2 ∂μ)*(∫ p,‖(A p).ofLp 1‖^2 ∂μ))=1/Real.sqrt 2:=by
    rw [hm0,hm1,hn,mul_comm,Real.sqrt_mul (by norm_num : 0≤(3:ℝ))]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3),Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
  refine ⟨hm0,hm1,kd,hn,hr,fun p=>twoSignFlip (A p),proper_gaussian_linear_map hA twoSignFlip,?_,?_⟩
  · exact two_sign_flip_laplace A
  · rw [two_sign_flip_edge]
    intro he
    have hz:K 0 1=0:=by
      change -K 0 1=K 0 1 at he
      linear_combination -he/2
    rw [hz,norm_zero] at hs
    norm_num at hs

end TwoChannel

end MathLibrary.OpticalCoherence
