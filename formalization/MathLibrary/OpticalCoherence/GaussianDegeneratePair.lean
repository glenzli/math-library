import MathLibrary.OpticalCoherence.FiniteGaussianIntensityLaw

open MeasureTheory ProbabilityTheory InnerProductSpace Matrix Filter
open scoped Matrix ComplexConjugate ComplexOrder InnerProductSpace ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

section Scalar
variable {Ω H:Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {μ:Measure Ω} [IsProbabilityMeasure μ]

/-- Math Workspace anchor: h-bedfe89fd2a0af12。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem proper_field_scalar_covariance (A:Ω→H) (hA:ProperHilbertGaussian μ A) (u:H) (d:ℝ)
    (hd:(∫ p,inner ℂ u (A p)*conj (inner ℂ u (A p)) ∂μ)=(d:ℂ)) (s t:Fin 2) :
    cov[fieldScalarCoord A u s,fieldScalarCoord A u t;μ]=if s=t then d/2 else 0 := by
  obtain ⟨hrr,hri,hir,hii⟩:=proper_complex_pair_real_moments
    (field_inner_memLp hA.memLp u) (field_inner_memLp hA.memLp u) d (hA.proper u u) hd
  unfold ProbabilityTheory.covariance
  rw [field_scalar_centered hA,field_scalar_centered hA]
  simp only [sub_zero]
  fin_cases s <;> fin_cases t <;> simp [fieldScalarCoord,hrr,hri,hir,hii]

/-- Math Workspace anchor: h-bedfe89fd2a0af12。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem proper_field_scalar_gaussian (A:Ω→H) (hA:ProperHilbertGaussian μ A) (u:H) (d:ℝ)
    (hd:(∫ p,inner ℂ u (A p)*conj (inner ℂ u (A p)) ∂μ)=(d:ℂ)) (s:Fin 2) :
    Measure.map (fieldScalarCoord A u s) μ=gaussianReal 0 (modeNormalVariance d) := by
  let X:=fieldScalarCoord A u s
  have hG:HasGaussianLaw X μ:=hA.jointlyGaussian.hasGaussianLaw_eval (u,s)
  have hm:=(field_scalar_memLp hA.memLp u s).aemeasurable
  have hv:Var[X;μ]=d/2:=by
    rw [←covariance_self hm]
    simpa [X] using proper_field_scalar_covariance A hA u d hd s s
  rw [hG.isGaussian_map.eq_gaussianReal]
  change gaussianReal (∫ x:ℝ,id x ∂Measure.map X μ) (Var[id;Measure.map X μ]).toNNReal=_
  rw [integral_map hm aestronglyMeasurable_id,variance_map measurable_id.aemeasurable hm]
  change gaussianReal (∫ p,X p ∂μ) (Var[X;μ]).toNNReal=_
  rw [show (∫ p,X p ∂μ)=0 from field_scalar_centered hA u s,hv]
  rfl

/-- Math Workspace anchor: h-bedfe89fd2a0af12。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem proper_field_scalar_pair_law (A:Ω→H) (hA:ProperHilbertGaussian μ A) (u:H) (d:ℝ)
    (hd:(∫ p,inner ℂ u (A p)*conj (inner ℂ u (A p)) ∂μ)=(d:ℂ)) :
    Measure.map (fieldModePair A u) μ=modeGaussianPair d := by
  let X:=fieldScalarCoord A u 0
  let Y:=fieldScalarCoord A u 1
  have hG:HasGaussianLaw (fun p=>(X p,Y p)) μ:=
    hA.jointlyGaussian.hasGaussianLaw_prodMk (s:=(u,0)) (t:=(u,1))
  have hc:cov[X,Y;μ]=0:=by simpa [X,Y] using proper_field_scalar_covariance A hA u d hd 0 1
  have hI:=hG.indepFun_of_covariance_eq_zero hc
  have hX:=(field_scalar_memLp hA.memLp u 0).aemeasurable
  have hY:=(field_scalar_memLp hA.memLp u 1).aemeasurable
  have heq:fieldModePair A u=fun p=>(X p,Y p):=by
    funext p
    simp [fieldModePair,X,Y,fieldScalarCoord]
  rw [heq,(indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hI,
    proper_field_scalar_gaussian A hA u d hd 0,proper_field_scalar_gaussian A hA u d hd 1]
  rfl

/-- Math Workspace anchor: h-bedfe89fd2a0af12。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem proper_field_scalar_energy_law (A:Ω→H) (hA:ProperHilbertGaussian μ A) (u:H) (d:ℝ)
    (hd:(∫ p,inner ℂ u (A p)*conj (inner ℂ u (A p)) ∂μ)=(d:ℂ)) (hpos:0<d) :
    Measure.map (fieldModeEnergy A u) μ=expMeasure (1/d) := by
  have hm:AEMeasurable (fieldModePair A u) μ:=
    ((field_inner_memLp hA.memLp u).continuousLinearMap_comp Complex.reCLM).aemeasurable.prodMk
    ((field_inner_memLp hA.memLp u).continuousLinearMap_comp Complex.imCLM).aemeasurable
  rw [show fieldModeEnergy A u=modeSquaredRadius ∘ fieldModePair A u by funext p;exact fieldModeEnergy_pair A u p,
    ←AEMeasurable.map_map_of_aemeasurable mode_squared_radius_measurable.aemeasurable hm,
    proper_field_scalar_pair_law A hA u d hd]
  exact mode_energy_exponential _ hpos

end Scalar

section Finite
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]

/-- Math Workspace anchor: h-bedfe89fd2a0af12。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem finite_coordinate_exponential (A:Ω→EuclideanSpace ℂ (Fin 2))
    (hA:ProperHilbertGaussian μ A) (i:Fin 2) (d:ℝ) (hd:0<d)
    (hk:finiteRowCovariance μ A i i=(d:ℂ)) :
    Measure.map (fun p=>‖(A p).ofLp i‖^2) μ=expMeasure (1/d) := by
  let u:=EuclideanSpace.basisFun (Fin 2) ℂ i
  have hc:(∫ p,inner ℂ u (A p)*conj (inner ℂ u (A p)) ∂μ)=(d:ℂ):=by
    simp only [u,EuclideanSpace.basisFun_inner]
    calc
      _=finiteRowCovariance μ A i i:=by
        apply integral_congr_ae
        exact Eventually.of_forall fun p=>mul_comm _ _
      _=_:=hk
  have hh:=proper_field_scalar_energy_law A hA u d hc hd
  have he:fieldModeEnergy A u=fun p=>‖(A p).ofLp i‖^2:=by
    funext p
    unfold fieldModeEnergy u
    rw [EuclideanSpace.basisFun_inner]
  rwa [he] at hh

/-- Math Workspace anchor: h-bedfe89fd2a0af12。真实二维 Gaussian 的秩一退化与总强度分布。 -/
def twoResidualVector (z:ℂ) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![-conj z,1]

/-- Math Workspace anchor: h-bedfe89fd2a0af12。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem two_residual_inner (x:EuclideanSpace ℂ (Fin 2)) (z:ℂ) :
    inner ℂ (twoResidualVector z) x=x.ofLp 1-z*x.ofLp 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
  simp [twoResidualVector,sub_eq_add_neg,mul_comm,add_comm]

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-bedfe89fd2a0af12。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem two_rank_one_residual_ae (A:Ω→EuclideanSpace ℂ (Fin 2)) (hA:MemLp A 2 μ) (z:ℂ)
    (hz:‖z‖^2=4) (h0:finiteRowCovariance μ A 0 0=1) (h1:finiteRowCovariance μ A 1 1=4)
    (h01:finiteRowCovariance μ A 0 1=z) :
    ∀ᵐ p ∂μ,(A p).ofLp 1=z*(A p).ofLp 0 := by
  let K:=finiteRowCovariance μ A
  change K 0 0=1 at h0
  change K 1 1=4 at h1
  change K 0 1=z at h01
  have h10:K 1 0=conj z:=by
    rw [←h01]
    exact ((finite_row_cov_psd A hA).isHermitian.apply 1 0).symm
  let u:=twoResidualVector z
  have hv:covariance μ A u=0:=by
    change ((covariance μ A : EuclideanSpace ℂ (Fin 2)→ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) u)=0
    rw [finite_column_cov_lin A hA,Matrix.toLpLin_apply]
    ext i
    fin_cases i
    · change ∑ j:Fin 2,K j 0*u.ofLp j=0
      rw [Fin.sum_univ_two,h0,h10]
      simp [u,twoResidualVector]
    · change ∑ j:Fin 2,K j 1*u.ofLp j=0
      rw [Fin.sum_univ_two,h01,h1]
      simp only [u,twoResidualVector,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one,mul_neg]
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
      norm_num
  obtain ⟨hi,he⟩:=covariance_quadratic hA u
  rw [hv,inner_zero_right] at he
  have hzero:(∫ p,‖inner ℂ u (A p)‖^2 ∂μ)=0:=by
    apply Complex.ofReal_inj.mp
    simpa using he.symm
  have ha: (fun p=>‖inner ℂ u (A p)‖^2)=ᶠ[ae μ] 0:=
    (integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) hi).mp hzero
  filter_upwards [ha] with p hp
  change ‖inner ℂ u (A p)‖^2=0 at hp
  have hp':inner ℂ u (A p)=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
  rw [show inner ℂ u (A p)=(A p).ofLp 1-z*(A p).ofLp 0 from two_residual_inner _ _] at hp'
  exact sub_eq_zero.mp hp'

/-- Math Workspace anchor: h-bedfe89fd2a0af12。真实二维 Gaussian 的秩一退化与总强度分布。 -/
theorem finite_two_rank_one_ex02 (A:Ω→EuclideanSpace ℂ (Fin 2)) (hA:ProperHilbertGaussian μ A)
    (φ:ℝ) (h0:finiteRowCovariance μ A 0 0=1) (h1:finiteRowCovariance μ A 1 1=4)
    (h01:finiteRowCovariance μ A 0 1=2*Complex.exp ((φ:ℂ)*Complex.I)) :
    (finiteRowCovariance μ A).det=0 ∧
    (∀ t u:ℝ,0≤t→0≤u→(finiteJointLaplace μ A ![t,u]:ℂ)=1/(1+(t:ℂ)+4*(u:ℂ))) ∧
    (∀ᵐ p ∂μ,(A p).ofLp 1=2*Complex.exp ((φ:ℂ)*Complex.I)*(A p).ofLp 0) ∧
    (∀ᵐ p ∂μ,‖(A p).ofLp 1‖^2=4*‖(A p).ofLp 0‖^2) ∧
    Measure.map (fun p=>‖(A p).ofLp 0‖^2) μ=expMeasure 1 ∧
    (∀ t u:ℝ,∀ᵐ p ∂μ,t*‖(A p).ofLp 0‖^2+u*‖(A p).ofLp 1‖^2=(t+4*u)*‖(A p).ofLp 0‖^2) := by
  let z:ℂ:=2*Complex.exp ((φ:ℂ)*Complex.I)
  have hz:‖z‖^2=4:=by
    norm_num [z,Complex.norm_exp_ofReal_mul_I]
  have hc:finiteRowCovariance μ A 1 0=conj z:=by
    rw [show z=finiteRowCovariance μ A 0 1 from h01.symm]
    exact ((finite_row_cov_psd A hA.memLp).isHermitian.apply 1 0).symm
  have hdet:(finiteRowCovariance μ A).det=0:=by
    rw [Matrix.det_fin_two,h0,h1,h01,hc]
    change 1*4-z*conj z=0
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  have hr:=two_rank_one_residual_ae A hA.memLp z hz h0 h1 h01
  have hi:∀ᵐ p ∂μ,‖(A p).ofLp 1‖^2=4*‖(A p).ofLp 0‖^2:=by
    filter_upwards [hr] with p hp
    rw [hp,norm_mul,mul_pow,hz]
  refine ⟨hdet,?_,hr,hi,?_,?_⟩
  · intro t u ht hu
    have he:=finite_two_laplace_inverse A hA t u ht hu
    rw [h0,h1,hdet] at he
    have hp:=congrArg Inv.inv he
    simpa [one_div] using hp
  · simpa using finite_coordinate_exponential A hA 0 1 zero_lt_one (by simpa using h0)
  · intro t u
    filter_upwards [hi] with p hp
    rw [hp]
    ring

end Finite
end MathLibrary.OpticalCoherence
