import MathLibrary.OpticalCoherence.HilbertGaussianModes
import MathLibrary.OpticalCoherence.PrincipalMinorExtraction

open MeasureTheory ProbabilityTheory InnerProductSpace Matrix Filter
open scoped ComplexConjugate InnerProductSpace Matrix ComplexOrder
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem proper_gaussian_linear_map {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {H G:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {A:Ω→H} (hA:ProperHilbertGaussian μ A) (U:H→L[ℂ] G) :
    ProperHilbertGaussian μ (fun x=>U (A x)) where
  memLp:=hA.memLp.continuousLinearMap_comp U
  centered:=by rw [U.integral_comp_comm (hA.memLp.integrable (by norm_num)),hA.centered,map_zero]
  jointlyGaussian:=by
    apply (hA.jointlyGaussian.comp_right (fun q:G×Fin 2=>(U.adjoint q.1,q.2))).congr
    intro q
    exact Eventually.of_forall fun p=>by
      simp only [Function.comp_apply,fieldScalarCoord,ContinuousLinearMap.adjoint_inner_left]
  proper:=by
    intro u v
    simpa only [←ContinuousLinearMap.adjoint_inner_left] using hA.proper (U.adjoint u) (U.adjoint v)

section Finite
variable {ι Ω:Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {μ:Measure Ω}

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
def finiteRealScalarCLM (q:EuclideanSpace ℂ ι×Fin 2) : EuclideanSpace ℂ ι→L[ℝ] ℝ := by
  let L:EuclideanSpace ℂ ι→L[ℝ] ℂ :=
    { toFun:=fun x=>inner ℂ q.1 x
      map_add':=fun x y=>inner_add_right _ _ _
      map_smul':=fun c x=>by
        change inner ℂ q.1 (c • x)=c • inner ℂ q.1 x
        have hx:c • x=(c:ℂ) • x:=by ext i;rfl
        rw [hx,inner_smul_right]
        rfl
      cont:=(innerSL ℂ q.1).continuous }
  exact if q.2=0 then Complex.reCLM.comp L else Complex.imCLM.comp L

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_gaussian_source_hypotheses (A:Ω→EuclideanSpace ℂ ι) (hg:HasGaussianLaw A μ)
    (hm:∀ i,(∫ p,(A p).ofLp i ∂μ)=0)
    (hp:∀ i j,(∫ p,(A p).ofLp i*(A p).ofLp j ∂μ)=0) :
    ProperHilbertGaussian μ A := by
  letI : IsProbabilityMeasure μ := hg.isProbabilityMeasure
  have hA:MemLp A 2 μ:=hg.memLp_two
  have hc(i:ι):MemLp (fun p=>(A p).ofLp i) 2 μ:=by
    simpa only [EuclideanSpace.basisFun_inner] using field_inner_memLp hA (EuclideanSpace.basisFun ι ℂ i)
  refine ⟨hA,?_,?_,?_⟩
  · ext i
    change (∫ p,A p ∂μ).ofLp i=0
    rw [←EuclideanSpace.basisFun_inner]
    change innerSL ℂ (EuclideanSpace.basisFun ι ℂ i) (∫ p,A p ∂μ)=0
    rw [←(innerSL ℂ (EuclideanSpace.basisFun ι ℂ i)).integral_comp_comm (hA.integrable (by norm_num))]
    change (∫ p,inner ℂ (EuclideanSpace.basisFun ι ℂ i) (A p) ∂μ)=0
    simpa only [EuclideanSpace.basisFun_inner] using hm i
  · constructor
    intro I
    let L:EuclideanSpace ℂ ι→L[ℝ] (I→ℝ):=ContinuousLinearMap.pi fun i:I=>finiteRealScalarCLM i
    convert hg.map_fun L using 1
    funext p q
    simp only [Finset.restrict,L,ContinuousLinearMap.pi_apply,finiteRealScalarCLM,fieldScalarCoord]
    by_cases h:q.val.2=0 <;> simp [h]
  · intro u v
    have hi (x y:EuclideanSpace ℂ ι) : inner ℂ x y=∑ i,conj (x.ofLp i)*y.ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    let f (i j:ι) (p:Ω) := conj (u.ofLp i)*conj (v.ofLp j)*((A p).ofLp i*(A p).ofLp j)
    have hf(i j:ι):Integrable (f i j) μ:= (hc i |>.integrable_mul (hc j)).const_mul _
    calc
      _=∫ p,∑ i,∑ j,f i j p ∂μ:=by
        apply integral_congr_ae
        refine Eventually.of_forall fun p=>?_
        change inner ℂ u (A p)*inner ℂ v (A p)=∑ i,∑ j,f i j p
        rw [hi,hi,Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp [f];ring
      _=∑ i,∫ p,∑ j,f i j p ∂μ:=integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hf i j))
      _=∑ i,∑ j,∫ p,f i j p ∂μ:=Finset.sum_congr rfl fun i _=>integral_finset_sum _ (fun j _=>hf i j)
      _=0:=by
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro j _
        calc
          _=(conj (u.ofLp i)*conj (v.ofLp j))*(∫ p,(A p).ofLp i*(A p).ofLp j ∂μ):=
            integral_const_mul _ _
          _=0:=by rw [hp i j,mul_zero]

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
def finiteRowCovariance (μ:Measure Ω) (A:Ω→EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j=>∫ p,conj ((A p).ofLp i)*(A p).ofLp j ∂μ

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
def finiteColumnCovariance (μ:Measure Ω) (A:Ω→EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  (finiteRowCovariance μ A)ᵀ

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
def finiteWeightRoot (t:ι→ℝ) : Matrix ι ι ℂ := Matrix.diagonal (fun i=>(Real.sqrt (t i):ℂ))

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
def finiteWeightedMap (t:ι→ℝ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap ((Matrix.toLpLin 2 2) (finiteWeightRoot t))

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
def finiteWeightedField (t:ι→ℝ) (A:Ω→EuclideanSpace ℂ ι) : Ω→EuclideanSpace ℂ ι :=
  fun p=>finiteWeightedMap t (A p)

omit [MeasurableSpace Ω] in
/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_weighted_coord (t:ι→ℝ) (A:Ω→EuclideanSpace ℂ ι) (p:Ω) (i:ι) :
    (finiteWeightedField t A p).ofLp i=(Real.sqrt (t i):ℂ)*(A p).ofLp i := by
  change (((Matrix.toLpLin 2 2) (finiteWeightRoot t)) (A p)).ofLp i=_
  rw [Matrix.toLpLin_apply]
  exact Matrix.mulVec_diagonal _ _ _

omit [MeasurableSpace Ω] in
/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_weighted_energy (t:ι→ℝ) (ht:∀ i,0≤t i) (A:Ω→EuclideanSpace ℂ ι) (p:Ω) :
    ‖finiteWeightedField t A p‖^2=∑ i,t i*‖(A p).ofLp i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [finite_weighted_coord,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (ht i)]

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_weighted_row_cov (t:ι→ℝ) (A:Ω→EuclideanSpace ℂ ι) :
    finiteRowCovariance μ (finiteWeightedField t A)=finiteWeightRoot t*finiteRowCovariance μ A*finiteWeightRoot t := by
  ext i j
  simp only [finiteRowCovariance,Matrix.of_apply,finiteWeightRoot,Matrix.mul_diagonal,Matrix.diagonal_mul,
    finite_weighted_coord,map_mul,Complex.conj_ofReal]
  calc
    _=∫ p,(Real.sqrt (t i):ℂ)*(conj ((A p).ofLp i)*(A p).ofLp j)*(Real.sqrt (t j):ℂ) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p=>by ring
    _=_ := by
      let f : Ω→ℂ := fun p=>conj ((A p).ofLp i)*(A p).ofLp j
      change (∫ p,(Real.sqrt (t i):ℂ)*f p*(Real.sqrt (t j):ℂ) ∂μ)=_
      calc
        _ = (∫ p,(Real.sqrt (t i):ℂ)*f p ∂μ)*(Real.sqrt (t j):ℂ) :=
          integral_mul_const (μ:=μ) (Real.sqrt (t j):ℂ) (fun p=>(Real.sqrt (t i):ℂ)*f p)
        _ = _ := congrArg (fun z=>z*(Real.sqrt (t j):ℂ)) (integral_const_mul (μ:=μ) (Real.sqrt (t i):ℂ) f)

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_row_cov_eq_inner (A:Ω→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ) (i j:ι) :
    finiteRowCovariance μ A i j =
      inner ℂ (EuclideanSpace.basisFun ι ℂ j) (covariance μ A (EuclideanSpace.basisFun ι ℂ i)) := by
  rw [covariance_weak_form hA]
  change (∫ p,conj ((A p).ofLp i)*(A p).ofLp j ∂μ)=_
  apply integral_congr_ae
  exact Eventually.of_forall fun p=>by
    change conj ((A p).ofLp i)*(A p).ofLp j=inner ℂ (EuclideanSpace.basisFun ι ℂ j) (A p)*inner ℂ (A p) (EuclideanSpace.basisFun ι ℂ i)
    rw [←inner_conj_symm (A p) (EuclideanSpace.basisFun ι ℂ i),
      EuclideanSpace.basisFun_inner,EuclideanSpace.basisFun_inner,mul_comm]

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_column_cov_hermitian (A:Ω→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ) :
    (finiteColumnCovariance μ A).IsHermitian:=by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [finiteColumnCovariance,Matrix.transpose_apply,finite_row_cov_eq_inner A hA]
  change conj (inner ℂ (EuclideanSpace.basisFun ι ℂ j) (covariance μ A (EuclideanSpace.basisFun ι ℂ i)))=_
  rw [inner_conj_symm]
  exact covariance_symmetric hA _ _

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_column_cov_lin (A:Ω→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ) :
    (covariance μ A:EuclideanSpace ℂ ι→ₗ[ℂ] EuclideanSpace ℂ ι)=
      (Matrix.toLpLin 2 2) (finiteColumnCovariance μ A) := by
  let b:=EuclideanSpace.basisFun ι ℂ
  apply LinearMap.ext_on b.toBasis.span_eq
  rintro x ⟨j,rfl⟩
  ext i
  change (covariance μ A (b j)).ofLp i=(((Matrix.toLpLin 2 2) (finiteColumnCovariance μ A)) (b j)).ofLp i
  rw [←EuclideanSpace.basisFun_inner,←finite_row_cov_eq_inner A hA,Matrix.toLpLin_apply]
  have hb:(b j).ofLp=Pi.single j (1:ℂ):=by
    funext k
    simp [b,EuclideanSpace.basisFun_apply,Pi.single_apply]
  rw [hb]
  simp [Matrix.mulVec_single,finiteColumnCovariance]

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_column_cov_psd (A:Ω→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ) :
    (finiteColumnCovariance μ A).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨finite_column_cov_hermitian A hA,?_⟩
  intro x
  let y : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have hq := (covariance_quadratic hA y).2
  have hl:=congrArg (fun L : EuclideanSpace ℂ ι→ₗ[ℂ] EuclideanSpace ℂ ι => L y)
    (finite_column_cov_lin A hA)
  change covariance μ A y=(Matrix.toLpLin 2 2 (finiteColumnCovariance μ A)) y at hl
  rw [Matrix.toLpLin_apply] at hl
  rw [hl] at hq
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hq
  rw [dotProduct_comm] at hq
  change star x ⬝ᵥ (finiteColumnCovariance μ A)*ᵥx = _ at hq
  rw [hq,Complex.nonneg_iff]
  exact ⟨integral_nonneg (fun _=>sq_nonneg _),rfl⟩

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_row_cov_psd (A:Ω→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ) :
    (finiteRowCovariance μ A).PosSemidef := by
  simpa [finiteColumnCovariance] using (finite_column_cov_psd A hA).transpose

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_weight_root_sq (t:ι→ℝ) (ht:∀ i,0≤t i) :
    finiteWeightRoot t*finiteWeightRoot t=Matrix.diagonal (fun i=>(t i:ℂ)) := by
  rw [finiteWeightRoot,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [←Complex.ofReal_mul,Real.mul_self_sqrt (ht i)]

end Finite
end MathLibrary.OpticalCoherence
