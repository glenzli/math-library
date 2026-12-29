import MathLibrary.OpticalCoherence.GaussianTotalEnergyExamples

open MeasureTheory ProbabilityTheory InnerProductSpace Matrix Filter
open scoped Matrix ComplexConjugate ComplexOrder InnerProductSpace ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

section Finite
variable {Ω ι:Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable {μ:Measure Ω} [IsProbabilityMeasure μ]

/-- Math Workspace anchor: h-e2a4f4fef9023a5c。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
def gaussianCoordinateMean (μ:Measure Ω) (A:Ω→EuclideanSpace ℂ ι) (i:ι) : ℝ :=
  ∫ p,‖(A p).ofLp i‖^2 ∂μ

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-e2a4f4fef9023a5c。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem gaussian_coordinate_mean_nonneg (A:Ω→EuclideanSpace ℂ ι) (i:ι) :
    0≤gaussianCoordinateMean μ A i:=integral_nonneg fun _=>sq_nonneg _

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-e2a4f4fef9023a5c。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem gaussian_coordinate_positive_law (A:Ω→EuclideanSpace ℂ ι) (hA:ProperHilbertGaussian μ A)
    (i:ι) (hd:0<gaussianCoordinateMean μ A i) :
    Measure.map (fun p=>‖(A p).ofLp i‖^2) μ=expMeasure (1/gaussianCoordinateMean μ A i) := by
  let u:=EuclideanSpace.basisFun ι ℂ i
  have hc:(∫ p,inner ℂ u (A p)*conj (inner ℂ u (A p)) ∂μ)=(gaussianCoordinateMean μ A i:ℂ):=by
    simp only [u,EuclideanSpace.basisFun_inner]
    calc
      _=finiteRowCovariance μ A i i:=by
        apply integral_congr_ae
        exact Eventually.of_forall fun p=>mul_comm _ _
      _=_:=finite_row_cov_mean A i
  have he:fieldModeEnergy A u=fun p=>‖(A p).ofLp i‖^2:=by
    funext p
    unfold fieldModeEnergy u
    rw [EuclideanSpace.basisFun_inner]
  rw [←he]
  exact proper_field_scalar_energy_law A hA u _ hc hd

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-e2a4f4fef9023a5c。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem gaussian_coordinate_zero_ae (A:Ω→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ)
    (i:ι) (hd:gaussianCoordinateMean μ A i=0) :
    (fun p=>‖(A p).ofLp i‖^2)=ᶠ[ae μ] 0 := by
  have hi := (covariance_quadratic hA (EuclideanSpace.basisFun ι ℂ i)).1
  simp only [EuclideanSpace.basisFun_inner] at hi
  exact (integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) hi).mp hd

/-- Math Workspace anchor: h-e2a4f4fef9023a5c。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem gaussian_diagonal_independent (A:Ω→EuclideanSpace ℂ ι) (hA:ProperHilbertGaussian μ A)
    (hd:∀ i j,i≠j→finiteRowCovariance μ A i j=0) :
    iIndepFun (fun i p=>‖(A p).ofLp i‖^2) μ := by
  let b:=(EuclideanSpace.basisFun ι ℂ).toHilbertBasis
  let l:=gaussianCoordinateMean μ A
  have he(i:ι):covariance μ A (b i)=(l i:ℂ) • b i:=by
    change covariance μ A ((EuclideanSpace.basisFun ι ℂ).toHilbertBasis i)=_
    simp only [OrthonormalBasis.coe_toHilbertBasis]
    change ((covariance μ A:EuclideanSpace ℂ ι→ₗ[ℂ] EuclideanSpace ℂ ι)
      (EuclideanSpace.basisFun ι ℂ i))=_
    rw [finite_column_cov_lin A hA.memLp,Matrix.toLpLin_apply,EuclideanSpace.basisFun_apply]
    ext j
    have hb:(EuclideanSpace.single i (1:ℂ)).ofLp=Pi.single i 1:=by
      funext k
      simp [Pi.single_apply]
    rw [hb,Matrix.mulVec_single]
    have hbI:b i=EuclideanSpace.single i (1:ℂ):=by
      simp [b,EuclideanSpace.basisFun_apply]
    rw [hbI]
    simp only [MulOpposite.op_one,one_smul,Matrix.col_apply]
    change finiteRowCovariance μ A i j=(l i:ℂ)*(EuclideanSpace.single i (1:ℂ)).ofLp j
    by_cases h:i=j
    · subst j
      simpa [l] using finite_row_cov_mean A i
    · rw [hd i j h]
      simp [Ne.symm h]
  have hh:=eigen_field_energy_independent b hA l he
  have heq:(fun i=>fieldModeEnergy A (b i))=(fun i p=>‖(A p).ofLp i‖^2):=by
    funext i p
    change ‖inner ℂ ((EuclideanSpace.basisFun ι ℂ).toHilbertBasis i) (A p)‖^2=_
    rw [show (EuclideanSpace.basisFun ι ℂ).toHilbertBasis i=EuclideanSpace.basisFun ι ℂ i from congrFun (OrthonormalBasis.coe_toHilbertBasis _) i,
      EuclideanSpace.basisFun_inner]
  rwa [heq] at hh

/-- Math Workspace anchor: h-e2a4f4fef9023a5c。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
def realSubsetIndicator (B:Finset ι) (i:ι) : ℝ:=if i∈B then 1 else 0

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-e2a4f4fef9023a5c。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem finite_indicator_laplace_sum (A:Ω→EuclideanSpace ℂ ι) (B:Finset ι) :
    finiteJointLaplace μ A (realSubsetIndicator B)=∫ p,Real.exp (-∑ i∈B,‖(A p).ofLp i‖^2) ∂μ:=by
  unfold finiteJointLaplace
  apply integral_congr_ae
  exact Eventually.of_forall fun p=>by
    simp only [realSubsetIndicator,ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]

/-- Math Workspace anchor: h-e2a4f4fef9023a5c。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem finite_indicator_inverse_powerset (A:Ω→EuclideanSpace ℂ ι) (hA:ProperHilbertGaussian μ A)
    (B:Finset ι) :
    (finiteJointLaplace μ A (realSubsetIndicator B):ℂ)⁻¹=
      ∑ C∈B.powerset,principalMinor (finiteRowCovariance μ A) C:=by
  rw [finite_joint_laplace_inverse_eq_det A hA _ (fun i=>by unfold realSubsetIndicator;split <;> norm_num)]
  have he:(fun i=>(realSubsetIndicator B i:ℂ))=principalIndicator B:=by
    funext i
    unfold realSubsetIndicator principalIndicator
    split <;> simp_all
  rw [he,principal_det_indicator]

/-- Math Workspace anchor: h-e2a4f4fef9023a5c。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem finite_indicator_single_inverse (A:Ω→EuclideanSpace ℂ ι) (hA:ProperHilbertGaussian μ A) (i:ι) :
    (finiteJointLaplace μ A (realSubsetIndicator {i}):ℂ)⁻¹=1+finiteRowCovariance μ A i i := by
  rw [finite_indicator_inverse_powerset A hA]
  have hp:({i}:Finset ι).powerset={∅,{i}}:=by
    rw [show ({i}:Finset ι)=insert i ∅ from rfl,Finset.powerset_insert,Finset.powerset_empty]
    simp
  rw [hp,Finset.sum_pair (by simp),principal_minor_empty,principal_minor_singleton]

/-- Math Workspace anchor: h-e2a4f4fef9023a5c。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem finite_indicator_pair_inverse (A:Ω→EuclideanSpace ℂ ι) (hA:ProperHilbertGaussian μ A)
    (i j:ι) (hij:i≠j) :
    (finiteJointLaplace μ A (realSubsetIndicator {i,j}):ℂ)⁻¹=
      1+finiteRowCovariance μ A i i+finiteRowCovariance μ A j j+
      finiteRowCovariance μ A i i*finiteRowCovariance μ A j j-(‖finiteRowCovariance μ A i j‖^2:ℝ) := by
  rw [finite_indicator_inverse_powerset A hA]
  have hp:({i,j}:Finset ι).powerset={∅,{i},{j},{i,j}}:=by
    rw [Finset.powerset_insert,show ({j}:Finset ι)=insert j ∅ from rfl,Finset.powerset_insert,Finset.powerset_empty]
    ext C
    simp
    tauto
  have hn0:(∅:Finset ι)≠{i,j}:=by
    intro h
    have hi:i∈(∅:Finset ι):=by rw [h];simp
    simp at hi
  have hni:({i}:Finset ι)≠{i,j}:=by
    intro h
    have hj:j∈({i}:Finset ι):=by rw [h];simp
    exact hij (Finset.mem_singleton.mp hj).symm
  have hnj:({j}:Finset ι)≠{i,j}:=by
    intro h
    have hi:i∈({j}:Finset ι):=by rw [h];simp
    exact hij (Finset.mem_singleton.mp hi)
  rw [hp,Finset.sum_insert (by simp [hn0]),Finset.sum_insert (by simp [hij,hni]),Finset.sum_pair hnj,
    principal_minor_empty,principal_minor_singleton,principal_minor_singleton,
    principal_minor_pair_hermitian _ (finite_row_cov_psd A hA.memLp).isHermitian i j hij]
  ring

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-e2a4f4fef9023a5c。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem gaussian_indep_pair_laplace (A:Ω→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ)
    (hi:iIndepFun (fun i p=>‖(A p).ofLp i‖^2) μ) (i j:ι) (hij:i≠j) :
    finiteJointLaplace μ A (realSubsetIndicator {i,j})=
      finiteJointLaplace μ A (realSubsetIndicator {i})*finiteJointLaplace μ A (realSubsetIndicator {j}):=by
  let X (i:ι) (p:Ω):ℝ:=Real.exp (-‖(A p).ofLp i‖^2)
  have hI:IndepFun (X i) (X j) μ:=(hi.indepFun hij).comp (φ:=fun y:ℝ=>Real.exp (-y))
    (ψ:=fun y:ℝ=>Real.exp (-y)) (by fun_prop) (by fun_prop)
  have hm(k:ι):AEStronglyMeasurable (X k) μ:=by
    simpa only [X,Function.comp_apply,EuclideanSpace.basisFun_inner] using
      (Real.measurable_exp.comp_aemeasurable
      ((field_inner_memLp hA (EuclideanSpace.basisFun ι ℂ k)).aemeasurable.norm.pow_const 2).neg).aestronglyMeasurable
  have hh:=hI.integral_mul_eq_mul_integral (hm i) (hm j)
  rw [finite_indicator_laplace_sum,finite_indicator_laplace_sum,finite_indicator_laplace_sum]
  simp only [Finset.sum_pair hij,Finset.sum_singleton,neg_add,Real.exp_add]
  exact hh

/-- Math Workspace anchor: h-e2a4f4fef9023a5c。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem gaussian_intensity_indep_implies_diagonal (A:Ω→EuclideanSpace ℂ ι) (hA:ProperHilbertGaussian μ A)
    (hi:iIndepFun (fun i p=>‖(A p).ofLp i‖^2) μ) (i j:ι) (hij:i≠j) :
    finiteRowCovariance μ A i j=0:=by
  have hp:=gaussian_indep_pair_laplace A hA.memLp hi i j hij
  have hq:=congrArg (fun r:ℝ=>(r:ℂ)⁻¹) hp
  dsimp only at hq
  rw [Complex.ofReal_mul,_root_.mul_inv_rev,finite_indicator_pair_inverse A hA i j hij,
    finite_indicator_single_inverse A hA i,finite_indicator_single_inverse A hA j] at hq
  have hz:(‖finiteRowCovariance μ A i j‖^2:ℝ)=0:=by
    have hz':((‖finiteRowCovariance μ A i j‖^2:ℝ):ℂ)=0:=by linear_combination -hq
    exact_mod_cast hz'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- Math Workspace anchor: h-e2a4f4fef9023a5c。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem gaussian_diagonal_laplace_product (A:Ω→EuclideanSpace ℂ ι) (hA:ProperHilbertGaussian μ A)
    (hd:∀ i j,i≠j→finiteRowCovariance μ A i j=0) (t:ι→ℝ) (ht:∀ i,0≤t i):
    (finiteJointLaplace μ A t:ℂ)=∏ i,(1+(t i:ℂ)*(gaussianCoordinateMean μ A i:ℂ))⁻¹ := by
  let l:=gaussianCoordinateMean μ A
  have he:finiteRowCovariance μ A=Matrix.diagonal (fun i=>(l i:ℂ)):=by
    ext i j
    by_cases h:i=j
    · subst j
      simpa [l] using finite_row_cov_mean A i
    · simp [h,hd _ _ h]
  rw [finite_joint_gaussian_laplace A hA t ht,he,Matrix.diagonal_mul_diagonal,
    ←Matrix.diagonal_one,Matrix.diagonal_add,Matrix.det_diagonal,←Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp [l,mul_comm]

/-- Math Workspace anchor: h-e2a4f4fef9023a5c。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem gaussian_intensity_independence_ex01 (A:Ω→EuclideanSpace ℂ ι) (hA:ProperHilbertGaussian μ A) :
    (iIndepFun (fun i p=>‖(A p).ofLp i‖^2) μ ↔ ∀ i j,i≠j→finiteRowCovariance μ A i j=0) ∧
      (∀ i,0<gaussianCoordinateMean μ A i→
        Measure.map (fun p=>‖(A p).ofLp i‖^2) μ=expMeasure (1/gaussianCoordinateMean μ A i)) ∧
      (∀ i,gaussianCoordinateMean μ A i=0→(fun p=>‖(A p).ofLp i‖^2)=ᶠ[ae μ] 0) ∧
      (∀ t, (∀ i,0≤t i)→(∀ i j,i≠j→finiteRowCovariance μ A i j=0)→
        (finiteJointLaplace μ A t:ℂ)=∏ i,(1+(t i:ℂ)*(gaussianCoordinateMean μ A i:ℂ))⁻¹) :=
  ⟨⟨fun h=>gaussian_intensity_indep_implies_diagonal A hA h,gaussian_diagonal_independent A hA⟩,
    gaussian_coordinate_positive_law A hA,gaussian_coordinate_zero_ae A hA.memLp,
    fun t ht hd=>gaussian_diagonal_laplace_product A hA hd t ht⟩

end Finite
end MathLibrary.OpticalCoherence
