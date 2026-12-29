import MathLibrary.OpticalCoherence.FiniteProperGaussianWeighted

open MeasureTheory ProbabilityTheory InnerProductSpace Matrix Filter
open scoped ComplexConjugate InnerProductSpace Matrix ComplexOrder
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

section Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_hermitian_det_one_add (C:Matrix ι ι ℂ) (hC:C.IsHermitian) :
    (1+C).det=∏ i,((1+hC.eigenvalues i:ℝ):ℂ) := by
  let u:Matrix ι ι ℂ:=hC.eigenvectorUnitary
  let D:Matrix ι ι ℂ:=Matrix.diagonal (fun i=>(hC.eigenvalues i:ℂ))
  have hu:u*star u=1:=Matrix.mem_unitaryGroup_iff.mp hC.eigenvectorUnitary.property
  have hspec:C=u*D*star u:=hC.spectral_theorem
  have hdet:u.det*(star u).det=1:=by rw [←Matrix.det_mul,hu,Matrix.det_one]
  calc
    _=(u*(1+D)*star u).det:=by rw [hspec,mul_add,mul_one,add_mul,hu]
    _=(1+D).det:=by rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,hdet,one_mul]
    _=_:=by
      rw [←Matrix.diagonal_one,show D=Matrix.diagonal (fun i=>(hC.eigenvalues i:ℂ)) from rfl,
        Matrix.diagonal_add,Matrix.det_diagonal]
      simp only [Complex.ofReal_add,Complex.ofReal_one]

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_positive_product_all (l:ι→ℝ) (hl:∀ i,0≤l i) :
    (∏ i:PositiveMode l,(1+l i)⁻¹) = ∏ i,(1+l i)⁻¹ := by
  have hz:(∏ i:{j:ι//¬0<l j},(1+l i)⁻¹)=1:=by
    apply Finset.prod_eq_one
    intro i _
    have hi:l i=0:=le_antisymm (le_of_not_gt i.property) (hl i)
    simp [hi]
  have hp:=Fintype.prod_subtype_mul_prod_subtype (fun i=>0<l i) (fun i=>(1+l i)⁻¹)
  rw [hz,mul_one] at hp
  exact hp

end Matrix

section Probability
variable {ι Ω:Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {μ:Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_column_eigenbasis (A:Ω→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ) :
    ∀ i, covariance μ A ((finite_column_cov_psd A hA).isHermitian.eigenvectorBasis.toHilbertBasis i) =
      (((finite_column_cov_psd A hA).isHermitian.eigenvalues i:ℝ):ℂ) •
        ((finite_column_cov_psd A hA).isHermitian.eigenvectorBasis.toHilbertBasis i) := by
  intro i
  let hC:=(finite_column_cov_psd A hA).isHermitian
  change covariance μ A (hC.eigenvectorBasis.toHilbertBasis i)=_ 
  simp only [OrthonormalBasis.coe_toHilbertBasis]
  change ((covariance μ A:EuclideanSpace ℂ ι→ₗ[ℂ] EuclideanSpace ℂ ι) (hC.eigenvectorBasis i))=_
  rw [finite_column_cov_lin A hA,Matrix.toLpLin_apply,hC.mulVec_eigenvectorBasis]
  ext j
  rfl

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
def finiteJointLaplace (μ:Measure Ω) (A:Ω→EuclideanSpace ℂ ι) (t:ι→ℝ) : ℝ :=
  ∫ p,Real.exp (-∑ i,t i*‖(A p).ofLp i‖^2) ∂μ

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_gaussian_norm_laplace (A:Ω→EuclideanSpace ℂ ι) (hA:ProperHilbertGaussian μ A) :
    ((∫ p,Real.exp (-‖A p‖^2) ∂μ:ℝ):ℂ)=(1+finiteColumnCovariance μ A).det⁻¹ := by
  let hC:=(finite_column_cov_psd A hA.memLp).isHermitian
  let b:=hC.eigenvectorBasis.toHilbertBasis
  let l:=hC.eigenvalues
  have hl:∀ i,0≤l i:=fun i=>(finite_column_cov_psd A hA.memLp).eigenvalues_nonneg i
  have he:∀ i,covariance μ A (b i)=(l i:ℂ) • b i:=finite_column_eigenbasis A hA.memLp
  have hp:=eigen_positive_laplace_eq b hA l he 1 (by norm_num)
  unfold mgf at hp
  simp only [neg_mul,one_mul,tprod_fintype] at hp
  rw [hp,finite_positive_product_all l hl,Complex.ofReal_prod,finite_hermitian_det_one_add _ hC]
  simp only [Complex.ofReal_inv,Finset.prod_inv_distrib]
  rfl
  
omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_weighted_det (A:Ω→EuclideanSpace ℂ ι) (t:ι→ℝ) (ht:∀ i,0≤t i) :
    (1+finiteColumnCovariance μ (finiteWeightedField t A)).det =
      (1+finiteRowCovariance μ A*Matrix.diagonal (fun i=>(t i:ℂ))).det := by
  let S:=finiteWeightRoot t
  let K:=finiteRowCovariance μ A
  change (1+(finiteRowCovariance μ (finiteWeightedField t A))ᵀ).det=_
  rw [←Matrix.det_transpose,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_transpose,finite_weighted_row_cov]
  change (1+S*K*S).det=_
  rw [Matrix.det_one_add_mul_comm (S*K) S,←Matrix.mul_assoc S S K,
    show S*S=Matrix.diagonal (fun i=>(t i:ℂ)) from finite_weight_root_sq t ht,Matrix.det_one_add_mul_comm]

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_joint_gaussian_laplace (A:Ω→EuclideanSpace ℂ ι) (hA:ProperHilbertGaussian μ A)
    (t:ι→ℝ) (ht:∀ i,0≤t i) :
    (finiteJointLaplace μ A t:ℂ)=(1+finiteRowCovariance μ A*Matrix.diagonal (fun i=>(t i:ℂ))).det⁻¹ := by
  have hw:ProperHilbertGaussian μ (finiteWeightedField t A):=proper_gaussian_linear_map hA (finiteWeightedMap t)
  have hn:=finite_gaussian_norm_laplace (finiteWeightedField t A) hw
  simp_rw [finite_weighted_energy t ht A] at hn
  rw [finite_weighted_det A t ht] at hn
  exact hn

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_weighted_det_positive (A:Ω→EuclideanSpace ℂ ι) (hA:MemLp A 2 μ)
    (t:ι→ℝ) (ht:∀ i,0≤t i) :
    0 < (1+finiteRowCovariance μ A*Matrix.diagonal (fun i=>(t i:ℂ))).det.re ∧
    (1+finiteRowCovariance μ A*Matrix.diagonal (fun i=>(t i:ℂ))).det.im=0 := by
  have hw:MemLp (finiteWeightedField t A) 2 μ:=hA.continuousLinearMap_comp (finiteWeightedMap t)
  let hC:=finite_column_cov_psd (finiteWeightedField t A) hw
  rw [←finite_weighted_det A t ht,finite_hermitian_det_one_add _ hC.isHermitian,←Complex.ofReal_prod]
  simp only [Complex.ofReal_re,Complex.ofReal_im,and_true]
  exact Finset.prod_pos fun i _=>by linarith [hC.eigenvalues_nonneg i]

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_joint_gaussian_laplace_of_source (A:Ω→EuclideanSpace ℂ ι) (hg:HasGaussianLaw A μ)
    (hm:∀ i,(∫ p,(A p).ofLp i ∂μ)=0)
    (hp:∀ i j,(∫ p,(A p).ofLp i*(A p).ofLp j ∂μ)=0)
    (t:ι→ℝ) (ht:∀ i,0≤t i) :
    (finiteJointLaplace μ A t:ℂ)=1/(1+finiteRowCovariance μ A*Matrix.diagonal (fun i=>(t i:ℂ))).det := by
  rw [one_div]
  exact finite_joint_gaussian_laplace A (finite_gaussian_source_hypotheses A hg hm hp) t ht

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_joint_laplace_inverse_eq_det (A:Ω→EuclideanSpace ℂ ι) (hA:ProperHilbertGaussian μ A)
    (t:ι→ℝ) (ht:∀ i,0≤t i) :
    (finiteJointLaplace μ A t:ℂ)⁻¹=principalDetPolynomial (finiteRowCovariance μ A) (fun i=>(t i:ℂ)) := by
  rw [finite_joint_gaussian_laplace A hA t ht,inv_inv]
  rfl

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_joint_laplace_inverse_expand (A:Ω→EuclideanSpace ℂ ι) (hA:ProperHilbertGaussian μ A)
    (t:ι→ℝ) (ht:∀ i,0≤t i) :
    (finiteJointLaplace μ A t:ℂ)⁻¹=∑ B:Finset ι,principalMinor (finiteRowCovariance μ A) B*(∏ i∈B,(t i:ℂ)) := by
  rw [finite_joint_laplace_inverse_eq_det A hA t ht,principal_det_expand]

/-- Math Workspace anchor: h-7a7177a736dd9ecf。真实有限 proper Gaussian 加权协方差及 Laplace 行列式。 -/
theorem finite_joint_laplace_minor_recovery (A:Ω→EuclideanSpace ℂ ι) (hA:ProperHilbertGaussian μ A) (B:Finset ι) :
    principalMinor (finiteRowCovariance μ A) B=
      ∑ C∈B.powerset,(-1:ℂ)^(B.card-C.card)*(finiteJointLaplace μ A (fun i=>if i∈C then 1 else 0):ℂ)⁻¹ := by
  rw [principal_minor_recovery]
  apply Finset.sum_congr rfl
  intro C _
  rw [finite_joint_laplace_inverse_eq_det A hA _ (fun i=>by split <;> norm_num)]
  congr 2
  funext i
  unfold principalIndicator
  split <;> simp_all

end Probability
end MathLibrary.OpticalCoherence
