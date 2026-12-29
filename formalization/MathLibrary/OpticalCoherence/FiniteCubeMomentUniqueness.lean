import MathLibrary.OpticalCoherence.FiniteGaussianLaplaceDeterminant
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

open MeasureTheory Set Filter
open scoped Topology
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
abbrev FiniteIntensityCube (ι:Type*) := ι→Set.Icc (0:ℝ) 1

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
def cubeCoord {ι:Type*} (i:ι) : C(FiniteIntensityCube ι,ℝ) :=
  ⟨fun x=>(x i:ℝ),continuous_subtype_val.comp (continuous_apply i)⟩

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
def cubeMonomial {ι:Type*} [Fintype ι] (a:ι→ℕ) : C(FiniteIntensityCube ι,ℝ) :=
  ∏ i,cubeCoord i ^ a i

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem cube_monomial_apply {ι:Type*} [Fintype ι] (a:ι→ℕ) (x:FiniteIntensityCube ι) :
    cubeMonomial a x=∏ i,(x i:ℝ)^a i := by
  simp only [cubeMonomial,ContinuousMap.coe_prod,ContinuousMap.coe_pow,Finset.prod_apply,
    Pi.pow_apply]
  rfl

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem cube_monomial_zero {ι:Type*} [Fintype ι] : cubeMonomial (fun _ :ι=>0)=1 := by
  ext x
  simp [cube_monomial_apply]

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem cube_monomial_mul {ι:Type*} [Fintype ι] (a b:ι→ℕ) :
    cubeMonomial a*cubeMonomial b=cubeMonomial (a+b) := by
  ext x
  simp only [ContinuousMap.mul_apply,cube_monomial_apply,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
def cubeMonomialMonoid (ι:Type*) [Fintype ι] : Submonoid C(FiniteIntensityCube ι,ℝ) where
  carrier:=Set.range cubeMonomial
  one_mem':=⟨fun _=>0,cube_monomial_zero⟩
  mul_mem':=by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,(cube_monomial_mul a b).symm⟩

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem cube_coord_monomial {ι:Type*} [Fintype ι] [DecidableEq ι] (i:ι) :
    cubeCoord i=cubeMonomial (fun j=>if j=i then 1 else 0) := by
  ext x
  rw [cube_monomial_apply,Finset.prod_eq_single i]
  · simp [cubeCoord]
  · intro j _ hj
    simp [hj]
  · simp

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
def cubePolynomialAlgebra (ι:Type*) [Fintype ι] : Subalgebra ℝ C(FiniteIntensityCube ι,ℝ) :=
  Algebra.adjoin ℝ (cubeMonomialMonoid ι : Set C(FiniteIntensityCube ι,ℝ))

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem cube_polynomial_separates {ι:Type*} [Fintype ι] [DecidableEq ι] :
    (cubePolynomialAlgebra ι).SeparatesPoints := by
  intro x y hxy
  have hi:∃ i,x i≠y i:=Function.ne_iff.mp hxy
  obtain ⟨i,hne⟩:=hi
  have hc:cubeCoord i∈cubePolynomialAlgebra ι:=by
    apply Algebra.subset_adjoin
    exact ⟨_,(cube_coord_monomial i).symm⟩
  exact ⟨cubeCoord i,⟨cubeCoord i,hc,rfl⟩,fun h=>hne (Subtype.ext h)⟩

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem cube_polynomial_span {ι:Type*} [Fintype ι] :
    (cubePolynomialAlgebra ι).toSubmodule=Submodule.span ℝ (Set.range cubeMonomial) := by
  unfold cubePolynomialAlgebra
  rw [Algebra.adjoin_eq_span,Submonoid.closure_eq]
  rfl

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
def cubeIntegralCLM {ι:Type*} [Fintype ι] (μ:Measure (FiniteIntensityCube ι)) [IsProbabilityMeasure μ] :
    C(FiniteIntensityCube ι,ℝ)→L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun:=fun f=>∫ x,f x ∂μ
      map_add':=fun f g=>integral_add ((BoundedContinuousFunction.mkOfCompact f).integrable μ)
        ((BoundedContinuousFunction.mkOfCompact g).integrable μ)
      map_smul':=fun r f=>integral_smul r f }
    1 (fun f=>by
      change ‖∫ x,f x ∂μ‖≤1*‖f‖
      have hb:=norm_integral_le_of_norm_le_const (μ:=μ)
        (f:=fun x=>f x) (Eventually.of_forall (ContinuousMap.norm_coe_le_norm f))
      simpa using hb)

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem cube_integral_clm_apply {ι:Type*} [Fintype ι] (μ:Measure (FiniteIntensityCube ι))
    [IsProbabilityMeasure μ] (f:C(FiniteIntensityCube ι,ℝ)) :
    cubeIntegralCLM μ f=∫ x,f x ∂μ := rfl

/-- Math Workspace anchor: h-fb149be375b4cefb。真实有限联合强度概率 measure、主子式和精确读取。 -/
theorem finite_cube_moments_determine {ι:Type*} [Fintype ι] [DecidableEq ι]
    (μ ν:Measure (FiniteIntensityCube ι)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h:∀ a:ι→ℕ,(∫ x,∏ i,(x i:ℝ)^a i ∂μ)=∫ x,∏ i,(x i:ℝ)^a i ∂ν) :
    μ=ν := by
  let L:=cubeIntegralCLM μ
  let M:=cubeIntegralCLM ν
  let S:=cubePolynomialAlgebra ι
  let Z:Submodule ℝ C(FiniteIntensityCube ι,ℝ):=(L-M).toLinearMap.ker
  have hz:Submodule.span ℝ (Set.range cubeMonomial) ≤ Z:=by
    apply Submodule.span_le.mpr
    rintro f ⟨a,rfl⟩
    change L (cubeMonomial a)-M (cubeMonomial a)=0
    apply sub_eq_zero.mpr
    simp only [L,M,cube_integral_clm_apply,cube_monomial_apply,h]
  have hs:(S:Set C(FiniteIntensityCube ι,ℝ))⊆{f | L f=M f}:=by
    intro f hf
    have hf':f∈Submodule.span ℝ (Set.range cubeMonomial):=by
      rw [←cube_polynomial_span]
      exact hf
    have hzero:=hz hf'
    exact sub_eq_zero.mp hzero
  have hc:=isClosed_eq L.continuous M.continuous
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hf:=ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints S cube_polynomial_separates f.toContinuousMap
  change f.toContinuousMap∈(S.topologicalClosure:Set C(FiniteIntensityCube ι,ℝ)) at hf
  rw [Subalgebra.topologicalClosure_coe] at hf
  have he:=closure_minimal hs hc hf
  exact he

end MathLibrary.OpticalCoherence
