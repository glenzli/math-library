-- Exercise 15.1: spectrum of D=I-K with the existing compact positive diagonal K.
import MathLibrary.FunctionalAnalysis.CompactBanachSpectrum
import MathLibrary.FunctionalAnalysis.L2CoordinateLimits

set_option autoImplicit false
noncomputable section
open Set Filter Function Module End
open scoped Topology BigOperators
namespace MathLibrary.FunctionalAnalysis
local notation "ℓ₂" => lp (fun _ : ℕ => ℂ) 2
local notation "Op" => ℓ₂ →L[ℂ] ℓ₂
local notation "K" => compactBanach_positiveDiagonal
local notation "c" => compactBanach_positiveCoeff

def diagonalLimitCoeff (j:ℕ) : ℂ := 1-c j
def diagonalLimit : Op := 1-K

theorem diagonalLimit_apply (x:ℓ₂) (j:ℕ) : diagonalLimit x j=diagonalLimitCoeff j*x j := by
  change x j-K x j=_
  change x j-c j*x j=(1-c j)*x j
  ring
theorem diagonalLimit_coordinate (j:ℕ) :
    diagonalLimit (l2CoordinateVector (𝕜:=ℂ) j)=diagonalLimitCoeff j • l2CoordinateVector j := by
  change l2CoordinateVector j-K (l2CoordinateVector j)=_
  rw [compactBanach_positiveDiagonal_coordinate,diagonalLimitCoeff,sub_smul,one_smul]
theorem diagonalLimit_eigenvalues (z:ℂ) :
    HasEigenvalue diagonalLimit.toLinearMap z ↔ z∈range diagonalLimitCoeff := by
  constructor
  · intro hz
    obtain ⟨x,hx,hne⟩:=hz.exists_hasEigenvector
    have he : diagonalLimit x=z • x := mem_eigenspace_iff.mp hx
    have hj : ∃ j:ℕ,x j≠0 := by
      by_contra! hn
      apply hne
      apply lp.ext
      funext j
      exact hn j
    obtain ⟨j,hj⟩:=hj
    have hcoord := congrArg (fun v:ℓ₂=>v j) he
    change diagonalLimit x j=z*x j at hcoord
    rw [diagonalLimit_apply] at hcoord
    exact ⟨j,mul_right_cancel₀ hj hcoord⟩
  · rintro ⟨j,rfl⟩
    apply hasEigenvalue_of_hasEigenvector (x:=l2CoordinateVector (𝕜:=ℂ) j)
    rw [hasEigenvector_iff,mem_eigenspace_iff]
    refine ⟨diagonalLimit_coordinate j,?_⟩
    intro hz
    have he:=l2CoordinateVector_norm (𝕜:=ℂ) j
    rw [hz,norm_zero] at he
    norm_num at he

theorem diagonalLimit_positive_eigenvalues (z:ℂ) :
    HasEigenvalue (K).toLinearMap z ↔ z∈range c := by
  constructor
  · intro hz
    obtain ⟨x,hx,hne⟩:=hz.exists_hasEigenvector
    have he : K x=z • x := mem_eigenspace_iff.mp hx
    have hj : ∃ j:ℕ,x j≠0 := by
      by_contra! hn
      apply hne
      apply lp.ext
      funext j
      exact hn j
    obtain ⟨j,hj⟩:=hj
    have hcoord := congrArg (fun v:ℓ₂=>v j) he
    change c j*x j=z*x j at hcoord
    exact ⟨j,mul_right_cancel₀ hj hcoord⟩
  · rintro ⟨j,rfl⟩
    apply hasEigenvalue_of_hasEigenvector (x:=l2CoordinateVector (𝕜:=ℂ) j)
    rw [hasEigenvector_iff,mem_eigenspace_iff]
    refine ⟨compactBanach_positiveDiagonal_coordinate j,?_⟩
    intro hz
    have he:=l2CoordinateVector_norm (𝕜:=ℂ) j
    rw [hz,norm_zero] at he
    norm_num at he

theorem diagonalLimit_positive_spectrum : spectrum ℂ K=range c∪{0} := by
  ext z
  by_cases hz:z=0
  · subst z
    exact ⟨fun _=>Or.inr rfl,fun _=>compactBanach_positiveDiagonal_zero_spectral⟩
  · rw [←compactBanach_positiveDiagonal_compact.hasEigenvalue_iff_mem_spectrum hz,
      diagonalLimit_positive_eigenvalues]
    constructor
    · exact Or.inl
    · rintro (h|h)
      · exact h
      · exact (hz h).elim

theorem diagonalLimit_spectral_translation (z:ℂ) :
    z∈spectrum ℂ diagonalLimit ↔ 1-z∈spectrum ℂ K := by
  rw [spectrum.mem_iff,spectrum.mem_iff,diagonalLimit,map_sub,map_one]
  have he : algebraMap ℂ Op z-(1-K) = -(1-algebraMap ℂ Op z-K) := by abel
  rw [he,IsUnit.neg_iff]
theorem diagonalLimit_spectrum : spectrum ℂ diagonalLimit=range diagonalLimitCoeff∪{1} := by
  ext z
  rw [diagonalLimit_spectral_translation,diagonalLimit_positive_spectrum]
  constructor
  · rintro (⟨j,hj⟩|h)
    · left
      refine ⟨j,?_⟩
      unfold diagonalLimitCoeff
      linear_combination -hj
    · right
      change 1-z=0 at h
      change z=1
      linear_combination -h
  · rintro (⟨j,hj⟩|h)
    · left
      refine ⟨j,?_⟩
      unfold diagonalLimitCoeff at hj
      linear_combination -hj
    · right
      change z=1 at h
      rw [h,sub_self]
      exact rfl

theorem diagonalLimit_defect : (1:Op)-diagonalLimit=K := by
  rw [diagonalLimit,sub_sub_cancel]
theorem diagonalLimit_residual_norm (j:ℕ) :
    ‖((1:Op)-diagonalLimit) (l2CoordinateVector (𝕜:=ℂ) j)‖ =
      1/((j:ℝ)+1) := by
  rw [diagonalLimit_defect,compactBanach_positiveDiagonal_coordinate,norm_smul,l2CoordinateVector_norm,mul_one,
    compactBanach_positiveCoeff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem diagonalLimit_residual_tends :
    Tendsto (fun j:ℕ=>‖((1:Op)-diagonalLimit) (l2CoordinateVector (𝕜:=ℂ) j)‖) atTop (𝓝 0) := by
  have h:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  exact h.congr (fun j=>(diagonalLimit_residual_norm j).symm)

theorem diagonalLimit_positive_single (j:ℕ) (a:ℂ) :
    K (lp.single 2 j a)=lp.single 2 j (c j*a) := by
  apply lp.ext
  funext i
  change c i*(lp.single (E:=fun _ : ℕ=>ℂ) 2 j a) i=_
  rw [lp.single_apply,lp.single_apply]
  by_cases hij:i=j
  · subst i; simp
  · simp [Pi.single_eq_of_ne hij]

theorem diagonalLimit_prefix_mem_range (x:ℓ₂) (N:ℕ) :
    l2Prefix x N∈range ((1:Op)-diagonalLimit) := by
  rw [diagonalLimit_defect]
  refine ⟨∑ j∈Finset.range N,lp.single 2 j (x j/c j),?_⟩
  rw [map_sum,l2Prefix]
  apply Finset.sum_congr rfl
  intro j hj
  rw [diagonalLimit_positive_single]
  congr 1
  field_simp [compactBanach_positiveCoeff_ne j]

theorem diagonalLimit_dense_range : DenseRange ((1:Op)-diagonalLimit) := by
  intro x
  exact mem_closure_of_tendsto (l2Prefix_tendsto x)
    (Eventually.of_forall (diagonalLimit_prefix_mem_range x))

theorem diagonalLimit_reciprocal_not_range :
    l2ReciprocalTest (𝕜:=ℂ)∉range ((1:Op)-diagonalLimit) := by
  rw [diagonalLimit_defect]
  rintro ⟨x,hx⟩
  have hone (j:ℕ) : x j=1 := by
    have hj:=congrArg (fun v:ℓ₂=>v j) hx
    change c j*x j=l2ReciprocalTest (𝕜:=ℂ) j at hj
    change c j*x j=c j at hj
    exact mul_left_cancel₀ (compactBanach_positiveCoeff_ne j) (hj.trans (mul_one _).symm)
  have hs:=(l2SquaredCoordinates_summable x).tendsto_atTop_zero
  have he : (fun j:ℕ=>‖x j‖^2)=fun _=>(1:ℝ) := by funext j;rw [hone,norm_one,one_pow]
  rw [he] at hs
  have hfalse:=tendsto_nhds_unique hs tendsto_const_nhds
  norm_num at hfalse

theorem diagonalLimit_exercise_15_1 :
    (∀ j:ℕ,diagonalLimit (l2CoordinateVector (𝕜:=ℂ) j) =
      (1-((1/((j:ℝ)+1):ℝ):ℂ)) • l2CoordinateVector j) ∧
    spectrum ℂ diagonalLimit=range diagonalLimitCoeff∪{1} ∧
    (∀ z:ℂ,HasEigenvalue diagonalLimit.toLinearMap z↔z∈range diagonalLimitCoeff) ∧
    DenseRange ((1:Op)-diagonalLimit) ∧
    l2ReciprocalTest (𝕜:=ℂ)∉range ((1:Op)-diagonalLimit) ∧
    Tendsto (fun j:ℕ=>‖((1:Op)-diagonalLimit) (l2CoordinateVector (𝕜:=ℂ) j)‖) atTop (𝓝 0) := 
  ⟨fun j=>diagonalLimit_coordinate j,diagonalLimit_spectrum,diagonalLimit_eigenvalues,
    diagonalLimit_dense_range,diagonalLimit_reciprocal_not_range,diagonalLimit_residual_tends⟩
end MathLibrary.FunctionalAnalysis
