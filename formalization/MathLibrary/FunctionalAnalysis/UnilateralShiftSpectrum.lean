-- Example 15.5: actual unilateral shift, using established boundary result.
import MathLibrary.FunctionalAnalysis.CompactWeightedShift
import MathLibrary.FunctionalAnalysis.ResolventBoundaryApproximation
import Mathlib.Analysis.Normed.Module.RCLike.Real

set_option autoImplicit false
noncomputable section
open Set Filter Function Module End Metric
open scoped Topology
namespace MathLibrary.FunctionalAnalysis
local notation "ℓ₂" => lp (fun _ : ℕ => ℂ) 2
local notation "Op" => ℓ₂ →L[ℂ] ℓ₂
local notation "S" => l2RightShift

local instance : Nontrivial ℓ₂ := by
  refine ⟨⟨l2CoordinateVector (𝕜:=ℂ) 0,0,?_⟩⟩
  intro h
  have he:=congrArg (fun x:ℓ₂=>x 0) h
  change l2CoordinateVector (𝕜:=ℂ) 0 0=0 at he
  rw [l2CoordinateVector,lp.single_apply] at he
  norm_num at he

theorem unilateralRightShift_norm : ‖(S:Op)‖=1 := by
  apply le_antisymm
  · exact (S).opNorm_le_bound zero_le_one (fun x=>by rw [l2RightShift_norm,one_mul])
  · have h:=(S).le_opNorm (l2CoordinateVector (𝕜:=ℂ) 0)
    rw [l2RightShift_norm,l2CoordinateVector_norm,mul_one] at h
    exact h

/-- No genuine eigenvectors exist, including at zero. -/
theorem unilateralRightShift_no_eigenvalue (z:ℂ) : ¬HasEigenvalue (S).toLinearMap z := by
  intro h
  obtain ⟨x,hx,hne⟩:=h.exists_hasEigenvector
  have he : S x=z • x:=mem_eigenspace_iff.mp hx
  by_cases hz:z=0
  · rw [hz,zero_smul] at he
    apply hne
    have hnorm:=l2RightShift_norm x
    rw [he,norm_zero] at hnorm
    exact norm_eq_zero.mp hnorm.symm
  · apply hne
    have hzero (j:ℕ) : x j=0 := by
      induction j with
      | zero =>
        have hh:=congrArg (fun v:ℓ₂=>v 0) he
        change S x 0=z*x 0 at hh
        rw [l2RightShift_zero] at hh
        exact (mul_eq_zero.mp hh.symm).resolve_left hz
      | succ j ih =>
        have hh:=congrArg (fun v:ℓ₂=>v (j+1)) he
        change S x (j+1)=z*x (j+1) at hh
        rw [l2RightShift_succ,ih] at hh
        exact (mul_eq_zero.mp hh.symm).resolve_left hz
    apply lp.ext
    funext j
    exact hzero j

/-- The explicit unreachable e₀ for |z|≤1. The recurrence gives a coordinate
norm at least one at every index, contradicting actual ℓ² summability.
This includes whole disk, rather than assuming spectrum membership. -/
theorem unilateralRightShift_e0_not_range (z:ℂ) (hz:‖z‖≤1) :
    l2CoordinateVector (𝕜:=ℂ) 0∉range (algebraMap ℂ Op z-S) := by
  rintro ⟨x,hx⟩
  have h0:=congrArg (fun v:ℓ₂=>v 0) hx
  change z*x 0-S x 0=l2CoordinateVector (𝕜:=ℂ) 0 0 at h0
  rw [l2RightShift_zero,sub_zero,l2CoordinateVector,lp.single_apply_self] at h0
  have hnorm0:=congrArg (fun a:ℂ=>‖a‖) h0
  change ‖z*x 0‖=‖(1:ℂ)‖ at hnorm0
  rw [norm_mul,norm_one] at hnorm0
  have hc (j:ℕ) : z*x (j+1)=x j := by
    have h:=congrArg (fun v:ℓ₂=>v (j+1)) hx
    change z*x (j+1)-S x (j+1)=l2CoordinateVector (𝕜:=ℂ) 0 (j+1) at h
    rw [l2RightShift_succ,l2CoordinateVector,lp.single_apply_ne _ _ _ (Nat.succ_ne_zero j)] at h
    exact sub_eq_zero.mp h
  have hlarge (j:ℕ) : 1≤‖x j‖ := by
    induction j with
    | zero =>
      calc
        1=‖z‖*‖x 0‖ := hnorm0.symm
        _≤‖x 0‖ := by simpa using mul_le_mul_of_nonneg_right hz (norm_nonneg (x 0))
    | succ j ih =>
      have he:=congrArg (fun a:ℂ=>‖a‖) (hc j)
      change ‖z*x (j+1)‖=‖x j‖ at he
      rw [norm_mul] at he
      calc
        1≤‖x j‖ := ih
        _=‖z‖*‖x (j+1)‖ := he.symm
        _≤‖x (j+1)‖ := by simpa using mul_le_mul_of_nonneg_right hz (norm_nonneg (x (j+1)))
  have hsq : ∀ j:ℕ,1≤‖x j‖^2 := by intro j;nlinarith [hlarge j,norm_nonneg (x j)]
  have ht:=(l2SquaredCoordinates_summable x).tendsto_atTop_zero
  have hfalse := ge_of_tendsto' ht hsq
  norm_num at hfalse

theorem unilateralRightShift_spectrum : spectrum ℂ S=closedBall (0:ℂ) 1 := by
  apply Set.Subset.antisymm
  · rw [←unilateralRightShift_norm]
    exact spectrum.subset_closedBall_norm S
  · intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    rw [spectrum.mem_iff,ContinuousLinearMap.isUnit_iff_bijective]
    intro h
    exact unilateralRightShift_e0_not_range z hz (h.2 (l2CoordinateVector (𝕜:=ℂ) 0))

/-- Both sides of the unit circle are excluded from approximate eigenvalues by
the literal reverse triangle lower estimates on the actual operator. -/
theorem unilateralRightShift_residual_lower (z:ℂ) (x:ℓ₂) :
    |1-‖z‖| * ‖x‖≤‖(algebraMap ℂ Op z-S) x‖ := by
  change |1-‖z‖| * ‖x‖≤‖z • x-S x‖
  have h₁ : ‖S x‖≤‖z • x‖+‖z • x-S x‖ := norm_le_norm_add_norm_sub _ _
  have h₂ : ‖z • x‖≤‖S x‖+‖z • x-S x‖ := norm_le_norm_add_norm_sub' _ _
  rw [l2RightShift_norm,norm_smul] at h₁ h₂
  by_cases hz:1≤‖z‖
  · rw [abs_of_nonpos (sub_nonpos.mpr hz)]
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hz))]
    nlinarith

/-- Exact approximate point spectrum: boundary existence from the independently
verified general boundary theorem, not an assumed approximation property. -/
theorem unilateralRightShift_approximate_iff (z:ℂ) :
    (∃ x:ℕ→ℓ₂,(∀ n,‖x n‖=1) ∧
      Tendsto (fun n=>(algebraMap ℂ Op z-S) (x n)) atTop (𝓝 0)) ↔ ‖z‖=1 := by
  constructor
  · rintro ⟨x,hx,ht⟩
    have hh (n:ℕ) : |1-‖z‖|≤‖(algebraMap ℂ Op z-S) (x n)‖ := by
      simpa only [hx n,mul_one] using unilateralRightShift_residual_lower z (x n)
    have hlim : Tendsto (fun n=>‖(algebraMap ℂ Op z-S) (x n)‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using ht.norm
    have hzero:=ge_of_tendsto' hlim hh
    have habs : |1-‖z‖|=0:=le_antisymm hzero (abs_nonneg _)
    have h:=abs_eq_zero.mp habs
    linarith
  · intro hz
    apply boundaryResolvent_approximate S z
    rw [unilateralRightShift_spectrum,frontier_closedBall (0:ℂ) (by norm_num)]
    simpa [Metric.mem_sphere,dist_zero_right] using hz

theorem unilateralRightShift_example_15_5 :
    ‖(S:Op)‖=1 ∧
    (∀ x:ℓ₂,‖S x‖=‖x‖) ∧
    spectrum ℂ S=closedBall (0:ℂ) 1 ∧
    (∀ z:ℂ,¬HasEigenvalue (S).toLinearMap z) ∧
    (∀ z:ℂ,‖z‖≤1→l2CoordinateVector (𝕜:=ℂ) 0∉range (algebraMap ℂ Op z-S)) ∧
    (∀ (z:ℂ) (x:ℓ₂),|1-‖z‖| * ‖x‖≤‖(algebraMap ℂ Op z-S) x‖) ∧
    (∀ z:ℂ,(∃ x:ℕ→ℓ₂,(∀ n,‖x n‖=1) ∧ Tendsto (fun n=>(algebraMap ℂ Op z-S) (x n)) atTop (𝓝 0)) ↔ ‖z‖=1) :=
  ⟨unilateralRightShift_norm,l2RightShift_norm,unilateralRightShift_spectrum,
    unilateralRightShift_no_eigenvalue,unilateralRightShift_e0_not_range,unilateralRightShift_residual_lower,
    unilateralRightShift_approximate_iff⟩
end MathLibrary.FunctionalAnalysis
