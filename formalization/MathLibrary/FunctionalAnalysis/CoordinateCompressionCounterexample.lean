import MathLibrary.FunctionalAnalysis.CompactL2Diagonal
import MathLibrary.FunctionalAnalysis.GalerkinNormError
import MathLibrary.FunctionalAnalysis.CompactSpectrumZero

set_option autoImplicit false
noncomputable section
open Classical
open Set Filter Module End
open scoped Topology ENNReal BigOperators InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 : Type*} [RCLike 𝕜]
local notation "ℓ₂" => lp (fun _ : ℕ => 𝕜) 2
local notation "Op" => ℓ₂ →L[𝕜] ℓ₂

/-- Actual subspace spanned by the chosen standard coordinate vectors. -/
def coordinateCompressionSpace (S : Finset ℕ) : Submodule 𝕜 ℓ₂ :=
  Submodule.span 𝕜 ((S.image (l2CoordinateVector (𝕜 := 𝕜))) : Set ℓ₂)

instance coordinateCompressionSpace_finite (S : Finset ℕ) : FiniteDimensional 𝕜 (coordinateCompressionSpace (𝕜 := 𝕜) S) :=
  FiniteDimensional.span_of_finite _ (Finset.finite_toSet _)

theorem coordinateCompressionVector_mem (S : Finset ℕ) (j : ℕ) (hj : j ∈ S) :
    l2CoordinateVector (𝕜 := 𝕜) j ∈ coordinateCompressionSpace S :=
  Submodule.subset_span (Finset.mem_image.mpr ⟨j,hj,rfl⟩)

/-- The span really has zero coordinates outside the specified finite set. -/
theorem coordinateCompressionSpace_zero (S : Finset ℕ) (x : ℓ₂)
    (hx : x ∈ coordinateCompressionSpace S) (j : ℕ) (hj : j ∉ S) : x j = 0 := by
  let V : Submodule 𝕜 ℓ₂ := LinearMap.ker (l2DiagonalCoord (𝕜 := 𝕜) j).toLinearMap
  have hle : coordinateCompressionSpace (𝕜 := 𝕜) S ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    have hne : j ≠ k := fun h => hj (h.symm ▸ hk)
    change l2CoordinateVector (𝕜 := 𝕜) k j = 0
    simp [l2CoordinateVector,lp.single_apply,Pi.single_eq_of_ne hne]
  exact hle hx

def coordinateCompressionMask (S : Finset ℕ) (j : ℕ) : 𝕜 := if j ∈ S then 1 else 0

theorem coordinateCompressionMask_norm (S : Finset ℕ) (j : ℕ) : ‖coordinateCompressionMask (𝕜 := 𝕜) S j‖ ≤ 1 := by
  unfold coordinateCompressionMask
  split <;> simp

def coordinateCompressionP (S : Finset ℕ) : Op :=
  l2DiagonalOperator (coordinateCompressionMask S) 1 (coordinateCompressionMask_norm S)

theorem coordinateCompressionP_apply (S : Finset ℕ) (x : ℓ₂) (j : ℕ) :
    coordinateCompressionP S x j = if j ∈ S then x j else 0 := by
  unfold coordinateCompressionP
  rw [l2DiagonalOperator_apply]
  unfold coordinateCompressionMask
  split <;> simp_all

theorem coordinateCompressionP_mem (S : Finset ℕ) (x : ℓ₂) :
    coordinateCompressionP S x ∈ coordinateCompressionSpace S := by
  have h : coordinateCompressionP S x = ∑ j ∈ S, lp.single 2 j (x j) := by
    apply lp.ext
    funext j
    rw [coordinateCompressionP_apply]
    simp only [lp.coeFn_sum,lp.coeFn_single,Finset.sum_apply,Finset.sum_pi_single]
  rw [h]
  apply Submodule.sum_mem
  intro j hj
  have he : lp.single 2 j (x j) = x j • l2CoordinateVector (𝕜 := 𝕜) j := by
    rw [l2CoordinateVector,← lp.single_smul,smul_eq_mul,mul_one]
  rw [he]
  exact Submodule.smul_mem _ _ (coordinateCompressionVector_mem S j hj)

/-- The diagonal mask is the actual orthogonal projection, not a surrogate. -/
theorem coordinateCompressionP_eq_projection (S : Finset ℕ) :
    coordinateCompressionP (𝕜 := 𝕜) S = galerkinProjection (coordinateCompressionSpace S) := by
  apply ContinuousLinearMap.ext
  intro x
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (coordinateCompressionP_mem S x)
  intro y hy
  rw [lp.inner_eq_tsum]
  have h : (fun j : ℕ => ⟪(x-coordinateCompressionP S x) j,y j⟫_𝕜) = fun _ => 0 := by
    funext j
    change ⟪x j-coordinateCompressionP S x j,y j⟫_𝕜 = 0
    rw [coordinateCompressionP_apply]
    by_cases hj : j ∈ S
    · simp [hj]
    · rw [coordinateCompressionSpace_zero S y hy j hj]; simp
  rw [h,tsum_zero]

def coordinateCompressionCoeff (j : ℕ) : 𝕜 := if j=0 then 1 else if j=1 then (1:𝕜)/2 else 0

theorem coordinateCompressionCoeff_norm (j : ℕ) : ‖coordinateCompressionCoeff (𝕜 := 𝕜) j‖ ≤ 1 := by
  unfold coordinateCompressionCoeff
  split <;> try simp
  split <;> norm_num

def coordinateCompressionT : Op :=
  l2DiagonalOperator coordinateCompressionCoeff 1 coordinateCompressionCoeff_norm

theorem coordinateCompressionT_formula (x : ℓ₂) :
    coordinateCompressionT x = x 0 • l2CoordinateVector 0 + ((1:𝕜)/2*x 1) • l2CoordinateVector 1 := by
  apply lp.ext
  funext j
  change coordinateCompressionT x j = x 0 * l2CoordinateVector (𝕜 := 𝕜) 0 j + ((1:𝕜)/2*x 1)*l2CoordinateVector (𝕜 := 𝕜) 1 j
  rw [coordinateCompressionT,l2DiagonalOperator_apply]
  by_cases h0 : j=0
  · subst j; simp [coordinateCompressionCoeff,l2CoordinateVector,lp.single_apply]
  by_cases h1 : j=1
  · subst j; simp [coordinateCompressionCoeff,l2CoordinateVector,lp.single_apply]
  · simp [coordinateCompressionCoeff,h0,h1,l2CoordinateVector,lp.single_apply,Pi.single_eq_of_ne]

theorem coordinateCompressionT_inner (x : ℓ₂) :
    coordinateCompressionT x = ⟪l2CoordinateVector 0,x⟫_𝕜 • l2CoordinateVector 0 +
      ((1:𝕜)/2*⟪l2CoordinateVector 1,x⟫_𝕜) • l2CoordinateVector 1 := by
  rw [coordinateCompressionT_formula]
  simp [l2CoordinateVector,lp.inner_single_left,RCLike.inner_apply]

theorem coordinateCompressionT_apply (x : ℓ₂) (j : ℕ) :
    coordinateCompressionT x j = coordinateCompressionCoeff j*x j := rfl

/-- The real finite-dimensional restriction A=P T|V. -/
def coordinateCompressionA (S : Finset ℕ) : coordinateCompressionSpace (𝕜 := 𝕜) S →ₗ[𝕜] coordinateCompressionSpace (𝕜 := 𝕜) S :=
  { toFun := fun x => ⟨coordinateCompressionP S (coordinateCompressionT (x : ℓ₂)),coordinateCompressionP_mem S _⟩
    map_add' := by intro x y; apply Subtype.ext; simp
    map_smul' := by intro c x; apply Subtype.ext; simp }

theorem coordinateCompressionA_apply (S : Finset ℕ) (x : coordinateCompressionSpace (𝕜 := 𝕜) S) (j : ℕ) :
    (coordinateCompressionA S x : ℓ₂) j = if j ∈ S then coordinateCompressionCoeff j*(x : ℓ₂) j else 0 := by
  change coordinateCompressionP S (coordinateCompressionT (x : ℓ₂)) j = _
  rw [coordinateCompressionP_apply,coordinateCompressionT_apply]

theorem coordinateCompressionA_eigenvalues (S : Finset ℕ) (z : 𝕜) :
    HasEigenvalue (coordinateCompressionA (𝕜 := 𝕜) S) z ↔ ∃ j ∈ S, z=coordinateCompressionCoeff j := by
  constructor
  · intro hz
    obtain ⟨x,hx,hne⟩ := hz.exists_hasEigenvector
    have he := mem_eigenspace_iff.mp hx
    have hn : (x : ℓ₂) ≠ 0 := fun h => hne (Subtype.ext h)
    have hj : ∃ j : ℕ, (x : ℓ₂) j ≠ 0 := by
      by_contra! h
      apply hn
      apply lp.ext
      funext j
      exact h j
    obtain ⟨j,hj⟩ := hj
    have hs : j ∈ S := by by_contra h; exact hj (coordinateCompressionSpace_zero (𝕜 := 𝕜) S (x : ℓ₂) x.property j h)
    have hh := congrArg (fun y : coordinateCompressionSpace (𝕜 := 𝕜) S => (y : ℓ₂) j) he
    change (coordinateCompressionA S x : ℓ₂) j = z*(x : ℓ₂) j at hh
    rw [coordinateCompressionA_apply,if_pos hs] at hh
    exact ⟨j,hs,(mul_right_cancel₀ hj hh).symm⟩
  · rintro ⟨j,hj,rfl⟩
    let x : coordinateCompressionSpace (𝕜 := 𝕜) S := ⟨l2CoordinateVector j,coordinateCompressionVector_mem S j hj⟩
    apply hasEigenvalue_of_hasEigenvector (x := x)
    refine ⟨mem_eigenspace_iff.mpr ?_,?_⟩
    · apply Subtype.ext
      apply lp.ext
      funext k
      change (coordinateCompressionA S x : ℓ₂) k = coordinateCompressionCoeff j*(l2CoordinateVector (𝕜 := 𝕜) j) k
      rw [coordinateCompressionA_apply]
      by_cases h : k=j
      · subst k; simp [hj,x,l2CoordinateVector,lp.single_apply]
      · simp [x,l2CoordinateVector,lp.single_apply, Pi.single_eq_of_ne h]
    · intro h
      have he : l2CoordinateVector (𝕜 := 𝕜) j = 0 := congrArg Subtype.val h
      simpa [he] using l2CoordinateVector_norm (𝕜 := 𝕜) j

/-- Original H_n=span of e_2,...,e_{n+1}, zero-based. -/
def coordinateCompressionMissing (n : ℕ) : Finset ℕ := (Finset.range n).image Nat.succ

theorem coordinateCompressionMissing_mem (n j : ℕ) : j ∈ coordinateCompressionMissing n ↔ 0 < j ∧ j ≤ n := by
  simp only [coordinateCompressionMissing,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨k,hk,rfl⟩; omega
  · rintro ⟨h0,hn⟩; exact ⟨j-1,by omega,by omega⟩

theorem coordinateCompressionMissing_spectrum (n : ℕ) (hn : 0<n) (z : 𝕜) :
    HasEigenvalue (coordinateCompressionA (𝕜 := 𝕜) (coordinateCompressionMissing n)) z ↔
      z=(1:𝕜)/2 ∨ (z=0 ∧ 1<n) := by
  rw [coordinateCompressionA_eigenvalues]
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨hj0,hjn⟩ := (coordinateCompressionMissing_mem n j).mp hj
    by_cases hj1 : j=1
    · left; simp [coordinateCompressionCoeff,hj1]
    · right; exact ⟨by simp [coordinateCompressionCoeff,show j≠0 by omega,hj1],by omega⟩
  · rintro (rfl|⟨rfl,h⟩)
    · exact ⟨1,(coordinateCompressionMissing_mem n 1).mpr ⟨by omega,by omega⟩,by simp [coordinateCompressionCoeff]⟩
    · exact ⟨2,(coordinateCompressionMissing_mem n 2).mpr ⟨by omega,by omega⟩,by simp [coordinateCompressionCoeff]⟩

def coordinateCompressionErrorCoeff (S : Finset ℕ) (j : ℕ) : 𝕜 := if j ∈ S then 0 else coordinateCompressionCoeff j

theorem coordinateCompression_error_apply (S : Finset ℕ) (x : ℓ₂) (j : ℕ) :
    ((coordinateCompressionT (𝕜 := 𝕜) - galerkinLift (coordinateCompressionT (𝕜 := 𝕜)) (coordinateCompressionSpace (𝕜 := 𝕜) S)) : Op) x j = coordinateCompressionErrorCoeff S j*x j := by
  unfold galerkinLift
  rw [← coordinateCompressionP_eq_projection]
  change coordinateCompressionT x j - coordinateCompressionP S (coordinateCompressionT (coordinateCompressionP S x)) j = _
  rw [coordinateCompressionT_apply,coordinateCompressionP_apply,coordinateCompressionT_apply,coordinateCompressionP_apply]
  by_cases hj : j ∈ S <;> simp [coordinateCompressionErrorCoeff,hj]

theorem coordinateCompression_error_norm (S : Finset ℕ) (M : ℝ) (hM : ∀ j, ‖coordinateCompressionErrorCoeff (𝕜 := 𝕜) S j‖ ≤ M) (i : ℕ)
    (hi : ‖coordinateCompressionErrorCoeff (𝕜 := 𝕜) S i‖ = M) :
    ‖coordinateCompressionT (𝕜 := 𝕜) - galerkinLift coordinateCompressionT (coordinateCompressionSpace S)‖ = M := by
  have he : coordinateCompressionT (𝕜 := 𝕜) - galerkinLift coordinateCompressionT (coordinateCompressionSpace S) =
      l2DiagonalOperator (coordinateCompressionErrorCoeff S) M hM := by
    apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext j
    rw [coordinateCompression_error_apply (𝕜 := 𝕜),l2DiagonalOperator_apply]
  rw [he]
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hM 0)) (l2DiagonalValue_norm_le _ _ hM)
  · have h := (l2DiagonalOperator (coordinateCompressionErrorCoeff S) M hM).le_opNorm (l2CoordinateVector (𝕜 := 𝕜) i)
    rw [l2DiagonalOperator_coordinateVector,l2CoordinateVector_norm,mul_one,lp.norm_single (by norm_num),hi] at h
    exact h

/-- Missing first direction: norm error exactly 1.
Math Workspace anchor: h-0f52f781a12aef39 压缩遗漏方向的解 -/
theorem coordinateCompressionMissing_error (n : ℕ) :
    ‖coordinateCompressionT (𝕜 := 𝕜) - galerkinLift coordinateCompressionT (coordinateCompressionSpace (coordinateCompressionMissing n))‖ = 1 := by
  refine coordinateCompression_error_norm _ _ ?_ 0 ?_
  · intro j; unfold coordinateCompressionErrorCoeff; split
    · simp
    · exact coordinateCompressionCoeff_norm j
  · simp [coordinateCompressionErrorCoeff,coordinateCompressionMissing_mem,coordinateCompressionCoeff]

/-- The original n≥1 compression is exactly the half-weight second coordinate. -/
theorem coordinateCompressionMissing_compression (n : ℕ) (hn : 0<n) (x : ℓ₂) :
    (galerkinLift (coordinateCompressionT (𝕜 := 𝕜)) (coordinateCompressionSpace (𝕜 := 𝕜) (coordinateCompressionMissing n))) x =
      ((1:𝕜)/2*x 1) • l2CoordinateVector 1 := by
  unfold galerkinLift
  rw [← coordinateCompressionP_eq_projection]
  apply lp.ext; funext j
  change coordinateCompressionP (coordinateCompressionMissing n) (coordinateCompressionT (coordinateCompressionP (coordinateCompressionMissing n) x)) j =
    ((1:𝕜)/2*x 1)*l2CoordinateVector (𝕜 := 𝕜) 1 j
  rw [coordinateCompressionP_apply,coordinateCompressionT_apply,coordinateCompressionP_apply]
  by_cases h0 : j=0
  · subst j; simp [coordinateCompressionMissing_mem,l2CoordinateVector,lp.single_apply]
  · by_cases h1 : j=1
    · subst j; simp [coordinateCompressionMissing_mem,show 1≤n by omega,coordinateCompressionCoeff,l2CoordinateVector,lp.single_apply]
    · simp [coordinateCompressionCoeff,h0,h1,l2CoordinateVector,lp.single_apply]

theorem coordinateCompressionMissing_not_strong :
    ¬ Tendsto (fun n => galerkinProjection (coordinateCompressionSpace (𝕜 := 𝕜) (coordinateCompressionMissing n)) (l2CoordinateVector 0)) atTop (𝓝 (l2CoordinateVector 0)) := by
  have he (n : ℕ) : galerkinProjection (coordinateCompressionSpace (𝕜 := 𝕜) (coordinateCompressionMissing n)) (l2CoordinateVector 0) = 0 := by
    rw [← coordinateCompressionP_eq_projection]
    apply lp.ext; funext j
    rw [coordinateCompressionP_apply]
    change (if j ∈ coordinateCompressionMissing n then l2CoordinateVector (𝕜 := 𝕜) 0 j else 0) = 0
    by_cases h : j=0
    · subst j; simp [coordinateCompressionMissing_mem]
    · simp [l2CoordinateVector,lp.single_apply,Pi.single_eq_of_ne h]
  intro h
  have hl := tendsto_nhds_unique h (show Tendsto (fun n => galerkinProjection (coordinateCompressionSpace (𝕜 := 𝕜) (coordinateCompressionMissing n)) (l2CoordinateVector 0)) atTop (𝓝 0) by simpa only [he] using tendsto_const_nhds)
  simpa [hl] using l2CoordinateVector_norm (𝕜 := 𝕜) 0

theorem coordinateCompressionHead_one_error :
    ‖coordinateCompressionT (𝕜 := 𝕜) - galerkinLift coordinateCompressionT (coordinateCompressionSpace (Finset.range 1))‖ = 1/2 := by
  refine coordinateCompression_error_norm _ _ ?_ 1 ?_
  · intro j
    by_cases h0 : j=0
    · subst j; simp [coordinateCompressionErrorCoeff]
    · by_cases h1 : j=1
      · subst j; norm_num [coordinateCompressionErrorCoeff,coordinateCompressionCoeff]
      · simp [coordinateCompressionErrorCoeff,coordinateCompressionCoeff,h0,h1]
  · norm_num [coordinateCompressionErrorCoeff,coordinateCompressionCoeff]

theorem coordinateCompressionHead_error_zero (n : ℕ) (hn : 2 ≤ n) :
    galerkinLift (coordinateCompressionT (𝕜 := 𝕜)) (coordinateCompressionSpace (Finset.range n)) = coordinateCompressionT := by
  have he : coordinateCompressionT (𝕜 := 𝕜) - galerkinLift coordinateCompressionT (coordinateCompressionSpace (Finset.range n)) = 0 := by
    apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext j
    rw [coordinateCompression_error_apply (𝕜 := 𝕜)]
    change coordinateCompressionErrorCoeff (Finset.range n) j * x j = 0
    by_cases hj : j<n
    · simp [coordinateCompressionErrorCoeff,hj]
    · have h0 : j≠0 := by omega
      have h1 : j≠1 := by omega
      simp [coordinateCompressionErrorCoeff,coordinateCompressionCoeff,hj,h0,h1]
  exact (sub_eq_zero.mp he).symm

/-- Math Workspace anchor: h-1ac051af2ef39218 压缩遗漏方向 -/
theorem coordinateCompression_exercise (n : ℕ) (hn : 0<n) :
    (∀ z : 𝕜, HasEigenvalue (coordinateCompressionA (𝕜 := 𝕜) (coordinateCompressionMissing n)) z ↔ z=(1:𝕜)/2 ∨ (z=0 ∧ 1<n)) ∧
    ‖coordinateCompressionT (𝕜 := 𝕜) - galerkinLift coordinateCompressionT (coordinateCompressionSpace (coordinateCompressionMissing n))‖ = 1 ∧
    (¬ Tendsto (fun n => galerkinProjection (coordinateCompressionSpace (𝕜 := 𝕜) (coordinateCompressionMissing n)) (l2CoordinateVector 0)) atTop (𝓝 (l2CoordinateVector 0))) ∧
    ‖coordinateCompressionT (𝕜 := 𝕜) - galerkinLift coordinateCompressionT (coordinateCompressionSpace (Finset.range 1))‖ = 1/2 ∧
    (2≤n → galerkinLift (coordinateCompressionT (𝕜 := 𝕜)) (coordinateCompressionSpace (Finset.range n)) = coordinateCompressionT) :=
  ⟨coordinateCompressionMissing_spectrum n hn,coordinateCompressionMissing_error n,coordinateCompressionMissing_not_strong,coordinateCompressionHead_one_error,coordinateCompressionHead_error_zero n⟩

end MathLibrary.FunctionalAnalysis
