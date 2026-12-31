-- The actual rank-one Fredholm example on real or complex ℓ².
import MathLibrary.FunctionalAnalysis.CompactL2Diagonal
import MathLibrary.FunctionalAnalysis.CompactOperatorCriteria
import Mathlib.Analysis.InnerProductSpace.Adjoint
set_option autoImplicit false
noncomputable section
open Set Module End InnerProductSpace
open scoped InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 : Type*} [RCLike 𝕜]
local notation "ℓ₂" => lp (fun _ : ℕ => 𝕜) 2
local notation "Op" => ℓ₂ →L[𝕜] ℓ₂
local notation "e₀" => l2CoordinateVector (𝕜 := 𝕜) 0
local notation "e₁" => l2CoordinateVector (𝕜 := 𝕜) 1

theorem fredholm_basis_inner (j : ℕ) (x : ℓ₂) :
    ⟪l2CoordinateVector (𝕜 := 𝕜) j,x⟫_𝕜=x j := by
  simp [l2CoordinateVector,lp.inner_single_left,RCLike.inner_apply]

/-- Genuine bounded rank-one operator on actual ℓ², zero-based indexing. -/
def fredholmRankOneK : Op := rankOne 𝕜 e₀ (e₀+e₁)
def fredholmRankOneT : Op := 1-fredholmRankOneK

theorem fredholmRankOneK_formula (x : ℓ₂) : fredholmRankOneK x=(x 0+x 1) • e₀ := by
  rw [fredholmRankOneK,rankOne_apply,inner_add_left,fredholm_basis_inner,fredholm_basis_inner]

theorem fredholmRankOneK_finite : FiniteDimensional 𝕜 (LinearMap.range (fredholmRankOneK (𝕜 := 𝕜)).toLinearMap) := by
  have hle : LinearMap.range (fredholmRankOneK (𝕜 := 𝕜)).toLinearMap ≤ 𝕜 ∙ e₀ := by
    rintro _ ⟨x,rfl⟩
    change fredholmRankOneK x ∈ 𝕜 ∙ e₀
    rw [fredholmRankOneK_formula]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

theorem fredholmRankOneK_compact : IsCompactOperator (fredholmRankOneK (𝕜 := 𝕜)) :=
  finiteRank_isCompactOperator _ fredholmRankOneK_finite

theorem fredholmRankOneT_apply (x : ℓ₂) (j : ℕ) :
    fredholmRankOneT x j = if j=0 then -x 1 else x j := by
  unfold fredholmRankOneT
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,fredholmRankOneK_formula]
  change x j-(x 0+x 1)*e₀ j = _
  by_cases hj:j=0
  · subst j; simp [l2CoordinateVector,lp.single_apply]
  · simp [hj,l2CoordinateVector,lp.single_apply,Pi.single_eq_of_ne]

/-- Precisely the presentation (c,y₂,y₃,...) in the textbook,
with arbitrary first coordinate and all other coordinates equal to y. -/
def fredholmRankOneSolution (y : ℓ₂) (c : 𝕜) : ℓ₂ := y+(c-y 0) • e₀

theorem fredholmRankOneSolution_apply (y : ℓ₂) (c : 𝕜) (j : ℕ) :
    fredholmRankOneSolution y c j = if j=0 then c else y j := by
  change y j+(c-y 0)*e₀ j=_
  by_cases hj:j=0
  · subst j; simp [l2CoordinateVector,lp.single_apply]
  · simp [hj,l2CoordinateVector,lp.single_apply,Pi.single_eq_of_ne]

theorem fredholmRankOneT_solution (x y : ℓ₂) :
    fredholmRankOneT x=y ↔ (y 0+y 1=0 ∧ ∃ c:𝕜,x=fredholmRankOneSolution y c) := by
  constructor
  · intro h
    have hcoord (j : ℕ) := congrArg (fun u:ℓ₂ => u j) h
    have h0 : -x 1=y 0 := by simpa [fredholmRankOneT_apply] using hcoord 0
    have h1 : x 1=y 1 := by simpa [fredholmRankOneT_apply] using hcoord 1
    refine ⟨by linear_combination -h0-h1, x 0,?_⟩
    apply lp.ext
    funext j
    rw [fredholmRankOneSolution_apply]
    by_cases hj:j=0
    · subst j; simp
    · simpa [fredholmRankOneT_apply,hj] using hcoord j
  · rintro ⟨hy,c,rfl⟩
    apply lp.ext
    funext j
    rw [fredholmRankOneT_apply,fredholmRankOneSolution_apply]
    by_cases hj:j=0
    · subst j
      simp
      linear_combination -hy
    · simp [fredholmRankOneSolution_apply,hj]

theorem fredholmRankOneT_range :
    ∀ y:ℓ₂, y∈LinearMap.range (fredholmRankOneT (𝕜 := 𝕜)).toLinearMap ↔ y 0+y 1=0 := by
  intro y
  constructor
  · rintro ⟨x,hx⟩
    exact ((fredholmRankOneT_solution x y).mp hx).1
  · intro hy
    refine ⟨fredholmRankOneSolution y 0,?_⟩
    exact (fredholmRankOneT_solution _ _).mpr ⟨hy,0,rfl⟩

theorem fredholmRankOneT_ker :
    LinearMap.ker (fredholmRankOneT (𝕜 := 𝕜)).toLinearMap=𝕜 ∙ e₀ := by
  ext x
  change fredholmRankOneT x=0 ↔ _
  rw [fredholmRankOneT_solution]
  simp only [lp.coeFn_zero,Pi.zero_apply,zero_add,true_and]
  constructor
  · rintro ⟨c,hc⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c,?_⟩
    unfold fredholmRankOneSolution at hc
    rw [show (0:ℓ₂) 0=0 from rfl,sub_zero,zero_add] at hc
    exact hc.symm
  · intro hx
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨c,?_⟩
    unfold fredholmRankOneSolution
    rw [show (0:ℓ₂) 0=0 from rfl,sub_zero,zero_add]
    exact hc.symm

/-- Actual Hilbert adjoint; not a separately postulated functional. -/
theorem fredholmRankOneT_adjoint_formula (x : ℓ₂) :
    ContinuousLinearMap.adjoint (fredholmRankOneT (𝕜 := 𝕜)) x=x-x 0 • (e₀+e₁) := by
  unfold fredholmRankOneT fredholmRankOneK
  rw [map_sub]
  simp only [ContinuousLinearMap.one_def,ContinuousLinearMap.adjoint_id,adjoint_rankOne,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,rankOne_apply,fredholm_basis_inner]

theorem fredholmRankOneT_adjoint_ker :
    LinearMap.ker (ContinuousLinearMap.adjoint (fredholmRankOneT (𝕜 := 𝕜))).toLinearMap =
      𝕜 ∙ (e₀+e₁) := by
  ext x
  change ContinuousLinearMap.adjoint (fredholmRankOneT (𝕜 := 𝕜)) x=0 ↔ _
  rw [fredholmRankOneT_adjoint_formula,sub_eq_zero]
  constructor
  · intro h
    exact Submodule.mem_span_singleton.mpr ⟨x 0,h.symm⟩
  · intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have h0 : x 0=c := by
      have h := congrArg (fun v:ℓ₂ => v 0) hc
      change c*(e₀ 0+e₁ 0)=x 0 at h
      simpa [l2CoordinateVector,lp.single_apply] using h.symm
    rw [h0]
    exact hc.symm

theorem fredholmRankOne_orthogonal_compatibility (y : ℓ₂) :
    (∀ z∈LinearMap.ker (ContinuousLinearMap.adjoint (fredholmRankOneT (𝕜 := 𝕜))).toLinearMap,
      ⟪z,y⟫_𝕜=0) ↔ y 0+y 1=0 := by
  rw [fredholmRankOneT_adjoint_ker]
  constructor
  · intro h
    have hz := h (e₀+e₁) (Submodule.subset_span (by simp))
    simpa [inner_add_left,fredholm_basis_inner] using hz
  · intro hy z hz
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [inner_smul_left,inner_add_left,fredholm_basis_inner,fredholm_basis_inner,hy,mul_zero]

/-- Source counterexample: y₁+y₂=0 does not mean y₁=0. -/
theorem fredholmRankOne_wrong_compatibility :
    ∃ y:ℓ₂, y 0≠0 ∧ y∈LinearMap.range (fredholmRankOneT (𝕜 := 𝕜)).toLinearMap := by
  refine ⟨e₀-e₁,?_,?_⟩
  · change e₀ 0-e₁ 0≠0
    simp [l2CoordinateVector,lp.single_apply]
  · apply (fredholmRankOneT_range _).mpr
    change e₀ 0-e₁ 0+(e₀ 1-e₁ 1)=0
    simp [l2CoordinateVector,lp.single_apply]

end MathLibrary.FunctionalAnalysis
