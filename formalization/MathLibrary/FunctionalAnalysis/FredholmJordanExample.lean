-- Exercise 14.2 and complete paired answer on actual complex ℓ².
import MathLibrary.FunctionalAnalysis.FredholmRankOneExample
import Mathlib.Analysis.Normed.Operator.FredholmAlternative
set_option autoImplicit false
noncomputable section
open Set Module End InnerProductSpace
open scoped InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
local notation "ℓ₂" => lp (fun _ : ℕ => ℂ) 2
local notation "Op" => ℓ₂ →L[ℂ] ℓ₂
local notation "e₀" => l2CoordinateVector (𝕜 := ℂ) 0
local notation "e₁" => l2CoordinateVector (𝕜 := ℂ) 1
local notation "V" => Submodule.span ℂ ({e₀,e₁}:Set ℓ₂)

/-- Actual ℓ² operator, no artificial two-dimensional replacement. -/
def fredholmJordanK : Op := fredholmRankOneK+rankOne ℂ e₁ e₁
def fredholmJordanT : Op := 1-fredholmJordanK

theorem fredholmJordanK_formula (x : ℓ₂) :
    fredholmJordanK x=(x 0+x 1) • e₀+x 1 • e₁ := by
  rw [fredholmJordanK,ContinuousLinearMap.add_apply,fredholmRankOneK_formula,rankOne_apply,fredholm_basis_inner]

theorem fredholmJordanK_finite : FiniteDimensional ℂ (LinearMap.range fredholmJordanK.toLinearMap) := by
  letI : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite _ ((Set.finite_singleton e₁).insert e₀)
  have hle : LinearMap.range fredholmJordanK.toLinearMap ≤ V := by
    rintro _ ⟨x,rfl⟩
    change fredholmJordanK x ∈ V
    rw [fredholmJordanK_formula]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

theorem fredholmJordanK_compact : IsCompactOperator fredholmJordanK :=
  finiteRank_isCompactOperator _ fredholmJordanK_finite

theorem fredholmJordanK_apply (x : ℓ₂) (j : ℕ) :
    fredholmJordanK x j=if j=0 then x 0+x 1 else if j=1 then x 1 else 0 := by
  rw [fredholmJordanK_formula]
  change (x 0+x 1)*e₀ j+x 1*e₁ j=_
  by_cases h0:j=0
  · subst j; simp [l2CoordinateVector,lp.single_apply]
  by_cases h1:j=1
  · subst j; simp [l2CoordinateVector,lp.single_apply]
  · simp [h0,h1,l2CoordinateVector,lp.single_apply,Pi.single_eq_of_ne]

theorem fredholmJordanT_apply (x : ℓ₂) (j : ℕ) :
    fredholmJordanT x j=if j=0 then -x 1 else if j=1 then 0 else x j := by
  unfold fredholmJordanT
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
  change x j-fredholmJordanK x j=_
  rw [fredholmJordanK_apply]
  by_cases h0:j=0
  · subst j; simp
  by_cases h1:j=1
  · subst j; simp
  · simp [h0,h1]

theorem fredholmJordanT_sq_apply (x : ℓ₂) (j : ℕ) :
    (fredholmJordanT^2 : Op) x j=if j=0 ∨ j=1 then 0 else x j := by
  rw [pow_two,ContinuousLinearMap.mul_apply]
  simp only [fredholmJordanT_apply]
  by_cases h0:j=0
  · subst j; simp
  by_cases h1:j=1
  · subst j; simp
  · simp [h0,h1]

theorem fredholmJordan_two_span_zero (x : ℓ₂) (hx : x∈V) (j : ℕ)
    (h0:j≠0) (h1:j≠1) : x j=0 := by
  let W := LinearMap.ker (l2DiagonalCoord (𝕜 := ℂ) j).toLinearMap
  have hle : V ≤ W := by
    apply Submodule.span_le.mpr
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl
    · change e₀ j=0
      simp [l2CoordinateVector,lp.single_apply,Pi.single_eq_of_ne h0]
    · change e₁ j=0
      simp [l2CoordinateVector,lp.single_apply,Pi.single_eq_of_ne h1]
  exact hle hx

theorem fredholmJordan_two_span_iff (x : ℓ₂) :
    x∈V ↔ ∀ j:ℕ,j≠0 → j≠1 → x j=0 := by
  refine ⟨fredholmJordan_two_span_zero x,fun hx => ?_⟩
  have he : x=x 0 • e₀+x 1 • e₁ := by
    apply lp.ext; funext j
    change x j=x 0*e₀ j+x 1*e₁ j
    by_cases h0:j=0
    · subst j; simp [l2CoordinateVector,lp.single_apply]
    by_cases h1:j=1
    · subst j; simp [l2CoordinateVector,lp.single_apply]
    · simp [h0,h1,hx j h0 h1,l2CoordinateVector,lp.single_apply,Pi.single_eq_of_ne]
  rw [he]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem fredholmJordan_one_span_iff (x : ℓ₂) :
    x∈ℂ ∙ e₀ ↔ ∀ j:ℕ,j≠0 → x j=0 := by
  constructor
  · intro hx j hj
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    change c*e₀ j=0
    simp [l2CoordinateVector,lp.single_apply,Pi.single_eq_of_ne hj]
  · intro hx
    refine Submodule.mem_span_singleton.mpr ⟨x 0,?_⟩
    apply lp.ext; funext j
    change x 0*e₀ j=x j
    by_cases hj:j=0
    · subst j; simp [l2CoordinateVector,lp.single_apply]
    · simp [hj,hx j hj,l2CoordinateVector,lp.single_apply,Pi.single_eq_of_ne]

theorem fredholmJordanT_ker : LinearMap.ker fredholmJordanT.toLinearMap=ℂ ∙ e₀ := by
  ext x
  change fredholmJordanT x=0 ↔ _
  rw [fredholmJordan_one_span_iff]
  constructor
  · intro h j hj
    have hcoord (k:ℕ) : fredholmJordanT x k=0 := by rw [h]; rfl
    by_cases h1:j=1
    · subst j
      simpa [fredholmJordanT_apply] using hcoord 0
    · simpa [fredholmJordanT_apply,hj,h1] using hcoord j
  · intro h
    apply lp.ext; funext j
    change fredholmJordanT x j=0
    rw [fredholmJordanT_apply]
    by_cases h0:j=0
    · subst j; simp [h 1 (by decide)]
    by_cases h1:j=1
    · subst j; simp
    · simp [h0,h1,h j h0]

theorem fredholmJordanT_sq_ker :
    LinearMap.ker (fredholmJordanT^2 : Op).toLinearMap=V := by
  ext x
  change (fredholmJordanT^2 : Op) x=0 ↔ _
  rw [fredholmJordan_two_span_iff]
  constructor
  · intro h j h0 h1
    have hcoord := congrArg (fun u:ℓ₂ => u j) h
    change (fredholmJordanT^2 : Op) x j=0 at hcoord
    rw [fredholmJordanT_sq_apply,if_neg (fun h => h.elim h0 h1)] at hcoord
    exact hcoord
  · intro h
    apply lp.ext; funext j
    change (fredholmJordanT^2 : Op) x j=0
    rw [fredholmJordanT_sq_apply]
    by_cases hj:j=0 ∨ j=1
    · simp [hj]
    · have h0 : j≠0 := fun h => hj (Or.inl h)
      have h1 : j≠1 := fun h => hj (Or.inr h)
      simp [h0,h1,h j h0 h1]

def fredholmJordanSolution (y:ℓ₂) (c:ℂ) : ℓ₂ :=
  y+(c-y 0) • e₀+(-y 0-y 1) • e₁

theorem fredholmJordanSolution_apply (y:ℓ₂) (c:ℂ) (j:ℕ) :
    fredholmJordanSolution y c j=if j=0 then c else if j=1 then -y 0 else y j := by
  change y j+(c-y 0)*e₀ j+(-y 0-y 1)*e₁ j=_
  by_cases h0:j=0
  · subst j; simp [l2CoordinateVector,lp.single_apply]
  by_cases h1:j=1
  · subst j; simp [l2CoordinateVector,lp.single_apply]
  · simp [h0,h1,l2CoordinateVector,lp.single_apply,Pi.single_eq_of_ne]

theorem fredholmJordanT_solution (x y:ℓ₂) :
    fredholmJordanT x=y ↔ y 1=0 ∧ ∃ c:ℂ,x=fredholmJordanSolution y c := by
  constructor
  · intro h
    have hcoord (j:ℕ) := congrArg (fun u:ℓ₂ => u j) h
    have hy : y 1=0 := by simpa [fredholmJordanT_apply] using (hcoord 1).symm
    have hx : x 1= -y 0 := by
      have h0 : -x 1=y 0 := by simpa [fredholmJordanT_apply] using hcoord 0
      linear_combination -h0
    refine ⟨hy,x 0,?_⟩
    apply lp.ext; funext j
    rw [fredholmJordanSolution_apply]
    by_cases h0:j=0
    · subst j; simp
    by_cases h1:j=1
    · subst j; simpa using hx
    · simpa [fredholmJordanT_apply,h0,h1] using hcoord j
  · rintro ⟨hy,c,rfl⟩
    apply lp.ext; funext j
    simp only [fredholmJordanT_apply,fredholmJordanSolution_apply]
    by_cases h0:j=0
    · subst j; simp
    by_cases h1:j=1
    · subst j; simp [hy]
    · simp [h0,h1]

theorem fredholmJordanT_range (y:ℓ₂) :
    y∈LinearMap.range fredholmJordanT.toLinearMap ↔ y 1=0 := by
  constructor
  · rintro ⟨x,hx⟩
    exact ((fredholmJordanT_solution x y).mp hx).1
  · intro hy
    exact ⟨fredholmJordanSolution y 0,(fredholmJordanT_solution _ _).mpr ⟨hy,0,rfl⟩⟩

theorem fredholmJordan_zero_eigenvector (x:ℓ₂) :
    fredholmJordanK x=0 ↔ x 0=0 ∧ x 1=0 := by
  constructor
  · intro h
    have h0 := congrArg (fun u:ℓ₂ => u 0) h
    have h1 := congrArg (fun u:ℓ₂ => u 1) h
    change fredholmJordanK x 0=0 at h0
    change fredholmJordanK x 1=0 at h1
    simp [fredholmJordanK_apply] at h0 h1
    exact ⟨by simpa [h1] using h0,h1⟩
  · rintro ⟨h0,h1⟩
    simp [fredholmJordanK_formula,h0,h1]

theorem fredholmJordan_one_eigenvector (x:ℓ₂) :
    fredholmJordanK x=x ↔ x∈ℂ ∙ e₀ := by
  have ht : fredholmJordanT x=0 ↔ fredholmJordanK x=x := by
    unfold fredholmJordanT
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,sub_eq_zero,eq_comm]
  rw [← ht,← fredholmJordanT_ker]
  rfl

theorem fredholmJordan_nonzero_eigenvector (z:ℂ) (hz:z≠0) (x:ℓ₂) (hx:x≠0)
    (h:fredholmJordanK x=z • x) : z=1 ∧ x∈ℂ ∙ e₀ := by
  have hcoord (j:ℕ) : fredholmJordanK x j=z*x j := congrArg (fun u:ℓ₂ => u j) h
  have hrest (j:ℕ) (h0:j≠0) (h1:j≠1) : x j=0 := by
    have he:=hcoord j
    rw [fredholmJordanK_apply,if_neg h0,if_neg h1] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hz
  have he0 : x 0+x 1=z*x 0 := by simpa [fredholmJordanK_apply] using hcoord 0
  have he1 : x 1=z*x 1 := by simpa [fredholmJordanK_apply] using hcoord 1
  have hz1 : z=1 := by
    by_contra hn
    have h1 : x 1=0 := by
      by_contra h1
      apply hn
      apply mul_right_cancel₀ h1
      simpa using he1.symm
    have h0 : x 0=0 := by
      by_contra h0
      apply hn
      apply mul_right_cancel₀ h0
      simpa [h1] using he0.symm
    apply hx
    apply lp.ext; funext j
    change x j=0
    by_cases hj0:j=0
    · subst j; exact h0
    by_cases hj1:j=1
    · subst j; exact h1
    · exact hrest j hj0 hj1
  subst z
  exact ⟨rfl,(fredholmJordan_one_eigenvector x).mp (by simpa using h)⟩

theorem fredholmJordan_eigenvalues (z:ℂ) :
    HasEigenvalue fredholmJordanK.toLinearMap z ↔ z=0 ∨ z=1 := by
  constructor
  · intro h
    by_cases hz:z=0
    · exact Or.inl hz
    obtain ⟨x,hx,hne⟩:=h.exists_hasEigenvector
    exact Or.inr (fredholmJordan_nonzero_eigenvector z hz x hne (mem_eigenspace_iff.mp hx)).1
  · rintro (rfl|rfl)
    · let x := l2CoordinateVector (𝕜 := ℂ) 2
      apply hasEigenvalue_of_hasEigenvector (x:=x)
      refine ⟨mem_eigenspace_iff.mpr ?_,?_⟩
      · change fredholmJordanK x=(0:ℂ) • x
        rw [zero_smul,fredholmJordan_zero_eigenvector]
        simp [x,l2CoordinateVector,lp.single_apply]
      · intro h; have hn:=l2CoordinateVector_norm (𝕜 := ℂ) 2
        change ‖x‖=1 at hn; simp [h] at hn
    · apply hasEigenvalue_of_hasEigenvector (x:=e₀)
      refine ⟨mem_eigenspace_iff.mpr ?_,?_⟩
      · change fredholmJordanK e₀=(1:ℂ) • e₀
        rw [one_smul,fredholmJordan_one_eigenvector]
        exact Submodule.subset_span (by simp)
      · intro h; have hn:=l2CoordinateVector_norm (𝕜 := ℂ) 0
        simp [h] at hn

theorem fredholmJordan_spectrum : spectrum ℂ fredholmJordanK=({0,1}:Set ℂ) := by
  ext z
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  by_cases hz:z=0
  · subst z
    have he := (fredholmJordan_eigenvalues 0).mpr (Or.inl rfl)
    rw [ContinuousLinearMap.spectrum_eq]
    simp [he.mem_spectrum]
  · rw [← fredholmJordanK_compact.hasEigenvalue_iff_mem_spectrum hz,fredholmJordan_eigenvalues]

/-- On the actual first-two-coordinate plane, every eigenvector lies in
the one-dimensional e₀-line; the entire plane cannot be generated by them. -/
theorem fredholmJordan_no_eigenbasis :
    Submodule.span ℂ {x:ℓ₂ | x∈V ∧ ∃ z:ℂ,HasEigenvector fredholmJordanK.toLinearMap z x} ≠ V := by
  have hle : Submodule.span ℂ {x:ℓ₂ | x∈V ∧ ∃ z:ℂ,HasEigenvector fredholmJordanK.toLinearMap z x} ≤ ℂ ∙ e₀ := by
    apply Submodule.span_le.mpr
    rintro x ⟨hx,z,hz⟩
    obtain ⟨hm,hne⟩:=hz
    have h := mem_eigenspace_iff.mp hm
    by_cases hz0:z=0
    · subst z
      have hzero : fredholmJordanK x=0 := by simpa using h
      obtain ⟨h0,h1⟩ := (fredholmJordan_zero_eigenvector x).mp hzero
      apply (fredholmJordan_one_span_iff x).mpr
      intro j hj
      by_cases hj1:j=1
      · subst j; exact h1
      · exact fredholmJordan_two_span_zero x hx j hj hj1
    · exact (fredholmJordan_nonzero_eigenvector z hz0 x hne h).2
  intro he
  have hmem : e₁∈V := Submodule.subset_span (by simp)
  have hbad : e₁∈ℂ ∙ e₀ := hle (he.symm ▸ hmem)
  have hh := (fredholmJordan_one_span_iff e₁).mp hbad 1 (by decide)
  simp [l2CoordinateVector,lp.single_apply] at hh

end MathLibrary.FunctionalAnalysis
