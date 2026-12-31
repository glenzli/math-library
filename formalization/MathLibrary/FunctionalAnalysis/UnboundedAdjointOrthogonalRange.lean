-- Candidate Lemma 17.1: actual densely-defined partial operators; no total extension.
import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option autoImplicit false
noncomputable section
namespace MathLibrary.FunctionalAnalysis
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The actual shift on the original domain, not on an arbitrarily extended operator. -/
def partialShift (A : H →ₗ.[ℂ] H) (z : ℂ) : A.domain →ₗ[ℂ] H :=
  A.toFun - z • A.domain.subtype

omit [CompleteSpace H] in
@[simp] theorem partialShift_apply (A : H →ₗ.[ℂ] H) (z : ℂ) (x : A.domain) :
    partialShift A z x = A x - z • (x : H) := rfl

/-- The shifted range orthogonal complement really is the kernel of the
adjoint shifted by the complex conjugate, viewed as a submodule of H, not merely
an abstract kernel inside the adjoint domain. Mathlib uses the second-linear
inner product; the textbook uses its conjugate convention. -/
theorem unboundedAdjoint_shift_orthogonal_range (A : H →ₗ.[ℂ] H)
    (hd : Dense (A.domain : Set H)) (z : ℂ) :
    (LinearMap.range (partialShift A z)).orthogonal =
      (LinearMap.ker (partialShift A.adjoint (star z))).map A.adjoint.domain.subtype := by
  ext y
  rw [Submodule.mem_orthogonal', Submodule.mem_map]
  constructor
  · intro hy
    have hform (x : A.domain) : ⟪star z • y, (x : H)⟫ = ⟪y, A x⟫ := by
      have hzero := hy (partialShift A z x) (LinearMap.mem_range_self _ x)
      rw [partialShift_apply, inner_sub_right, inner_smul_right, sub_eq_zero] at hzero
      simp only [inner_smul_left, starRingEnd_apply, star_star]
      exact hzero.symm
    have hyD : y ∈ A.adjoint.domain :=
      LinearPMap.mem_adjoint_domain_of_exists y ⟨star z • y, hform⟩
    let u : A.adjoint.domain := ⟨y, hyD⟩
    refine ⟨u, ?_, rfl⟩
    rw [LinearMap.mem_ker, partialShift_apply]
    exact sub_eq_zero.mpr (LinearPMap.adjoint_apply_eq hd u hform)
  · rintro ⟨u, hu, rfl⟩
    rw [LinearMap.mem_ker, partialShift_apply, sub_eq_zero] at hu
    intro v hv
    obtain ⟨x, rfl⟩ := hv
    have hform := LinearPMap.adjoint_isFormalAdjoint hd u x
    change ⟪A.adjoint u, (x : H)⟫ = ⟪(u : H), A x⟫ at hform
    simp only [hu, inner_smul_left, starRingEnd_apply, star_star] at hform
    change ⟪(u : H), partialShift A z x⟫ = 0
    rw [partialShift_apply, inner_sub_right, inner_smul_right, ← hform, sub_self]

/-- Complete original lemma: actual adjoint closedness reused exactly, and
the shifted orthogonal range identity for every complex parameter. -/
theorem unboundedAdjoint_source_17_1 (A : H →ₗ.[ℂ] H)
    (hd : Dense (A.domain : Set H)) :
    A.adjoint.IsClosed ∧ ∀ z : ℂ,
      (LinearMap.range (partialShift A z)).orthogonal =
      (LinearMap.ker (partialShift A.adjoint (star z))).map A.adjoint.domain.subtype :=
  ⟨LinearPMap.adjoint_isClosed hd, unboundedAdjoint_shift_orthogonal_range A hd⟩
end MathLibrary.FunctionalAnalysis
