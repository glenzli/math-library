import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-! # Exercise 36.4: the side conditions follow by actual linear-map algebra.
We prove precisely the displayed HI and H² identities independently of the
full perturbation theorem. A may be any actual endomorphism. This isolates
which of the original side conditions is used in each proof. -/
namespace MathLibrary.HomologicalAlgebra.PerturbedSideConditions

universe u v w
variable {R : Type u} {C : Type v} {K : Type w}
variable [Ring R] [AddCommGroup C] [Module R C] [AddCommGroup K] [Module R K]
local notation "E" => Module.End R C

/-- The actual adjusted homotopy, h−hAh. -/
def adjustedH (h A : E) : E := h-h*A*h

/-- The actual adjusted inclusion, i−hAi. -/
def adjustedI (h A : E) (i : K →ₗ[R] C) : K →ₗ[R] C := i-h.comp (A.comp i)

/-- The actual adjusted projection, p−pAh. -/
def adjustedP (h A : E) (p : C →ₗ[R] K) : C →ₗ[R] K := p-p.comp (A.comp h)

theorem adjustedH_apply (h A : E) (x : C) : adjustedH h A x = h x-h (A (h x)) := rfl

theorem adjustedI_apply (h A : E) (i : K →ₗ[R] C) (x : K) :
    adjustedI h A i x = i x-h (A (i x)) := rfl

theorem adjustedP_apply (h A : E) (p : C →ₗ[R] K) (x : C) :
    adjustedP h A p x = p x-p (A (h x)) := rfl

/-- The four terms of the actual typed HI composite. -/
theorem HI_four_terms (h A : E) (i : K →ₗ[R] C) :
    (adjustedH h A).comp (adjustedI h A i) =
      h.comp i - (h*h).comp (A.comp i) - (h*A).comp (h.comp i) +
      (h*A*(h*h)).comp (A.comp i) := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.add_apply,
    adjustedH_apply,adjustedI_apply,Module.End.mul_apply,map_sub]
  abel

/-- Each of the four terms vanishes for exactly the two hypotheses hi=0
and h²=0, with no projection present in the assumptions. -/
theorem HI_terms_zero (h A : E) (i : K →ₗ[R] C) (hi : h.comp i=0) (hh : h*h=0) :
    h.comp i=0 ∧ (h*h).comp (A.comp i)=0 ∧ (h*A).comp (h.comp i)=0 ∧
    (h*A*(h*h)).comp (A.comp i)=0 := by
  refine ⟨hi,?_,?_,?_⟩
  · rw [hh,LinearMap.zero_comp]
  · rw [hi,LinearMap.comp_zero]
  · rw [hh,mul_zero,LinearMap.zero_comp]

theorem HI_zero (h A : E) (i : K →ₗ[R] C) (hi : h.comp i=0) (hh : h*h=0) :
    (adjustedH h A).comp (adjustedI h A i)=0 := by
  rw [HI_four_terms]
  obtain ⟨a,b,_c,d⟩ := HI_terms_zero h A i hi hh
  simp only [a,b,d,LinearMap.comp_zero,sub_zero,add_zero]

/-- The four terms of (h−hAh)², exposing adjacent h² factors. -/
theorem H_square_four_terms (h A : E) :
    adjustedH h A * adjustedH h A =
      h*h - (h*h)*A*h - h*A*(h*h) + h*A*(h*h)*A*h := by
  unfold adjustedH
  noncomm_ring

/-- Unlike HI=0, this identity needs only h²=0. -/
theorem H_square_zero (h A : E) (hh : h*h=0) : adjustedH h A * adjustedH h A=0 := by
  rw [H_square_four_terms,hh]
  simp

/-- The alternative side condition uses ph=0, as explained in the paired
solution; hi is not an assumption of this theorem. -/
theorem PH_four_terms (h A : E) (p : C →ₗ[R] K) :
    (adjustedP h A p).comp (adjustedH h A) =
      p.comp h - (p.comp h).comp (A*h) - p.comp (A*(h*h)) +
      p.comp (A*(h*h)*A*h) := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.add_apply,
    adjustedP_apply,adjustedH_apply,Module.End.mul_apply,map_sub]
  abel

theorem PH_zero (h A : E) (p : C →ₗ[R] K) (ph : p.comp h=0) (hh : h*h=0) :
    (adjustedP h A p).comp (adjustedH h A)=0 := by
  rw [PH_four_terms,ph,hh]
  simp

/-- Complete direct proof of the two requested side conditions, using
only hi=0 and h²=0, with the explicit terms above. -/
theorem required_conditions (h A : E) (i : K →ₗ[R] C) (hi : h.comp i=0) (hh : h*h=0) :
    (adjustedH h A).comp (adjustedI h A i)=0 ∧ (adjustedH h A)^2=0 := by
  exact ⟨HI_zero h A i hi hh, by rw [pow_two,H_square_zero h A hh]⟩

end MathLibrary.HomologicalAlgebra.PerturbedSideConditions
