import MathLibrary.HomologicalAlgebra.CyclicModules

set_option autoImplicit false
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace MathLibrary.HomologicalAlgebra.CyclicLocalLift

abbrev Z := ModuleCat.of ℤ ℤ
abbrev B := ModuleCat.of ℤ (ZMod 2)

/-- Reuse the actual cyclic short exact sequence's quotient arrow. -/
abbrev reduction : Z ⟶ B := (cyclicIntegerSequence 2).g

theorem reduction_epi : Epi reduction :=
  (cyclicIntegerSequence_shortExact (m := 2) (by decide)).epi_g

/-- A cyclic group of order two has no nonzero maps to the torsion-free
module of integers. Reuse the established cyclic Hom computation. -/
theorem all_hom_zero (f : B ⟶ Z) : f = 0 := by
  let E := zmod_hom_torsion Z 2
  apply E.injective
  rw [map_zero]
  apply Subtype.ext
  have h := (E f).property
  change (2 : ℤ) * (E f).val = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (by decide)

/-- The identity of the residue module cannot be lifted through reduction. -/
theorem identity_has_no_lift : ¬ ∃ y : B ⟶ Z, y ≫ reduction = 𝟙 B := by
  rintro ⟨y,hy⟩
  rw [all_hom_zero y,zero_comp] at hy
  have h := congrArg (fun f : B ⟶ B => f.hom (1 : ZMod 2)) hy
  exact (by decide : (0 : ZMod 2) ≠ 1) h

/-- The quotient arrow itself is an epimorphic refinement, and the identity
of Z is the required lift of id_B after refining its source. -/
theorem epi_local_identity_lift :
    Epi reduction ∧ (𝟙 Z) ≫ reduction = reduction ≫ (𝟙 B) :=
  ⟨reduction_epi,by simp⟩

/-- Both claims of the exact source exercise, with an explicit epimorphism
and explicit lifting morphism. -/
theorem complete_exercise :
    (¬ ∃ y : B ⟶ Z, y ≫ reduction = 𝟙 B) ∧
    ∃ (e : Z ⟶ B) (h : Z ⟶ Z), Epi e ∧ h ≫ reduction = e ≫ 𝟙 B :=
  ⟨identity_has_no_lift,reduction,𝟙 Z,epi_local_identity_lift⟩

end MathLibrary.HomologicalAlgebra.CyclicLocalLift
