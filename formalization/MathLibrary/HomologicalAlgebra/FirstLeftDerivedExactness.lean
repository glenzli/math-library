import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex ZeroObject

namespace MathLibrary.HomologicalAlgebra.FirstLeftDerivedExactness

variable {A D : Type*} [Category A] [Category D] [Abelian A] [Abelian D]

section Resolution

variable {X : A} (P : ProjectiveResolution X)

/-- The actual augmentation kernel of a projective resolution. -/
noncomputable abbrev relationObject := kernel (P.π.f 0)

noncomputable def relationInclusion : relationObject P ⟶ P.complex.X 0 :=
  kernel.ι (P.π.f 0)

noncomputable def relationPresentation : P.complex.X 1 ⟶ relationObject P :=
  kernel.lift _ (P.complex.d 1 0) P.complex_d_comp_π_f_zero

@[reassoc] theorem relationPresentation_comp :
    relationPresentation P ≫ relationInclusion P = P.complex.d 1 0 := by
  simp [relationPresentation,relationInclusion]

theorem relationPresentation_epi : Epi (relationPresentation P) := by
  rw [epi_iff_surjective_up_to_refinements]
  intro Y y
  obtain ⟨Z, e, he, z, hz⟩ := P.exact₀.exact_up_to_refinements
    (y ≫ relationInclusion P) (by simp [relationInclusion])
  refine ⟨Z,e,he,z,?_⟩
  apply (cancel_mono (kernel.ι (P.π.f 0))).1
  change (e ≫ y) ≫ relationInclusion P =
    (z ≫ relationPresentation P) ≫ relationInclusion P
  simpa only [assoc,relationPresentation_comp] using hz

@[reassoc] theorem relationPresentation_zero :
    P.complex.d 2 1 ≫ relationPresentation P = 0 := by
  apply (cancel_mono (kernel.ι (P.π.f 0))).1
  change (P.complex.d 2 1 ≫ relationPresentation P) ≫ relationInclusion P =
    0 ≫ relationInclusion P
  rw [assoc,relationPresentation_comp,HomologicalComplex.d_comp_d,zero_comp]

variable [HasProjectiveResolutions A] (F : A ⥤ D) [F.Additive]

noncomputable abbrev mappedResolution :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex

theorem mappedResolution_exact_one (h : IsZero ((F.leftDerived 1).obj X)) :
    (mappedResolution P F).ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact h.of_iso (P.isoLeftDerivedObj F 1).symm

/-- Vanishing of the actual first derived object forces the augmentation
kernel inclusion of any projective resolution to remain mono under F. -/
theorem mappedRelation_mono [PreservesFiniteColimits F]
    (h : IsZero ((F.leftDerived 1).obj X)) : Mono (F.map (relationInclusion P)) := by
  letI : Epi (relationPresentation P) := relationPresentation_epi P
  letI : Epi (F.map (relationPresentation P)) := inferInstance
  have exactRow : ((mappedResolution P F).sc' 2 1 0).Exact := by
    rw [← HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)]
    exact mappedResolution_exact_one P F h
  apply Preadditive.mono_of_cancel_zero
  intro Y y hy
  obtain ⟨Z,e,he,z,hz⟩ := surjective_up_to_refinements_of_epi
    (F.map (relationPresentation P)) y
  have hz0 : z ≫ (mappedResolution P F).d 1 0 = 0 := by
    change z ≫ F.map (P.complex.d 1 0) = 0
    rw [← relationPresentation_comp, F.map_comp, ← assoc, ← hz, assoc, hy, comp_zero]
  obtain ⟨W,e',he',w,hw⟩ := exactRow.exact_up_to_refinements z hz0
  change e' ≫ z = w ≫ F.map (P.complex.d 2 1) at hw
  letI : Epi e := he
  letI : Epi e' := he'
  apply (cancel_epi e).1
  apply (cancel_epi e').1
  rw [comp_zero,comp_zero,hz,← assoc,hw,assoc,← F.map_comp,relationPresentation_zero,
    F.map_zero,comp_zero]

end Resolution

section Pushout

variable (S : ShortComplex A) (hS : S.ShortExact)
variable (P : ProjectiveResolution S.X₃)

/-- Lift the actual projective augmentation to the middle of S. -/
noncomputable def projectiveLift : P.complex.X 0 ⟶ S.X₂ := by
  letI : Epi S.g := hS.epi_g
  exact Projective.factorThru (P.π.f 0) S.g

@[reassoc] theorem projectiveLift_comp : projectiveLift S hS P ≫ S.g = P.π.f 0 := by
  letI : Epi S.g := hS.epi_g
  exact Projective.factorThru_comp _ _

/-- The lifted augmentation sends its true kernel into the left term. -/
noncomputable def relationLift : relationObject P ⟶ S.X₁ :=
  hS.fIsKernel.lift (KernelFork.ofι (relationInclusion P ≫ projectiveLift S hS P) (by
    simp only [assoc,projectiveLift_comp,relationInclusion,kernel.condition]))

@[reassoc] theorem relationLift_comp :
    relationLift S hS P ≫ S.f = relationInclusion P ≫ projectiveLift S hS P :=
  hS.fIsKernel.fac _ WalkingParallelPair.zero

/-- The square between the projective presentation and the given inclusion
is the actual pullback of the latter along the chosen lift. -/
theorem relationPullback : IsPullback (relationLift S hS P) (relationInclusion P)
    S.f (projectiveLift S hS P) := by
  apply IsPullback.of_isLimit' ⟨relationLift_comp S hS P⟩
  refine PullbackCone.IsLimit.mk _ (fun t => kernel.lift (P.π.f 0) t.snd (by
      rw [← projectiveLift_comp S hS P, ← assoc, ← t.condition, assoc,S.zero,comp_zero])) ?_ ?_ ?_
  · intro t
    letI : Mono S.f := hS.mono_f
    apply (cancel_mono S.f).1
    simp only [assoc, relationLift_comp, relationInclusion, kernel.lift_ι_assoc]
    exact t.condition.symm
  · intro t
    simp [relationInclusion]
  · intro t m h₁ h₂
    apply (cancel_mono (kernel.ι (P.π.f 0))).1
    simpa [relationInclusion] using h₂

noncomputable abbrev presentationPushout :=
  pushout (relationLift S hS P) (relationInclusion P)

noncomputable def presentationComparison : presentationPushout S hS P ⟶ S.X₂ :=
  pushout.desc S.f (projectiveLift S hS P) (relationLift_comp S hS P)

@[reassoc] theorem presentationComparison_left :
    pushout.inl _ _ ≫ presentationComparison S hS P = S.f := by
  simp [presentationComparison]

@[reassoc] theorem presentationComparison_right :
    pushout.inr _ _ ≫ presentationComparison S hS P = projectiveLift S hS P := by
  simp [presentationComparison]

theorem presentationComparison_mono : Mono (presentationComparison S hS P) := by
  letI : Mono S.f := hS.mono_f
  exact (IsPushout.of_hasPushout _ _).mono_of_isPullback_of_mono
    (relationPullback S hS P) (presentationComparison S hS P)
    (presentationComparison_left S hS P) (presentationComparison_right S hS P)

/-- The comparison is epi: after an epi refinement, lift the image of a
test morphism to the projective term; its difference factors through S.f. -/
theorem presentationComparison_epi : Epi (presentationComparison S hS P) := by
  rw [epi_iff_surjective_up_to_refinements]
  intro Y y
  obtain ⟨Z,e,he,z,hz⟩ := surjective_up_to_refinements_of_epi
    (P.π.f 0) (y ≫ S.g)
  have hzero : (e ≫ y - z ≫ projectiveLift S hS P) ≫ S.g = 0 := by
    rw [Preadditive.sub_comp,assoc,assoc,projectiveLift_comp,← hz,sub_self]
  let a : Z ⟶ S.X₁ := hS.fIsKernel.lift (KernelFork.ofι _ hzero)
  have ha : a ≫ S.f = e ≫ y - z ≫ projectiveLift S hS P :=
    hS.fIsKernel.fac _ WalkingParallelPair.zero
  refine ⟨Z,e,he,a ≫ pushout.inl (relationLift S hS P) (relationInclusion P) +
    z ≫ pushout.inr (relationLift S hS P) (relationInclusion P),?_⟩
  rw [Preadditive.add_comp,assoc,assoc,presentationComparison_left,
    presentationComparison_right,ha,sub_add_cancel]

theorem presentationComparison_iso : IsIso (presentationComparison S hS P) := by
  letI := presentationComparison_mono S hS P
  letI := presentationComparison_epi S hS P
  exact isIso_of_mono_of_epi _

variable [HasProjectiveResolutions A] (F : A ⥤ D) [F.Additive] [PreservesFiniteColimits F]

include hS P in
/-- A right exact functor with L₁F(S.X₃)=0 preserves the actual monomorphism
in S. The square is a genuine pushout, not an assumed derived LES. -/
theorem map_mono_of_firstDerived_zero
    (h : IsZero ((F.leftDerived 1).obj S.X₃)) : Mono (F.map S.f) := by
  letI : Mono (F.map (relationInclusion P)) := mappedRelation_mono P F h
  letI := presentationComparison_iso S hS P
  have po := (IsPushout.of_hasPushout (relationLift S hS P) (relationInclusion P)).map F
  letI : Mono (F.map (pushout.inl (relationLift S hS P) (relationInclusion P))) :=
    Abelian.mono_inl_of_isColimit _ _ po.isColimit
  rw [← presentationComparison_left S hS P, F.map_comp]
  infer_instance

end Pushout

variable [HasProjectiveResolutions A] (F : A ⥤ D) [F.Additive]

/-- Complete exactness from right exactness and the vanishing of all
first left-derived values, precisely the short-exact-row formulation of
exercise 5.1. -/
theorem exact_of_firstDerived_zero
    (hre : ∀ S : ShortComplex A, S.ShortExact → (S.map F).Exact ∧ Epi (F.map S.g))
    (h : ∀ X : A, IsZero ((F.leftDerived 1).obj X))
    (S : ShortComplex A) (hS : S.ShortExact) : (S.map F).ShortExact := by
  letI : PreservesFiniteColimits F :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).2 hre
  exact ShortComplex.ShortExact.mk' (hre S hS).1
    (map_mono_of_firstDerived_zero S hS (projectiveResolution S.X₃) F (h _)) (hre S hS).2

end MathLibrary.HomologicalAlgebra.FirstLeftDerivedExactness
