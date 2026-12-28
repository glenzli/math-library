import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.CategoryTheory.Abelian.Projective.Extend
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex ZeroObject
open scoped ZeroObject

namespace MathLibrary.HomologicalAlgebra.NegativeDerivedHomVanishing

variable {A : Type*} [Category A] [Abelian A]
attribute [local instance] HasDerivedCategory.standard

/-- The actual one-term complex, shifted by -k. Its only possible nonzero
term is in positive cochain degree k. -/
noncomputable abbrev target (N : A) (k : ℤ) : CochainComplex A ℤ :=
  ((CochainComplex.singleFunctor A 0).obj N)⟦-k⟧

theorem targetStrictGE (N : A) (k : ℤ) : (target N k).IsStrictlyGE k :=
  CochainComplex.isStrictlyGE_shift _ 0 (-k) k (by omega)

theorem targetStrictLE (N : A) (k : ℤ) : (target N k).IsStrictlyLE k :=
  CochainComplex.isStrictlyLE_shift _ 0 (-k) k (by omega)

theorem targetOutside (N : A) (k i : ℤ) (hi : i ≠ k) :
    IsZero ((target N k).X i) := by
  by_cases h : i < k
  · letI := targetStrictGE N k
    exact (target N k).isZero_of_isStrictlyGE k i h
  · letI := targetStrictLE N k
    exact (target N k).isZero_of_isStrictlyLE k i (by omega)

/-- Actual derived M[0]. -/
noncomputable abbrev sourceD (M : A) := (DerivedCategory.singleFunctor A 0).obj M

/-- Actual derived N[0][-k]. -/
noncomputable abbrev targetD (N : A) (k : ℤ) := ((DerivedCategory.singleFunctor A 0).obj N)⟦-k⟧

/-- The genuine shift comparison identifies the actual complex target with
the actual shifted derived object. -/
noncomputable def targetIso (N : A) (k : ℤ) : targetD N k ≅ DerivedCategory.Q.obj (target N k) :=
  (shiftFunctor (DerivedCategory A) (-k)).mapIso
    ((DerivedCategory.singleFunctorIsoCompQ A 0).app N) ≪≫
  (DerivedCategory.Q.commShiftIso (-k)).symm.app ((CochainComplex.singleFunctor A 0).obj N)

/-- First proof, exactly the canonical t-structure orthogonality. -/
theorem vanishing_tStructure (M N : A) (k : ℤ) (hk : 0 < k)
    (f : sourceD M ⟶ targetD N k) : f = 0 := by
  letI : (targetD N k).IsGE k :=
    DerivedCategory.TStructure.t.isGE_shift (sourceD N) 0 (-k) k (by omega)
  exact DerivedCategory.TStructure.t.zero f 0 k hk

/-- The second proof starts from literally disjoint degree supports: every
chain map, not merely its homotopy class, out of an actual bounded-above
complex into the shifted single complex is zero. -/
theorem chainMapZero (P : CochainComplex A ℤ) [P.IsStrictlyLE 0]
    (N : A) (k : ℤ) (hk : 0 < k) (f : P ⟶ target N k) : f = 0 := by
  ext i
  by_cases hi : i ≤ 0
  · exact (targetOutside N k i (by omega)).eq_of_tgt _ _
  · exact (P.isZero_of_isStrictlyLE 0 i (by omega)).eq_of_src _ _

/-- Every actual morphism of the homotopy category vanishes for those
supports, by surjectivity of the genuine homotopy quotient on morphisms. -/
theorem homotopyClassZero (P : CochainComplex A ℤ) [P.IsStrictlyLE 0]
    (N : A) (k : ℤ) (hk : 0 < k)
    (f : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (target N k)) : f = 0 := by
  obtain ⟨g,rfl⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective f
  rw [chainMapZero P N k hk g, Functor.map_zero]

/-- If P is K-projective, the genuine derived localization map on these
homotopy classes is onto, so all derived arrows vanish, without invoking
the t-structure orthogonality theorem. -/
theorem localizedClassZero (P : CochainComplex A ℤ) [P.IsStrictlyLE 0] [P.IsKProjective]
    (N : A) (k : ℤ) (hk : 0 < k)
    (f : DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj P) ⟶
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (target N k))) :
    f = 0 := by
  obtain ⟨g,rfl⟩ :=
    (CochainComplex.IsKProjective.Qh_map_bijective P
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (target N k))).2 f
  rw [homotopyClassZero P N k hk g, Functor.map_zero]

theorem quotDerivedZero (P : CochainComplex A ℤ) [P.IsStrictlyLE 0] [P.IsKProjective]
    (N : A) (k : ℤ) (hk : 0 < k)
    (f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (target N k)) : f = 0 := by
  let eP := (DerivedCategory.quotientCompQhIso A).app P
  let eN := (DerivedCategory.quotientCompQhIso A).app (target N k)
  have hz := localizedClassZero P N k hk (eP.hom ≫ f ≫ eN.inv)
  apply (cancel_epi eP.hom).1
  apply (cancel_mono eN.inv).1
  simpa only [Category.assoc, comp_zero, zero_comp] using hz

/-- The actual extended projective resolution, augmented via the Mathlib
quasi-isomorphism, represents the original degree-zero derived object. -/
noncomputable def resolutionIso {M : A} (R : ProjectiveResolution M) :
    DerivedCategory.Q.obj R.cochainComplex ≅ sourceD M := by
  letI : IsIso (DerivedCategory.Q.map R.π') :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A _).2 inferInstance
  exact asIso (DerivedCategory.Q.map R.π') ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ A 0).app M).symm

/-- The direct resolution proof applies to every chosen actual projective
resolution, without choosing a particular representative for M. -/
theorem vanishing_resolution {M : A} (R : ProjectiveResolution M)
    (N : A) (k : ℤ) (hk : 0 < k) (f : sourceD M ⟶ targetD N k) : f = 0 := by
  letI : R.cochainComplex.IsKProjective := CochainComplex.isKProjective_of_projective _ 0
  have hz := quotDerivedZero R.cochainComplex N k hk
    ((resolutionIso R).hom ≫ f ≫ (targetIso N k).hom)
  apply (cancel_epi (resolutionIso R).hom).1
  apply (cancel_mono (targetIso N k).hom).1
  simpa only [Category.assoc, comp_zero, zero_comp] using hz

/-- In categories with enough projectives, the second method gives the
claim for every pair of objects, in particular every pair of modules. -/
theorem vanishing_enoughProjectives [EnoughProjectives A]
    (M N : A) (k : ℤ) (hk : 0 < k) (f : sourceD M ⟶ targetD N k) : f = 0 :=
  vanishing_resolution (projectiveResolution M) N k hk f

universe u

/-- Literal exercise for modules over an arbitrary ring: the true
negative-one shifted derived Hom group is trivial, by orthogonality. -/
theorem moduleExercise_tStructure (R : Type u) [Ring R] (M N : ModuleCat.{u} R) :
    Subsingleton (sourceD M ⟶ targetD N 1) :=
  ⟨fun f g => (vanishing_tStructure M N 1 (by decide) f).trans
    (vanishing_tStructure M N 1 (by decide) g).symm⟩

/-- The same actual Hom group, obtained by the independent projective
resolution proof, using enough projectives in the module category. -/
theorem moduleExercise_resolution (R : Type u) [Ring R] (M N : ModuleCat.{u} R) :
    Subsingleton (sourceD M ⟶ targetD N 1) :=
  ⟨fun f g => (vanishing_enoughProjectives M N 1 (by decide) f).trans
    (vanishing_enoughProjectives M N 1 (by decide) g).symm⟩

end MathLibrary.HomologicalAlgebra.NegativeDerivedHomVanishing
