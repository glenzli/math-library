import MathLibrary.SheafTheory.DerivedGlobalSections
import MathLibrary.SheafTheory.DiscreteAbelianSections

/-! # Positive cohomology of injective sheaves and of sheaves on discrete spaces -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}}

/-- An injective abelian sheaf has no positive cohomology.

Math Workspace anchor: h-b644e5054b93cd9e -/
theorem isZero_cohomology_injective_succ (I : X.Sheaf AddCommGrpCat.{u})
    (hI : Injective I) (n : ℕ) : IsZero ((abelianSheafCohomology X (n + 1)).obj I) := by
  letI : EnoughInjectives (X.Sheaf AddCommGrpCat.{u}) := abelianSheavesEnoughInjectives X
  exact @Functor.isZero_rightDerived_obj_injective_succ _ _ _ _ _ _ _
    (abelianSheafGlobalSections X) (abelianSheafGlobalSections_additive X) n I hI

variable [DiscreteTopology X]

private def singletonNeighborhood (x : X) : OpenNhds x :=
  ⟨⟨{x}, isOpen_discrete _⟩, rfl⟩

private def singletonNeighborhood_initial (x : X) : IsInitial (singletonNeighborhood x) :=
  IsInitial.ofUniqueHom
    (fun V => homOfLE (fun y hy => (show y = x from hy).symm ▸ V.property))
    (fun _ _ => Subsingleton.elim _ _)

private theorem singletonGerm_isIso (F : X.Sheaf AddCommGrpCat.{u}) (x : X) :
    IsIso (F.presheaf.germ (singletonNeighborhood x).val x (singletonNeighborhood x).property) :=
  (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ F.presheaf)).isIso_ι_app_of_isTerminal
    (op (singletonNeighborhood x)) (singletonNeighborhood_initial x).op

private abbrev singletonOpens (x : X) : Opens X := (singletonNeighborhood x).val

private theorem singleton_cover : (⊤ : Opens X) ≤ iSup (singletonOpens (X := X)) :=
  fun x _ => Opens.mem_iSup.mpr ⟨x, rfl⟩

private def globalGerms (F : X.Sheaf AddCommGrpCat.{u}) :
    F.presheaf.obj (op (⊤ : Opens X)) →+ (∀ x : X, F.presheaf.stalk x) where
  toFun s x := F.presheaf.Γgerm x s
  map_zero' := funext (fun x => map_zero (F.presheaf.Γgerm x).hom)
  map_add' s t := funext (fun x => map_add (F.presheaf.Γgerm x).hom s t)

private theorem singleton_germs_eq (F : X.Sheaf AddCommGrpCat.{u}) (x : X)
    (s : F.presheaf.obj (op (⊤ : Opens X))) :
    F.presheaf.germ (singletonOpens x) x (singletonNeighborhood x).property
      (F.presheaf.map (Opens.leTop (singletonOpens x)).op s) = F.presheaf.Γgerm x s :=
  F.presheaf.germ_res_apply _ x _ s

/-- On a discrete space, sending a global section to its family of germs is an additive
isomorphism onto the product of the stalk groups.

Math Workspace anchor: h-b644e5054b93cd9e -/
def discreteGlobalSectionsEquivStalkProduct (F : X.Sheaf AddCommGrpCat.{u}) :
    F.presheaf.obj (op (⊤ : Opens X)) ≃+ (∀ x : X, F.presheaf.stalk x) := by
  let U : X → Opens X := singletonOpens
  let incl (x : X) : U x ⟶ (⊤ : Opens X) := Opens.leTop (U x)
  let g (x : X) := F.presheaf.germ (U x) x (singletonNeighborhood x).property
  have hg (x : X) : Function.Bijective (g x) := by
    have hIso : IsIso (g x) := singletonGerm_isIso F x
    exact (ConcreteCategory.isIso_iff_bijective (g x)).mp hIso
  apply AddEquiv.ofBijective (globalGerms F)
  constructor
  · intro s t h
    apply F.eq_of_locally_eq' U ⊤ incl singleton_cover s t
    intro x
    apply (hg x).1
    exact (singleton_germs_eq F x s).trans <| (congrFun h x).trans (singleton_germs_eq F x t).symm
  · intro t
    choose s hs using fun x => (hg x).2 (t x)
    have hmatch : F.presheaf.IsCompatible U s := by
      intro x y
      by_cases h : x = y
      · subst y
        rw [Subsingleton.elim (Opens.infLELeft (U x) (U x)) (Opens.infLERight (U x) (U x))]
      · let W : PEmpty.{u + 1} → Opens X := fun j => isEmptyElim j
        have hcover : U x ⊓ U y ≤ iSup W := by
          intro z hz
          change z = x ∧ z = y at hz
          exact (h (hz.1.symm.trans hz.2)).elim
        exact F.eq_of_locally_eq' W (U x ⊓ U y) (fun j => isEmptyElim j) hcover _ _
          (fun j => isEmptyElim j)
    obtain ⟨a, ha, _⟩ := F.existsUnique_gluing' U ⊤ incl singleton_cover s hmatch
    refine ⟨a, funext (fun x => ?_)⟩
    exact (singleton_germs_eq F x a).symm.trans ((congrArg (g x) (ha x)).trans (hs x))

/-- Global sections are exact for abelian sheaves on a discrete space.

Math Workspace anchor: h-b644e5054b93cd9e -/
theorem discreteGlobalSections_map_shortExact (S : ShortComplex (X.Sheaf AddCommGrpCat.{u}))
    (hS : S.ShortExact) : (S.map (abelianSheafGlobalSections X)).ShortExact := by
  let Γ := abelianSheafGlobalSections X
  have h := (Γ.preservesFiniteLimits_iff_forall_exact_map_and_mono).mp
    (abelianSheafGlobalSections_preservesFiniteLimits X) S hS
  letI : Epi S.g := hS.epi_g
  have hRight : Epi (Γ.map S.g) := (AddCommGrpCat.epi_iff_surjective _).mpr
    (epi_app_surjective_discrete S.g ⊤)
  exact { exact := h.1, mono_f := h.2, epi_g := hRight }

/-- Every abelian sheaf on a discrete space has zero cohomology in each positive degree.

Math Workspace anchor: h-b644e5054b93cd9e -/
theorem isZero_cohomology_discrete_succ (F : X.Sheaf AddCommGrpCat.{u}) (n : ℕ) :
    IsZero ((abelianSheafCohomology X (n + 1)).obj F) := by
  letI : EnoughInjectives (X.Sheaf AddCommGrpCat.{u}) := abelianSheavesEnoughInjectives X
  let Γ := abelianSheafGlobalSections X
  let I := (HasInjectiveResolution.out (Z := F)).some
  have hExact := ((Γ.exact_tfae).out 0 1).mp (fun S hS => discreteGlobalSections_map_shortExact S hS)
  let C := (Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  have hC : C.ExactAt (n + 1) := by
    apply (HomologicalComplex.exactAt_iff' C n (n + 1) (n + 2) (by simp)
      (by simp only [CochainComplex.next]; rfl)).mpr
    exact hExact _ (I.exact_succ n)
  exact ((HomologicalComplex.exactAt_iff_isZero_homology C (n + 1)).mp hC).of_iso
    (abelianSheafCohomologyIsoOfResolution I (n + 1))

end

end MathLibrary.SheafTheory
