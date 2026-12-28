import MathLibrary.HomologicalAlgebra.CartanEilenbergConstruction
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-! Projective horseshoe obtained by actual category duality from the
previously constructed injective horseshoe for prescribed ends. -/
namespace MathLibrary.HomologicalAlgebra.ProjectiveHorseshoe
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite ZeroObject
open HomologicalComplex CategoryTheory.Preadditive
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
variable {A : Type*} [Category A] [Abelian A]

def opSingleIso (X : A) :
    (CochainComplex.single₀ Aᵒᵖ).obj (op X) ≅ ((ChainComplex.single₀ A).obj X).op :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => by
      cases n with
      | zero => exact Iso.refl _
      | succ n =>
        exact (isZero_single_obj_X (ComplexShape.up ℕ) 0 (op X) (n+1) (by simp)).iso
          ((isZero_single_obj_X (ComplexShape.down ℕ) 0 X (n+1) (by simp)).op))
    (by intro n m h; simp [single_obj_d])

def unopSingleIso (X : Aᵒᵖ) :
    ((CochainComplex.single₀ Aᵒᵖ).obj X).unop ≅ (ChainComplex.single₀ A).obj (unop X) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => by
      cases n with
      | zero => exact Iso.refl _
      | succ n =>
        exact ((isZero_single_obj_X (ComplexShape.up ℕ) 0 X (n+1) (by simp)).unop).iso
          (isZero_single_obj_X (ComplexShape.down ℕ) 0 (unop X) (n+1) (by simp)))
    (by intro n m h; simp [single_obj_d])

def dualInjective {X : A} (P : ProjectiveResolution X) : InjectiveResolution (op X) where
  cocomplex := P.complex.op
  injective n := by
    letI := P.projective n
    exact inferInstanceAs (Injective (op (P.complex.X n)))
  ι := (opSingleIso X).hom ≫ (opFunctor A (ComplexShape.down ℕ)).map P.π.op
  quasiIso := by infer_instance

@[simp] lemma dualInjective_aug_zero {X : A} (P : ProjectiveResolution X) :
    (dualInjective P).ι.f 0 = (P.π.f 0).op := by
  simp [dualInjective,opSingleIso]

def dualProjective {X : Aᵒᵖ} (I : InjectiveResolution X) : ProjectiveResolution (unop X) where
  complex := I.cocomplex.unop
  projective n := by
    letI := I.injective n
    exact inferInstanceAs (Projective (unop (I.cocomplex.X n)))
  π := (unopFunctor A (ComplexShape.up ℕ)).map I.ι.op ≫ (unopSingleIso X).hom
  quasiIso := by infer_instance

@[simp] lemma dualProjective_aug_zero {X : Aᵒᵖ} (I : InjectiveResolution X) :
    (dualProjective I).π.f 0 = (I.ι.f 0).unop := by
  simp [dualProjective,unopSingleIso]

section Horseshoe
open CartanEilenbergConstruction
variable (S : ShortComplex A) (hS : S.ShortExact)
  (P : ProjectiveResolution S.X₁) (Q : ProjectiveResolution S.X₃)

abbrev dualMiddle := middleResolution S.op hS.op (dualInjective Q) (dualInjective P)
def middle : ProjectiveResolution S.X₂ := dualProjective (dualMiddle S hS P Q)

def incl : P.complex ⟶ (middle S hS P Q).complex :=
  (unopFunctor A (ComplexShape.up ℕ)).map
    (CartanEilenbergConstruction.proj S.op hS.op (dualInjective Q) (dualInjective P)).op

def proj : (middle S hS P Q).complex ⟶ Q.complex :=
  (unopFunctor A (ComplexShape.up ℕ)).map
    (CartanEilenbergConstruction.incl S.op hS.op (dualInjective Q) (dualInjective P)).op

lemma incl_proj : incl S hS P Q ≫ proj S hS P Q = 0 := by
  ext n
  apply Quiver.Hom.op_inj
  change ((incl S hS P Q).f n ≫ (proj S hS P Q).f n).op = (0 : P.complex.X n ⟶ Q.complex.X n).op
  rw [op_comp,op_zero]
  simp [incl,proj,CartanEilenbergConstruction.incl,CartanEilenbergConstruction.proj]

def row : ShortComplex (ChainComplex A ℕ) :=
  ShortComplex.mk (incl S hS P Q) (proj S hS P Q) (incl_proj S hS P Q)

def degreeSplit (n : ℕ) :
    ((row S hS P Q).map (eval A (ComplexShape.down ℕ) n)).Splitting := by
  let s := CartanEilenbergConstruction.degreeSplit S.op hS.op (dualInjective Q) (dualInjective P) n
  exact s.unop

theorem rowExact : (row S hS P Q).ShortExact :=
  shortExact_of_degreewise_shortExact _ (fun n => (degreeSplit S hS P Q n).shortExact)

def termBiprod (n : ℕ) : (middle S hS P Q).complex.X n ≅ P.complex.X n ⊞ Q.complex.X n :=
  (degreeSplit S hS P Q n).isoBinaryBiproduct

lemma incl_aug : (incl S hS P Q).f 0 ≫ (middle S hS P Q).π.f 0 = P.π.f 0 ≫ S.f := by
  apply Quiver.Hom.op_inj
  rw [op_comp,op_comp]
  simp [incl,middle,CartanEilenbergConstruction.middleResolution,
    CartanEilenbergConstruction.middleAugMap_zero]

lemma proj_aug : (proj S hS P Q).f 0 ≫ Q.π.f 0 = (middle S hS P Q).π.f 0 ≫ S.g := by
  apply Quiver.Hom.op_inj
  have h := CartanEilenbergConstruction.leftAug S.op hS.op (dualInjective Q) (dualInjective P)
  rw [op_comp,op_comp]
  simpa [proj,middle,dualMiddle,CartanEilenbergConstruction.middleResolution,
    CartanEilenbergConstruction.middleAugMap_zero] using h.symm

end Horseshoe

section Comparison
variable {S : ShortComplex A} (s : S.Splitting)
variable [Projective S.X₁] [Projective S.X₃]

include s in
/-- A degreewise split short exact row with projective end terms is
projective as an object of the abelian category of short complexes.
This lets the usual comparison theorem lift a whole commuting row. -/
theorem splitRowProjective : Projective S where
  factors {T U} f e _ := by
    haveI : Epi e.τ₁ := ShortComplex.π₁.map_epi e
    haveI : Epi e.τ₂ := ShortComplex.π₂.map_epi e
    let l := Projective.factorThru f.τ₁ e.τ₁
    let r := Projective.factorThru (s.s ≫ f.τ₂) e.τ₂
    let g : S ⟶ T :=
      { τ₁ := l
        τ₂ := s.r ≫ l ≫ T.f + S.g ≫ r
        τ₃ := r ≫ T.g
        comm₁₂ := by
          simp [comp_add,← assoc,s.f_r,S.zero]
        comm₂₃ := by
          simp [add_comp,assoc,T.zero] }
    refine ⟨g,?_⟩
    ext
    · exact Projective.factorThru_comp f.τ₁ e.τ₁
    · change (s.r ≫ l ≫ T.f + S.g ≫ r) ≫ e.τ₂ = f.τ₂
      rw [add_comp,assoc,assoc,← e.comm₁₂,← assoc l,Projective.factorThru_comp]
      rw [f.comm₁₂,assoc,Projective.factorThru_comp]
      have he := congrArg (fun k => k ≫ f.τ₂) s.id
      simpa [add_comp,assoc] using he
    · change (r ≫ T.g) ≫ e.τ₃ = f.τ₃
      rw [assoc,← e.comm₂₃,← assoc,Projective.factorThru_comp,assoc,f.comm₂₃,s.s_g_assoc]

end Comparison

section RowComplex
variable (S : ShortComplex A) (hS : S.ShortExact)
  (P : ProjectiveResolution S.X₁) (Q : ProjectiveResolution S.X₃)
abbrev M := middle S hS P Q

def rowTerms (n : ℕ) : ShortComplex A :=
  (row S hS P Q).map (eval A (ComplexShape.down ℕ) n)

def rowComplex : ChainComplex (ShortComplex A) ℕ where
  X := rowTerms S hS P Q
  d n m :=
    { τ₁ := P.complex.d n m
      τ₂ := (M S hS P Q).complex.d n m
      τ₃ := Q.complex.d n m
      comm₁₂ := ((incl S hS P Q).comm n m).symm
      comm₂₃ := ((proj S hS P Q).comm n m).symm }
  shape n m h := by
    ext
    · exact P.complex.shape _ _ h
    · exact (M S hS P Q).complex.shape _ _ h
    · exact Q.complex.shape _ _ h
  d_comp_d' n m k _ _ := by
    ext
    · exact P.complex.d_comp_d n m k
    · exact (M S hS P Q).complex.d_comp_d n m k
    · exact Q.complex.d_comp_d n m k

lemma rowTermProjective (n : ℕ) : Projective ((rowComplex S hS P Q).X n) := by
  change Projective (rowTerms S hS P Q n)
  letI : Projective (rowTerms S hS P Q n).X₁ := P.projective n
  letI : Projective (rowTerms S hS P Q n).X₃ := Q.projective n
  exact splitRowProjective (degreeSplit S hS P Q n)

def rowAugZero : (rowComplex S hS P Q).X 0 ⟶ S where
  τ₁ := P.π.f 0
  τ₂ := (M S hS P Q).π.f 0
  τ₃ := Q.π.f 0
  comm₁₂ := (incl_aug S hS P Q).symm
  comm₂₃ := (proj_aug S hS P Q).symm

lemma rowAugClosed :
    (rowComplex S hS P Q).d 1 0 ≫ rowAugZero S hS P Q=0 := by
  ext
  · exact P.complex_d_comp_π_f_zero
  · exact (M S hS P Q).complex_d_comp_π_f_zero
  · exact Q.complex_d_comp_π_f_zero

def rowAug : rowComplex S hS P Q ⟶ (ChainComplex.single₀ (ShortComplex A)).obj S :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨rowAugZero S hS P Q,rowAugClosed S hS P Q⟩

lemma rowAug_f_zero : (rowAug S hS P Q).f 0 = rowAugZero S hS P Q :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

abbrev rowProjectionIso (F : ShortComplex A ⥤ A) [F.PreservesZeroMorphisms] :=
  (singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).app S

abbrev rowProjectionMap (F : ShortComplex A ⥤ A) [F.PreservesZeroMorphisms] :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (rowAug S hS P Q)

lemma projection₁_aug :
    rowProjectionMap S hS P Q ShortComplex.π₁ ≫ (rowProjectionIso S ShortComplex.π₁).hom = P.π := by
  apply to_single_hom_ext
  change ((rowAug S hS P Q).f 0).τ₁ ≫ (rowProjectionIso S ShortComplex.π₁).hom.f 0 = _
  rw [rowAug_f_zero]
  simp [rowAugZero,rowProjectionIso]

lemma projection₂_aug :
    rowProjectionMap S hS P Q ShortComplex.π₂ ≫ (rowProjectionIso S ShortComplex.π₂).hom = (M S hS P Q).π := by
  apply to_single_hom_ext
  change ((rowAug S hS P Q).f 0).τ₂ ≫ (rowProjectionIso S ShortComplex.π₂).hom.f 0 = _
  rw [rowAug_f_zero]
  simp [rowAugZero,rowProjectionIso]

lemma projection₃_aug :
    rowProjectionMap S hS P Q ShortComplex.π₃ ≫ (rowProjectionIso S ShortComplex.π₃).hom = Q.π := by
  apply to_single_hom_ext
  change ((rowAug S hS P Q).f 0).τ₃ ≫ (rowProjectionIso S ShortComplex.π₃).hom.f 0 = _
  rw [rowAug_f_zero]
  simp [rowAugZero,rowProjectionIso]

lemma projection₁_qi : QuasiIso (rowProjectionMap S hS P Q ShortComplex.π₁) :=
  (quasiIso_iff_comp_right _ (rowProjectionIso S ShortComplex.π₁).hom).1 (by rw [projection₁_aug]; infer_instance)

lemma projection₂_qi : QuasiIso (rowProjectionMap S hS P Q ShortComplex.π₂) :=
  (quasiIso_iff_comp_right _ (rowProjectionIso S ShortComplex.π₂).hom).1 (by rw [projection₂_aug]; infer_instance)

lemma projection₃_qi : QuasiIso (rowProjectionMap S hS P Q ShortComplex.π₃) :=
  (quasiIso_iff_comp_right _ (rowProjectionIso S ShortComplex.π₃).hom).1 (by rw [projection₃_aug]; infer_instance)

lemma projectionHomologyMapIso (F : ShortComplex A ⥤ A) [F.PreservesZeroMorphisms]
    [F.PreservesHomology] (hq : QuasiIso (rowProjectionMap S hS P Q F)) (n : ℕ) :
    IsIso (F.map (homologyMap (rowAug S hS P Q) n)) := by
  letI := hq
  let M₁ := (rowComplex S hS P Q).sc n
  let M₂ := ((ChainComplex.single₀ (ShortComplex A)).obj S).sc n
  let m := (shortComplexFunctor (ShortComplex A) (ComplexShape.down ℕ) n).map (rowAug S hS P Q)
  have he := ShortComplex.mapHomologyIso_hom_naturality m F
  haveI : IsIso (ShortComplex.homologyMap (F.mapShortComplex.map m)) :=
    inferInstanceAs (IsIso (homologyMap (rowProjectionMap S hS P Q F) n))
  haveI : IsIso ((M₁.mapHomologyIso F).hom ≫ F.map (homologyMap (rowAug S hS P Q) n)) := by
    change IsIso ((M₁.mapHomologyIso F).hom ≫ F.map (ShortComplex.homologyMap m))
    rw [← he]
    infer_instance
  exact IsIso.of_isIso_comp_left (M₁.mapHomologyIso F).hom _

lemma wholeRowQuasiIso : QuasiIso (rowAug S hS P Q) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let f := homologyMap (rowAug S hS P Q) n
  letI : IsIso f.τ₁ := projectionHomologyMapIso S hS P Q ShortComplex.π₁ (projection₁_qi S hS P Q) n
  letI : IsIso f.τ₂ := projectionHomologyMapIso S hS P Q ShortComplex.π₂ (projection₂_qi S hS P Q) n
  letI : IsIso f.τ₃ := projectionHomologyMapIso S hS P Q ShortComplex.π₃ (projection₃_qi S hS P Q) n
  exact ShortComplex.isIso_of_isIso f

/-- A genuine projective resolution of the original row S in the
abelian category of short complexes. Its three projections recover the
prescribed left/right and constructed middle projective resolutions. -/
def wholeRowResolution : ProjectiveResolution S where
  complex := rowComplex S hS P Q
  projective := rowTermProjective S hS P Q
  π := rowAug S hS P Q
  quasiIso := wholeRowQuasiIso S hS P Q

end RowComplex
section Simultaneous
variable {S T : ShortComplex A} (hS : S.ShortExact) (hT : T.ShortExact)
  (P : ProjectiveResolution S.X₁) (Q : ProjectiveResolution S.X₃)
  (P' : ProjectiveResolution T.X₁) (Q' : ProjectiveResolution T.X₃)
  (f : S ⟶ T)

/-- One actual comparison of the whole row, hence three compatible
comparison maps. This works for every original commuting diagram. -/
def comparison :
    rowComplex S hS P Q ⟶ rowComplex T hT P' Q' :=
  ProjectiveResolution.lift f (wholeRowResolution S hS P Q) (wholeRowResolution T hT P' Q')

abbrev comparison₁ := (ShortComplex.π₁.mapHomologicalComplex (ComplexShape.down ℕ)).map
  (comparison hS hT P Q P' Q' f)
abbrev comparison₂ := (ShortComplex.π₂.mapHomologicalComplex (ComplexShape.down ℕ)).map
  (comparison hS hT P Q P' Q' f)
abbrev comparison₃ := (ShortComplex.π₃.mapHomologicalComplex (ComplexShape.down ℕ)).map
  (comparison hS hT P Q P' Q' f)

theorem comparisonRespectIncl :
    incl S hS P Q ≫ comparison₂ hS hT P Q P' Q' f =
      comparison₁ hS hT P Q P' Q' f ≫ incl T hT P' Q' := by
  ext i
  exact ((comparison hS hT P Q P' Q' f).f i).comm₁₂.symm

theorem comparisonRespectProj :
    proj S hS P Q ≫ comparison₃ hS hT P Q P' Q' f =
      comparison₂ hS hT P Q P' Q' f ≫ proj T hT P' Q' := by
  ext i
  exact ((comparison hS hT P Q P' Q' f).f i).comm₂₃.symm

theorem comparisonAug :
    comparison hS hT P Q P' Q' f ≫ rowAug T hT P' Q' =
      rowAug S hS P Q ≫ (ChainComplex.single₀ (ShortComplex A)).map f :=
  ProjectiveResolution.lift_commutes f (wholeRowResolution S hS P Q) (wholeRowResolution T hT P' Q')

theorem comparisonAug₁ :
    (comparison₁ hS hT P Q P' Q' f).f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ f.τ₁ := by
  have h := ProjectiveResolution.lift_commutes_zero f (wholeRowResolution S hS P Q)
    (wholeRowResolution T hT P' Q')
  have he := congrArg ShortComplex.Hom.τ₁ h
  change ((comparison hS hT P Q P' Q' f).f 0).τ₁ ≫ ((rowAug T hT P' Q').f 0).τ₁ =
    ((rowAug S hS P Q).f 0).τ₁ ≫ f.τ₁ at he
  rw [rowAug_f_zero,rowAug_f_zero] at he
  exact he

theorem comparisonAug₂ :
    (comparison₂ hS hT P Q P' Q' f).f 0 ≫ (M T hT P' Q').π.f 0 =
      (M S hS P Q).π.f 0 ≫ f.τ₂ := by
  have h := ProjectiveResolution.lift_commutes_zero f (wholeRowResolution S hS P Q)
    (wholeRowResolution T hT P' Q')
  have he := congrArg ShortComplex.Hom.τ₂ h
  change ((comparison hS hT P Q P' Q' f).f 0).τ₂ ≫ ((rowAug T hT P' Q').f 0).τ₂ =
    ((rowAug S hS P Q).f 0).τ₂ ≫ f.τ₂ at he
  rw [rowAug_f_zero,rowAug_f_zero] at he
  exact he

theorem comparisonAug₃ :
    (comparison₃ hS hT P Q P' Q' f).f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫ f.τ₃ := by
  have h := ProjectiveResolution.lift_commutes_zero f (wholeRowResolution S hS P Q)
    (wholeRowResolution T hT P' Q')
  have he := congrArg ShortComplex.Hom.τ₃ h
  change ((comparison hS hT P Q P' Q' f).f 0).τ₃ ≫ ((rowAug T hT P' Q').f 0).τ₃ =
    ((rowAug S hS P Q).f 0).τ₃ ≫ f.τ₃ at he
  rw [rowAug_f_zero,rowAug_f_zero] at he
  exact he

/-- Any two coherent lift maps respecting augmentation are homotopic
even in the abelian category of short complexes. -/
def comparisonHomotopy
    (g h : rowComplex S hS P Q ⟶ rowComplex T hT P' Q')
    (hg : g ≫ rowAug T hT P' Q' = rowAug S hS P Q ≫ (ChainComplex.single₀ (ShortComplex A)).map f)
    (hh : h ≫ rowAug T hT P' Q' = rowAug S hS P Q ≫ (ChainComplex.single₀ (ShortComplex A)).map f) :
    Homotopy g h :=
  ProjectiveResolution.liftHomotopy f (P:=wholeRowResolution S hS P Q)
    (Q:=wholeRowResolution T hT P' Q') g h hg hh

end Simultaneous
section DualComparison

def opCochainSingleIso (X : A) :
    ((CochainComplex.single₀ A).obj X).op ≅ (ChainComplex.single₀ Aᵒᵖ).obj (op X) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => by
      cases n with
      | zero => exact Iso.refl _
      | succ n =>
        exact ((isZero_single_obj_X (ComplexShape.up ℕ) 0 X (n+1) (by simp)).op).iso
          (isZero_single_obj_X (ComplexShape.down ℕ) 0 (op X) (n+1) (by simp)))
    (by intro n m h; simp [single_obj_d])

def unopChainSingleIso (X : Aᵒᵖ) :
    (CochainComplex.single₀ A).obj (unop X) ≅ ((ChainComplex.single₀ Aᵒᵖ).obj X).unop :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => by
      cases n with
      | zero => exact Iso.refl _
      | succ n =>
        exact (isZero_single_obj_X (ComplexShape.up ℕ) 0 (unop X) (n+1) (by simp)).iso
          ((isZero_single_obj_X (ComplexShape.down ℕ) 0 X (n+1) (by simp)).unop))
    (by intro n m h; simp [single_obj_d])

def opProjective {X : A} (I : InjectiveResolution X) : ProjectiveResolution (op X) where
  complex := I.cocomplex.op
  projective n := by
    letI := I.injective n
    exact inferInstanceAs (Projective (op (I.cocomplex.X n)))
  π := (opFunctor A (ComplexShape.up ℕ)).map I.ι.op ≫ (opCochainSingleIso X).hom
  quasiIso := by infer_instance

@[simp] lemma opProjective_aug_zero {X : A} (I : InjectiveResolution X) :
    (opProjective I).π.f 0 = (I.ι.f 0).op := by
  simp [opProjective,opCochainSingleIso]

def unopInjective {X : Aᵒᵖ} (P : ProjectiveResolution X) : InjectiveResolution (unop X) where
  cocomplex := P.complex.unop
  injective n := by
    letI := P.projective n
    exact inferInstanceAs (Injective (unop (P.complex.X n)))
  ι := (unopChainSingleIso X).hom ≫ (unopFunctor A (ComplexShape.down ℕ)).map P.π.op
  quasiIso := by infer_instance

@[simp] lemma unopInjective_aug_zero {X : Aᵒᵖ} (P : ProjectiveResolution X) :
    (unopInjective P).ι.f 0 = (P.π.f 0).unop := by
  simp [unopInjective,unopChainSingleIso]

variable (S : ShortComplex A) (hS : S.ShortExact)
  (I : InjectiveResolution S.X₁) (J : InjectiveResolution S.X₃)

def injectiveMiddle : InjectiveResolution S.X₂ :=
  unopInjective (middle S.op hS.op (opProjective J) (opProjective I))

def injectiveIncl : I.cocomplex ⟶ (injectiveMiddle S hS I J).cocomplex :=
  (unopFunctor A (ComplexShape.down ℕ)).map (proj S.op hS.op (opProjective J) (opProjective I)).op

def injectiveProj : (injectiveMiddle S hS I J).cocomplex ⟶ J.cocomplex :=
  (unopFunctor A (ComplexShape.down ℕ)).map (incl S.op hS.op (opProjective J) (opProjective I)).op

lemma injectiveIncl_proj : injectiveIncl S hS I J ≫ injectiveProj S hS I J=0 := by
  ext n
  apply Quiver.Hom.op_inj
  change ((injectiveIncl S hS I J).f n ≫ (injectiveProj S hS I J).f n).op =
    (0 : I.cocomplex.X n ⟶ J.cocomplex.X n).op
  rw [op_comp,op_zero]
  exact congrArg (fun k => HomologicalComplex.Hom.f k n)
    (incl_proj S.op hS.op (opProjective J) (opProjective I))

def injectiveRow : ShortComplex (CochainComplex A ℕ) :=
  ShortComplex.mk (injectiveIncl S hS I J) (injectiveProj S hS I J) (injectiveIncl_proj S hS I J)

def injectiveDegreeSplit (n : ℕ) :
    ((injectiveRow S hS I J).map (eval A (ComplexShape.up ℕ) n)).Splitting :=
  (degreeSplit S.op hS.op (opProjective J) (opProjective I) n).unop

theorem injectiveRowExact : (injectiveRow S hS I J).ShortExact :=
  shortExact_of_degreewise_shortExact _ (fun n => (injectiveDegreeSplit S hS I J n).shortExact)

def injectiveTermBiprod (n : ℕ) :
    (injectiveMiddle S hS I J).cocomplex.X n ≅ I.cocomplex.X n ⊞ J.cocomplex.X n :=
  (injectiveDegreeSplit S hS I J n).isoBinaryBiproduct

lemma injectiveInclAug :
    I.ι.f 0 ≫ (injectiveIncl S hS I J).f 0 = S.f ≫ (injectiveMiddle S hS I J).ι.f 0 := by
  apply Quiver.Hom.op_inj
  rw [op_comp,op_comp]
  have h := proj_aug S.op hS.op (opProjective J) (opProjective I)
  simpa [injectiveIncl,injectiveMiddle] using h

lemma injectiveProjAug :
    (injectiveMiddle S hS I J).ι.f 0 ≫ (injectiveProj S hS I J).f 0 = S.g ≫ J.ι.f 0 := by
  apply Quiver.Hom.op_inj
  rw [op_comp,op_comp]
  have h := incl_aug S.op hS.op (opProjective J) (opProjective I)
  simpa [injectiveProj,injectiveMiddle] using h

variable {T : ShortComplex A} (hT : T.ShortExact)
  (I' : InjectiveResolution T.X₁) (J' : InjectiveResolution T.X₃)
  (f : S ⟶ T)

abbrev reverseComparison := comparison hT.op hS.op (opProjective J') (opProjective I')
  (opProjective J) (opProjective I) (ShortComplex.opMap f)

def injectiveComparison₁ : I.cocomplex ⟶ I'.cocomplex :=
  (unopFunctor A (ComplexShape.down ℕ)).map
    (comparison₃ hT.op hS.op (opProjective J') (opProjective I') (opProjective J) (opProjective I) (ShortComplex.opMap f)).op

def injectiveComparison₂ :
    (injectiveMiddle S hS I J).cocomplex ⟶ (injectiveMiddle T hT I' J').cocomplex :=
  (unopFunctor A (ComplexShape.down ℕ)).map
    (comparison₂ hT.op hS.op (opProjective J') (opProjective I') (opProjective J) (opProjective I) (ShortComplex.opMap f)).op

def injectiveComparison₃ : J.cocomplex ⟶ J'.cocomplex :=
  (unopFunctor A (ComplexShape.down ℕ)).map
    (comparison₁ hT.op hS.op (opProjective J') (opProjective I') (opProjective J) (opProjective I) (ShortComplex.opMap f)).op

theorem injectiveComparisonRespectIncl :
    injectiveIncl S hS I J ≫ injectiveComparison₂ S hS I J hT I' J' f =
      injectiveComparison₁ S hS I J hT I' J' f ≫ injectiveIncl T hT I' J' := by
  ext n
  apply Quiver.Hom.op_inj
  change ((injectiveIncl S hS I J).f n ≫ (injectiveComparison₂ S hS I J hT I' J' f).f n).op =
    ((injectiveComparison₁ S hS I J hT I' J' f).f n ≫ (injectiveIncl T hT I' J').f n).op
  rw [op_comp,op_comp]
  exact (congrArg (fun k => HomologicalComplex.Hom.f k n)
    (comparisonRespectProj hT.op hS.op (opProjective J') (opProjective I')
      (opProjective J) (opProjective I) (ShortComplex.opMap f))).symm

theorem injectiveComparisonRespectProj :
    injectiveProj S hS I J ≫ injectiveComparison₃ S hS I J hT I' J' f =
      injectiveComparison₂ S hS I J hT I' J' f ≫ injectiveProj T hT I' J' := by
  ext n
  apply Quiver.Hom.op_inj
  change ((injectiveProj S hS I J).f n ≫ (injectiveComparison₃ S hS I J hT I' J' f).f n).op =
    ((injectiveComparison₂ S hS I J hT I' J' f).f n ≫ (injectiveProj T hT I' J').f n).op
  rw [op_comp,op_comp]
  exact (congrArg (fun k => HomologicalComplex.Hom.f k n)
    (comparisonRespectIncl hT.op hS.op (opProjective J') (opProjective I')
      (opProjective J) (opProjective I) (ShortComplex.opMap f))).symm

theorem injectiveComparisonAug₁ :
    I.ι.f 0 ≫ (injectiveComparison₁ S hS I J hT I' J' f).f 0 = f.τ₁ ≫ I'.ι.f 0 := by
  apply Quiver.Hom.op_inj
  rw [op_comp,op_comp]
  have h := comparisonAug₃ hT.op hS.op (opProjective J') (opProjective I') (opProjective J) (opProjective I) (ShortComplex.opMap f)
  simpa [injectiveComparison₁,ShortComplex.opMap] using h

theorem injectiveComparisonAug₂ :
    (injectiveMiddle S hS I J).ι.f 0 ≫ (injectiveComparison₂ S hS I J hT I' J' f).f 0 =
      f.τ₂ ≫ (injectiveMiddle T hT I' J').ι.f 0 := by
  apply Quiver.Hom.op_inj
  rw [op_comp,op_comp]
  have h := comparisonAug₂ hT.op hS.op (opProjective J') (opProjective I') (opProjective J) (opProjective I) (ShortComplex.opMap f)
  simpa [injectiveComparison₂,injectiveMiddle,ShortComplex.opMap] using h

theorem injectiveComparisonAug₃ :
    J.ι.f 0 ≫ (injectiveComparison₃ S hS I J hT I' J' f).f 0 = f.τ₃ ≫ J'.ι.f 0 := by
  apply Quiver.Hom.op_inj
  rw [op_comp,op_comp]
  have h := comparisonAug₁ hT.op hS.op (opProjective J') (opProjective I') (opProjective J) (opProjective I) (ShortComplex.opMap f)
  simpa [injectiveComparison₃,ShortComplex.opMap] using h

end DualComparison
/-- The uniqueness clause, in terms of the actual degree-zero
augmentation equations used for each of the three vertical maps. -/
def projectiveDegreeZeroHomotopy {X Y : A} (u : X ⟶ Y)
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (g h : P.complex ⟶ Q.complex)
    (hg : g.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ u)
    (hh : h.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ u) : Homotopy g h :=
  ProjectiveResolution.liftHomotopy u g h
    (by apply to_single_hom_ext; simpa using hg)
    (by apply to_single_hom_ext; simpa using hh)

def injectiveDegreeZeroHomotopy {X Y : A} (u : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (g h : I.cocomplex ⟶ J.cocomplex)
    (hg : I.ι.f 0 ≫ g.f 0 = u ≫ J.ι.f 0)
    (hh : I.ι.f 0 ≫ h.f 0 = u ≫ J.ι.f 0) : Homotopy g h :=
  InjectiveResolution.descHomotopy u g h
    (by apply from_single_hom_ext; simpa using hg)
    (by apply from_single_hom_ext; simpa using hh)

end
end MathLibrary.HomologicalAlgebra.ProjectiveHorseshoe
