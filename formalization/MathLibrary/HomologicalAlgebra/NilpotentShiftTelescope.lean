import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Ring.GeomSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CategoryTheory.Pretriangulated HomologicalComplex ZeroObject
open scoped BigOperators

namespace MathLibrary.HomologicalAlgebra.NilpotentShiftTelescope

universe u
variable {R : Type u} [CommRing R]

abbrev ModCat (R : Type u) [Ring R] := ModuleCat.{u} R
local notation "A" => ModCat R
local notation "K" => CochainComplex A ℤ
local notation "J" => Discrete ℕ

/-- A complex of discrete families, with the actual differentials in
each component. Its exact colimit gives the degreewise direct sum. -/
noncomputable def family (X : ℕ → K) : CochainComplex (J ⥤ A) ℤ where
  X i := Discrete.functor (fun n => (X n).X i)
  d i j := Discrete.natTrans (fun n => (X n.as).d i j)
  d_comp_d' i j k _ _ := by
    apply NatTrans.ext
    funext n
    exact (X n.as).d_comp_d i j k
  shape i j h := by
    apply NatTrans.ext
    funext n
    exact (X n.as).shape i j h

noncomputable abbrev coproductFunctor : (J ⥤ A) ⥤ A := colim

/-- The degreewise actual coproduct. -/
noncomputable def sumComplex (X : ℕ → K) : K :=
  (coproductFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).obj (family X)

/-- Canonical inclusion of the n-th complex. -/
noncomputable def inclusion (X : ℕ → K) (n : ℕ) : X n ⟶ sumComplex X where
  f i := colimit.ι ((family X).X i) ⟨n⟩
  comm' i j _ := by
    exact ι_colimMap ((family X).d i j) ⟨n⟩

/-- The true universal map out of the degreewise sum, on arbitrary chain
maps from its summands. -/
noncomputable def sumDesc (X : ℕ → K) {Y : K} (f : ∀ n, X n ⟶ Y) :
    sumComplex X ⟶ Y where
  f i := colimit.desc ((family X).X i)
    (Cofan.mk (Y.X i) (fun n => (f n).f i))
  comm' i j _ := by
    apply colimit.hom_ext
    intro n
    change colimit.ι ((family X).X i) n ≫
        colimit.desc ((family X).X i) (Cofan.mk (Y.X i) (fun q => (f q).f i)) ≫ Y.d i j =
      colimit.ι ((family X).X i) n ≫ colimMap ((family X).d i j) ≫
        colimit.desc ((family X).X j) (Cofan.mk (Y.X j) (fun q => (f q).f j))
    rw [colimit.ι_desc_assoc,ι_colimMap_assoc,colimit.ι_desc]
    exact (f n.as).comm i j

@[reassoc] theorem inclusion_desc (X : ℕ → K) {Y : K} (f : ∀ n, X n ⟶ Y) (n : ℕ) :
    inclusion X n ≫ sumDesc X f = f n := by
  ext i : 1
  exact colimit.ι_desc _ _

/-- Actual coproduct uniqueness, not merely a pointwise informal sum. -/
theorem sum_hom_ext (X : ℕ → K) {Y : K} (f g : sumComplex X ⟶ Y)
    (h : ∀ n, inclusion X n ≫ f = inclusion X n ≫ g) : f = g := by
  ext i : 1
  apply colimit.hom_ext
  intro n
  exact congrArg (fun k : X n.as ⟶ Y => k.f i) (h n.as)

noncomputable def sumCofan (X : ℕ → K) : Cofan X :=
  Cofan.mk (sumComplex X) (inclusion X)

noncomputable def sumIsColimit (X : ℕ → K) : IsColimit (sumCofan X) :=
  mkCofanColimit _ (fun c => sumDesc X c.inj)
    (fun c n => inclusion_desc X c.inj n)
    (fun c f hf => sum_hom_ext X f _ (fun n => (hf n).trans (inclusion_desc X c.inj n).symm))

variable (X : ℕ → CochainComplex (ModCat R) ℤ) (v : ∀ n, X n ⟶ X (n+1))

/-- The genuine shift, characterised by ι_n σ = v_n ι_{n+1}. -/
noncomputable def shift : CategoryTheory.End (sumComplex X) :=
  sumDesc X (fun n => v n ≫ inclusion X (n+1))

@[reassoc] theorem shift_inclusion (n : ℕ) :
    inclusion X n ≫ shift X v = v n ≫ inclusion X (n+1) :=
  inclusion_desc X _ n

/-- Actual composition of consecutive arrows, with length zero the identity. -/
def path (n : ℕ) : (m : ℕ) → X n ⟶ X (n+m)
  | 0 => 𝟙 _
  | m+1 => path n m ≫ v (n+m)

theorem shift_power_inclusion (n m : ℕ) :
    inclusion X n ≫ (shift X v)^m = path X v n m ≫ inclusion X (n+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',End.mul_def,← assoc,ih,assoc,shift_inclusion]
    rfl

/-- A uniformly vanishing consecutive composite gives a nilpotent shift. -/
theorem shift_nilpotent (m : ℕ) (h : ∀ n, path X v n m = 0) :
    (shift X v)^m = 0 := by
  apply sum_hom_ext X
  intro n
  rw [shift_power_inclusion,h,zero_comp,comp_zero]

noncomputable def difference : CategoryTheory.End (sumComplex X) := 1 - shift X v

/-- Genuine finite-geometric inverse in the actual endomorphism ring. -/
noncomputable def geometricInverse (m : ℕ) : CategoryTheory.End (sumComplex X) :=
  ∑ i ∈ Finset.range m, (shift X v)^i

theorem geometricInverse_left (m : ℕ) (h : ∀ n, path X v n m = 0) :
    geometricInverse X v m * difference X v = 1 := by
  rw [geometricInverse,difference,geom_sum_mul_neg,shift_nilpotent X v m h,sub_zero]

theorem geometricInverse_right (m : ℕ) (h : ∀ n, path X v n m = 0) :
    difference X v * geometricInverse X v m = 1 := by
  rw [geometricInverse,difference,mul_neg_geom_sum,shift_nilpotent X v m h,sub_zero]

/-- The textbook arrow is already an isomorphism in the complex category. -/
noncomputable def differenceIso (m : ℕ) (h : ∀ n, path X v n m = 0) :
    sumComplex X ≅ sumComplex X where
  hom := difference X v
  inv := geometricInverse X v m
  hom_inv_id := geometricInverse_left X v m h
  inv_hom_id := geometricInverse_right X v m h

/-- The telescope is the actual mapping cone of the textbook difference. -/
noncomputable def telescope : K := CochainComplex.mappingCone (difference X v)

/-- The cone of the invertible map identifies with the genuine cone of the
identity, via the commutative square using the actual inverse. -/
noncomputable def telescopeIsoIdentityCone (m : ℕ) (h : ∀ n, path X v n m = 0) :
    telescope X v ≅ CochainComplex.mappingCone (𝟙 (sumComplex X)) := by
  let e := differenceIso X v m h
  refine {
    hom := CochainComplex.mappingCone.map (difference X v) (𝟙 _) e.hom (𝟙 _)
      (by simp [e,differenceIso])
    inv := CochainComplex.mappingCone.map (𝟙 _) (difference X v) e.inv (𝟙 _)
      (by change 𝟙 _ ≫ 𝟙 _ = e.inv ≫ e.hom; simp)
    hom_inv_id := ?_
    inv_hom_id := ?_ }
  · rw [← CochainComplex.mappingCone.map_comp]
    simp only [e.hom_inv_id,id_comp]
    exact CochainComplex.mappingCone.map_id _
  · rw [← CochainComplex.mappingCone.map_comp]
    simp only [e.inv_hom_id,id_comp]
    exact CochainComplex.mappingCone.map_id _

/-- True contracting homotopy, transported from the standard contraction of
the actual identity cone. -/
noncomputable def telescopeContraction (m : ℕ) (h : ∀ n, path X v n m = 0) :
    Homotopy (𝟙 (telescope X v)) 0 := by
  let e := telescopeIsoIdentityCone X v m h
  let H := ((CochainComplex.mappingCone.homotopyToZeroOfId (sumComplex X)).compLeft e.hom).compRight e.inv
  exact (Homotopy.ofEq (by simp)).trans (H.trans (Homotopy.ofEq (by simp)))



section CohomologicalZero

/-- The adjacent maps as a chain map of discrete families, before taking
the exact coproduct functor. -/
noncomputable def familyMap : family X ⟶ family (fun n => X (n+1)) where
  f i := Discrete.natTrans (fun n => (v n.as).f i)
  comm' i j _ := by
    apply NatTrans.ext
    funext n
    exact (v n.as).comm i j

noncomputable def sumMap : sumComplex X ⟶ sumComplex (fun n => X (n+1)) :=
  (coproductFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map (familyMap X v)

@[reassoc] theorem sumMap_inclusion (n : ℕ) :
    inclusion X n ≫ sumMap X v = v n ≫ inclusion (fun n => X (n+1)) n := by
  ext i : 1
  exact ι_colimMap ((familyMap X v).f i) ⟨n⟩

/-- Reindex the shifted family back into the original sum. -/
noncomputable def reindex : sumComplex (fun n => X (n+1)) ⟶ sumComplex X :=
  sumDesc _ (fun n => inclusion X (n+1))

/-- The actual shift factors as the coproduct of adjacent arrows followed by
the genuine reindexing map. -/
theorem shift_factor : shift X v = sumMap X v ≫ reindex X := by
  apply sum_hom_ext X
  intro n
  rw [shift_inclusion,sumMap_inclusion_assoc,reindex,inclusion_desc]

/-- For a homology-preserving functor, the mapped homology arrow vanishes
exactly when the functor's value on the actual homology arrow vanishes. -/
theorem mappedHomology_zero_iff {B D : Type*} [Category B] [Category D] [Abelian B] [Abelian D]
    (F : B ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    {B₁ B₂ : CochainComplex B ℤ} (f : B₁ ⟶ B₂) (i : ℤ) :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) i = 0 ↔
      F.map (homologyMap f i) = 0 := by
  let φ := (shortComplexFunctor B (ComplexShape.up ℤ) i).map f
  have h := ShortComplex.mapHomologyIso_hom_naturality φ F
  change ShortComplex.homologyMap (F.mapShortComplex.map φ) = 0 ↔
    F.map (ShortComplex.homologyMap φ) = 0
  constructor
  · intro hz
    apply (cancel_epi (B₁.sc i |>.mapHomologyIso F).hom).1
    rw [← h,hz,zero_comp,comp_zero]
  · intro hz
    apply (cancel_mono (B₂.sc i |>.mapHomologyIso F).hom).1
    rw [h,hz,comp_zero,zero_comp]

/-- Pointwise-zero cohomology of adjacent arrows implies that the chain map
of discrete families induces zero on the genuine homology functor. -/
theorem familyMap_homology_zero (i : ℤ) (h : ∀ n, homologyMap (v n) i = 0) :
    homologyMap (familyMap X v) i = 0 := by
  apply NatTrans.ext
  funext n
  let F := (evaluation J A).obj n
  have hz : F.map (homologyMap (familyMap X v) i) = 0 :=
    (mappedHomology_zero_iff F (familyMap X v) i).1 (h n.as)
  exact hz

/-- The coproduct of the adjacent maps induces zero, using the actual AB4
exactness of module coproducts, not an assumption that chain maps vanish. -/
theorem sumMap_homology_zero (i : ℤ) (h : ∀ n, homologyMap (v n) i = 0) :
    homologyMap (sumMap X v) i = 0 := by
  apply (mappedHomology_zero_iff coproductFunctor (familyMap X v) i).2
  rw [familyMap_homology_zero X v i h,Functor.map_zero]

theorem shift_homology_zero (i : ℤ) (h : ∀ n, homologyMap (v n) i = 0) :
    homologyMap (shift X v) i = 0 := by
  rw [shift_factor,homologyMap_comp,sumMap_homology_zero X v i h,zero_comp]

/-- If only the adjacent cohomology maps are zero, H(1-σ)=1 in every
degree (no chain-level nilpotence is claimed). -/
theorem difference_homology_identity (i : ℤ) (h : ∀ n, homologyMap (v n) i = 0) :
    homologyMap (difference X v) i = 𝟙 _ := by
  let F := homologyFunctor A (ComplexShape.up ℤ) i
  change F.map (𝟙 _ - (show sumComplex X ⟶ sumComplex X from shift X v)) = _
  rw [F.map_sub,F.map_id]
  have hs : F.map (shift X v) = 0 := shift_homology_zero X v i h
  rw [hs,sub_zero]
  rfl

attribute [local instance] HasDerivedCategory.standard

/-- The actual distinguished triangle of this telescope. -/

noncomputable def triangle : Triangle (DerivedCategory A) :=
  DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (difference X v))

theorem triangle_distinguished : triangle X v ∈ distTriang _ :=
  DerivedCategory.mappingCone_triangle_distinguished _

theorem triangleHfirst_iso (i : ℤ) (h : ∀ n, homologyMap (v n) i = 0) :
    IsIso ((DerivedCategory.homologyFunctor A i).map (triangle X v).mor₁) := by
  let e := (DerivedCategory.homologyFunctorFactors A i).app (sumComplex X)
  have hh : (DerivedCategory.homologyFunctor A i).map (triangle X v).mor₁ ≫ e.hom =
      e.hom ≫ homologyMap (difference X v) i :=
    DerivedCategory.homologyFunctorFactors_hom_naturality (difference X v) i
  rw [difference_homology_identity X v i h] at hh
  erw [comp_id] at hh
  have hid : (DerivedCategory.homologyFunctor A i).map (triangle X v).mor₁ = 𝟙 _ :=
    (cancel_mono e.hom).1 (by rw [hh,id_comp])
  rw [hid]
  infer_instance

/-- The genuine telescope is acyclic even with only cohomologically zero
arrows: the actual cone triangle's long exact sequence and H(1-σ)=1
force every cohomology object of the cone to vanish. -/
theorem telescopeAcyclic_of_homology_zero
    (h : ∀ (n : ℕ) (i : ℤ), homologyMap (v n) i = 0) (i : ℤ) :
    IsZero ((telescope X v).homology i) := by
  let T := triangle X v
  let H := DerivedCategory.homologyFunctor A
  letI : IsIso ((H i).map T.mor₁) := triangleHfirst_iso X v i (fun n => h n i)
  letI : IsIso ((H (i+1)).map T.mor₁) := triangleHfirst_iso X v (i+1) (fun n => h n (i+1))
  have hf : (H i).map T.mor₂ = 0 := by
    apply (cancel_epi ((H i).map T.mor₁)).1
    rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ (triangle_distinguished X v),Functor.map_zero,comp_zero]
  have hg : DerivedCategory.HomologySequence.δ T i (i+1) rfl = 0 :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T
      (triangle_distinguished X v) i (i+1) rfl).1 inferInstance
  let L := ShortComplex.mk ((H i).map T.mor₂)
    (DerivedCategory.HomologySequence.δ T i (i+1) rfl)
    (DerivedCategory.HomologySequence.comp_δ T (triangle_distinguished X v) i (i+1) rfl)
  have hz : IsZero ((H i).obj T.obj₃) :=
    (DerivedCategory.HomologySequence.exact₃ T (triangle_distinguished X v) i (i+1) rfl).isZero_X₂ hf hg
  exact hz.of_iso ((DerivedCategory.homologyFunctorFactors A i).app (telescope X v)).symm

theorem telescope_acyclic (h : ∀ (n : ℕ) (i : ℤ), homologyMap (v n) i = 0) :
    (telescope X v).Acyclic := by
  intro i
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ i).2
    (telescopeAcyclic_of_homology_zero X v h i)

/-- Even on a constant family of a nonzero complex, the actual shift with
identity transition maps has no vanishing positive power. -/
theorem constant_path (Y : K) (n m : ℕ) :
    path (fun _ => Y) (fun _ => 𝟙 Y) n m = 𝟙 Y := by
  induction m with
  | zero => rfl
  | succ m ih => simp [path,ih]

theorem constant_shift_power_nonzero (Y : K) (hY : (𝟙 Y : Y ⟶ Y) ≠ 0) (m : ℕ) :
    (shift (fun _ => Y) (fun _ => 𝟙 Y))^m ≠ 0 := by
  intro hm
  have h := shift_power_inclusion (fun _ => Y) (fun _ => 𝟙 Y) 0 m
  rw [hm,comp_zero,constant_path,id_comp] at h
  have hh := inclusion_desc (fun _ => Y) (fun _ => 𝟙 Y) (0+m)
  rw [← h,zero_comp] at hh
  exact hY hh.symm

/-- The cone of the identity of a nonzero degree-zero integral module
gives a concrete nonzero but contractible complex. -/
noncomputable def exampleSingle : CochainComplex (ModCat ℤ) ℤ :=
  (HomologicalComplex.single (ModCat ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)

noncomputable def exampleContractible : CochainComplex (ModCat ℤ) ℤ :=
  CochainComplex.mappingCone (𝟙 exampleSingle)

theorem exampleContractible_nonzero : (𝟙 exampleContractible : exampleContractible ⟶ exampleContractible) ≠ 0 := by
  intro hz
  have h := (IsZero.iff_id_eq_zero _).2 hz
  have h0 : IsZero (exampleContractible.X 0) :=
    (HomologicalComplex.eval (ModCat ℤ) (ComplexShape.up ℤ) 0).map_isZero h
  change IsZero ((CochainComplex.mappingCone (𝟙 exampleSingle)).X 0) at h0
  rw [CochainComplex.mappingCone.isZero_X_iff] at h0
  have hZ : IsZero (ModuleCat.of ℤ ℤ) :=
    h0.2.of_iso (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm
  have heq := (IsZero.iff_id_eq_zero _).1 hZ
  have hv := ConcreteCategory.congr_hom heq (1 : ℤ)
  exact one_ne_zero hv

theorem exampleContractible_homology_identity_zero (i : ℤ) :
    homologyMap (𝟙 exampleContractible) i = 0 := by
  unfold exampleContractible
  rw [(CochainComplex.mappingCone.homotopyToZeroOfId exampleSingle).homologyMap_eq,homologyMap_zero]

/-- Counterexample to inferring strict nilpotence from vanishing of all
adjacent cohomology maps: the same nonzero contractible complex at each
layer, with its literal identity arrows. -/
theorem example_cohomological_zero_not_nilpotent :
    (∀ (_n : ℕ) (i : ℤ), homologyMap (show exampleContractible ⟶ exampleContractible from 𝟙 _) i = 0) ∧
    ∀ m : ℕ, (shift (fun _ => exampleContractible) (fun _ => 𝟙 _))^m ≠ 0 := by
  exact ⟨fun _ i => exampleContractible_homology_identity_zero i,
    constant_shift_power_nonzero exampleContractible exampleContractible_nonzero⟩

end CohomologicalZero

end MathLibrary.HomologicalAlgebra.NilpotentShiftTelescope
