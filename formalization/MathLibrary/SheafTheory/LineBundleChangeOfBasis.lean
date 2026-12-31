import MathLibrary.SheafTheory.ModuleSheafTensor
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Changes of local bases for rank-one module sheaves -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace

universe u v

noncomputable section

variable {X : TopCat.{u}} (R : X.Sheaf CommRingCat.{u})
variable (M : SheafOfModules.{u} (moduleCoefficientRingSheaf R))

private abbrev Coefficients (U : Opens X) := R.presheaf.obj (op U)
private abbrev Sections (U : Opens X) := M.val.obj (op U)

private abbrev coeffRestrict {U V : Opens X} (i : U ⟶ V) := R.presheaf.map i.op
private abbrev sectionRestrict {U V : Opens X} (i : U ⟶ V)
    (s : Sections R M V) : Sections R M U := M.val.map i.op s

private def moduleSectionSheaf : X.Sheaf AddCommGrpCat.{u} := ⟨M.val.presheaf, M.isSheaf⟩

private theorem coeffRestrict_comp {U V W : Opens X} (i : U ⟶ V) (j : V ⟶ W)
    (a : Coefficients R W) :
    coeffRestrict R i (coeffRestrict R j a) = coeffRestrict R (i ≫ j) a := by
  change R.presheaf.map i.op (R.presheaf.map j.op a) = R.presheaf.map (i ≫ j).op a
  rw [op_comp, R.presheaf.map_comp, ConcreteCategory.comp_apply]

private theorem sectionRestrict_comp {U V W : Opens X} (i : U ⟶ V) (j : V ⟶ W)
    (s : Sections R M W) :
    sectionRestrict R M i (sectionRestrict R M j s) = sectionRestrict R M (i ≫ j) s := by
  change M.val.map i.op (M.val.map j.op s) = M.val.map (i ≫ j).op s
  rw [op_comp, M.val.map_comp_apply]

private theorem sectionRestrict_smul {U V : Opens X} (i : U ⟶ V)
    (a : Coefficients R V) (s : Sections R M V) :
    sectionRestrict R M i (a • s) = coeffRestrict R i a • sectionRestrict R M i s :=
  M.val.map_smul i.op a s

/-- A section is a basis on an open set if its restriction freely generates the module
of sections on every subopen.

Math Workspace anchor: h-85255db47840e0a8 -/
def IsModuleBasisOn {U : Opens X} (e : Sections R M U) : Prop :=
  ∀ ⦃V : Opens X⦄ (i : V ⟶ U), Function.Bijective fun a : Coefficients R V =>
    a • sectionRestrict R M i e

private theorem basisOn_restrict {U V : Opens X} {e : Sections R M U}
    (h : IsModuleBasisOn R M e) (i : V ⟶ U) :
    IsModuleBasisOn R M (sectionRestrict R M i e) := by
  intro W j
  simpa only [sectionRestrict_comp] using h (j ≫ i)

private theorem basisOn_bijective {U : Opens X} {e : Sections R M U}
    (h : IsModuleBasisOn R M e) : Function.Bijective fun a : Coefficients R U => a • e := by
  have hid : sectionRestrict R M (𝟙 U) e = e := by
    change M.val.presheaf.map (𝟙 U).op e = e
    rw [op_id]
    exact CategoryTheory.congr_fun (M.val.presheaf.map_id (op U)) e
  simpa only [hid] using h (𝟙 U)

private def restrictUnit {U V : Opens X} (i : U ⟶ V) (a : (Coefficients R V)ˣ) :
    (Coefficients R U)ˣ :=
  Units.map (coeffRestrict R i).hom.toMonoidHom a

private theorem basisOn_smul_unit {U : Opens X} {e : Sections R M U}
    (he : IsModuleBasisOn R M e) (a : (Coefficients R U)ˣ) :
    IsModuleBasisOn R M ((a : Coefficients R U) • e) := by
  intro V i
  let b := restrictUnit R i a
  let mulByUnit : Coefficients R V ≃ Coefficients R V :=
    ⟨(· * (b : Coefficients R V)), (· * ((b⁻¹ : (Coefficients R V)ˣ) : Coefficients R V)),
      fun z => by simp [mul_assoc], fun z => by simp [mul_assoc]⟩
  have h := (he i).comp mulByUnit.bijective
  simp only [sectionRestrict_smul]
  change Function.Bijective (fun z : Coefficients R V => z • ((b : Coefficients R V) • _))
  change Function.Bijective (fun z : Coefficients R V => (z * (b : Coefficients R V)) • _) at h
  simpa only [mul_smul] using h

private theorem basisOn_exists_unit {U : Opens X} {e e' : Sections R M U}
    (he : IsModuleBasisOn R M e) (he' : IsModuleBasisOn R M e') :
    ∃ a : (Coefficients R U)ˣ, (a : Coefficients R U) • e = e' := by
  let hb := basisOn_bijective R M he
  obtain ⟨a, ha⟩ := hb.2 e'
  obtain ⟨b, hb'⟩ := (basisOn_bijective R M he').2 e
  change a • e = e' at ha
  change b • e' = e at hb'
  have hab : b * a = 1 := hb.1 (show (b * a) • e = 1 • e by rw [mul_smul, ha, hb', one_smul])
  exact ⟨⟨a, b, (mul_comm a b).trans hab, hab⟩, ha⟩

variable {ι : Type v} (U : ι → Opens X)

private abbrev LocalSections := ∀ i, Sections R M (U i)
private abbrev LocalUnits := ∀ i, (Coefficients R (U i))ˣ
private abbrev TransitionUnits := ∀ i j, (Coefficients R (U i ⊓ U j))ˣ

/-- The transition units for the bases `hᵢ • eᵢ`, with the convention `eⱼ = gᵢⱼ • eᵢ`.

Math Workspace anchor: h-85255db47840e0a8 -/
def gaugeTransitionUnits (g : TransitionUnits R U) (h : LocalUnits R U) :
    TransitionUnits R U := fun i j =>
  restrictUnit R (Opens.infLERight (U i) (U j)) (h j) * g i j *
    (restrictUnit R (Opens.infLELeft (U i) (U j)) (h i))⁻¹

/-- The gauge formula identifies the actual restricted, rescaled basis sections.

Math Workspace anchor: h-85255db47840e0a8 -/
theorem gaugeTransitionUnits_apply (e : LocalSections R M U) (g : TransitionUnits R U)
    (hg : ∀ i j, sectionRestrict R M (Opens.infLERight (U i) (U j)) (e j) =
      (g i j : Coefficients R (U i ⊓ U j)) • sectionRestrict R M (Opens.infLELeft (U i) (U j)) (e i))
    (h : LocalUnits R U) (i j : ι) :
    sectionRestrict R M (Opens.infLERight (U i) (U j)) ((h j : Coefficients R (U j)) • e j) =
      (gaugeTransitionUnits R U g h i j : Coefficients R (U i ⊓ U j)) •
        sectionRestrict R M (Opens.infLELeft (U i) (U j)) ((h i : Coefficients R (U i)) • e i) := by
  let l := Opens.infLELeft (U i) (U j)
  let r := Opens.infLERight (U i) (U j)
  rw [sectionRestrict_smul, sectionRestrict_smul, hg i j]
  have hu : restrictUnit R r (h j) * g i j =
      gaugeTransitionUnits R U g h i j * restrictUnit R l (h i) := by
    simp [gaugeTransitionUnits, l, r, mul_assoc]
  simpa only [Units.val_mul, mul_smul] using
    congrArg (fun a : (Coefficients R (U i ⊓ U j))ˣ =>
      (a : Coefficients R (U i ⊓ U j)) • sectionRestrict R M l (e i)) hu

private theorem coefficients_bijective_of_cover {V : Opens X} (toV : ∀ i, U i ⟶ V)
    (cover : V ≤ iSup U) (e : Sections R M V)
    (hlocal : ∀ i, IsModuleBasisOn R M (sectionRestrict R M (toV i) e)) :
    Function.Bijective (fun a : Coefficients R V => a • e) := by
  constructor
  · intro a b h
    change a • e = b • e at h
    apply R.eq_of_locally_eq' U V toV cover a b
    intro i
    apply (basisOn_bijective R M (hlocal i)).1
    change coeffRestrict R (toV i) a • sectionRestrict R M (toV i) e =
      coeffRestrict R (toV i) b • sectionRestrict R M (toV i) e
    rw [← sectionRestrict_smul, ← sectionRestrict_smul, h]
  · intro s
    choose a ha using fun i => (basisOn_bijective R M (hlocal i)).2 (sectionRestrict R M (toV i) s)
    have lift (i : ι) : a i • sectionRestrict R M (toV i) e = sectionRestrict R M (toV i) s := ha i
    have agree (i j : ι) (z : Sections R M V) :
        sectionRestrict R M (Opens.infLELeft (U i) (U j)) (sectionRestrict R M (toV i) z) =
          sectionRestrict R M (Opens.infLERight (U i) (U j)) (sectionRestrict R M (toV j) z) := by
      rw [sectionRestrict_comp, sectionRestrict_comp,
        Subsingleton.elim (Opens.infLELeft (U i) (U j) ≫ toV i) (Opens.infLERight (U i) (U j) ≫ toV j)]
    have compat : TopCat.Presheaf.IsCompatible R.presheaf U a := by
      intro i j
      let l := Opens.infLELeft (U i) (U j)
      let r := Opens.infLERight (U i) (U j)
      change coeffRestrict R l (a i) = coeffRestrict R r (a j)
      apply (hlocal i l).1
      calc
        coeffRestrict R l (a i) • sectionRestrict R M l (sectionRestrict R M (toV i) e) =
            sectionRestrict R M l (a i • sectionRestrict R M (toV i) e) :=
          (sectionRestrict_smul R M l _ _).symm
        _ = sectionRestrict R M r (a j • sectionRestrict R M (toV j) e) := by
          rw [lift i, lift j, agree]
        _ = coeffRestrict R r (a j) • sectionRestrict R M l (sectionRestrict R M (toV i) e) := by
          rw [sectionRestrict_smul, agree i j e]
    obtain ⟨a₀, ha₀, _⟩ := R.existsUnique_gluing' U V toV cover a compat
    refine ⟨a₀, ?_⟩
    apply (moduleSectionSheaf R M).eq_of_locally_eq' U V toV cover
    intro i
    change sectionRestrict R M (toV i) (a₀ • e) = sectionRestrict R M (toV i) s
    have hai : coeffRestrict R (toV i) a₀ = a i := ha₀ i
    rw [sectionRestrict_smul, hai, lift]

/-- A section whose restrictions are bases on an open cover is itself a basis.

Math Workspace anchor: h-85255db47840e0a8 -/
theorem isModuleBasisOn_of_cover {V : Opens X} (toV : ∀ i, U i ⟶ V)
    (cover : V ≤ iSup U) (e : Sections R M V)
    (hlocal : ∀ i, IsModuleBasisOn R M (sectionRestrict R M (toV i) e)) :
    IsModuleBasisOn R M e := by
  intro W k
  let Wᵢ : ι → Opens X := fun i => W ⊓ U i
  let toW (i : ι) : Wᵢ i ⟶ W := Opens.infLELeft W (U i)
  let toU (i : ι) : Wᵢ i ⟶ U i := Opens.infLERight W (U i)
  have coverW : W ≤ iSup Wᵢ := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cover (k.le hx))
    exact Opens.mem_iSup.mpr ⟨i, ⟨hx, hi⟩⟩
  apply coefficients_bijective_of_cover R M Wᵢ toW coverW
  intro i
  rw [sectionRestrict_comp, Subsingleton.elim (toW i ≫ k) (toU i ≫ toV i), ← sectionRestrict_comp]
  exact basisOn_restrict R M (hlocal i) (toU i)

/-- Compatible local bases glue to a basis, with the prescribed restriction on every
covering open set.

Math Workspace anchor: h-85255db47840e0a8 -/
theorem exists_moduleBasisOn_of_compatible {V : Opens X} (toV : ∀ i, U i ⟶ V)
    (cover : V ≤ iSup U) (e : LocalSections R M U) (he : ∀ i, IsModuleBasisOn R M (e i))
    (compat : TopCat.Presheaf.IsCompatible (moduleSectionSheaf R M).presheaf U e) :
    ∃ s : Sections R M V, IsModuleBasisOn R M s ∧ ∀ i, sectionRestrict R M (toV i) s = e i := by
  obtain ⟨s, hs, _⟩ := (moduleSectionSheaf R M).existsUnique_gluing' U V toV cover e compat
  have restricts (i : ι) : sectionRestrict R M (toV i) s = e i := hs i
  refine ⟨s, isModuleBasisOn_of_cover R M U toV cover s (fun i => ?_), restricts⟩
  rw [restricts]
  exact he i

/-- A line bundle has a global basis exactly when unit changes of its local bases make
all transitions equal to one.

Math Workspace anchor: h-85255db47840e0a8 -/
theorem exists_globalModuleBasis_iff_trivialGauges (cover : (⊤ : Opens X) ≤ iSup U)
    (e : LocalSections R M U) (he : ∀ i, IsModuleBasisOn R M (e i))
    (g : TransitionUnits R U)
    (hg : ∀ i j, sectionRestrict R M (Opens.infLERight (U i) (U j)) (e j) =
      (g i j : Coefficients R (U i ⊓ U j)) • sectionRestrict R M (Opens.infLELeft (U i) (U j)) (e i)) :
    (∃ s : Sections R M (⊤ : Opens X), IsModuleBasisOn R M s) ↔
      ∃ h : LocalUnits R U, ∀ i j, gaugeTransitionUnits R U g h i j = 1 := by
  classical
  let incl (i : ι) : U i ⟶ (⊤ : Opens X) := Opens.leTop (U i)
  constructor
  · rintro ⟨s, hs⟩
    choose h hh using fun i => basisOn_exists_unit R M (he i) (basisOn_restrict R M hs (incl i))
    refine ⟨h, fun i j => ?_⟩
    let l := Opens.infLELeft (U i) (U j)
    let r := Opens.infLERight (U i) (U j)
    have common : sectionRestrict R M r ((h j : Coefficients R (U j)) • e j) =
        sectionRestrict R M l ((h i : Coefficients R (U i)) • e i) := by
      rw [hh j, hh i, sectionRestrict_comp, sectionRestrict_comp,
        Subsingleton.elim (r ≫ incl j) (l ≫ incl i)]
    apply Units.ext
    apply (basisOn_smul_unit R M (he i) (h i) l).1
    change (gaugeTransitionUnits R U g h i j : Coefficients R (U i ⊓ U j)) •
        sectionRestrict R M l ((h i : Coefficients R (U i)) • e i) =
      (1 : Coefficients R (U i ⊓ U j)) • sectionRestrict R M l ((h i : Coefficients R (U i)) • e i)
    rw [one_smul]
    exact (gaugeTransitionUnits_apply R M U e g hg h i j).symm.trans common
  · rintro ⟨h, hgauge⟩
    let e' (i : ι) : Sections R M (U i) := (h i : Coefficients R (U i)) • e i
    have hmatch : TopCat.Presheaf.IsCompatible (moduleSectionSheaf R M).presheaf U e' := by
      intro i j
      change sectionRestrict R M (Opens.infLELeft (U i) (U j)) (e' i) =
        sectionRestrict R M (Opens.infLERight (U i) (U j)) (e' j)
      have hchange := gaugeTransitionUnits_apply R M U e g hg h i j
      rw [hgauge, Units.val_one, one_smul] at hchange
      exact hchange.symm
    obtain ⟨s, hs, _⟩ := exists_moduleBasisOn_of_compatible R M U incl cover e'
      (fun i => basisOn_smul_unit R M (he i) (h i)) hmatch
    exact ⟨s, hs⟩

/-- A global basis induces the isomorphism from the free rank-one module sheaf by
multiplying with the restricted basis section.

Math Workspace anchor: h-85255db47840e0a8 -/
def moduleSheafIsoOfGlobalBasis {s : Sections R M (⊤ : Opens X)}
    (hs : IsModuleBasisOn R M s) : SheafOfModules.unit (moduleCoefficientRingSheaf R) ≅ M := by
  let e : M.sections := PresheafOfModules.sectionsMk
    (fun V => sectionRestrict R M (Opens.leTop V.unop) s) (by
      intro V W f
      change M.val.map f (M.val.map (Opens.leTop V.unop).op s) =
        M.val.map (Opens.leTop W.unop).op s
      rw [← M.val.map_comp_apply]
      exact M.val.congr_map_apply (Subsingleton.elim _ _) s)
  let φ := M.unitHomEquiv.symm e
  have hbij (V : (Opens X)ᵒᵖ) : Function.Bijective (φ.val.app V) := by
    change Function.Bijective (fun a : Coefficients R V.unop =>
      a • sectionRestrict R M (Opens.leTop V.unop) s)
    exact hs (Opens.leTop V.unop)
  exact (SheafOfModules.fullyFaithfulForget _).preimageIso (PresheafOfModules.isoMk
    (fun V => (LinearEquiv.ofBijective (φ.val.app V).hom (hbij V)).toModuleIso)
    (fun {_ _} f => φ.val.naturality f))

end

end MathLibrary.SheafTheory
