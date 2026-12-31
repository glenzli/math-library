import MathLibrary.SheafTheory.LineBundleChangeOfBasis
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Twisting sheaves on the projective line -/

namespace MathLibrary.SheafTheory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace
open scoped AlgebraicGeometry Polynomial LaurentPolynomial

universe u

noncomputable section

section Match

variable {X : TopCat.{u}} (R : X.Sheaf CommRingCat.{u})

private abbrev Sections (O : Opens X) := R.presheaf.obj (op O)

private abbrev restrictRing {P O : Opens X} (h : O ≤ P) :
    Sections R P ⟶ Sections R O := R.presheaf.map (homOfLE h).op

private theorem restrictRing_id {O : Opens X} (a : Sections R O) :
    restrictRing R (le_refl O) a = a := by
  change R.presheaf.map (𝟙 (op O)) a = a
  exact CategoryTheory.congr_fun (R.presheaf.map_id (op O)) a

private theorem restrictRing_comp {O P Q : Opens X} (h : O ≤ P) (k : P ≤ Q)
    (a : Sections R Q) : restrictRing R h (restrictRing R k a) = restrictRing R (h.trans k) a := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private local instance intersectionModule (O A : Opens X) :
    Module (Sections R O) (Sections R (O ⊓ A)) :=
  Module.compHom _ (restrictRing R (inf_le_left : O ⊓ A ≤ O)).hom

variable {U V : Opens X} (τ : (Sections R (U ⊓ V))ˣ)

private abbrev common (O : Opens X) := O ⊓ (U ⊓ V)

private theorem common_le_left (O : Opens X) : common (U := U) (V := V) O ≤ O ⊓ U :=
  inf_le_inf_left _ inf_le_left

private theorem common_le_right (O : Opens X) : common (U := U) (V := V) O ≤ O ⊓ V :=
  inf_le_inf_left _ inf_le_right

private def glueUnit (O : Opens X) : (Sections R (common (U := U) (V := V) O))ˣ :=
  Units.map (restrictRing R inf_le_right).hom.toMonoidHom τ

private theorem restrictGlueUnit {O P : Opens X} (h : O ≤ P) :
    restrictRing R (inf_le_inf_right (U ⊓ V) h) (glueUnit R τ P).val =
      (glueUnit R τ O).val :=
  restrictRing_comp R _ _ τ.val

private def matchingSubmodule (O : Opens X) :
    Submodule (Sections R O) (Sections R (O ⊓ U) × Sections R (O ⊓ V)) where
  carrier := {p | restrictRing R (common_le_left O) p.1 =
    (glueUnit R τ O).val * restrictRing R (common_le_right O) p.2}
  zero_mem' := by simp only [Set.mem_setOf_eq, Prod.fst_zero, Prod.snd_zero, map_zero, mul_zero]
  add_mem' := by
    intro a b ha hb
    change restrictRing R (common_le_left O) (a.1 + b.1) =
      (glueUnit R τ O).val * restrictRing R (common_le_right O) (a.2 + b.2)
    rw [map_add, map_add, mul_add, ha, hb]
  smul_mem' := by
    intro c a ha
    change restrictRing R (common_le_left O) (restrictRing R inf_le_left c * a.1) =
      (glueUnit R τ O).val *
        restrictRing R (common_le_right O) (restrictRing R inf_le_left c * a.2)
    rw [map_mul, map_mul, restrictRing_comp, restrictRing_comp, ha]
    exact mul_left_comm _ _ _

private abbrev MatchedModule (O : Opens X) :=
  ModuleCat.of (Sections R O) (matchingSubmodule R τ O)

private def restrictMatched {O P : Opens X} (h : O ≤ P) :
    MatchedModule R τ P ⟶
      (ModuleCat.restrictScalars (restrictRing R h).hom).obj (MatchedModule R τ O) := by
  letI : Module (Sections R P) (matchingSubmodule R τ O) :=
    ((ModuleCat.restrictScalars (restrictRing R h).hom).obj (MatchedModule R τ O)).isModule
  refine ModuleCat.ofHom {
    toFun := fun x => ⟨⟨restrictRing R (inf_le_inf_right U h) x.1.1,
      restrictRing R (inf_le_inf_right V h) x.1.2⟩, by
      have hx : restrictRing R (common_le_left P) x.1.1 =
          (glueUnit R τ P).val * restrictRing R (common_le_right P) x.1.2 :=
        x.2
      have he := congrArg (restrictRing R (inf_le_inf_right (U ⊓ V) h)) hx
      change restrictRing R (common_le_left O) (restrictRing R _ x.1.1) =
        (glueUnit R τ O).val *
          restrictRing R (common_le_right O) (restrictRing R _ x.1.2)
      rw [map_mul, restrictGlueUnit R τ h] at he
      simpa only [restrictRing_comp] using he⟩
    map_add' := fun x y => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
    map_smul' := fun a x => Subtype.ext (Prod.ext (by
      change restrictRing R (inf_le_inf_right U h) (restrictRing R inf_le_left a * x.1.1) =
        restrictRing R inf_le_left (restrictRing R h a) *
          restrictRing R (inf_le_inf_right U h) x.1.1
      simp only [map_mul, restrictRing_comp]) (by
      change restrictRing R (inf_le_inf_right V h) (restrictRing R inf_le_left a * x.1.2) =
        restrictRing R inf_le_left (restrictRing R h a) *
          restrictRing R (inf_le_inf_right V h) x.1.2
      simp only [map_mul, restrictRing_comp])) }

private def matchingPresheaf : PresheafOfModules.{u} (moduleCoefficientRingSheaf R).obj where
  obj O := MatchedModule R τ O.unop
  map f := restrictMatched R τ f.unop.le
  map_id O := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (Prod.ext (restrictRing_id R x.1.1) (restrictRing_id R x.1.2))
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (Prod.ext (restrictRing_comp R _ _ x.1.1).symm
      (restrictRing_comp R _ _ x.1.2).symm)

/-- Glue the two free rank-one sheaves with transition unit on the overlap.
Sections are pairs whose left coordinate is the transition times the right coordinate.

Math Workspace anchor: h-a3e41a1fe5f2d138 -/
def twoChartTwistedModule : SheafOfModules.{u} (moduleCoefficientRingSheaf R) where
  val := matchingPresheaf R τ
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
    intro ι A s hs
    let O := iSup A
    let Aₗ (i : ι) := A i ⊓ U
    let Aᵣ (i : ι) := A i ⊓ V
    let A₀ (i : ι) := common (U := U) (V := V) (A i)
    let pₗ (i : ι) : Aₗ i ≤ O ⊓ U := inf_le_inf_right U (le_iSup A i)
    let pᵣ (i : ι) : Aᵣ i ≤ O ⊓ V := inf_le_inf_right V (le_iSup A i)
    let p₀ (i : ι) : A₀ i ≤ common (U := U) (V := V) O := inf_le_inf_right _ (le_iSup A i)
    let left (i : ι) : Sections R (Aₗ i) := (s i).1.1
    let right (i : ι) : Sections R (Aᵣ i) := (s i).1.2
    have hl : TopCat.Presheaf.IsCompatible R.presheaf Aₗ left := by
      intro i j
      have h : Aₗ i ⊓ Aₗ j ≤ (A i ⊓ A j) ⊓ U :=
        le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
          (inf_le_left.trans inf_le_right)
      have e := congrArg (fun z : matchingSubmodule R τ (A i ⊓ A j) =>
        restrictRing R h z.1.1) (hs i j)
      change restrictRing R h (restrictRing R _ (left i)) =
        restrictRing R h (restrictRing R _ (left j)) at e
      simpa only [restrictRing_comp] using e
    have hr : TopCat.Presheaf.IsCompatible R.presheaf Aᵣ right := by
      intro i j
      have h : Aᵣ i ⊓ Aᵣ j ≤ (A i ⊓ A j) ⊓ V :=
        le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
          (inf_le_left.trans inf_le_right)
      have e := congrArg (fun z : matchingSubmodule R τ (A i ⊓ A j) =>
        restrictRing R h z.1.2) (hs i j)
      change restrictRing R h (restrictRing R _ (right i)) =
        restrictRing R h (restrictRing R _ (right j)) at e
      simpa only [restrictRing_comp] using e
    obtain ⟨a, ha, hua⟩ := R.existsUnique_gluing' Aₗ (O ⊓ U) (fun i => homOfLE (pₗ i))
      (iSup_inf_eq A U).le left hl
    obtain ⟨b, hb, hub⟩ := R.existsUnique_gluing' Aᵣ (O ⊓ V) (fun i => homOfLE (pᵣ i))
      (iSup_inf_eq A V).le right hr
    have hab : restrictRing R (common_le_left O) a =
        (glueUnit R τ O).val * restrictRing R (common_le_right O) b := by
      apply R.eq_of_locally_eq' A₀ _ (fun i => homOfLE (p₀ i)) (iSup_inf_eq A (U ⊓ V)).le
      intro i
      change restrictRing R (p₀ i) (restrictRing R (common_le_left O) a) =
        restrictRing R (p₀ i) ((glueUnit R τ O).val * restrictRing R
          (common_le_right O) b)
      have ha' : restrictRing R (pₗ i) a = left i := ha i
      have hb' : restrictRing R (pᵣ i) b = right i := hb i
      calc
        _ = restrictRing R (common_le_left (A i)) (left i) := by
          rw [← ha', restrictRing_comp, restrictRing_comp]
        _ = (glueUnit R τ (A i)).val *
            restrictRing R (common_le_right (A i)) (right i) := (s i).2
        _ = _ := by
          rw [← hb', map_mul, restrictGlueUnit R τ (le_iSup A i), restrictRing_comp, restrictRing_comp]
    refine ⟨⟨⟨a, b⟩, hab⟩, ?_, ?_⟩
    · intro i
      exact Subtype.ext (Prod.ext (ha i) (hb i))
    · intro t ht
      apply Subtype.ext
      apply Prod.ext
      · exact hua t.1.1 (fun i => congrArg (fun z : matchingSubmodule R τ (A i) => z.1.1) (ht i))
      · exact hub t.1.2 (fun i => congrArg (fun z : matchingSubmodule R τ (A i) => z.1.2) (ht i))

private theorem restrictRing_bijective {O P : Opens X} (h : O ≤ P) (h' : P ≤ O) :
    Function.Bijective (restrictRing R h) := ⟨
  (show Function.LeftInverse (restrictRing R h') (restrictRing R h) from
    fun x => (restrictRing_comp R h' h x).trans (restrictRing_id R x)).injective,
  (show Function.RightInverse (restrictRing R h') (restrictRing R h) from
    fun x => (restrictRing_comp R h h' x).trans (restrictRing_id R x)).surjective⟩

private theorem leftProjection_bijective {O : Opens X} (h : O ≤ U) :
    Function.Bijective (fun z : matchingSubmodule R τ O => z.1.1) := by
  let p : O ⊓ V ≤ common (U := U) (V := V) O :=
    le_inf inf_le_left (le_inf (inf_le_left.trans h) inf_le_right)
  let b := glueUnit R τ O
  constructor
  · intro x y he
    have hx : restrictRing R (common_le_left O) x.1.1 =
        b.val * restrictRing R (common_le_right O) x.1.2 := x.2
    have hy : restrictRing R (common_le_left O) y.1.1 =
        b.val * restrictRing R (common_le_right O) y.1.2 := y.2
    have hv := b.mul_right_inj.mp
      (hx.symm.trans ((congrArg (restrictRing R (common_le_left O)) he).trans hy))
    exact Subtype.ext (Prod.ext he ((restrictRing_bijective R (common_le_right O) p).1 hv))
  · intro a
    let x := (b⁻¹).val * restrictRing R (common_le_left O) a
    refine ⟨⟨⟨a, restrictRing R p x⟩, ?_⟩, rfl⟩
    change _ = b.val * restrictRing R (common_le_right O) (restrictRing R p x)
    rw [restrictRing_comp, restrictRing_id]
    dsimp only [x]
    rw [← mul_assoc]; simp

private theorem rightProjection_bijective {O : Opens X} (h : O ≤ V) :
    Function.Bijective (fun z : matchingSubmodule R τ O => z.1.2) := by
  let p : O ⊓ U ≤ common (U := U) (V := V) O :=
    le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans h))
  let b := glueUnit R τ O
  constructor
  · intro x y he
    have hx : restrictRing R (common_le_left O) x.1.1 =
        b.val * restrictRing R (common_le_right O) x.1.2 := x.2
    have hy : restrictRing R (common_le_left O) y.1.1 =
        b.val * restrictRing R (common_le_right O) y.1.2 := y.2
    have hv : restrictRing R (common_le_left O) x.1.1 = restrictRing R (common_le_left O) y.1.1 :=
      hx.trans ((congrArg (fun z => b.val *
        restrictRing R (common_le_right O) z) he).trans hy.symm)
    exact Subtype.ext (Prod.ext ((restrictRing_bijective R (common_le_left O) p).1 hv) he)
  · intro a
    let x := b.val * restrictRing R (common_le_right O) a
    refine ⟨⟨⟨restrictRing R p x, a⟩, ?_⟩, rfl⟩
    change restrictRing R (common_le_left O) (restrictRing R p x) = _
    rw [restrictRing_comp, restrictRing_id]

private def leftGenerator : (twoChartTwistedModule R τ).val.obj (op U) :=
  Classical.choose ((leftProjection_bijective R τ le_rfl).2 1)

private def rightGenerator : (twoChartTwistedModule R τ).val.obj (op V) :=
  Classical.choose ((rightProjection_bijective R τ le_rfl).2 1)

private theorem leftGenerator_value : (leftGenerator R τ).1.1 = 1 :=
  Classical.choose_spec ((leftProjection_bijective R τ le_rfl).2 1)

private theorem rightGenerator_value : (rightGenerator R τ).1.2 = 1 :=
  Classical.choose_spec ((rightProjection_bijective R τ le_rfl).2 1)

/-- The left coordinate trivializes the glued sheaf on every subopen in the left chart.

Math Workspace anchor: h-a3e41a1fe5f2d138 -/
theorem twoChartLeftGenerator_isBasis :
    IsModuleBasisOn R (twoChartTwistedModule R τ) (leftGenerator R τ) := by
  intro O i
  let e : (twoChartTwistedModule R τ).val.obj (op O) :=
    (twoChartTwistedModule R τ).val.map i.op (leftGenerator R τ)
  have h e' : (e' • e : (twoChartTwistedModule R τ).val.obj (op O)).1.1 =
      restrictRing R (inf_le_left : O ⊓ U ≤ O) e' := by
    change restrictRing R inf_le_left e' *
      restrictRing R (inf_le_inf_right U i.le) (leftGenerator R τ).1.1 = _
    rw [leftGenerator_value, map_one, mul_one]
  have hproj : Function.Bijective
      ((fun z : matchingSubmodule R τ O => z.1.1) ∘
        (fun a : Sections R O => a • e)) := by
    convert restrictRing_bijective R (inf_le_left : O ⊓ U ≤ O) (le_inf le_rfl i.le) using 1
    exact funext h
  exact (Function.Bijective.of_comp_iff' (leftProjection_bijective R τ i.le) _).mp hproj

/-- The right coordinate trivializes the glued sheaf on every subopen in the right chart.

Math Workspace anchor: h-a3e41a1fe5f2d138 -/
theorem twoChartRightGenerator_isBasis :
    IsModuleBasisOn R (twoChartTwistedModule R τ) (rightGenerator R τ) := by
  intro O i
  let e : (twoChartTwistedModule R τ).val.obj (op O) :=
    (twoChartTwistedModule R τ).val.map i.op (rightGenerator R τ)
  have h e' : (e' • e : (twoChartTwistedModule R τ).val.obj (op O)).1.2 =
      restrictRing R (inf_le_left : O ⊓ V ≤ O) e' := by
    change restrictRing R inf_le_left e' *
      restrictRing R (inf_le_inf_right V i.le) (rightGenerator R τ).1.2 = _
    rw [rightGenerator_value, map_one, mul_one]
  have hproj : Function.Bijective
      ((fun z : matchingSubmodule R τ O => z.1.2) ∘
        (fun a : Sections R O => a • e)) := by
    convert restrictRing_bijective R (inf_le_left : O ⊓ V ≤ O) (le_inf le_rfl i.le) using 1
    exact funext h
  exact (Function.Bijective.of_comp_iff' (rightProjection_bijective R τ i.le) _).mp hproj

/-- The basis from the second chart is the chosen transition unit times the
basis from the first chart on their intersection.

Math Workspace anchor: h-a3e41a1fe5f2d138 -/
theorem twoChartGenerators_transition :
    (twoChartTwistedModule R τ).val.map (Opens.infLERight U V).op (rightGenerator R τ) =
      τ.val • (show (twoChartTwistedModule R τ).val.obj (op (U ⊓ V)) from
        (twoChartTwistedModule R τ).val.map (Opens.infLELeft U V).op (leftGenerator R τ)) := by
  let O := U ⊓ V
  let r := (twoChartTwistedModule R τ).val.map (Opens.infLERight U V).op (rightGenerator R τ)
  let l := (twoChartTwistedModule R τ).val.map (Opens.infLELeft U V).op (leftGenerator R τ)
  apply (leftProjection_bijective R τ (inf_le_left : O ≤ U)).1
  have hl : l.1.1 = 1 := by
    change restrictRing R (inf_le_inf_right U inf_le_left) (leftGenerator R τ).1.1 = 1
    rw [leftGenerator_value, map_one]
  have hr : r.1.2 = 1 := by
    change restrictRing R (inf_le_inf_right V inf_le_right) (rightGenerator R τ).1.2 = 1
    rw [rightGenerator_value, map_one]
  have e : restrictRing R (common_le_left O) r.1.1 =
      (glueUnit R τ O).val * restrictRing R (common_le_right O) r.1.2 := r.2
  have back : O ⊓ U ≤ common (U := U) (V := V) O := inf_le_left.trans (le_inf le_rfl le_rfl)
  change r.1.1 = restrictRing R (inf_le_left : O ⊓ U ≤ O) τ.val * l.1.1
  rw [hl, mul_one]
  calc
    _ = restrictRing R back (restrictRing R (common_le_left O) r.1.1) :=
      ((restrictRing_comp R back (common_le_left O) r.1.1).trans (restrictRing_id R r.1.1)).symm
    _ = restrictRing R back ((glueUnit R τ O).val * restrictRing R (common_le_right O) r.1.2) :=
      congrArg (restrictRing R back) e
    _ = _ := by
      rw [hr, map_one, mul_one]
      exact restrictRing_comp R _ _ τ.val

end Match


section TwistRigidity

variable {X : TopCat.{u}} (R : X.Sheaf CommRingCat.{u})

private abbrev Modules := SheafOfModules.{u} (moduleCoefficientRingSheaf R)

private theorem basis_coordinates_bijective {M : Modules R} {O : Opens X}
    {e : M.val.obj (op O)} (h : IsModuleBasisOn R M e) :
    Function.Bijective (fun a : Sections R O => a • e) := by
  have he : (show M.val.obj (op O) from M.val.map (𝟙 (op O)) e) = e := by
    change M.val.presheaf.map (𝟙 (op O)) e = e
    exact CategoryTheory.congr_fun (M.val.presheaf.map_id (op O)) e
  have h' := h (𝟙 O)
  change Function.Bijective (fun a : Sections R O => a •
    (show M.val.obj (op O) from M.val.map (𝟙 O).op e)) at h'
  simpa only [op_id, he] using h'

private theorem unit_of_basis_iso {M N : Modules R} (f : M ≅ N) {O : Opens X}
    {e : M.val.obj (op O)} {e' : N.val.obj (op O)}
    (he : IsModuleBasisOn R M e) (he' : IsModuleBasisOn R N e') :
    ∃ a : (Sections R O)ˣ, f.hom.val.app (op O) e = a.val • e' := by
  let φ := f.hom.val.app (op O)
  let ψ := f.inv.val.app (op O)
  obtain ⟨a, ha⟩ := (basis_coordinates_bijective R he').2 (φ e)
  obtain ⟨b, hb⟩ := (basis_coordinates_bijective R he).2 (ψ e')
  change a • e' = φ e at ha
  change b • e = ψ e' at hb
  have hφψ : φ (ψ e') = e' :=
    CategoryTheory.congr_fun (congrArg (fun l : N ⟶ N => l.val.app (op O)) f.inv_hom_id) e'
  have h : b * a = 1 := (basis_coordinates_bijective R he').1 (by
    change (b * a) • e' = (1 : Sections R O) • e'
    calc
      (b * a) • e' = b • (a • e') := mul_smul _ _ _
      _ = φ (b • e) := by rw [ha]; exact (φ.hom.map_smul b e).symm
      _ = e' := (congrArg φ hb).trans hφψ
      _ = (1 : Sections R O) • e' := (one_smul (Sections R O) e').symm)
  exact ⟨⟨a, b, (mul_comm a b).trans h, h⟩, ha.symm⟩

/-- A module-sheaf isomorphism between two gluings induces unit changes of the
two local bases. Naturality gives the resulting equality on the overlap.

Math Workspace anchor: h-a3e41a1fe5f2d138 -/
theorem twoChartTwistedModule_iso_equation {A B : Opens X}
    (τ σ : (Sections R (A ⊓ B))ˣ) (f : twoChartTwistedModule R τ ≅ twoChartTwistedModule R σ) :
    ∃ a : (Sections R A)ˣ, ∃ b : (Sections R B)ˣ,
      τ.val * restrictRing R (inf_le_left : A ⊓ B ≤ A) a.val =
        restrictRing R (inf_le_right : A ⊓ B ≤ B) b.val * σ.val := by
  let l := Opens.infLELeft A B
  let r := Opens.infLERight A B
  let M := twoChartTwistedModule R τ
  let N := twoChartTwistedModule R σ
  let eL : M.val.obj (op (A ⊓ B)) := M.val.map l.op (leftGenerator R τ)
  let eR : M.val.obj (op (A ⊓ B)) := M.val.map r.op (rightGenerator R τ)
  let eL' : N.val.obj (op (A ⊓ B)) := N.val.map l.op (leftGenerator R σ)
  let eR' : N.val.obj (op (A ⊓ B)) := N.val.map r.op (rightGenerator R σ)
  let φ := f.hom.val.app (op (A ⊓ B))
  obtain ⟨a, ha⟩ := unit_of_basis_iso R f
    (twoChartLeftGenerator_isBasis R τ) (twoChartLeftGenerator_isBasis R σ)
  obtain ⟨b, hb⟩ := unit_of_basis_iso R f
    (twoChartRightGenerator_isBasis R τ) (twoChartRightGenerator_isBasis R σ)
  have hl : φ eL = restrictRing R l.le a.val • eL' := by
    calc
      _ = N.val.map l.op (f.hom.val.app (op A) (leftGenerator R τ)) :=
        PresheafOfModules.naturality_apply f.hom.val l.op (leftGenerator R τ)
      _ = N.val.map l.op (a.val • leftGenerator R σ) := congrArg (fun s => N.val.map l.op s) ha
      _ = _ := N.val.map_smul l.op a.val (leftGenerator R σ)
  have hr : φ eR = restrictRing R r.le b.val • eR' := by
    calc
      _ = N.val.map r.op (f.hom.val.app (op B) (rightGenerator R τ)) :=
        PresheafOfModules.naturality_apply f.hom.val r.op (rightGenerator R τ)
      _ = N.val.map r.op (b.val • rightGenerator R σ) := congrArg (fun s => N.val.map r.op s) hb
      _ = _ := N.val.map_smul r.op b.val (rightGenerator R σ)
  have ht : eR = τ.val • eL := twoChartGenerators_transition R τ
  have hs : eR' = σ.val • eL' := twoChartGenerators_transition R σ
  refine ⟨a, b, (twoChartLeftGenerator_isBasis R σ l).1 ?_⟩
  change (τ.val * restrictRing R l.le a.val) • eL' =
    (restrictRing R r.le b.val * σ.val) • eL'
  calc
    _ = τ.val • φ eL := by rw [mul_smul, hl]
    _ = φ eR := ((congrArg φ ht).trans (φ.hom.map_smul τ.val eL)).symm
    _ = _ := by rw [hr, hs, mul_smul]

end TwistRigidity

variable (k : Type u) [Field k]

private abbrev PolynomialRing := CommRingCat.of k[X]
private abbrev LaurentRing := CommRingCat.of k[T;T⁻¹]
private abbrev AffineChart := Spec (PolynomialRing k)
private abbrev PuncturedChart := Spec (LaurentRing k)

private def invertLaurent : LaurentRing k ≅ LaurentRing k :=
  LaurentPolynomial.invert.toRingEquiv.toCommRingCatIso

private def chartToLaurent (right : Bool) : PolynomialRing k ⟶ LaurentRing k :=
  if right then CommRingCat.ofHom Polynomial.toLaurent ≫ (invertLaurent k).hom
  else CommRingCat.ofHom Polynomial.toLaurent

private abbrev leftRingMap : PolynomialRing k ⟶ LaurentRing k :=
  CommRingCat.ofHom (Polynomial.toLaurent (R := k))

private abbrev leftChartInclusion : PuncturedChart k ⟶ AffineChart k := Spec.map (leftRingMap k)

private instance leftOpen : IsOpenImmersion (leftChartInclusion k) :=
  IsOpenImmersion.of_isLocalization (R := k[X]) (S := k[T;T⁻¹]) Polynomial.X

private def rightChartInclusion : PuncturedChart k ⟶ AffineChart k :=
  Spec.map (invertLaurent k).hom ≫ leftChartInclusion k

private instance rightOpen : IsOpenImmersion (rightChartInclusion k) := by
  unfold rightChartInclusion
  infer_instance

private def overlapInChart : Bool → (PuncturedChart k ⟶ AffineChart k)
  | false => leftChartInclusion k
  | true => rightChartInclusion k

private theorem overlapInChart_eq_specMap (i : Bool) :
    overlapInChart k i = Spec.map (chartToLaurent k i) := by
  cases i
  · rfl
  · exact (Spec.map_comp (leftRingMap k) (invertLaurent k).hom).symm

private instance overlapIsOpen (i : Bool) : IsOpenImmersion (overlapInChart k i) := by
  cases i
  · exact leftOpen k
  · exact rightOpen k

private abbrev projectiveDiagram : WidePushoutShape Bool ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan (PuncturedChart k) (fun _ => AffineChart k) (overlapInChart k)

private instance diagramArrowsOpen {i j : WidePushoutShape Bool} (f : i ⟶ j) :
    IsOpenImmersion ((projectiveDiagram k).map f) := by
  cases f with
  | id i => exact inferInstanceAs (IsOpenImmersion (𝟙 ((projectiveDiagram k).obj i)))
  | init i => exact overlapIsOpen k i

/-- The projective line formed by gluing the two polynomial spectra along their shared
Laurent spectrum, using reciprocal coordinates on the second chart.

Math Workspace anchor: h-a3e41a1fe5f2d138 -/
def sheafProjectiveLine : Scheme.{u} := colimit (projectiveDiagram k)

private abbrev chartInProjective (i : Bool) : AffineChart k ⟶ sheafProjectiveLine k :=
  colimit.ι (projectiveDiagram k) (some i)

private abbrev overlapInProjective : PuncturedChart k ⟶ sheafProjectiveLine k :=
  colimit.ι (projectiveDiagram k) none

private instance (i : Bool) : IsOpenImmersion (chartInProjective k i) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (projectiveDiagram k) (some i)))

private instance : IsOpenImmersion (overlapInProjective k) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (projectiveDiagram k) none))

private theorem overlap_commutes (i : Bool) :
    overlapInChart k i ≫ chartInProjective k i = overlapInProjective k :=
  colimit.w (projectiveDiagram k) (WidePushoutShape.Hom.init i)

private theorem overlap_point_commutes (i : Bool) (x : PuncturedChart k) :
    chartInProjective k i (overlapInChart k i x) = overlapInProjective k x :=
  congrArg (fun f : PuncturedChart k ⟶ sheafProjectiveLine k => f x) (overlap_commutes k i)

/-- The two affine opens, in order of coordinates t and u.

Math Workspace anchor: h-a3e41a1fe5f2d138 -/
def projectiveChartOpen (i : Bool) : (sheafProjectiveLine k).Opens :=
  (chartInProjective k i).opensRange

private abbrev U := projectiveChartOpen k false
private abbrev V := projectiveChartOpen k true
private abbrev W := U k ⊓ V k

/-- The affine opens cover the glued projective line.

Math Workspace anchor: h-a3e41a1fe5f2d138 -/
theorem projectiveChartOpen_cover : U k ⊔ V k = ⊤ := by
  ext p
  change p ∈ U k ∨ p ∈ V k ↔ True
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨i, x, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (projectiveDiagram k) p
  cases i with
  | none =>
      left
      exact ⟨overlapInChart k false x, overlap_point_commutes k false x⟩
  | some i =>
      cases i
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨x, rfl⟩

private theorem overlap_range : (overlapInProjective k).opensRange = W k := by
  apply le_antisymm
  · rintro p ⟨x, rfl⟩
    exact ⟨⟨overlapInChart k false x, overlap_point_commutes k false x⟩,
      ⟨overlapInChart k true x, overlap_point_commutes k true x⟩⟩
  · intro p hp
    obtain ⟨x, hx⟩ := hp.1
    obtain ⟨y, hy⟩ := hp.2
    obtain ⟨i, a, b, z, ha, _⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (projectiveDiagram k)
        (i := some false) (j := some true) (xi := x) (xj := y)).mp (hx.trans hy.symm)
    cases i with
    | none =>
        cases a
        exact ⟨z, (overlap_point_commutes k false z).symm.trans
          ((congrArg (chartInProjective k false) ha).trans hx)⟩
    | some i =>
        cases i
        · cases b
        · cases a

private def affineSectionsIso {S : CommRingCat.{u}} {P : Scheme.{u}}
    (j : Spec S ⟶ P) [IsOpenImmersion j] (O : P.Opens) (e : j.opensRange = O) : Γ(P, O) ≅ S :=
  P.presheaf.mapIso (eqToIso (j.image_top_eq_opensRange.trans e)).op ≪≫
    j.appIso ⊤ ≪≫ Scheme.ΓSpecIso S

private theorem affineSectionsIso_hom {S : CommRingCat.{u}} {P : Scheme.{u}}
    (j : Spec S ⟶ P) [IsOpenImmersion j] (O : P.Opens) (e : j.opensRange = O) :
    (affineSectionsIso j O e).hom = j.appLE O ⊤ (by rw [← e]; simp) ≫ (Scheme.ΓSpecIso S).hom := by
  simp [affineSectionsIso, Scheme.Hom.appIso_hom']

/-- The section ring of either affine chart is the polynomial ring.

Math Workspace anchor: h-a3e41a1fe5f2d138 -/
def projectiveChartRingIso (i : Bool) :
    Γ(sheafProjectiveLine k, projectiveChartOpen k i) ≅ PolynomialRing k :=
  affineSectionsIso (chartInProjective k i) (projectiveChartOpen k i) rfl

/-- The section ring of the intersection is the Laurent polynomial ring.

Math Workspace anchor: h-a3e41a1fe5f2d138 -/
def projectiveOverlapRingIso : Γ(sheafProjectiveLine k, W k) ≅ LaurentRing k :=
  affineSectionsIso (overlapInProjective k) (W k) (overlap_range k)

private theorem projectiveOverlap_le_chart (i : Bool) : W k ≤ projectiveChartOpen k i := by
  cases i
  · exact inf_le_left
  · exact inf_le_right

private theorem projectiveRestrictChart (i : Bool) :
    (sheafProjectiveLine k).presheaf.map (homOfLE (projectiveOverlap_le_chart k i)).op ≫
      (projectiveOverlapRingIso k).hom =
      (projectiveChartRingIso k i).hom ≫ chartToLaurent k i := by
  let j := chartInProjective k i
  let a := overlapInChart k i
  let c := overlapInProjective k
  change _ ≫ (affineSectionsIso c (W k) (overlap_range k)).hom =
    (affineSectionsIso j (projectiveChartOpen k i) rfl).hom ≫ _
  rw [affineSectionsIso_hom, affineSectionsIso_hom, Scheme.Hom.map_appLE_assoc,
    Category.assoc, ← Scheme.ΓSpecIso_naturality, ← overlapInChart_eq_specMap]
  have happTop : a.appTop = a.appLE ⊤ ⊤ le_rfl := by
    simp [Scheme.Hom.appLE]
  rw [happTop, Scheme.Hom.appLE_comp_appLE_assoc]
  have h := overlap_commutes k i
  have comm {f g : PuncturedChart k ⟶ sheafProjectiveLine k} (h' : f = g)
      {H : (⊤ : (PuncturedChart k).Opens) ≤ f ⁻¹ᵁ projectiveChartOpen k i}
      {H' : (⊤ : (PuncturedChart k).Opens) ≤ g ⁻¹ᵁ projectiveChartOpen k i} :
      f.appLE (projectiveChartOpen k i) ⊤ H = g.appLE (projectiveChartOpen k i) ⊤ H' := by
    subst g
    rfl
  exact congrArg (fun m => m ≫ (Scheme.ΓSpecIso (LaurentRing k)).hom) (comm h.symm)


private abbrev ProjectiveRing := (sheafProjectiveLine k).sheaf

private def laurentTransitionUnit (m : ℤ) : k[T;T⁻¹]ˣ where
  val := LaurentPolynomial.T m
  inv := LaurentPolynomial.T (-m)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

private def projectiveTransitionUnit (m : ℤ) : (Sections (ProjectiveRing k) (W k))ˣ :=
  Units.map (projectiveOverlapRingIso k).inv.hom.toMonoidHom (laurentTransitionUnit k m)

/-- The twisting module sheaf on the glued projective line with transition
from the right basis to the left basis equal to the m-th power of the overlap coordinate.

Math Workspace anchor: h-a3e41a1fe5f2d138 -/
def projectiveLineTwist (m : ℤ) : (sheafProjectiveLine k).Modules :=
  twoChartTwistedModule (ProjectiveRing k) (projectiveTransitionUnit k m)

private theorem projectiveTransitionUnit_coordinate (m : ℤ) :
    (projectiveOverlapRingIso k).hom (projectiveTransitionUnit k m).val =
      LaurentPolynomial.T m :=
  CategoryTheory.congr_fun (projectiveOverlapRingIso k).inv_hom_id (LaurentPolynomial.T m)

private theorem chartToLaurent_C (i : Bool) (a : k) :
    (chartToLaurent k i) (Polynomial.C a) = LaurentPolynomial.C a := by
  cases i
  · exact Polynomial.toLaurent_C a
  · change LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C a)) = _
    rw [Polynomial.toLaurent_C, LaurentPolynomial.invert_C]

private theorem exponents_eq_of_chart_unit_equation (m n : ℤ) {p q : k[X]}
    (hp : IsUnit p) (hq : IsUnit q)
    (h : LaurentPolynomial.T m * chartToLaurent k false p =
      chartToLaurent k true q * LaurentPolynomial.T n) : m = n := by
  obtain ⟨a, ha, rfl⟩ := Polynomial.isUnit_iff.mp hp
  obtain ⟨b, hb, rfl⟩ := Polynomial.isUnit_iff.mp hq
  rw [chartToLaurent_C, chartToLaurent_C, mul_comm (LaurentPolynomial.T m)] at h
  have hd := congrArg LaurentPolynomial.degree h
  rw [LaurentPolynomial.degree_C_mul_T _ _ ha.ne_zero,
    LaurentPolynomial.degree_C_mul_T _ _ hb.ne_zero] at hd
  exact WithBot.coe_injective hd

/-- Exercise 13.3. The actual module sheaves with the two affine trivializations
and transition powers are isomorphic exactly when their exponents agree.

Math Workspace anchor: h-a3e41a1fe5f2d138 -/
theorem projectiveLineTwist_iso_iff (m n : ℤ) :
    Nonempty (projectiveLineTwist k m ≅ projectiveLineTwist k n) ↔ m = n := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨a, b, h⟩ := twoChartTwistedModule_iso_equation (ProjectiveRing k)
      (projectiveTransitionUnit k m) (projectiveTransitionUnit k n) f
    let a' := (projectiveChartRingIso k false).hom a.val
    let b' := (projectiveChartRingIso k true).hom b.val
    have ha : IsUnit a' := a.isUnit.map (projectiveChartRingIso k false).hom.hom
    have hb : IsUnit b' := b.isUnit.map (projectiveChartRingIso k true).hom.hom
    apply exponents_eq_of_chart_unit_equation k m n ha hb
    let c := (projectiveOverlapRingIso k).hom
    have ha' := CategoryTheory.congr_fun (projectiveRestrictChart k false) a.val
    have hb' := CategoryTheory.congr_fun (projectiveRestrictChart k true) b.val
    calc
      LaurentPolynomial.T m * chartToLaurent k false a' =
          c (projectiveTransitionUnit k m).val * c (restrictRing (ProjectiveRing k) inf_le_left a.val) :=
        congrArg₂ (· * ·) (projectiveTransitionUnit_coordinate k m).symm ha'.symm
      _ = c ((projectiveTransitionUnit k m).val * restrictRing (ProjectiveRing k) inf_le_left a.val) :=
        (map_mul c.hom _ _).symm
      _ = c (restrictRing (ProjectiveRing k) inf_le_right b.val * (projectiveTransitionUnit k n).val) :=
        congrArg c h
      _ = c (restrictRing (ProjectiveRing k) inf_le_right b.val) * c (projectiveTransitionUnit k n).val :=
        map_mul c.hom _ _
      _ = chartToLaurent k true b' * LaurentPolynomial.T n :=
        congrArg₂ (· * ·) hb' (projectiveTransitionUnit_coordinate k n)
  · rintro rfl
    exact ⟨Iso.refl _⟩

end
end MathLibrary.SheafTheory
