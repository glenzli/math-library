import MathLibrary.SheafTheory.DerivedGlobalSections
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic

/-! # The product of reciprocal-point skyscraper sheaves at the origin -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Filter Opposite TopCat TopologicalSpace Topology

noncomputable section

private abbrev realLine := TopCat.of ℝ
private abbrev modTwo := AddCommGrpCat.of (ZMod 2)

local instance pointMembership (x : realLine) (U : Opens realLine) : Decidable (x ∈ U) :=
  Classical.propDecidable _

/-- The points indexed by the positive integers, with the Lean index shifted by one.

Math Workspace anchor: h-50ed876e2c8abe11 -/
def reciprocalSkyscraperPoint (n : ℕ) : realLine := (1 : ℝ) / ((n : ℝ) + 1)

/-- The skyscraper sheaf with value `ℤ/2ℤ` at the corresponding reciprocal point.

Math Workspace anchor: h-50ed876e2c8abe11 -/
def reciprocalSkyscraper (n : ℕ) : realLine.Sheaf AddCommGrpCat :=
  skyscraperSheaf (reciprocalSkyscraperPoint n) modTwo

private abbrev productSheaf := ∏ᶜ reciprocalSkyscraper
private abbrev Γ := abelianSheafGlobalSections realLine
private abbrev stalkAtOrigin :=
  TopCat.Sheaf.forget AddCommGrpCat realLine ⋙ Presheaf.stalkFunctor AddCommGrpCat (0 : ℝ)

private instance : PreservesLimit (Discrete.functor reciprocalSkyscraper) Γ := by
  let forgetSheaf := TopCat.Sheaf.forget AddCommGrpCat realLine
  let ev := (evaluation (Opens realLine)ᵒᵖ AddCommGrpCat).obj (op (⊤ : Opens realLine))
  exact @comp_preservesLimit _ _ _ _ _ _ (Discrete.functor reciprocalSkyscraper) _ _ forgetSheaf ev
    (by infer_instance) (evaluation_preservesLimitsOfShape (J := Discrete ℕ) (op (⊤ : Opens realLine))).preservesLimit

private def sectionCoord (n : ℕ) (U : Opens realLine) (hU : reciprocalSkyscraperPoint n ∈ U) :
    (reciprocalSkyscraper n).presheaf.obj (op U) ⟶ modTwo :=
  eqToHom (if_pos hU)

private theorem sectionCoord_restrict (n : ℕ) (U : Opens realLine) (hU : reciprocalSkyscraperPoint n ∈ U) :
    (reciprocalSkyscraper n).presheaf.map (Opens.leTop U).op ≫ sectionCoord n U hU =
      sectionCoord n ⊤ (by trivial) := by
  change (skyscraperPresheaf (reciprocalSkyscraperPoint n) modTwo).map (Opens.leTop U).op ≫
    eqToHom (if_pos hU) = eqToHom (if_pos (show reciprocalSkyscraperPoint n ∈ (⊤ : Opens realLine) by trivial))
  rw [skyscraperPresheaf_map, dif_pos hU]
  exact eqToHom_trans _ _

private def oneCoordMap (n : ℕ) : AddCommGrpCat.of ℤ ⟶ Γ.obj (reciprocalSkyscraper n) :=
  AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2)) ≫
    eqToHom (if_pos (show reciprocalSkyscraperPoint n ∈ (⊤ : Opens realLine) by trivial)).symm

private def onesMap : AddCommGrpCat.of ℤ ⟶ Γ.obj productSheaf :=
  Pi.lift oneCoordMap ≫ inv (piComparison Γ reciprocalSkyscraper)

/-- The global section whose coordinate at each reciprocal point is `1` modulo `2`.

Math Workspace anchor: h-50ed876e2c8abe11 -/
def reciprocalSkyscraperOnes : Γ.obj productSheaf := onesMap (1 : ℤ)

private theorem onesMap_projection (n : ℕ) :
    onesMap ≫ Γ.map (Pi.π reciprocalSkyscraper n) = oneCoordMap n := by
  rw [onesMap, Category.assoc, inv_piComparison_comp_map_π, Pi.lift_π]

private theorem ones_projection_on_open (n : ℕ) (U : Opens realLine)
    (hU : reciprocalSkyscraperPoint n ∈ U) :
    sectionCoord n U hU ((Pi.π reciprocalSkyscraper n).hom.app (op U)
      (productSheaf.presheaf.map (Opens.leTop U).op reciprocalSkyscraperOnes)) = (1 : ZMod 2) := by
  let p := Pi.π reciprocalSkyscraper n
  have hn := CategoryTheory.congr_fun (p.hom.naturality (Opens.leTop U).op) reciprocalSkyscraperOnes
  change p.hom.app (op U) (productSheaf.presheaf.map (Opens.leTop U).op reciprocalSkyscraperOnes) =
    (reciprocalSkyscraper n).presheaf.map (Opens.leTop U).op
      (p.hom.app (op (⊤ : Opens realLine)) reciprocalSkyscraperOnes) at hn
  rw [hn]
  have hr := CategoryTheory.congr_fun (sectionCoord_restrict n U hU)
    (p.hom.app (op (⊤ : Opens realLine)) reciprocalSkyscraperOnes)
  change sectionCoord n U hU ((reciprocalSkyscraper n).presheaf.map (Opens.leTop U).op
    (p.hom.app (op (⊤ : Opens realLine)) reciprocalSkyscraperOnes)) =
    sectionCoord n ⊤ _ (p.hom.app (op (⊤ : Opens realLine)) reciprocalSkyscraperOnes) at hr
  rw [hr]
  have hp := CategoryTheory.congr_fun (onesMap_projection n) (1 : ℤ)
  change p.hom.app (op (⊤ : Opens realLine)) reciprocalSkyscraperOnes = oneCoordMap n (1 : ℤ) at hp
  rw [hp]
  let e : (reciprocalSkyscraper n).presheaf.obj (op (⊤ : Opens realLine)) = modTwo :=
    if_pos (show reciprocalSkyscraperPoint n ∈ (⊤ : Opens realLine) by trivial)
  change ((AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2)) ≫ eqToHom e.symm) ≫ eqToHom e) (1 : ℤ) = _
  have he : eqToHom e.symm ≫ eqToHom e = 𝟙 modTwo := (eqToHom_trans e.symm e).trans (by rfl)
  rw [Category.assoc, he, Category.comp_id]
  exact Int.cast_one

/-- The stalk at the origin of each individual skyscraper factor is zero.

Math Workspace anchor: h-50ed876e2c8abe11 -/
theorem isZero_reciprocalSkyscraper_stalk_at_origin (n : ℕ) :
    IsZero ((reciprocalSkyscraper n).presheaf.stalk (0 : ℝ)) := by
  have hpos : (0 : ℝ) < reciprocalSkyscraperPoint n := by unfold reciprocalSkyscraperPoint; positivity
  have h : ¬ reciprocalSkyscraperPoint n ⤳ (0 : ℝ) := by
    rw [specializes_iff_mem_closure, closure_singleton]
    exact fun h0 => (ne_of_gt hpos) h0.symm
  exact (skyscraperPresheafStalkOfNotSpecializesIsTerminal (reciprocalSkyscraperPoint n) modTwo h).isZero

/-- At the origin, the germ of the all-ones section of the infinite product is nonzero.

Math Workspace anchor: h-50ed876e2c8abe11 -/
theorem reciprocalSkyscraperOnes_germ_ne_zero :
    productSheaf.presheaf.Γgerm (0 : ℝ) reciprocalSkyscraperOnes ≠ 0 := by
  intro hz
  have he : productSheaf.presheaf.Γgerm (0 : ℝ) reciprocalSkyscraperOnes =
      productSheaf.presheaf.Γgerm (0 : ℝ) 0 := hz.trans (map_zero _).symm
  obtain ⟨U, hU, i, j, heq⟩ := productSheaf.presheaf.germ_eq (0 : ℝ) (by trivial) (by trivial)
    reciprocalSkyscraperOnes 0 he
  have hres : productSheaf.presheaf.map (Opens.leTop U).op reciprocalSkyscraperOnes = 0 := by
    rw [Subsingleton.elim (Opens.leTop U) i, heq]
    exact map_zero _
  have ht : Tendsto reciprocalSkyscraperPoint atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (ht.eventually (U.isOpen.mem_nhds hU)).exists
  have hnz := ones_projection_on_open n U hn
  rw [hres, map_zero, map_zero] at hnz
  exact zero_ne_one hnz

/-- The natural comparison from the product stalk to the product of stalks at the origin
has a nonzero kernel, witnessed by the germ of the all-ones section.

Math Workspace anchor: h-50ed876e2c8abe11 -/
theorem reciprocalSkyscraperProduct_stalkComparison_has_nonzero_kernel :
    ∃ s : stalkAtOrigin.obj productSheaf, s ≠ 0 ∧
      piComparison stalkAtOrigin reciprocalSkyscraper s = 0 := by
  refine ⟨_, reciprocalSkyscraperOnes_germ_ne_zero, ?_⟩
  have hcmp : piComparison stalkAtOrigin reciprocalSkyscraper = 0 := by
    apply Pi.hom_ext
    intro n
    rw [piComparison_comp_π, zero_comp]
    exact (isZero_reciprocalSkyscraper_stalk_at_origin n).eq_of_tgt _ _
  rw [hcmp]
  rfl

end

end MathLibrary.SheafTheory
