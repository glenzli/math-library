import MathLibrary.SheafTheory.OpenExtensionSupport
import MathLibrary.SheafTheory.PositiveHalfLineImages
import Mathlib.Tactic.Linarith

/-! # Support of two continuous sections on the positive half-line -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace

noncomputable section

private abbrev realLine := TopCat.of ℝ
private abbrev halfLineSpace := (Opens.toTopCat realLine).obj positiveHalfLine
private abbrev halfLineOpen (V : Opens realLine) := (Opens.map positiveHalfLine.inclusion').obj V

private abbrev realFunctionPresheaf : halfLineSpace.Presheaf AddCommGrpCat.{0} :=
  TopCat.presheafToTopCommRing halfLineSpace (TopCommRingCat.of ℝ) ⋙
    forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

/-- Continuous real functions on the positive half-line, with the additive group structure.

Math Workspace anchor: h-7b08ae28d3709dd2 -/
def halfLineContinuousRealSheaf : halfLineSpace.Sheaf AddCommGrpCat.{0} :=
  ⟨realFunctionPresheaf,
    (Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget AddCommGrpCat) _).mpr
      ((Presheaf.isSheaf_iso_iff
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) :
          realFunctionPresheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
            TopCat.presheafToTop halfLineSpace realLine)).mpr
        (TopCat.sheafToTop (X := halfLineSpace) realLine).2)⟩

private abbrev RealSections (W : Opens halfLineSpace) :=
  (Opens.toTopCat halfLineSpace).obj W ⟶ realLine

private def sectionFromRealFunction (f : C(ℝ, ℝ)) (V : Opens realLine) :
    halfLineContinuousRealSheaf.presheaf.obj (op (halfLineOpen V)) :=
  TopCat.ofHom (f.comp ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩)

/-- The coordinate function, regarded as a global section of ordinary direct image.

Math Workspace anchor: h-7b08ae28d3709dd2 -/
def halfLineRealCoordinate :
    halfLineContinuousRealSheaf.presheaf.obj (op (halfLineOpen ⊤)) :=
  sectionFromRealFunction (ContinuousMap.id ℝ) ⊤

private theorem coordinate_support_of_pos (x : (⊤ : Opens realLine)) (hx : 0 < x.1) :
    x ∈ nonzeroGermSupport halfLineContinuousRealSheaf ⊤ halfLineRealCoordinate := by
  refine ⟨hx, ?_⟩
  intro h
  let P := halfLineContinuousRealSheaf.presheaf
  let t : halfLineSpace := ⟨x.1, hx⟩
  have he : P.germ (halfLineOpen ⊤) t x.2 halfLineRealCoordinate =
      P.germ (halfLineOpen ⊤) t x.2 0 := h.trans (map_zero _).symm
  obtain ⟨W, hW, _, _, hr⟩ := P.germ_eq t x.2 x.2 halfLineRealCoordinate 0 he
  exact (ne_of_gt hx) (congrArg (fun f : RealSections W => f ⟨t, hW⟩) hr)

/-- The closure of the positive coordinate's nonzero germs contains the origin.

Math Workspace anchor: h-7b08ae28d3709dd2 -/
theorem halfLineRealCoordinate_zero_mem_closure_support :
    (⟨0, by trivial⟩ : (⊤ : Opens realLine)) ∈
      closure (nonzeroGermSupport halfLineContinuousRealSheaf ⊤ halfLineRealCoordinate) := by
  apply mem_closure_iff.mpr
  intro N hN h0
  let M := (Subtype.val : (⊤ : Opens realLine) → ℝ) '' N
  have hM : IsOpen M := (⊤ : Opens realLine).isOpen.isOpenMap_subtype_val N hN
  have h0M : 0 ∈ M := ⟨⟨0, by trivial⟩, h0, rfl⟩
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hM.mem_nhds h0M)
  obtain ⟨t, ht, htb⟩ := exists_between hb
  obtain ⟨w, hw, he⟩ := hsub ⟨ha.trans ht, htb⟩
  exact ⟨w, hw, coordinate_support_of_pos w (by simpa only [he] using ht)⟩

/-- The coordinate does not extend by zero as a global section in the textbook's sense.

Math Workspace anchor: h-7b08ae28d3709dd2 -/
theorem halfLineRealCoordinate_not_vanishNearComplement :
    ¬ vanishesNearOpenComplement halfLineContinuousRealSheaf halfLineRealCoordinate := by
  intro h
  exact (lt_irrefl (0 : ℝ)) ((vanishesNearOpenComplement_iff_closure_support_subset
    halfLineContinuousRealSheaf ⊤ halfLineRealCoordinate).mp h
      halfLineRealCoordinate_zero_mem_closure_support)

/-- The continuous tent function in the textbook's second example.

Math Workspace anchor: h-7b08ae28d3709dd2 -/
def halfLineTentFunction : C(ℝ, ℝ) :=
  ⟨fun t => max 0 (1 - 2 * |t - 2|),
    continuous_const.max
      (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs))⟩

private abbrev tentInterval : Set ℝ := Set.Icc (3 / 2) (5 / 2)
private abbrev tentExterior : Opens realLine := ⟨tentIntervalᶜ, isClosed_Icc.isOpen_compl⟩

private theorem halfLineTentFunction_zero_outside (t : ℝ) (ht : t ∉ tentInterval) :
    halfLineTentFunction t = 0 := by
  change max 0 (1 - 2 * |t - 2|) = 0
  apply max_eq_left
  by_cases hl : t < 3 / 2
  · rw [abs_of_neg (by linarith : t - 2 < 0)]
    linarith
  · have hr : 5 / 2 < t := lt_of_not_ge (fun hh => ht ⟨le_of_not_gt hl, hh⟩)
    rw [abs_of_pos (by linarith : 0 < t - 2)]
    linarith

/-- The tent function on the half-line as a global section of ordinary direct image.

Math Workspace anchor: h-7b08ae28d3709dd2 -/
def halfLineTentSection :
    halfLineContinuousRealSheaf.presheaf.obj (op (halfLineOpen ⊤)) :=
  sectionFromRealFunction halfLineTentFunction ⊤

/-- Every nonzero germ of the tent section lies in the interval given in the source.

Math Workspace anchor: h-7b08ae28d3709dd2 -/
theorem halfLineTentSection_support_subset :
    nonzeroGermSupport halfLineContinuousRealSheaf ⊤ halfLineTentSection ⊆
      {x : (⊤ : Opens realLine) | x.1 ∈ tentInterval} := by
  let P := halfLineContinuousRealSheaf.presheaf
  let i : tentExterior ⟶ (⊤ : Opens realLine) := homOfLE (fun _ _ => trivial)
  let j := (Opens.map positiveHalfLine.inclusion').map i
  have hzero : P.map j.op halfLineTentSection = 0 := by
    apply TopCat.ext
    intro x
    exact halfLineTentFunction_zero_outside x.1.1 x.2
  rintro x ⟨hx, hn⟩
  by_contra h
  apply hn
  have hg := P.germ_res_apply j ⟨x.1, hx⟩ h halfLineTentSection
  rw [hzero, map_zero] at hg
  exact hg.symm

/-- The tent function determines a genuine global section of extension by zero.

Math Workspace anchor: h-7b08ae28d3709dd2 -/
def halfLineTentExtension :
    (openExtensionByZero halfLineContinuousRealSheaf).presheaf.obj (op ⊤) := by
  refine ⟨halfLineTentSection, (vanishesNearOpenComplement_iff_closure_support_subset
    halfLineContinuousRealSheaf ⊤ halfLineTentSection).mpr ?_⟩
  have hc := closure_minimal halfLineTentSection_support_subset
    (isClosed_Icc.preimage (continuous_subtype_val : Continuous (Subtype.val : (⊤ : Opens realLine) → ℝ)))
  intro x hx
  exact lt_of_lt_of_le (by norm_num) (hc hx).1

end

end MathLibrary.SheafTheory
