import MathLibrary.SheafTheory.OpenExtensionByZero
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sheaves.CommRingCat
import Mathlib.Topology.Sheaves.LocalPredicate

/-! # Direct image and extension by zero from the positive real half-line -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

noncomputable section

private abbrev realLine := TopCat.of ℝ
private abbrev integerSpace := TopCat.of ℤ

/-- The positive real half-line as an open subspace.

Math Workspace anchor: h-c9bdabd5d0d171e7 -/
def positiveHalfLine : Opens realLine := ⟨Set.Ioi 0, isOpen_Ioi⟩

private abbrev positiveSpace := (Opens.toTopCat realLine).obj positiveHalfLine
private abbrev positivePart (V : Opens realLine) := (Opens.map positiveHalfLine.inclusion').obj V

private abbrev integerPresheaf : positiveSpace.Presheaf AddCommGrpCat.{0} :=
  TopCat.presheafToTopCommRing positiveSpace (TopCommRingCat.of ℤ) ⋙
    forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

/-- The locally constant integer sheaf on the positive half-line, presented by maps to
the discrete space of integers.

Math Workspace anchor: h-c9bdabd5d0d171e7 -/
def positiveHalfLineIntegerSheaf : positiveSpace.Sheaf AddCommGrpCat.{0} :=
  ⟨integerPresheaf,
    (Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget AddCommGrpCat) _).mpr
      ((Presheaf.isSheaf_iso_iff
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) :
          integerPresheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
            TopCat.presheafToTop positiveSpace integerSpace)).mpr
        (TopCat.sheafToTop (X := positiveSpace) integerSpace).2)⟩

/-- The actual direct image of the locally constant integer sheaf.

Math Workspace anchor: h-c9bdabd5d0d171e7 -/
def positiveHalfLineIntegerPushforward : realLine.Sheaf AddCommGrpCat.{0} :=
  (TopCat.Sheaf.pushforward AddCommGrpCat positiveHalfLine.inclusion').obj
    positiveHalfLineIntegerSheaf

private abbrev PosSections (V : Opens realLine) :=
  (Opens.toTopCat positiveSpace).obj (positivePart V) ⟶ integerSpace

private abbrev push := positiveHalfLineIntegerPushforward.presheaf

private def constSection (V : Opens realLine) (n : ℤ) : push.obj (op V) :=
  TopCat.ofHom (ContinuousMap.const _ n)

private theorem positivePart_nonempty_of_mem_zero (V : Opens realLine) (hV : 0 ∈ V) :
    Nonempty (positivePart V) := by
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (V.isOpen.mem_nhds hV)
  obtain ⟨x, hx, hxb⟩ := exists_between hb
  exact ⟨⟨⟨x, hx⟩, hsub ⟨ha.trans hx, hxb⟩⟩⟩

private def realOpenInterval (a b : ℝ) : Opens realLine := ⟨Set.Ioo a b, isOpen_Ioo⟩

private theorem positivePart_interval_preconnected (a b : ℝ) (ha : a < 0) :
    PreconnectedSpace (positivePart (realOpenInterval a b)) := by
  let J := Set.Ioo (0 : ℝ) b
  letI : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Ioo
  let e : J → positivePart (realOpenInterval a b) :=
    fun x => ⟨⟨x.1, x.2.1⟩, ⟨ha.trans x.2.1, x.2.2⟩⟩
  have hc : Continuous e :=
    (continuous_subtype_val.subtype_mk (fun x : J => x.2.1)).subtype_mk
      (fun x : J => And.intro (ha.trans x.2.1) x.2.2)
  have hs : Function.Surjective e := by
    intro y
    have hy : y.1.1 ∈ Set.Ioo a b := y.2
    exact ⟨⟨y.1.1, y.1.2, hy.2⟩, Subtype.ext (Subtype.ext rfl)⟩
  exact hs.denseRange.preconnectedSpace hc

private def constStalkHom :
    AddCommGrpCat.of ℤ ⟶ push.stalk 0 :=
  AddCommGrpCat.ofHom
    { toFun := constSection ⊤
      map_zero' := TopCat.ext (fun _ => rfl)
      map_add' _ _ := TopCat.ext (fun _ => rfl) } ≫
    push.germ ⊤ 0 (by trivial)

private theorem constStalkHom_bijective : Function.Bijective constStalkHom := by
  constructor
  · intro m n h
    have he : push.germ ⊤ 0 (by trivial) (constSection ⊤ m) =
        push.germ ⊤ 0 (by trivial) (constSection ⊤ n) := h
    obtain ⟨W, hW, _, _, hEq⟩ :=
      push.germ_eq 0 (by trivial) (by trivial) (constSection ⊤ m) (constSection ⊤ n) he
    obtain ⟨z⟩ := positivePart_nonempty_of_mem_zero W hW
    exact congrArg (fun k : PosSections W => k z) hEq
  · intro t
    obtain ⟨V, hV, s, rfl⟩ := push.germ_exist 0 t
    obtain ⟨a, b, h0, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (V.isOpen.mem_nhds hV)
    let W := realOpenInterval a b
    let i : W ⟶ V := homOfLE hsub
    let j : W ⟶ (⊤ : Opens realLine) := homOfLE (fun _ _ => trivial)
    let r : PosSections W := push.map i.op s
    obtain ⟨z⟩ := positivePart_nonempty_of_mem_zero W h0
    letI := positivePart_interval_preconnected a b h0.1
    have hconstant : IsLocallyConstant (fun x : positivePart W => r x) :=
      (IsLocallyConstant.iff_continuous _).mpr r.hom.continuous
    refine ⟨r z, ?_⟩
    change push.germ ⊤ 0 (by trivial) (constSection ⊤ (r z)) = push.germ V 0 hV s
    apply push.germ_ext W h0 j i
    apply TopCat.ext
    intro x
    exact hconstant.apply_eq_of_preconnectedSpace z x

/-- The direct-image stalk at zero is isomorphic, as an abelian group, to the integers.
The inverse is the germ of a constant function.

Math Workspace anchor: h-c9bdabd5d0d171e7 -/
def positiveHalfLineIntegerPushforwardStalkIso :
    positiveHalfLineIntegerPushforward.presheaf.stalk 0 ≅ AddCommGrpCat.of ℤ :=
  (AddEquiv.ofBijective constStalkHom.hom constStalkHom_bijective).toAddCommGrpIso.symm

/-- The extension by zero of this sheaf along the positive half-line inclusion.

Math Workspace anchor: h-c9bdabd5d0d171e7 -/
def positiveHalfLineIntegerExtension : realLine.Sheaf AddCommGrpCat.{0} :=
  openExtensionByZero positiveHalfLineIntegerSheaf

/-- The stalk of the extension by zero at the origin is zero.

Math Workspace anchor: h-c9bdabd5d0d171e7 -/
theorem positiveHalfLineIntegerExtension_isZero_stalk :
    IsZero (positiveHalfLineIntegerExtension.presheaf.stalk 0) :=
  openExtensionByZero_isZero_stalk positiveHalfLineIntegerSheaf (show ¬ (0 : ℝ) < 0 from lt_irrefl _)

/-- The only global section of the extension by zero on the real line is zero.

Math Workspace anchor: h-c9bdabd5d0d171e7 -/
theorem positiveHalfLineIntegerExtension_isZero_global :
    IsZero (positiveHalfLineIntegerExtension.presheaf.obj (op ⊤)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply AddCommGrpCat.ext
  intro s
  change openExtensionByZeroSections positiveHalfLineIntegerSheaf ⊤ at s
  obtain ⟨W, hW, i, hzero⟩ := s.2 0 (by trivial) (show ¬ (0 : ℝ) < 0 from lt_irrefl _)
  obtain ⟨z⟩ := positivePart_nonempty_of_mem_zero W hW
  let f : PosSections ⊤ := s.1
  let topPoint (x : positiveSpace) : positivePart ⊤ := ⟨x, by trivial⟩
  have hf : IsLocallyConstant (fun x : positiveSpace => f (topPoint x)) :=
    (IsLocallyConstant.iff_continuous _).mpr
      (f.hom.continuous.comp (continuous_id.subtype_mk _))
  letI : PreconnectedSpace positiveSpace := Subtype.preconnectedSpace isPreconnected_Ioi
  have hz : f (topPoint z.1) = 0 := congrArg (fun k : PosSections W => k z) hzero
  apply Subtype.ext
  apply TopCat.ext
  intro y
  exact (hf.apply_eq_of_preconnectedSpace y.1 z.1).trans hz

end

end MathLibrary.SheafTheory
