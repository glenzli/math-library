import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.LocalPredicate

/-! # The two independent germs in direct image from the punctured real line -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace
open scoped Topology

noncomputable section

private abbrev realLine := TopCat.of ℝ
private abbrev discreteSpace (A : Type) := TopCat.discrete.obj A

/-- The real line with the origin removed, as an actual open subspace.

Math Workspace anchor: h-7563e7bffb469d1f -/
def puncturedRealLine : Opens realLine := ⟨({0} : Set ℝ)ᶜ, isClosed_singleton.isOpen_compl⟩

private abbrev puncturedSpace := (Opens.toTopCat realLine).obj puncturedRealLine
private abbrev puncturedPart (V : Opens realLine) := (Opens.map puncturedRealLine.inclusion').obj V

/-- The direct image from the punctured line of the locally constant sheaf with values in a set.

Math Workspace anchor: h-7563e7bffb469d1f -/
def puncturedLineLocallyConstantPushforward (A : Type) : realLine.Sheaf (Type 0) :=
  (TopCat.Sheaf.pushforward (Type 0) puncturedRealLine.inclusion').obj
    (TopCat.sheafToTop (X := puncturedSpace) (discreteSpace A))

private abbrev Sections (A : Type) (V : Opens realLine) :=
  (Opens.toTopCat puncturedSpace).obj (puncturedPart V) ⟶ discreteSpace A

private abbrev P (A : Type) := (puncturedLineLocallyConstantPushforward A).presheaf

private def signSection (A : Type) (V : Opens realLine) (a : A × A) :
    (P A).obj (op V) := by
  let f (y : puncturedPart V) : discreteSpace A := if y.1.1 < 0 then a.1 else a.2
  have hc : Continuous (fun y : puncturedPart V => y.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro y
    have hy : y.1.1 ≠ 0 := y.1.2
    rcases lt_or_gt_of_ne hy with hy | hy
    · have hN : {t : puncturedPart V | t.1.1 < 0} ∈ 𝓝 y :=
        (isOpen_lt hc continuous_const).mem_nhds hy
      refine Filter.mem_of_superset hN (fun z hz => ?_)
      change z.1.1 < 0 at hz
      change f z = f y
      simp only [f, if_pos hz, if_pos hy]
    · have hN : {t : puncturedPart V | 0 < t.1.1} ∈ 𝓝 y :=
        (isOpen_lt continuous_const hc).mem_nhds hy
      refine Filter.mem_of_superset hN (fun z hz => ?_)
      change 0 < z.1.1 at hz
      change f z = f y
      simp only [f, if_neg (not_lt_of_ge hz.le), if_neg (not_lt_of_ge hy.le)]
  change (Opens.toTopCat puncturedSpace).obj (puncturedPart V) ⟶ discreteSpace A
  exact TopCat.Hom.mk (X := (Opens.toTopCat puncturedSpace).obj (puncturedPart V))
    (Y := discreteSpace A) ⟨f, hf.continuous⟩

private theorem both_signs_near_zero (V : Opens realLine) (hV : 0 ∈ V) :
    (∃ x : puncturedPart V, x.1.1 < 0) ∧ (∃ y : puncturedPart V, 0 < y.1.1) := by
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (V.isOpen.mem_nhds hV)
  obtain ⟨x, hax, hx⟩ := exists_between ha
  obtain ⟨y, hy, hyb⟩ := exists_between hb
  exact ⟨⟨⟨⟨x, ne_of_lt hx⟩, hsub ⟨hax, hx.trans hb⟩⟩, hx⟩,
    ⟨⟨⟨y, ne_of_gt hy⟩, hsub ⟨ha.trans hy, hyb⟩⟩, hy⟩⟩

private theorem section_eq_on_interval {A : Type} {V : Opens realLine} (s : Sections A V)
    {a b : ℝ} (hV : Set.Ioo a b ⊆ V) (hzero : ∀ t ∈ Set.Ioo a b, t ≠ 0)
    {x y : puncturedPart V} (hx : x.1.1 ∈ Set.Ioo a b) (hy : y.1.1 ∈ Set.Ioo a b) :
    s x = s y := by
  let J := Set.Ioo a b
  letI : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Ioo
  let e (t : J) : puncturedPart V := ⟨⟨t.1, hzero t.1 t.2⟩, hV t.2⟩
  have he : Continuous e := (continuous_subtype_val.subtype_mk _).subtype_mk _
  letI : DiscreteTopology (discreteSpace A) := ⟨rfl⟩
  let f (t : J) : discreteSpace A := s (e t)
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_continuous _).mpr (s.hom.continuous.comp he)
  exact hf.apply_eq_of_preconnectedSpace ⟨x.1.1, hx⟩ ⟨y.1.1, hy⟩

private def germOfPair (A : Type) (a : A × A) : (P A).stalk 0 :=
  (P A).germ ⊤ 0 (by trivial) (signSection A ⊤ a)

private theorem germOfPair_bijective (A : Type) : Function.Bijective (germOfPair A) := by
  constructor
  · intro a b h
    obtain ⟨W, hW, _, _, hW_eq⟩ := (P A).germ_eq 0 (by trivial) (by trivial)
      (signSection A ⊤ a) (signSection A ⊤ b) h
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := both_signs_near_zero W hW
    have hneg := congrArg (fun s : Sections A W => s x) hW_eq
    have hpos := congrArg (fun s : Sections A W => s y) hW_eq
    change (if x.1.1 < 0 then a.1 else a.2) = (if x.1.1 < 0 then b.1 else b.2) at hneg
    change (if y.1.1 < 0 then a.1 else a.2) = (if y.1.1 < 0 then b.1 else b.2) at hpos
    exact Prod.ext (by simpa only [if_pos hx] using hneg)
      (by simpa only [if_neg (not_lt_of_ge hy.le)] using hpos)
  · intro t
    obtain ⟨V, hV, s, rfl⟩ := (P A).germ_exist 0 t
    obtain ⟨a, b, h0, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (V.isOpen.mem_nhds hV)
    let W : Opens realLine := ⟨Set.Ioo a b, isOpen_Ioo⟩
    let i : W ⟶ V := homOfLE hsub
    let j : W ⟶ (⊤ : Opens realLine) := homOfLE (fun _ _ => trivial)
    let r : Sections A W := (P A).map i.op s
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := both_signs_near_zero W h0
    refine ⟨⟨r x, r y⟩, ?_⟩
    apply (P A).germ_ext W h0 j i
    apply TopCat.ext
    intro z
    change (if z.1.1 < 0 then r x else r y) = r z
    have hzW : z.1.1 ∈ Set.Ioo a b := z.2
    have hxW : x.1.1 ∈ Set.Ioo a b := x.2
    have hyW : y.1.1 ∈ Set.Ioo a b := y.2
    rcases lt_or_gt_of_ne (show z.1.1 ≠ 0 from z.1.2) with hz | hz
    · rw [if_pos hz]
      exact section_eq_on_interval r (fun _ ht => ⟨ht.1, ht.2.trans h0.2⟩)
        (fun _ ht => ne_of_lt ht.2) ⟨hxW.1, hx⟩ ⟨hzW.1, hz⟩
    · rw [if_neg (not_lt_of_ge hz.le)]
      exact section_eq_on_interval r (fun _ ht => ⟨h0.1.trans ht.1, ht.2⟩)
        (fun _ ht => ne_of_gt ht.1) ⟨hy, hyW.2⟩ ⟨hz, hzW.2⟩

/-- At the origin, the direct image of the locally constant sheaf on the punctured line
has stalk equivalent to two independent values, ordered from the left and right sides.

Math Workspace anchor: h-7563e7bffb469d1f -/
def puncturedLineLocallyConstantPushforwardStalkIso (A : Type) :
    (puncturedLineLocallyConstantPushforward A).presheaf.stalk 0 ≃ A × A :=
  (Equiv.ofBijective (germOfPair A) (germOfPair_bijective A)).symm

end

end MathLibrary.SheafTheory
