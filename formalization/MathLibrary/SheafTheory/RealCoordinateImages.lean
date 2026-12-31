import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.CommRingCat
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.Tactic.Ring

/-! # The images of multiplication by the real coordinate and its square -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

private abbrev realLine := TopCat.of ℝ

/-- The presheaf of continuous real functions with only the additive group structure retained.

Math Workspace anchor: h-acd1fdf5d056df6d -/
def realContinuousAdditivePresheaf : realLine.Presheaf AddCommGrpCat.{0} :=
  TopCat.presheafToTopCommRing realLine (TopCommRingCat.of ℝ) ⋙
    forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

/-- Forgetting the additive structure leaves the original continuous-function presheaf.

Math Workspace anchor: h-acd1fdf5d056df6d -/
def realContinuousAdditiveUnderlyingIso :
    realContinuousAdditivePresheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
      TopCat.presheafToTop realLine realLine :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- The abelian-group sheaf of continuous real functions.

Math Workspace anchor: h-acd1fdf5d056df6d -/
def realContinuousAdditiveSheaf : realLine.Sheaf AddCommGrpCat.{0} :=
  ⟨realContinuousAdditivePresheaf,
    (Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget AddCommGrpCat) _).mpr
      ((Presheaf.isSheaf_iso_iff realContinuousAdditiveUnderlyingIso).mpr
        (TopCat.sheafToTop (X := realLine) realLine).2)⟩

/-- The real coordinate as a continuous function on an open subspace.

Math Workspace anchor: h-acd1fdf5d056df6d -/
def realCoordinate (U : Opens ℝ) : (Opens.toTopCat realLine).obj U ⟶ realLine :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Multiplication by the coordinate raised to a nonnegative integer power.

Math Workspace anchor: h-acd1fdf5d056df6d -/
noncomputable def multiplyRealCoordinate (n : ℕ) :
    realContinuousAdditiveSheaf ⟶ realContinuousAdditiveSheaf :=
  ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun := fun f => TopCat.ofHom ((realCoordinate U.unop).hom ^ n *
            (show (Opens.toTopCat realLine).obj U.unop ⟶ realLine from f).hom)
          map_zero' := by
            apply TopCat.ext
            intro x
            change (x.1 : ℝ) ^ n * 0 = 0
            exact mul_zero _
          map_add' := by
            intro f g
            apply TopCat.ext
            intro x
            exact mul_add (x.1 ^ n : ℝ) _ _ }
      naturality _ _ _ := by
        apply AddCommGrpCat.ext
        intro f
        exact TopCat.ext (fun _ => rfl) }

/-- Multiplication by the coordinate squared factors through multiplication by the coordinate.

Math Workspace anchor: h-acd1fdf5d056df6d -/
theorem multiplyRealCoordinate_two :
    multiplyRealCoordinate 2 = multiplyRealCoordinate 1 ≫ multiplyRealCoordinate 1 := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro f
  change ((Opens.toTopCat realLine).obj U.unop ⟶ realLine) at f
  apply TopCat.ext
  intro x
  change ↥U.unop at x
  change (x : ℝ) ^ 2 * f x = (x : ℝ) ^ 1 * ((x : ℝ) ^ 1 * f x)
  ring

/-- The image layer for multiplication by the square is contained in the image layer
for multiplication by the coordinate.

Math Workspace anchor: h-acd1fdf5d056df6d -/
theorem imageSubobject_multiplyRealCoordinate_le :
    imageSubobject (multiplyRealCoordinate 2) ≤ imageSubobject (multiplyRealCoordinate 1) := by
  rw [multiplyRealCoordinate_two]
  exact imageSubobject_comp_le _ _

private noncomputable abbrev realStalk (x : ℝ) := Presheaf.stalkFunctor AddCommGrpCat.{0} (X := realLine) x

/-- The germ of the coordinate at the origin.

Math Workspace anchor: h-acd1fdf5d056df6d -/
noncomputable def realCoordinateGermZero : realContinuousAdditiveSheaf.presheaf.stalk 0 :=
  realContinuousAdditiveSheaf.presheaf.germ ⊤ 0 (by trivial) (realCoordinate ⊤)

/-- The coordinate germ comes from multiplication of the constant one by the coordinate.

Math Workspace anchor: h-acd1fdf5d056df6d -/
theorem realCoordinateGermZero_mem_range :
    realCoordinateGermZero ∈ ((realStalk 0).map (multiplyRealCoordinate 1).1).hom.range := by
  let F := realContinuousAdditiveSheaf.presheaf
  let one : F.obj (op ⊤) := TopCat.ofHom 1
  refine ⟨F.germ ⊤ 0 (by trivial) one, ?_⟩
  have heq : (multiplyRealCoordinate 1).1.app (op ⊤) one = realCoordinate ⊤ := by
    apply TopCat.ext
    intro x
    change ↥(⊤ : Opens ℝ) at x
    change (x : ℝ) ^ 1 * 1 = (x : ℝ)
    simp
  exact (Presheaf.stalkFunctor_map_germ_apply ⊤ 0 (by trivial) (multiplyRealCoordinate 1).1 one).trans
    (congrArg (F.germ ⊤ 0 (by trivial)) heq)

/-- The coordinate germ at zero does not come from multiplication by the square.

Math Workspace anchor: h-acd1fdf5d056df6d -/
theorem realCoordinateGermZero_not_mem_square_range :
    realCoordinateGermZero ∉ ((realStalk 0).map (multiplyRealCoordinate 2).1).hom.range := by
  let F := realContinuousAdditiveSheaf.presheaf
  rintro ⟨a, ha⟩
  obtain ⟨U, hx, s, rfl⟩ := F.germ_exist 0 a
  have heq := (Presheaf.stalkFunctor_map_germ_apply U 0 hx (multiplyRealCoordinate 2).1 s).symm.trans ha
  obtain ⟨W, hW, i, j, hr⟩ := F.germ_eq 0 hx (by trivial)
    ((multiplyRealCoordinate 2).1.app (op U) s) (realCoordinate ⊤) heq
  let g : (Opens.toTopCat realLine).obj W ⟶ realLine := F.map i.op s
  have hprod (z : W) : (z : ℝ) ^ 2 * g z = (z : ℝ) :=
    congrArg (fun k : (Opens.toTopCat realLine).obj W ⟶ realLine => k z) hr
  have hnonzero (z : W) (hz : (z : ℝ) ≠ 0) : (z : ℝ) * g z = 1 := by
    apply mul_left_cancel₀ hz
    calc
      (z : ℝ) * ((z : ℝ) * g z) = (z : ℝ) ^ 2 * g z := by ring
      _ = (z : ℝ) := hprod z
      _ = (z : ℝ) * 1 := (mul_one _).symm
  let S : Set W := (fun z => (z : ℝ) * g z) ⁻¹' ({1} : Set ℝ)ᶜ
  have hS : IsOpen S := isClosed_singleton.isOpen_compl.preimage
    (continuous_subtype_val.mul g.hom.continuous)
  have h0 : (⟨0, hW⟩ : W) ∈ S := by
    change 0 * g ⟨0, hW⟩ ≠ 1
    simp
  have hsubset : (Subtype.val '' S) ⊆ ({0} : Set ℝ) := by
    rintro _ ⟨z, hz, rfl⟩
    change (z : ℝ) = 0
    by_contra hn
    exact hz (hnonzero z hn)
  have hset : Subtype.val '' S = ({0} : Set ℝ) :=
    hsubset.antisymm (Set.singleton_subset_iff.mpr ⟨⟨0, hW⟩, h0, rfl⟩)
  exact not_isOpen_singleton (0 : ℝ) (hset ▸ W.isOpen.isOpenMap_subtype_val S hS)

/-- The image of the stalk map for multiplication by the square is strictly smaller
at the origin than that for multiplication by the coordinate.

Math Workspace anchor: h-acd1fdf5d056df6d -/
theorem realCoordinate_stalk_image_strict :
    ((realStalk 0).map (multiplyRealCoordinate 2).1).hom.range <
      ((realStalk 0).map (multiplyRealCoordinate 1).1).hom.range := by
  apply lt_of_le_not_ge
  · rintro _ ⟨a, rfl⟩
    have h : (realStalk 0).map (multiplyRealCoordinate 2).1 =
        (realStalk 0).map (multiplyRealCoordinate 1).1 ≫
          (realStalk 0).map (multiplyRealCoordinate 1).1 :=
      (congrArg (fun f => (realStalk 0).map f.1) multiplyRealCoordinate_two).trans
        ((realStalk 0).map_comp _ _)
    exact ⟨_, (ConcreteCategory.congr_hom h a).symm⟩
  · exact fun h => realCoordinateGermZero_not_mem_square_range (h realCoordinateGermZero_mem_range)

end MathLibrary.SheafTheory
