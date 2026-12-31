import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections

/-! # The augmented Čech complex of a two-open cover -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace ZeroObject

universe u

noncomputable section

variable {X : TopCat.{u}} (F : X.Sheaf AddCommGrpCat.{u})

private abbrev restrictSections {V W : Opens X} (h : V ≤ W) :
    F.presheaf.obj (op W) ⟶ F.presheaf.obj (op V) :=
  F.presheaf.map (homOfLE h).op

variable {U V W : Opens X}

private theorem twoOpenRestriction_isPullback (hcover : V ⊔ W = U) :
    IsPullback (restrictSections F (le_sup_left.trans_eq hcover))
      (restrictSections F (le_sup_right.trans_eq hcover))
      (restrictSections F (inf_le_left : V ⊓ W ≤ V))
      (restrictSections F (inf_le_right : V ⊓ W ≤ W)) := by
  subst U
  exact IsPullback.of_isLimit (F.isLimitPullbackCone V W)

/-- The augmentation restricts a section to each of the two covering opens.

Math Workspace anchor: h-ef55d1168f344092 -/
def twoOpenCechAugmentation (hcover : V ⊔ W = U) :
    F.presheaf.obj (op U) ⟶ AddCommGrpCat.of (F.presheaf.obj (op V) × F.presheaf.obj (op W)) :=
  AddCommGrpCat.ofHom ((restrictSections F (le_sup_left.trans_eq hcover)).hom.prod
    (restrictSections F (le_sup_right.trans_eq hcover)).hom)

/-- The Čech differential subtracts the first restriction from the second.

Math Workspace anchor: h-ef55d1168f344092 -/
def twoOpenCechDifference (V W : Opens X) :
    AddCommGrpCat.of (F.presheaf.obj (op V) × F.presheaf.obj (op W)) ⟶
      F.presheaf.obj (op (V ⊓ W)) :=
  AddCommGrpCat.ofHom
    ((restrictSections F (inf_le_right : V ⊓ W ≤ W)).hom.comp
        (AddMonoidHom.snd (F.presheaf.obj (op V)) (F.presheaf.obj (op W))) -
      (restrictSections F (inf_le_left : V ⊓ W ≤ V)).hom.comp
        (AddMonoidHom.fst (F.presheaf.obj (op V)) (F.presheaf.obj (op W))))

/-- The three potentially nonzero terms of the augmented two-open Čech complex.

Math Workspace anchor: h-ef55d1168f344092 -/
def twoOpenCechShortComplex (hcover : V ⊔ W = U) : ShortComplex AddCommGrpCat.{u} :=
  ShortComplex.mk (twoOpenCechAugmentation F hcover) (twoOpenCechDifference F V W) (by
    apply AddCommGrpCat.hom_ext
    apply DFunLike.ext
    intro s
    change restrictSections F (inf_le_right : V ⊓ W ≤ W)
        (restrictSections F (le_sup_right.trans_eq hcover) s) -
      restrictSections F (inf_le_left : V ⊓ W ≤ V)
        (restrictSections F (le_sup_left.trans_eq hcover) s) = 0
    exact sub_eq_zero.mpr (CategoryTheory.congr_fun (twoOpenRestriction_isPullback F hcover).w s).symm)

/-- Local uniqueness makes the Čech augmentation a monomorphism.

Math Workspace anchor: h-ef55d1168f344092 -/
theorem twoOpenCech_augmentation_mono (hcover : V ⊔ W = U) :
    Mono (twoOpenCechAugmentation F hcover) := by
  apply (AddCommGrpCat.mono_iff_injective _).mpr
  intro s t h
  have square := (CategoryTheory.forget AddCommGrpCat.{u}).map_isPullback
    (twoOpenRestriction_isPullback F hcover)
  exact Types.ext_of_isPullback square (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- A compatible pair of sections glues to a section on the covered open.

Math Workspace anchor: h-ef55d1168f344092 -/
theorem twoOpenCech_exact (hcover : V ⊔ W = U) : (twoOpenCechShortComplex F hcover).Exact := by
  apply (ShortComplex.ab_exact_iff _).mpr
  rintro ⟨s, t⟩ h
  change restrictSections F (inf_le_right : V ⊓ W ≤ W) t -
    restrictSections F (inf_le_left : V ⊓ W ≤ V) s = 0 at h
  have square := (CategoryTheory.forget AddCommGrpCat.{u}).map_isPullback
    (twoOpenRestriction_isPullback F hcover)
  obtain ⟨r, hrV, hrW⟩ := Types.exists_of_isPullback square s t (sub_eq_zero.mp h).symm
  exact ⟨r, Prod.ext hrV hrW⟩

/-- For a flasque sheaf a section on the intersection lifts as the pair `(0, t)`.

Math Workspace anchor: h-ef55d1168f344092 -/
theorem twoOpenCech_difference_surjective (hF : F.IsFlasque) (V W : Opens X) :
    Function.Surjective (twoOpenCechDifference F V W) := by
  intro r
  obtain ⟨t, ht⟩ := (AddCommGrpCat.epi_iff_surjective _).mp
    (hF.epi (homOfLE (inf_le_right : V ⊓ W ≤ W)).op) r
  refine ⟨(0, t), ?_⟩
  change restrictSections F (inf_le_right : V ⊓ W ≤ W) t -
    restrictSections F (inf_le_left : V ⊓ W ≤ V) 0 = r
  rw [map_zero, sub_zero, ht]

/-- The augmented two-open Čech sequence of a flasque abelian sheaf is short exact.

Math Workspace anchor: h-ef55d1168f344092 -/
theorem twoOpenCech_shortExact (hcover : V ⊔ W = U) (hF : F.IsFlasque) :
    (twoOpenCechShortComplex F hcover).ShortExact :=
  .mk' (twoOpenCech_exact F hcover) (twoOpenCech_augmentation_mono F hcover)
    ((AddCommGrpCat.epi_iff_surjective _).mpr (twoOpenCech_difference_surjective F hF V W))

private def twoOpenCechTerm (U V W : Opens X) : ℕ → AddCommGrpCat.{u}
  | 0 => F.presheaf.obj (op U)
  | 1 => AddCommGrpCat.of (F.presheaf.obj (op V) × F.presheaf.obj (op W))
  | 2 => F.presheaf.obj (op (V ⊓ W))
  | _ + 3 => 0

private def twoOpenCechDifferential (hcover : V ⊔ W = U) : (n : ℕ) →
    twoOpenCechTerm F U V W n ⟶ twoOpenCechTerm F U V W (n + 1)
  | 0 => twoOpenCechAugmentation F hcover
  | 1 => twoOpenCechDifference F V W
  | _ + 2 => 0

/-- The augmented complex in degrees `0, 1, 2`, with zero terms in all higher degrees.

Math Workspace anchor: h-ef55d1168f344092 -/
def twoOpenAugmentedCechComplex (hcover : V ⊔ W = U) : CochainComplex AddCommGrpCat.{u} ℕ :=
  CochainComplex.of (twoOpenCechTerm F U V W) (twoOpenCechDifferential F hcover) (by
    rintro (_ | _ | n)
    · exact (twoOpenCechShortComplex F hcover).zero
    · simp [twoOpenCechDifferential]
    · simp [twoOpenCechDifferential])

/-- For a flasque sheaf the augmented complex is exact in every degree.

Math Workspace anchor: h-ef55d1168f344092 -/
theorem twoOpenAugmentedCechComplex_acyclic (hcover : V ⊔ W = U) (hF : F.IsFlasque) :
    (twoOpenAugmentedCechComplex F hcover).Acyclic := by
  let K := twoOpenAugmentedCechComplex F hcover
  have hS := twoOpenCech_shortExact F hcover hF
  have h01 : K.d 0 1 = twoOpenCechAugmentation F hcover := CochainComplex.of_d _ _ _ 0
  have h12 : K.d 1 2 = twoOpenCechDifference F V W := CochainComplex.of_d _ _ _ 1
  have h23 : K.d 2 3 = 0 := CochainComplex.of_d _ _ _ 2
  change ∀ n, K.ExactAt n
  intro n
  match n with
  | 0 =>
      rw [K.exactAt_iff' 0 0 1 CochainComplex.prev_nat_zero (by simp [CochainComplex.next])]
      have hz : K.d 0 0 = 0 := K.shape 0 0 (by decide)
      apply (ShortComplex.exact_iff_mono _ hz).mpr
      change Mono (K.d 0 1)
      rw [h01]
      exact hS.mono_f
  | 1 =>
      rw [K.exactAt_iff' 0 1 2 (CochainComplex.prev_nat_succ 0) (by simp [CochainComplex.next])]
      apply (ShortComplex.ab_exact_iff _).mpr
      intro x hx
      change K.d 1 2 x = 0 at hx
      rw [h12] at hx
      obtain ⟨s, hs⟩ := (ShortComplex.ab_exact_iff _).mp hS.exact x hx
      refine ⟨s, ?_⟩
      change K.d 0 1 s = x
      rw [h01]
      exact hs
  | 2 =>
      rw [K.exactAt_iff' 1 2 3 (CochainComplex.prev_nat_succ 1) (by simp [CochainComplex.next])]
      apply (ShortComplex.exact_iff_epi _ h23).mpr
      change Epi (K.d 1 2)
      rw [h12]
      exact hS.epi_g
  | n + 3 =>
      apply ShortComplex.exact_of_isZero_X₂
      change IsZero (0 : AddCommGrpCat.{u})
      exact isZero_zero _

end

end MathLibrary.SheafTheory
