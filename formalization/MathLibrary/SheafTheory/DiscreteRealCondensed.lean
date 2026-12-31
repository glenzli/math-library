import Mathlib.Algebra.Module.ULift
import Mathlib.Condensed.Epi
import Mathlib.Condensed.TopComparison
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.ContinuousMap.Algebra

/-! # The discrete real additive group on the compact Hausdorff site -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite Set Topology

noncomputable section

private abbrev LiftedReal := ULift.{1} ℝ
private abbrev LiftedIntegers := ULift.{1} ℤ

/-- The real additive group equipped with the discrete topology.

Math Workspace anchor: h-d46293b574145fd2 -/
def DiscreteCondensedReal : Type 1 := LiftedReal

private instance : AddCommGroup DiscreteCondensedReal :=
  inferInstanceAs (AddCommGroup LiftedReal)

private instance : Module LiftedIntegers DiscreteCondensedReal :=
  inferInstanceAs (Module LiftedIntegers LiftedReal)

instance : TopologicalSpace DiscreteCondensedReal := ⊥

/-- Every subset of the discretely topologized reals is open.

Math Workspace anchor: h-d46293b574145fd2 -/
instance discreteCondensedReal_isDiscrete : DiscreteTopology DiscreteCondensedReal := ⟨rfl⟩

private instance : IsTopologicalAddGroup DiscreteCondensedReal where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

private instance : ContinuousConstSMul LiftedIntegers DiscreteCondensedReal where
  continuous_const_smul _ := continuous_of_discreteTopology

private def continuousAbPresheaf (A : Type 1) [TopologicalSpace A] [AddCommGroup A]
    [IsTopologicalAddGroup A] [Module LiftedIntegers A] [ContinuousConstSMul LiftedIntegers A] :
    CompHaus.{0}ᵒᵖ ⥤ ModuleCat LiftedIntegers where
  obj S := ModuleCat.of LiftedIntegers C(S.unop, A)
  map f := ModuleCat.ofHom
    { toFun a := a.comp f.unop.hom.hom
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_id S := by
    ext a x
    rfl
  map_comp f g := by
    ext a x
    rfl

private def continuousAbSheaf (A : Type 1) [TopologicalSpace A] [AddCommGroup A]
    [IsTopologicalAddGroup A] [Module LiftedIntegers A] [ContinuousConstSMul LiftedIntegers A] :
    CondensedAb.{0} where
  obj := continuousAbPresheaf A
  property :=
    (Presheaf.isSheaf_iff_isSheaf_forget (coherentTopology CompHaus.{0})
      (continuousAbPresheaf A) (forget (ModuleCat.{1} LiftedIntegers))).mpr
      (TopCat.of A).toCondensedSet.property

/-- The condensed abelian sheaf of continuous functions to the ordinary reals.

Math Workspace anchor: h-d46293b574145fd2 -/
abbrev ordinaryRealSections : CondensedAb.{0} :=
  continuousAbSheaf LiftedReal

/-- The condensed abelian sheaf of continuous functions to the discrete reals.

Math Workspace anchor: h-d46293b574145fd2 -/
abbrev discreteRealSections : CondensedAb.{0} :=
  continuousAbSheaf DiscreteCondensedReal

private def discreteRealToOrdinary : C(DiscreteCondensedReal, LiftedReal) :=
  ⟨fun x => x, continuous_of_discreteTopology⟩

/-- Postcomposition with the identity from the discrete to the ordinary reals.

Math Workspace anchor: h-d46293b574145fd2 -/
def discreteRealSectionsMap : discreteRealSections ⟶ ordinaryRealSections where
  hom :=
    { app S := ModuleCat.ofHom
        { toFun a := discreteRealToOrdinary.comp a
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      naturality := by
        intro S T f
        ext a
        rfl }

/-- The one-point compact Hausdorff test space.

Math Workspace anchor: h-d46293b574145fd2 -/
abbrev condensedRealPoint : CompHaus.{0} := CompHaus.of PUnit.{1}

private def pointMapEquiv (A : Type 1) [TopologicalSpace A] : C(condensedRealPoint, A) ≃ A where
  toFun f := f PUnit.unit
  invFun a := ContinuousMap.const _ a
  left_inv f := by
    ext x
    cases x
    rfl
  right_inv _ := rfl

/-- Evaluation identifies the ordinary real sections on one point with the reals.

Math Workspace anchor: h-d46293b574145fd2 -/
def ordinaryRealPointEquiv : ordinaryRealSections.obj.obj (op condensedRealPoint) ≃ ℝ :=
  (pointMapEquiv LiftedReal).trans Equiv.ulift

/-- Evaluation identifies the discrete real sections on one point with the reals.

Math Workspace anchor: h-d46293b574145fd2 -/
def discreteRealPointEquiv : discreteRealSections.obj.obj (op condensedRealPoint) ≃ ℝ :=
  (pointMapEquiv DiscreteCondensedReal).trans Equiv.ulift

/-- In the section coordinates on one point, the sheaf map is the identity on real numbers.

Math Workspace anchor: h-d46293b574145fd2 -/
theorem discreteRealSectionsMap_point_identity
    (s : discreteRealSections.obj.obj (op condensedRealPoint)) :
    ordinaryRealPointEquiv (discreteRealSectionsMap.hom.app (op condensedRealPoint) s) =
      discreteRealPointEquiv s :=
  rfl

/-- In particular, the component of the sheaf map at one point is bijective.

Math Workspace anchor: h-d46293b574145fd2 -/
theorem discreteRealSectionsMap_point_bijective :
    Function.Bijective (discreteRealSectionsMap.hom.app (op condensedRealPoint)) := by
  constructor
  · intro x y h
    exact discreteRealPointEquiv.injective (congrArg ordinaryRealPointEquiv h)
  · intro y
    refine ⟨discreteRealPointEquiv.symm (ordinaryRealPointEquiv y), ordinaryRealPointEquiv.injective ?_⟩
    exact discreteRealPointEquiv.apply_symm_apply _

/-- The closed unit interval, used as a compact Hausdorff test space.

Math Workspace anchor: h-d46293b574145fd2 -/
abbrev condensedRealInterval : CompHaus.{0} := CompHaus.of (Icc (0 : ℝ) 1)

/-- The real-valued identity function of the closed interval.

Math Workspace anchor: h-d46293b574145fd2 -/
def condensedRealIntervalIdentity : ordinaryRealSections.obj.obj (op condensedRealInterval) :=
  ⟨fun x => ULift.up x.1, continuous_uliftUp.comp continuous_subtype_val⟩

/-- The identity function of the interval has no lifts on a finite jointly surjective family.

Math Workspace anchor: h-d46293b574145fd2 -/
theorem condensedRealInterval_noFiniteLocalLift {ι : Type*} [Finite ι] (T : ι → CompHaus.{0})
    (p : ∀ i, T i ⟶ condensedRealInterval)
    (hcover : ∀ x : condensedRealInterval, ∃ (i : ι) (t : T i), p i t = x)
    (s : ∀ i, discreteRealSections.obj.obj (op (T i)))
    (hs : ∀ i, discreteRealSectionsMap.hom.app (op (T i)) (s i) =
      ordinaryRealSections.obj.map (p i).op condensedRealIntervalIdentity) : False := by
  let localSection (i : ι) : C(T i, DiscreteCondensedReal) := s i
  let values (i : ι) : Set ℝ := Set.range (fun t : T i => ULift.down (localSection i t))
  have hf (i : ι) : (values i).Finite := by
    have hi : (Set.range (localSection i)).Finite :=
      (isCompact_range (localSection i).continuous).finite_of_discrete
    simpa only [values, Set.range_comp'] using
      hi.image (fun x : DiscreteCondensedReal => ULift.down x)
  have hIcc : Icc (0 : ℝ) 1 ⊆ ⋃ i, values i := by
    intro x hx
    obtain ⟨i, t, ht⟩ := hcover ⟨x, hx⟩
    have hvalue : ULift.down (localSection i t) = (p i t).1 :=
      congrArg (fun a : C(T i, LiftedReal) => (a t).down) (hs i)
    exact Set.mem_iUnion.mpr ⟨i, t, hvalue.trans (congrArg Subtype.val ht)⟩
  exact (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)) ((Set.finite_iUnion hf).subset hIcc)

private theorem condensedRealInterval_noSurjectiveLift {T : CompHaus.{0}}
    (p : T ⟶ condensedRealInterval) (hsurj : Function.Surjective p)
    (s : discreteRealSections.obj.obj (op T))
    (hs : discreteRealSectionsMap.hom.app (op T) s =
      ordinaryRealSections.obj.map p.op condensedRealIntervalIdentity) : False := by
  refine condensedRealInterval_noFiniteLocalLift (ι := Unit) (fun _ => T) (fun _ => p)
    ?_ (fun _ => s) (fun _ => hs)
  intro x
  obtain ⟨t, ht⟩ := hsurj x
  exact ⟨(), t, ht⟩

/-- The map of condensed abelian sheaves is not an epimorphism.

Math Workspace anchor: h-d46293b574145fd2 -/
theorem discreteRealSectionsMap_not_epi : ¬Epi discreteRealSectionsMap := by
  intro h
  obtain ⟨T, p, hsurj, s, hs⟩ :=
    (CondensedMod.epi_iff_locallySurjective_on_compHaus LiftedIntegers discreteRealSectionsMap).mp h
      condensedRealInterval condensedRealIntervalIdentity
  exact condensedRealInterval_noSurjectiveLift p hsurj s hs

/-- The underlying morphism of set-valued sheaves has the same local obstruction.

Math Workspace anchor: h-d46293b574145fd2 -/
theorem discreteRealSectionsMap_forget_not_epi : ¬Epi (Condensed.abForget.map discreteRealSectionsMap) := by
  intro h
  obtain ⟨T, p, hsurj, s, hs⟩ :=
    (CondensedSet.epi_iff_locallySurjective_on_compHaus (Condensed.abForget.map discreteRealSectionsMap)).mp h
      condensedRealInterval condensedRealIntervalIdentity
  exact condensedRealInterval_noSurjectiveLift p hsurj s hs

end

end MathLibrary.SheafTheory
