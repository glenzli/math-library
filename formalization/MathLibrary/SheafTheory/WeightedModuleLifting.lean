import MathLibrary.SheafTheory.CompactNormalizedBumps
import MathLibrary.SheafTheory.ModuleSheafTensor
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Gluing a weighted local lift of a section of a module sheaf -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite Set TopCat TopologicalSpace
open scoped BigOperators

universe v

noncomputable section

/-- The sheaf on a topological space whose sections are continuous real-valued functions.

Math Workspace anchor: h-99f1a9cb7b4497e6 -/
def continuousRealFunctionSheaf (X : TopCat.{0}) : X.Sheaf CommRingCat.{0} :=
  ⟨TopCat.presheafToTopCommRing X (TopCommRingCat.of ℝ),
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget CommRingCat) _).mpr
      (TopCat.sheafToTop (X := X) (TopCat.of ℝ)).property⟩

variable {X : TopCat.{0}}

private abbrev realRing := moduleCoefficientRingSheaf (continuousRealFunctionSheaf X)
private abbrev RealModuleSheaf := SheafOfModules.{0} (realRing (X := X))
private abbrev ModuleSections (M : RealModuleSheaf (X := X)) (U : Opens X) := M.val.obj (op U)
private abbrev scalarSections (U : Opens X) := (continuousRealFunctionSheaf X).presheaf.obj (op U)

private abbrev moduleRes (M : RealModuleSheaf (X := X)) {U V : Opens X} (i : U ⟶ V)
    (s : ModuleSections M V) : ModuleSections M U := M.val.map i.op s

private def moduleAbelianSheaf (M : RealModuleSheaf (X := X)) : X.Sheaf AddCommGrpCat :=
  ⟨M.val.presheaf, M.isSheaf⟩

private def realWeightSection (ρ : C(X, ℝ)) (U : Opens X) : scalarSections U :=
  TopCat.ofHom (ρ.comp ⟨Subtype.val, continuous_subtype_val⟩)

private def weightZeroOpen (ρ : C(X, ℝ)) : Opens X := ⟨(tsupport (ρ : X → ℝ))ᶜ, isClosed_closure.isOpen_compl⟩

private theorem realWeightSection_map (ρ : C(X, ℝ)) {U V : Opens X} (i : U ⟶ V) :
    (continuousRealFunctionSheaf X).presheaf.map i.op (realWeightSection ρ V) = realWeightSection ρ U := rfl

private theorem weightSection_zero (ρ : C(X, ℝ)) (U : Opens X) (hU : U ≤ weightZeroOpen ρ) :
    realWeightSection ρ U = 0 := by
  apply @TopCat.ext ((Opens.toTopCat X).obj U) (TopCat.of ℝ)
  intro x
  change ρ x.1 = 0
  by_contra h
  exact hU x.2 (subset_closure h)

private theorem moduleRes_zero (M : RealModuleSheaf (X := X)) {U V : Opens X} (i : U ⟶ V) :
    moduleRes M i 0 = 0 := map_zero _

private theorem moduleRes_weight (M : RealModuleSheaf (X := X)) (ρ : C(X, ℝ)) {U V : Opens X}
    (i : U ⟶ V) (s : ModuleSections M V) :
    moduleRes M i (realWeightSection ρ V • s) = realWeightSection ρ U • moduleRes M i s := by
  have h := M.val.map_smul i.op (realWeightSection ρ V) s
  change moduleRes M i (realWeightSection ρ V • s) =
    (continuousRealFunctionSheaf X).presheaf.map i.op (realWeightSection ρ V) • moduleRes M i s at h
  rw [realWeightSection_map] at h
  exact h

private theorem moduleMap_weight {M N : RealModuleSheaf (X := X)} (φ : M ⟶ N) (ρ : C(X, ℝ))
    (U : Opens X) (s : ModuleSections M U) :
    φ.val.app (op U) (realWeightSection ρ U • s) = realWeightSection ρ U • φ.val.app (op U) s :=
  (φ.val.app (op U)).hom.map_smul _ _

private theorem moduleMap_restrict {M N : RealModuleSheaf (X := X)} (φ : M ⟶ N) {U V : Opens X}
    (i : U ⟶ V) (s : ModuleSections M V) :
    φ.val.app (op U) (moduleRes M i s) = moduleRes N i (φ.val.app (op V) s) :=
  PresheafOfModules.naturality_apply φ.val i.op s

/-- With support inside an open set, a weighted local lift glues to zero off the support.
Its image is the global target section multiplied by that weight.

Math Workspace anchor: h-99f1a9cb7b4497e6 -/
theorem weightedLocalLift_extension {M N : RealModuleSheaf (X := X)} (φ : M ⟶ N)
    (ρ : C(X, ℝ)) (U : Opens X) (hρ : tsupport (ρ : X → ℝ) ⊆ U)
    (s : ModuleSections M U) (t : ModuleSections N (⊤ : Opens X))
    (hs : φ.val.app (op U) s = moduleRes N (Opens.leTop U) t) :
    ∃ e : ModuleSections M (⊤ : Opens X),
      moduleRes M (Opens.leTop U) e = realWeightSection ρ U • s ∧
      moduleRes M (Opens.leTop (weightZeroOpen ρ)) e = 0 ∧
      φ.val.app (op (⊤ : Opens X)) e = realWeightSection ρ ⊤ • t := by
  classical
  let V : Bool → Opens X := fun b => if b then U else weightZeroOpen ρ
  let values (b : Bool) : ModuleSections M (V b) :=
    match b with
    | .false => 0
    | .true => realWeightSection ρ U • s
  let incl (b : Bool) : V b ⟶ (⊤ : Opens X) := Opens.leTop (V b)
  have hc : (⊤ : Opens X) ≤ iSup V := by
    intro x _
    by_cases hx : x ∈ tsupport (ρ : X → ℝ)
    · exact Opens.mem_iSup.mpr ⟨true, hρ hx⟩
    · exact Opens.mem_iSup.mpr ⟨false, hx⟩
  have hzero {W : Opens X} (i : W ⟶ U) (hW : W ≤ weightZeroOpen ρ) :
      moduleRes M i (realWeightSection ρ U • s) = 0 := by
    rw [moduleRes_weight, weightSection_zero ρ W hW, zero_smul]
  have hm : TopCat.Presheaf.IsCompatible (moduleAbelianSheaf M).presheaf V values := by
    intro a b
    cases a <;> cases b
    · exact (moduleRes_zero M (Opens.infLELeft (V false) (V false))).trans
        (moduleRes_zero M (Opens.infLERight (V false) (V false))).symm
    · change moduleRes M (Opens.infLELeft (weightZeroOpen ρ) U) 0 =
        moduleRes M (Opens.infLERight (weightZeroOpen ρ) U) (realWeightSection ρ U • s)
      exact (moduleRes_zero M _).trans (hzero _ (Opens.infLELeft (weightZeroOpen ρ) U).le).symm
    · change moduleRes M (Opens.infLELeft U (weightZeroOpen ρ)) (realWeightSection ρ U • s) =
        moduleRes M (Opens.infLERight U (weightZeroOpen ρ)) 0
      exact (hzero _ (Opens.infLERight U (weightZeroOpen ρ)).le).trans (moduleRes_zero M _).symm
    · exact congrArg (fun i : U ⊓ U ⟶ U => moduleRes M i (realWeightSection ρ U • s))
        (Subsingleton.elim (Opens.infLELeft U U) (Opens.infLERight U U))
  obtain ⟨e, he, _⟩ := (moduleAbelianSheaf M).existsUnique_gluing' V ⊤ incl hc values hm
  have heU : moduleRes M (Opens.leTop U) e = realWeightSection ρ U • s := he true
  have heV : moduleRes M (Opens.leTop (weightZeroOpen ρ)) e = 0 := he false
  refine ⟨e, heU, heV, ?_⟩
  apply (moduleAbelianSheaf N).eq_of_locally_eq' V ⊤ incl hc
  intro b
  change moduleRes N (incl b) (φ.val.app (op (⊤ : Opens X)) e) =
    moduleRes N (incl b) (realWeightSection ρ ⊤ • t)
  rw [← moduleMap_restrict, moduleRes_weight]
  cases b
  · change φ.val.app (op (weightZeroOpen ρ)) (moduleRes M (Opens.leTop (weightZeroOpen ρ)) e) =
      realWeightSection ρ (weightZeroOpen ρ) • moduleRes N (Opens.leTop (weightZeroOpen ρ)) t
    rw [heV, map_zero, weightSection_zero ρ _ le_rfl, zero_smul]
  · change φ.val.app (op U) (moduleRes M (Opens.leTop U) e) =
      realWeightSection ρ U • moduleRes N (Opens.leTop U) t
    rw [heU, moduleMap_weight, hs]

private theorem realWeightSection_sum {ι : Type v} (S : Finset ι) (ρ : ι → C(X, ℝ))
    (hρ : ∀ x : X, ∑ i ∈ S, ρ i x = 1) :
    ∑ i ∈ S, realWeightSection (ρ i) (⊤ : Opens X) = 1 := by
  apply @TopCat.ext ((Opens.toTopCat X).obj (⊤ : Opens X)) (TopCat.of ℝ)
  intro x
  let ev : scalarSections (⊤ : Opens X) →+ ℝ :=
    { toFun := fun g => (show (Opens.toTopCat X).obj (⊤ : Opens X) ⟶ TopCat.of ℝ from g) x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (∑ i ∈ S, realWeightSection (ρ i) (⊤ : Opens X)) = ev 1
  rw [map_sum]
  exact hρ x.1

/-- Local lifts on a finite open cover of a compact metric space give a global lift by
summing the zero extensions weighted by the normalized metric bump functions.

Math Workspace anchor: h-99f1a9cb7b4497e6 -/
theorem exists_global_lift_by_normalized_metric_bumps {Y : Type} [MetricSpace Y] [CompactSpace Y]
    {ι : Type v} [DecidableEq ι] (U : ι → Opens Y) (hU : ∀ x, ∃ i, x ∈ U i)
    {M N : RealModuleSheaf (X := TopCat.of Y)} (φ : M ⟶ N)
    (s : ∀ i, ModuleSections M (U i)) (t : ModuleSections N (⊤ : Opens Y))
    (hs : ∀ i, φ.val.app (op (U i)) (s i) = moduleRes N (Opens.leTop (U i)) t) :
    ∃ (B : CompactBallRefinement U) (e : ι → ModuleSections M (⊤ : Opens Y)),
      (∀ i, moduleRes M (Opens.leTop (U i)) (e i) =
          realWeightSection (X := TopCat.of Y) (B.groupedWeight i) (U i) • s i ∧
        moduleRes M (Opens.leTop (weightZeroOpen (X := TopCat.of Y) (B.groupedWeight i))) (e i) = 0) ∧
      φ.val.app (op (⊤ : Opens Y)) (∑ i ∈ B.centers.image B.label, e i) = t := by
  obtain ⟨B⟩ := exists_compactBallRefinement U hU
  let L := B.centers.image B.label
  have he (i : ι) := weightedLocalLift_extension (X := TopCat.of Y) φ (B.groupedWeight i) (U i)
    (B.groupedWeight_tsupport_subset i) (s i) t (hs i)
  choose e he using he
  have hsum : ∑ i ∈ L, realWeightSection (X := TopCat.of Y) (B.groupedWeight i) (⊤ : Opens Y) = 1 :=
    realWeightSection_sum (X := TopCat.of Y) L B.groupedWeight B.sum_groupedWeight
  refine ⟨B, e, fun i => ⟨(he i).1, (he i).2.1⟩, ?_⟩
  change (φ.val.app (op (⊤ : Opens Y))).hom (∑ i ∈ L, e i) = t
  calc
    _ = ∑ i ∈ L, φ.val.app (op (⊤ : Opens Y)) (e i) := map_sum _ _ _
    _ = ∑ i ∈ L, realWeightSection (X := TopCat.of Y) (B.groupedWeight i) (⊤ : Opens Y) • t :=
      Finset.sum_congr rfl (fun i _ => (he i).2.2)
    _ = (∑ i ∈ L, realWeightSection (X := TopCat.of Y) (B.groupedWeight i) (⊤ : Opens Y)) • t := Finset.sum_smul.symm
    _ = t := by rw [hsum, one_smul]

end

end MathLibrary.SheafTheory
