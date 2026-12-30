import MathLibrary.AlgebraicTopology.SingularConstantEdge
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvarianceTopCat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Contractible

namespace MathLibrary.AlgebraicTopology.SingularHomologyExamples

open CategoryTheory CategoryTheory.Limits Opposite Simplicial unitInterval
open _root_.AlgebraicTopology
open SingularConstantEdge (chains integerCoefficients constantSimplex)

universe u

noncomputable section

private abbrev integerHomology (n : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} ℤ :=
  (singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj integerCoefficients

/-- A topological homotopy equivalence induces an isomorphism in every integer singular homology degree. -/
def homologyIsoOfEquivalence {X Y : TopCat.{u}} (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    (chains X).homology n ≅ (chains Y).homology n := by
  let F := integerHomology n
  change F.obj X ≅ F.obj Y
  let f : X ⟶ Y := TopCat.ofHom e.toFun
  let g : Y ⟶ X := TopCat.ofHom e.invFun
  have left : TopCat.Homotopy (f ≫ g) (𝟙 X) := by
    change (e.invFun.comp e.toFun).Homotopy (ContinuousMap.id X)
    exact Classical.choice e.left_inv
  have right : TopCat.Homotopy (g ≫ f) (𝟙 Y) := by
    change (e.toFun.comp e.invFun).Homotopy (ContinuousMap.id Y)
    exact Classical.choice e.right_inv
  have leftMap : F.map (f ≫ g) = F.map (𝟙 X) :=
    left.congr_homologyMap_singularChainComplexFunctor (C := ModuleCat.{u} ℤ) integerCoefficients n
  have rightMap : F.map (g ≫ f) = F.map (𝟙 Y) :=
    right.congr_homologyMap_singularChainComplexFunctor (C := ModuleCat.{u} ℤ) integerCoefficients n
  refine ⟨F.map f, F.map g, ?_, ?_⟩
  · rw [← F.map_comp f g, leftMap, F.map_id]
  · rw [← F.map_comp g f, rightMap, F.map_id]

/-- The one-point space in the universe of the source space. -/
abbrev Point : TopCat.{u} := TopCat.of (ULift.{u} Unit)

/-- Math Workspace anchor: h-de677482d2470c0a. A point has precisely one singular simplex
in each degree. -/
theorem pointSimplex_unique (n : ℕ) : ∃! _ : (TopCat.toSSet.obj Point.{u}) _⦋n⦌, True := by
  refine ⟨constantSimplex Point.{u} n default, trivial, fun s _ => ?_⟩
  apply (Point.{u}.toSSetObjEquiv (op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro z
  exact Subsingleton.elim _ _

/-- The one-point singular chain complex alternates between zero and identity differentials. -/
def pointChainIso :
    chains Point.{u} ≅ ChainComplex.alternatingConst.obj (integerCoefficients : ModuleCat.{u} ℤ) :=
  singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat.{u} ℤ) integerCoefficients Point.{u} ≪≫
    ChainComplex.alternatingConst.mapIso (coproductUniqueIso (fun _ : Point.{u} => integerCoefficients))

/-- The differential from positive even degree is the identity, and from odd degree is zero. -/
theorem pointModel_differential (n : ℕ) :
    (ChainComplex.alternatingConst.obj (integerCoefficients : ModuleCat.{u} ℤ)).d (n + 1) n =
      if Even (n + 1) then 𝟙 integerCoefficients else 0 := by
  simp [ChainComplex.alternatingConst]

/-- The integer zeroth homology of a point is `ℤ`. -/
def pointZeroHomology : (chains Point.{u}).homology 0 ≃ₗ[ℤ] ℤ :=
  ((singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{u} ℤ) integerCoefficients Point.{u}) ≪≫
    coproductUniqueIso (fun _ : Point.{u} => integerCoefficients)).toLinearEquiv.trans ULift.moduleEquiv

/-- The integer singular homology of a point vanishes in positive degrees. -/
theorem pointPositiveHomology (n : ℕ) (hn : 0 < n) : IsZero ((chains Point.{u}).homology n) :=
  isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} ℤ) n
    integerCoefficients Point.{u} hn.ne'

private def contractibleEquivPoint (X : TopCat.{u}) [ContractibleSpace X] :
    ContinuousMap.HomotopyEquiv X Point.{u} :=
  (ContractibleSpace.hequiv_unit X).some.trans
    (Homeomorph.ulift.symm : Unit ≃ₜ ULift.{u} Unit).toHomotopyEquiv

/-- The integer zeroth homology of a contractible space is `ℤ`. -/
def contractibleZeroHomology (X : TopCat.{u}) [ContractibleSpace X] : (chains X).homology 0 ≃ₗ[ℤ] ℤ :=
  (homologyIsoOfEquivalence (contractibleEquivPoint X) 0).toLinearEquiv.trans pointZeroHomology

/-- A contractible space has zero integer singular homology in every positive degree. -/
theorem contractiblePositiveHomology (X : TopCat.{u}) [ContractibleSpace X] (n : ℕ) (hn : 0 < n) :
    IsZero ((chains X).homology n) :=
  (pointPositiveHomology n hn).of_iso (homologyIsoOfEquivalence (contractibleEquivPoint X) n)

/-- Euclidean two-dimensional space. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The subspace obtained by removing the origin from the plane. -/
abbrev PuncturedPlane := {x : Plane // x ≠ 0}

/-- The unit circle with its Euclidean subspace topology. -/
abbrev UnitCircle := ↥(Metric.sphere (0 : Plane) 1)

private theorem circle_norm (x : UnitCircle) : ‖(x : Plane)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property

private theorem circle_ne_zero (x : UnitCircle) : (x : Plane) ≠ 0 := by
  intro h
  have hx := circle_norm x
  rw [h, norm_zero] at hx
  exact zero_ne_one hx

/-- Realize the unit circle as a subspace of the punctured plane. -/
def circleInclusion : C(UnitCircle, PuncturedPlane) :=
  ⟨_, continuous_subtype_val.subtype_mk circle_ne_zero⟩

private theorem circleProjection_mem (x : PuncturedPlane) :
    ‖(x : Plane)‖⁻¹ • (x : Plane) ∈ Metric.sphere (0 : Plane) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact norm_smul_inv_norm (𝕜 := ℝ) x.property

/-- Move a nonzero vector along its ray to the unit circle. -/
def circleProjection : C(PuncturedPlane, UnitCircle) := by
  have hx : Continuous (fun x : PuncturedPlane => (x : Plane)) := continuous_subtype_val
  exact ⟨_, ((hx.norm.inv₀ fun x => norm_ne_zero_iff.mpr x.property).smul hx).subtype_mk
    circleProjection_mem⟩

/-- Radial projection is the identity on the embedded circle. -/
theorem circleProjection_inclusion : circleProjection.comp circleInclusion = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change ‖(x : Plane)‖⁻¹ • (x : Plane) = (x : Plane)
  rw [circle_norm, inv_one, one_smul]

private def radialScale (t : I) (x : PuncturedPlane) : ℝ :=
  1 - (t : ℝ) + (t : ℝ) * ‖(x : Plane)‖⁻¹

private theorem radialScale_pos (t : I) (x : PuncturedPlane) : 0 < radialScale t x := by
  rcases eq_or_lt_of_le t.property.1 with ht | ht
  · simp [radialScale, ← ht]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
      (mul_pos ht (inv_pos.mpr (norm_pos_iff.mpr x.property)))

private def radialMotion (t : I) (x : PuncturedPlane) : PuncturedPlane :=
  ⟨radialScale t x • (x : Plane), smul_ne_zero (radialScale_pos t x).ne' x.property⟩

private theorem continuous_radialMotion : Continuous (fun p : I × PuncturedPlane => radialMotion p.1 p.2) := by
  have ht : Continuous (fun p : I × PuncturedPlane => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun p : I × PuncturedPlane => (p.2 : Plane)) := continuous_subtype_val.comp continuous_snd
  have hr : Continuous (fun p : I × PuncturedPlane => ‖(p.2 : Plane)‖⁻¹) :=
    hx.norm.inv₀ fun p => norm_ne_zero_iff.mpr p.2.property
  exact (((continuous_const.sub ht).add (ht.mul hr)).smul hx).subtype_mk _

/-- The radial strong deformation retract fixes the unit circle throughout. -/
def circleDeformation : (ContinuousMap.id PuncturedPlane).HomotopyRel
    (circleInclusion.comp circleProjection) (Set.range circleInclusion) := {
  toContinuousMap := ⟨fun p => radialMotion p.1 p.2, continuous_radialMotion⟩
  map_zero_left := by
    intro x
    apply Subtype.ext
    change radialScale 0 x • (x : Plane) = (x : Plane)
    simp [radialScale]
  map_one_left := by
    intro x
    apply Subtype.ext
    change radialScale 1 x • (x : Plane) = ‖(x : Plane)‖⁻¹ • (x : Plane)
    simp [radialScale]
  prop' := by
    rintro t _ ⟨x, rfl⟩
    apply Subtype.ext
    change radialScale t (circleInclusion x) • (x : Plane) = (x : Plane)
    have hx : ‖(circleInclusion x : Plane)‖ = 1 := circle_norm x
    simp [radialScale, hx] }

/-- The standard radial maps give a homotopy equivalence of the punctured plane and the circle. -/
def planeCircleEquivalence : ContinuousMap.HomotopyEquiv PuncturedPlane UnitCircle where
  toFun := circleProjection
  invFun := circleInclusion
  left_inv := ⟨circleDeformation.toHomotopy.symm⟩
  right_inv := by rw [circleProjection_inclusion]

/-- The punctured plane and the unit circle have isomorphic integer singular homology in all degrees. -/
def planeCircleHomologyIso (n : ℕ) :
    (chains (TopCat.of PuncturedPlane)).homology n ≅ (chains (TopCat.of UnitCircle)).homology n :=
  homologyIsoOfEquivalence planeCircleEquivalence n

end

end MathLibrary.AlgebraicTopology.SingularHomologyExamples
