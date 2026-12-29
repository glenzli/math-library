import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalLocalAtlas
import MathLibrary.GeometricMeasureTheory.NormalTubeDilation.NormalTubeDilation

/-! # The tangent shape operator of an embedded normal chart -/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "E[" m "]" => EuclideanSpace ℝ (Fin (m + 1))

variable {m : ℕ} {M : Set (E[m])} {ν : M → E[m]} {x : M}

/-- An embedded short normal chart provides the actual ambient patch,
tangent derivative, and differentiable local unit normal of a tube chart. -/
def ShortNormalEmbeddedChart.toTubeSurfaceChart (c : ShortNormalEmbeddedChart m M ν x)
    (hν : Continuous ν) (hunit : ∀ y, ‖ν y‖ = 1) : TubeSurfaceChart m ν x where
  param := c.position
  atParam := c.center
  centered := congrArg Subtype.val c.center_eq
  regular := c.regular
  smooth := c.smooth
  patch := by
    obtain ⟨V, hV, hTarget⟩ :=
      (isOpen_induced_iff (f := (Subtype.val : M → E[m]))).mp c.coordinates.open_target
    have hxTarget : x ∈ c.coordinates.target :=
      (congrArg (fun y : M => y ∈ c.coordinates.target) c.center_eq).mp
        (c.coordinates.map_source c.center_mem)
    have hxV : (x : E[m]) ∈ V := by
      change x ∈ (Subtype.val : M → E[m]) ⁻¹' V
      rwa [hTarget]
    refine ⟨c.coordinates.source, V, c.coordinates.open_source, c.center_mem, hV, hxV, ?_, ?_⟩
    · exact fun _ hu _ hv huv => c.coordinates.injOn hu hv (Subtype.ext huv)
    · ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨(c.coordinates u).property, ?_⟩
        change c.coordinates u ∈ (Subtype.val : M → E[m]) ⁻¹' V
        rw [hTarget]
        exact c.coordinates.map_source hu
      · rintro ⟨hyM, hyV⟩
        let z : M := ⟨y, hyM⟩
        have hz : z ∈ c.coordinates.target := by
          rw [← hTarget]
          exact hyV
        exact ⟨c.coordinates.symm z, c.coordinates.map_target hz,
          congrArg Subtype.val (c.coordinates.right_inv hz)⟩
  normalAlong := c.normal
  normalDiff := (c.normal_contDiffAt hν hunit).differentiableAt one_ne_zero
  agrees := Eventually.of_forall fun u => ⟨(c.coordinates u).property, rfl⟩
  normalOrthogonal := c.orthogonal

/-- The derivative of the normal on the actual range of the position
derivative. The sign convention is the derivative of the given normal. -/
def ShortNormalEmbeddedChart.shape (c : ShortNormalEmbeddedChart m M ν x)
    (hν : Continuous ν) (hunit : ∀ y, ‖ν y‖ = 1) :
    normalTubeChartTangent c.position c.center →ₗ[ℝ] normalTubeChartTangent c.position c.center :=
  (c.toTubeSurfaceChart hν hunit).shape hunit

theorem ShortNormalEmbeddedChart.shape_compatible (c : ShortNormalEmbeddedChart m M ν x)
    (hν : Continuous ν) (hunit : ∀ y, ‖ν y‖ = 1) :
    NormalTubeChartShapeCompatible c.position c.normal c.center (c.shape hν hunit) :=
  (c.toTubeSurfaceChart hν hunit).shape_compatible hunit

theorem ShortNormalEmbeddedChart.shape_symmetric (c : ShortNormalEmbeddedChart m M ν x)
    (hν : Continuous ν) (hunit : ∀ y, ‖ν y‖ = 1) :
    (c.shape hν hunit).IsSymmetric :=
  (c.toTubeSurfaceChart hν hunit).shape_symmetric hunit

theorem ShortNormalEmbeddedChart.tangent_finrank (c : ShortNormalEmbeddedChart m M ν x)
    (hν : Continuous ν) (hunit : ∀ y, ‖ν y‖ = 1) :
    Module.finrank ℝ (normalTubeChartTangent c.position c.center) = m :=
  (c.toTubeSurfaceChart hν hunit).tangent_finrank

end MathLibrary.GeometricMeasureTheory
