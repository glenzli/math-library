import MathLibrary.GeometricMeasureTheory.MassDistribution.CantorDimension
import MathLibrary.GeometricMeasureTheory.RieszProjection.PlanarScalarProjection
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

open Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The true Euclidean point with the given ordered coordinate pair. -/
def euclideanPlaneOfPair (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1,p.2]

theorem continuous_euclideanPlaneOfPair : Continuous euclideanPlaneOfPair := by
  have h : Continuous (fun p : ℝ × ℝ => ![p.1,p.2]) := continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h

theorem euclideanPlaneOfPair_coordinates (w : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlaneOfPair (w 0,w 1) = w := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- The actual Cartesian product of the middle-thirds Cantor set with itself,
with the Euclidean norm on the plane.

Math Workspace anchor: h-13dd066e1e3c4165
-/
def cantorSquare : Set (EuclideanSpace ℝ (Fin 2)) := {w | w 0 ∈ cantorSet ∧ w 1 ∈ cantorSet}

theorem cantorSquare_eq_image :
    cantorSquare = euclideanPlaneOfPair '' (cantorSet ×ˢ cantorSet) := by
  ext w
  constructor
  · intro hw
    exact ⟨(w 0,w 1), hw, euclideanPlaneOfPair_coordinates w⟩
  · rintro ⟨⟨x,y⟩, h, rfl⟩
    exact h

theorem cantorSquare_isCompact : IsCompact cantorSquare := by
  rw [cantorSquare_eq_image]
  exact (isCompact_cantorSet.prod isCompact_cantorSet).image continuous_euclideanPlaneOfPair

/-- The exact exponent inequalities that distinguish the coordinate directions
from a typical projection of the product.

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem cantorSquare_exponent_comparisons :
    cantorCriticalExponent < 1 ∧ 1 < 2 * cantorCriticalExponent := by
  have h₁ : (3 : ℝ)^cantorCriticalExponent < (3 : ℝ)^(1 : ℝ) := by
    rw [three_rpow_cantor_critical_exponent, Real.rpow_one]
    norm_num
  have h₂ : (3 : ℝ)^(1 : ℝ) < (3 : ℝ)^(2 * cantorCriticalExponent) := by
    rw [Real.rpow_one, two_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      three_rpow_cantor_critical_exponent]
    norm_num
  exact ⟨(Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mp h₁,
    (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mp h₂⟩

/-- Each coordinate direction has exactly the middle-thirds Cantor set as its
scalar image under the true Euclidean projection.

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem cantorSquare_axis_projections :
    planeScalarProjection 0 '' cantorSquare = cantorSet ∧
      planeScalarProjection (Real.pi/2) '' cantorSquare = cantorSet := by
  have h₀ : planeScalarProjection 0 = fun w : EuclideanSpace ℝ (Fin 2) => w 0 := by
    funext w
    rw [planeScalarProjection_eq_coordinates]
    simp
  have h₁ : planeScalarProjection (Real.pi/2) = fun w : EuclideanSpace ℝ (Fin 2) => w 1 := by
    funext w
    rw [planeScalarProjection_eq_coordinates]
    simp
  rw [h₀,h₁]
  constructor
  · apply Subset.antisymm
    · rintro z ⟨w, hw, rfl⟩
      exact hw.1
    · intro z hz
      exact ⟨euclideanPlaneOfPair (z,0), ⟨hz,zero_mem_cantorSet⟩, rfl⟩
  · apply Subset.antisymm
    · rintro z ⟨w, hw, rfl⟩
      exact hw.2
    · intro z hz
      exact ⟨euclideanPlaneOfPair (0,z), ⟨zero_mem_cantorSet,hz⟩, rfl⟩

/-- Both coordinate projections have the Cantor dimension strictly below one.

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem cantorSquare_axis_dimensions :
    dimH (planeScalarProjection 0 '' cantorSquare) = ENNReal.ofReal cantorCriticalExponent ∧
      dimH (planeScalarProjection (Real.pi/2) '' cantorSquare) = ENNReal.ofReal cantorCriticalExponent ∧
      ENNReal.ofReal cantorCriticalExponent < 1 := by
  have hDim : dimH cantorSet = ENNReal.ofReal cantorCriticalExponent :=
    cantor_critical_measure_bounds_and_dimension.2.2
  rw [cantorSquare_axis_projections.1, cantorSquare_axis_projections.2, hDim]
  exact ⟨rfl,rfl,by simpa only [ENNReal.ofReal_one] using
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr cantorSquare_exponent_comparisons.1⟩

end MathLibrary.GeometricMeasureTheory
