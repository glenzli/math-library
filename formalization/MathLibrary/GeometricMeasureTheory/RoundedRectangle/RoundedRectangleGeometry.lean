import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

open Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual Cartesian point in the Euclidean plane. -/
def rectangle_point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] theorem rectangle_point_zero (x y : ℝ) : rectangle_point x y 0 = x := rfl
@[simp] theorem rectangle_point_one (x y : ℝ) : rectangle_point x y 1 = y := rfl

/-- The open rectangle with opposite corners at the origin and at (a,b). -/
def rounded_open_rectangle (a b : ℝ) : Set Plane :=
  {x | x 0 ∈ Ioo 0 a ∧ x 1 ∈ Ioo 0 b}

/-- The actual open metric disc restricted to one of its strict
coordinate quadrants at the centre. -/
def open_ball_quarter (c : Plane) (right above : Bool) (ρ : ℝ) : Set Plane :=
  Metric.ball c ρ ∩ {x |
    (if right then c 0 < x 0 else x 0 < c 0) ∧ (if above then c 1 < x 1 else x 1 < c 1)}

end MathLibrary.GeometricMeasureTheory
