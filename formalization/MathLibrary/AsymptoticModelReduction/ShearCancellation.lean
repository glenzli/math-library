import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact nonlinear shear loops -/

namespace MathLibrary.AsymptoticModelReduction

variable {R : Type*} [CommRing R]

/-- The horizontal translation by a signed time. -/
def horizontalFlow (t : R) (p : R × R) : R × R := (p.1 + t, p.2)

/-- A vertical shear whose speed stays fixed along its own trajectory. -/
def verticalFlow (f : R → R) (t : R) (p : R × R) : R × R := (p.1, p.2 + t * f p.1)

/-- The four stages `X, Y, -X, -Y` in chronological order. -/
def nonlinearShearCycle (f : R → R) (ε : R) (p : R × R) : R × R :=
  verticalFlow f (-ε) (horizontalFlow (-ε) (verticalFlow f ε (horizontalFlow ε p)))

/-- Each stage is exactly affine in its time, with its prescribed constant velocity. -/
theorem shear_stage_displacement (f : R → R) (s t x y : R) :
    (horizontalFlow t (x, y)).1 - (horizontalFlow s (x, y)).1 = t - s ∧
    (horizontalFlow t (x, y)).2 = y ∧
    (verticalFlow f t (x, y)).1 = x ∧
    (verticalFlow f t (x, y)).2 - (verticalFlow f s (x, y)).2 = (t - s) * f x := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp [horizontalFlow, add_sub_add_left_eq_sub]
  · simp only [verticalFlow]
    ring

theorem nonlinear_shear_cycle_exact (f : R → R) (ε x y : R) :
    nonlinearShearCycle f ε (x, y) = (x, y + ε * (f (x + ε) - f x)) := by
  have hreturn : x + ε + -ε = x := by ring
  apply Prod.ext
  · exact hreturn
  · change y + ε * f (x + ε) + -ε * f (x + ε + -ε) = _
    rw [hreturn]
    ring

/-- The exact displacement for the quadratic vertical field. -/
theorem quadratic_shear_cycle (ε x y : R) :
    nonlinearShearCycle (fun x : R => x ^ 2) ε (x, y) =
      (x, y + (2 * ε ^ 2 * x + ε ^ 3)) := by
  rw [nonlinear_shear_cycle_exact]
  apply congrArg (fun v => (x, v))
  ring

/-- Undo the four stages in their reverse order. -/
def reverseShearCycle (f : R → R) (ε : R) (p : R × R) : R × R :=
  horizontalFlow (-ε) (verticalFlow f (-ε) (horizontalFlow ε (verticalFlow f ε p)))

theorem reverse_shear_cycle_exact (f : R → R) (ε x y : R) :
    reverseShearCycle f ε (x, y) = (x, y - ε * (f (x + ε) - f x)) := by
  apply Prod.ext
  · change x + ε + -ε = x
    ring
  · change y + ε * f x + -ε * f (x + ε) = _
    ring

/-- Perform one loop, translate, undo the loop at the translated point, and translate back. -/
def translatedOppositeCycles (f : R → R) (ε : R) (p : R × R) : R × R :=
  horizontalFlow (-ε) (reverseShearCycle f ε (horizontalFlow ε (nonlinearShearCycle f ε p)))

theorem translated_opposite_cycles_exact (f : R → R) (ε x y : R) :
    translatedOppositeCycles f ε (x, y) =
      (x, y - ε * (f (x + 2 * ε) - 2 * f (x + ε) + f x)) := by
  unfold translatedOppositeCycles
  rw [nonlinear_shear_cycle_exact]
  change horizontalFlow (-ε) (reverseShearCycle f ε
    (x + ε, y + ε * (f (x + ε) - f x))) = _
  rw [reverse_shear_cycle_exact, show x + ε + ε = x + 2 * ε by ring]
  apply Prod.ext
  · change x + ε + -ε = x
    ring
  · change y + ε * (f (x + ε) - f x) - ε * (f (x + 2 * ε) - f (x + ε)) = _
    ring

theorem quadratic_opposite_cycles (ε x y : R) :
    translatedOppositeCycles (fun x : R => x ^ 2) ε (x, y) = (x, y - 2 * ε ^ 3) := by
  rw [translated_opposite_cycles_exact]
  apply congrArg (fun v => (x, v))
  ring

/-- Accumulate the endpoint and the signed area term for an axis-aligned control path.
On each vertical segment, its starting horizontal coordinate is constant. -/
def axisAlignedPath (start : R × R) : List (R × R) → (R × R) × R
  | [] => (start, 0)
  | step :: rest =>
    let result := axisAlignedPath (start.1 + step.1, start.2 + step.2) rest
    (result.1, start.1 * step.2 + result.2)

/-- The two loops have opposite signed areas, and the horizontal translations add none. -/
theorem opposite_cycles_control_path :
    axisAlignedPath ((0, 0) : R × R)
      [(1, 0), (0, 1), (-1, 0), (0, -1), (1, 0),
        (0, 1), (1, 0), (0, -1), (-1, 0), (-1, 0)] = ((0, 0), 0) := by
  norm_num [axisAlignedPath]

/-- Math Workspace anchor: h-5ca7ea329a103cbc

The closed control path has zero signed area but the quadratic shear
produces a nonzero cubic displacement at every nonzero step size. -/
theorem zero_area_quadratic_displacement [NoZeroDivisors R] [CharZero R]
    {ε : R} (hε : ε ≠ 0) (x y : R) :
    axisAlignedPath ((0, 0) : R × R)
      [(1, 0), (0, 1), (-1, 0), (0, -1), (1, 0),
        (0, 1), (1, 0), (0, -1), (-1, 0), (-1, 0)] = ((0, 0), 0) ∧
    translatedOppositeCycles (fun x : R => x ^ 2) ε (x, y) = (x, y - 2 * ε ^ 3) ∧
    (translatedOppositeCycles (fun x : R => x ^ 2) ε (x, y)).2 ≠ y := by
  refine ⟨opposite_cycles_control_path, quadratic_opposite_cycles ε x y, ?_⟩
  rw [quadratic_opposite_cycles]
  change y - 2 * ε ^ 3 ≠ y
  intro heq
  exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hε)) (sub_eq_self.mp heq)

end MathLibrary.AsymptoticModelReduction
