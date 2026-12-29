import MathLibrary.MathematicalRelativity.Rapidity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Prod

/-! # Perpendicular boosts in two spatial dimensions -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

/-- A time coordinate and two spatial coordinates, represented as `((T, x), y)`.
Math Workspace anchor: h-d9cc2f7703273658 -/
abbrev MinkowskiSpace21 := MinkowskiPlane × ℝ

/-- The quadratic form with one positive time square and two negative spatial squares.
Math Workspace anchor: h-d9cc2f7703273658 -/
def quadraticForm21 (w : MinkowskiSpace21) : ℝ :=
  quadraticForm w.1 - w.2 ^ 2

private def swapSpatialAxes : MinkowskiSpace21 →ₗ[ℝ] MinkowskiSpace21 where
  toFun w := ((w.1.1, w.2), w.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Apply the existing velocity map along the first spatial axis.
Math Workspace anchor: h-d9cc2f7703273658 -/
def boostAlongX (β : ℝ) : MinkowskiSpace21 →ₗ[ℝ] MinkowskiSpace21 :=
  (velocityMap β).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)

/-- Apply the same velocity map along the second spatial axis.
Math Workspace anchor: h-d9cc2f7703273658 -/
def boostAlongY (β : ℝ) : MinkowskiSpace21 →ₗ[ℝ] MinkowskiSpace21 :=
  swapSpatialAxes.comp ((boostAlongX β).comp swapSpatialAxes)

private theorem boostAlongX_coordinates (β T x y : ℝ) :
    boostAlongX β ((T, x), y) =
      ((velocityFactor β * (T - β * x), velocityFactor β * (x - β * T)), y) := rfl

private theorem boostAlongY_coordinates (β T x y : ℝ) :
    boostAlongY β ((T, x), y) =
      ((velocityFactor β * (T - β * y), x), velocityFactor β * (y - β * T)) := rfl

private theorem swapSpatialAxes_preserves (w : MinkowskiSpace21) :
    quadraticForm21 (swapSpatialAxes w) = quadraticForm21 w := by
  change quadraticForm (w.1.1, w.2) - w.1.2 ^ 2 = quadraticForm w.1 - w.2 ^ 2
  simp only [quadraticForm_apply]
  ring

/-- For a subluminal parameter, the first-axis boost preserves the full quadratic form.
Math Workspace anchor: h-d9cc2f7703273658 -/
theorem boostAlongX_preserves {β : ℝ} (hβ : |β| < 1) (w : MinkowskiSpace21) :
    quadraticForm21 (boostAlongX β w) = quadraticForm21 w := by
  change quadraticForm (velocityMap β w.1) - w.2 ^ 2 = quadraticForm w.1 - w.2 ^ 2
  rw [(velocityMap_preserves β hβ).1]

/-- For a subluminal parameter, the second-axis boost preserves the full quadratic form.
Math Workspace anchor: h-d9cc2f7703273658 -/
theorem boostAlongY_preserves {β : ℝ} (hβ : |β| < 1) (w : MinkowskiSpace21) :
    quadraticForm21 (boostAlongY β w) = quadraticForm21 w := by
  change quadraticForm21 (swapSpatialAxes (boostAlongX β (swapSpatialAxes w))) = _
  rw [swapSpatialAxes_preserves, boostAlongX_preserves hβ, swapSpatialAxes_preserves]

/-- The same two boosts give the two stated coordinate results on the time-axis displacement.
The first spatial coordinates distinguish their linear-map composites.
Math Workspace anchor: h-d9cc2f7703273658 -/
theorem perpendicular_boosts_order {β L : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hL : 0 < L) :
    let G := velocityFactor β
    let w : MinkowskiSpace21 := ((L, 0), 0)
    boostAlongY β (boostAlongX β w) = ((G ^ 2 * L, -(G * β * L)), -(G ^ 2 * β * L)) ∧
    boostAlongX β (boostAlongY β w) = ((G ^ 2 * L, -(G ^ 2 * β * L)), -(G * β * L)) ∧
    boostAlongY β (boostAlongX β w) ≠ boostAlongX β (boostAlongY β w) ∧
    (boostAlongY β).comp (boostAlongX β) ≠ (boostAlongX β).comp (boostAlongY β) := by
  intro G w
  have hβ : |β| < 1 := by rwa [abs_of_pos hβ₀]
  have hRapidity := rapidity_velocity_formula (c := 1) (v := β) (by norm_num) hβ
  have hF : G = Real.cosh (Real.artanh β) := by simpa only [div_one] using hRapidity.2.2.2.1
  have hη : Real.artanh β ≠ 0 := by
    intro ht
    have h := Real.tanh_artanh (abs_lt.mp hβ)
    rw [ht, Real.tanh_zero] at h
    exact hβ₀.ne' h.symm
  have hG : 1 < G := hF ▸ Real.one_lt_cosh.mpr hη
  have hYX : boostAlongY β (boostAlongX β w) = ((G ^ 2 * L, -(G * β * L)), -(G ^ 2 * β * L)) := by
    change boostAlongY β (boostAlongX β ((L, 0), 0)) = _
    rw [boostAlongX_coordinates, boostAlongY_coordinates]
    exact Prod.ext (Prod.ext (by dsimp [G]; ring) (by dsimp [G]; ring)) (by dsimp [G]; ring)
  have hXY : boostAlongX β (boostAlongY β w) = ((G ^ 2 * L, -(G ^ 2 * β * L)), -(G * β * L)) := by
    change boostAlongX β (boostAlongY β ((L, 0), 0)) = _
    rw [boostAlongY_coordinates, boostAlongX_coordinates]
    exact Prod.ext (Prod.ext (by dsimp [G]; ring) (by dsimp [G]; ring)) (by dsimp [G]; ring)
  have hlt : G * β * L < G ^ 2 * β * L := by
    have hpositive : 0 < G * β * L := mul_pos (mul_pos (zero_lt_one.trans hG) hβ₀) hL
    calc
      _ = 1 * (G * β * L) := (one_mul _).symm
      _ < G * (G * β * L) := mul_lt_mul_of_pos_right hG hpositive
      _ = _ := by ring
  have hne : boostAlongY β (boostAlongX β w) ≠ boostAlongX β (boostAlongY β w) := by
    intro he
    rw [hYX, hXY] at he
    have hx : -(G * β * L) = -(G ^ 2 * β * L) := congrArg (fun p : MinkowskiSpace21 => p.1.2) he
    exact (neg_lt_neg hlt).ne hx.symm
  exact ⟨hYX, hXY, hne, fun h => hne (congrArg (fun f : MinkowskiSpace21 →ₗ[ℝ] MinkowskiSpace21 => f w) h)⟩

end

end MathLibrary.MathematicalRelativity
