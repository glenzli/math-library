import MathLibrary.GeometricMeasureTheory.HemisphereArea.HemisphereGraphProfile
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Metric Set
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Ambient" => EuclideanSpace ℝ (Fin 3)

private noncomputable abbrev splitCoordinates :
    Ambient ≃L[ℝ] Plane × EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.finAddEquivProd (n := 2) (m := 1)

private theorem hemisphere_norm_sq (z : Ambient) :
    ‖z‖^2 = ‖(splitCoordinates z).1‖^2 + ((splitCoordinates z).2 0)^2 := by
  let e : Ambient ≃ₗᵢ[ℝ] WithLp 2 (Plane × EuclideanSpace ℝ (Fin 1)) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 2 ⊕ Fin 1 => ℝ))
  have hLast : ‖(e z).snd‖^2 = ((e z).snd 0)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  change ‖z‖^2 = ‖(e z).fst‖^2 + ((e z).snd 0)^2
  rw [← hLast, ← WithLp.prod_norm_sq_eq_of_L2, e.norm_map]

private theorem scalarGraph_coordinates_eq {u : Plane → ℝ} {x : Plane} {z : Ambient}
    (hx : (splitCoordinates z).1 = x) (hz : (splitCoordinates z).2 0 = u x) :
    scalarEuclideanGraph u x = z := by
  apply splitCoordinates.injective
  apply Prod.ext
  · rw [scalarEuclideanGraph, euclideanGraph_coordinates, hx]
  · apply PiLp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [scalarEuclideanGraph_height, hz]

private theorem scalarGraph_norm_sq (u : Plane → ℝ) (x : Plane) :
    ‖scalarEuclideanGraph u x‖^2 = ‖x‖^2 + (u x)^2 := by
  rw [hemisphere_norm_sq, scalarEuclideanGraph_height]
  conv_lhs =>
    congr
    · rw [scalarEuclideanGraph, euclideanGraph_coordinates]

/-- The actual closed upper hemisphere in three-dimensional Euclidean space.

Math Workspace anchor: h-457ba871783f57ca
-/
def closedUpperHemisphere (R : ℝ) : Set Ambient :=
  {z | ‖z‖ = R ∧ 0 ≤ (splitCoordinates z).2 0}

/-- The closed upper hemisphere is the graph over the open disk together
with its actual equator, the radius-R circle in the height-zero plane.

Math Workspace anchor: h-457ba871783f57ca
-/
theorem closedUpperHemisphere_eq_graph_union_equator {R : ℝ} (hR : 0 < R) :
    closedUpperHemisphere R = scalarEuclideanGraph (hemisphereHeight R) '' ball (0 : Plane) R ∪
      scalarEuclideanGraph (fun _ => 0) '' sphere (0 : Plane) R := by
  ext z
  constructor
  · intro hz
    rcases hz with ⟨hNorm, hHeight⟩
    let x : Plane := (splitCoordinates z).1
    let t : ℝ := (splitCoordinates z).2 0
    have hS : R^2 = ‖x‖^2 + t^2 := by simpa only [hNorm] using hemisphere_norm_sq z
    have hHeight' : 0 ≤ t := hHeight
    have hBound : ‖x‖ ≤ R := (sq_le_sq₀ (norm_nonneg x) hR.le).mp
      (by nlinarith only [hS, sq_nonneg t])
    rcases hBound.lt_or_eq with hx | hx
    · left
      refine ⟨x, by rwa [mem_ball, dist_zero_right], scalarGraph_coordinates_eq rfl ?_⟩
      have ht : R^2 - ‖x‖^2 = t^2 := by linarith only [hS]
      rw [hemisphereHeight, ht, Real.sqrt_sq hHeight']
    · right
      refine ⟨x, by rwa [mem_sphere, dist_zero_right], scalarGraph_coordinates_eq rfl ?_⟩
      rw [hx] at hS
      change t = 0
      exact sq_eq_zero_iff.mp (by linarith only [hS])
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hLess : ‖x‖ < R := by rwa [mem_ball, dist_zero_right] at hx
      have hRad : 0 ≤ R^2 - ‖x‖^2 := sub_nonneg.2
        ((sq_le_sq₀ (norm_nonneg x) hR.le).mpr hLess.le)
      constructor
      · apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
        rw [scalarGraph_norm_sq, hemisphereHeight, Real.sq_sqrt hRad]
        ring
      · rw [scalarEuclideanGraph_height]
        exact Real.sqrt_nonneg _
    · have hEq : ‖x‖ = R := by rwa [mem_sphere, dist_zero_right] at hx
      constructor
      · apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
        simp [scalarGraph_norm_sq, hEq]
      · rw [scalarEuclideanGraph_height]

/-- The height-zero equator has zero normalized two-dimensional area.

Math Workspace anchor: h-61377aa154e198ca
-/
theorem hemisphereEquator_area_zero (R : ℝ) :
    normalizedHausdorffMeasure 2
      (scalarEuclideanGraph (fun _ => 0) '' sphere (0 : Plane) R) = 0 := by
  let A : Plane →L[ℝ] EuclideanSpace ℝ (Fin 1) := 0
  have hFlat : scalarEuclideanGraph (fun _ : Plane => 0) = euclideanGraphDifferential A := by
    funext x
    simp [A, scalarEuclideanGraph, euclideanGraph, euclideanGraphDifferential, Function.comp_apply]
  rw [hFlat, (normalizedHausdorffMeasure_image_linear_full_rank _
    (euclideanGraphDifferential_injective A) _).2, Measure.addHaar_sphere, mul_zero]

end MathLibrary.GeometricMeasureTheory
