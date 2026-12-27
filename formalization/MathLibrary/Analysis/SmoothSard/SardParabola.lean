import MathLibrary.Analysis.SmoothSard.SardSquareFold
import MathLibrary.Analysis.SmoothSard.SardLowerDimensionalImage
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

namespace MathLibrary.Analysis

open MeasureTheory Set

/-- The parabola as a curve with values in the Euclidean plane. -/
noncomputable def sardParabola (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  sardPlaneCoordinates.symm (t, t ^ 2)

theorem sardParabola_coordinates (t : ℝ) :
    sardPlaneCoordinates (sardParabola t) = (t, t ^ 2) :=
  sardPlaneCoordinates.apply_symm_apply _

theorem hasDerivAt_sardParabola (t : ℝ) :
    HasDerivAt sardParabola (sardPlaneCoordinates.symm (1, 2 * t)) t := by
  have hSquare : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  exact sardPlaneCoordinates.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' (x := t)).prodMk hSquare)

theorem fderiv_sardParabola_coordinates (t h : ℝ) :
    sardPlaneCoordinates (fderiv ℝ sardParabola t h) = (h, 2 * t * h) := by
  rw [fderiv_eq_smul_deriv, (hasDerivAt_sardParabola t).deriv, map_smul,
    sardPlaneCoordinates.apply_symm_apply]
  change (h * 1, h * (2 * t)) = _
  rw [mul_one, mul_comm h]

/-- Math Workspace anchor: h-4a13d6e775852890
-/
theorem finrank_range_fderiv_sardParabola (t : ℝ) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ sardParabola t).toLinearMap) = 1 := by
  have hInj : Function.Injective (fderiv ℝ sardParabola t).toLinearMap := by
    intro h k hEqual
    change fderiv ℝ sardParabola t h = fderiv ℝ sardParabola t k at hEqual
    have hCoords := congrArg sardPlaneCoordinates hEqual
    rw [fderiv_sardParabola_coordinates, fderiv_sardParabola_coordinates] at hCoords
    exact congrArg Prod.fst hCoords
  rw [LinearMap.finrank_range_of_inj hInj, Module.finrank_self]

/-- The derivative has rank one in a target of dimension two, so every point
of the given open interval is critical.

Math Workspace anchor: h-4a13d6e775852890
-/
theorem sardParabola_criticalSet_on_open_interval :
    {t ∈ Ioo (-1 : ℝ) 1 | ¬ Function.Surjective (fderiv ℝ sardParabola t)} = Ioo (-1 : ℝ) 1 := by
  refine Subset.antisymm (fun _ ht => ht.1) ?_
  intro t ht
  refine ⟨ht, ?_⟩
  intro hOnto
  have hRange : LinearMap.range (fderiv ℝ sardParabola t).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hOnto
  have hRank := finrank_range_fderiv_sardParabola t
  rw [hRange, finrank_top, finrank_euclideanSpace_fin] at hRank
  norm_num at hRank

theorem norm_deriv_sardParabola_le {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ‖deriv sardParabola t‖ ≤ Real.sqrt 5 := by
  have hCoords := sardPlaneCoordinates.apply_symm_apply (1, 2 * t)
  have hFirst := congrArg Prod.fst hCoords
  have hSecond := congrArg Prod.snd hCoords
  change (sardPlaneCoordinates.symm (1, 2 * t)) 0 = 1 at hFirst
  change (sardPlaneCoordinates.symm (1, 2 * t)) 1 = 2 * t at hSecond
  rw [(hasDerivAt_sardParabola t).deriv, EuclideanSpace.norm_eq, Fin.sum_univ_two, hFirst, hSecond]
  simp only [Real.norm_eq_abs, sq_abs, one_pow]
  apply Real.sqrt_le_sqrt
  have hLeft : 0 < 1 + t := by linarith [ht.1]
  have hRight : 0 < 1 - t := sub_pos.mpr ht.2
  nlinarith [mul_pos hLeft hRight]

theorem lipschitzOnWith_sardParabola :
    LipschitzOnWith ⟨Real.sqrt 5, Real.sqrt_nonneg _⟩ sardParabola (Ioo (-1 : ℝ) 1) :=
  (convex_Ioo (-1 : ℝ) 1).lipschitzOnWith_of_nnnorm_deriv_le
    (fun t _ => (hasDerivAt_sardParabola t).differentiableAt)
    (fun _ ht => norm_deriv_sardParabola_le ht)

/-- The image of the actual open curve interval is null for Euclidean planar volume.

Math Workspace anchor: h-4a13d6e775852890
-/
theorem volume_sardParabola_image_open_interval :
    volume (sardParabola '' Ioo (-1 : ℝ) 1) = 0 := by
  let coordinate : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let U := coordinate ⁻¹' Ioo (-1 : ℝ) 1
  have hLip := lipschitzOnWith_sardParabola.comp coordinate.lipschitz.lipschitzOnWith
    (show MapsTo coordinate U (Ioo (-1 : ℝ) 1) from fun _ hx => hx)
  have hNull : volume ((sardParabola ∘ coordinate) '' U) = 0 :=
    volume_image_eq_zero_of_locallyLipschitzOn_of_dim_lt (by decide : (1 : ℕ) < 2)
      (fun _ _ => ⟨_, U, self_mem_nhdsWithin, hLip⟩)
  have hImage : (sardParabola ∘ coordinate) '' U = sardParabola '' Ioo (-1 : ℝ) 1 := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨coordinate x, hx, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      let x := EuclideanSpace.single (0 : Fin 1) t
      have hx : coordinate x = t := by
        change (EuclideanSpace.single (0 : Fin 1) t) 0 = t
        simp [EuclideanSpace.single]
      refine ⟨x, ?_, congrArg sardParabola hx⟩
      change coordinate x ∈ Ioo (-1 : ℝ) 1
      rwa [hx]
  rwa [hImage] at hNull

end MathLibrary.Analysis
