import MathLibrary.Analysis.SmoothSard.SardParabola
import MathLibrary.Analysis.SmoothSard.SardLowerDimensionalImage
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace MathLibrary.Analysis

open MeasureTheory Set

/-- The equation `x = b₁`, `x² = b₂`, as one Euclidean vector equation. -/
noncomputable def parametricParabola (p : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  sardParabola p.1 - p.2

theorem parametricParabola_coordinates (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    sardPlaneCoordinates (parametricParabola p) = (p.1 - p.2 0, p.1 ^ 2 - p.2 1) := by
  rw [parametricParabola, map_sub, sardParabola_coordinates, sardPlaneCoordinates_apply]
  rfl

theorem parametricParabola_eq_zero_iff (x : ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    parametricParabola (x, b) = 0 ↔ x = b 0 ∧ x ^ 2 = b 1 := by
  change sardParabola x - b = 0 ↔ _
  rw [sub_eq_zero, ← sardPlaneCoordinates.injective.eq_iff, sardParabola_coordinates,
    sardPlaneCoordinates_apply, Prod.mk.injEq]

theorem fderiv_parametricParabola_apply (p v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ parametricParabola p v = fderiv ℝ sardParabola p.1 v.1 - v.2 := by
  let fst := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))
  let snd := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))
  have hParabola := (hasDerivAt_sardParabola p.1).differentiableAt.hasFDerivAt
  have hTotal : HasFDerivAt parametricParabola ((fderiv ℝ sardParabola p.1).comp fst - snd) p :=
    (hParabola.comp p fst.hasFDerivAt).sub snd.hasFDerivAt
  rw [hTotal.fderiv]
  rfl

/-- A pure parameter direction is sent to its negative by the total derivative. -/
theorem fderiv_parametricParabola_parameter (p : ℝ × EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ parametricParabola p (0, w) = -w := by
  simp [fderiv_parametricParabola_apply]

/-- Math Workspace anchor: h-6cbe5a90a0f922db
-/
theorem surjective_fderiv_parametricParabola (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    Function.Surjective (fderiv ℝ parametricParabola p) := by
  intro w
  exact ⟨(0, -w), by simp [fderiv_parametricParabola_parameter]⟩

theorem fderiv_parametricParabola_section (b : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    fderiv ℝ (fun t => parametricParabola (t, b)) x = fderiv ℝ sardParabola x := by
  have h := (hasDerivAt_sardParabola x).hasFDerivAt
  exact (h.sub_const b).fderiv.trans h.fderiv.symm

theorem parametricParabola_section_not_surjective (b : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    ¬ Function.Surjective (fderiv ℝ (fun t => parametricParabola (t, b)) x) := by
  rw [fderiv_parametricParabola_section]
  intro hOnto
  have hRange : LinearMap.range (fderiv ℝ sardParabola x).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hOnto
  have hRank := finrank_range_fderiv_sardParabola x
  rw [hRange, finrank_top, finrank_euclideanSpace_fin] at hRank
  norm_num at hRank

/-- Math Workspace anchor: h-6cbe5a90a0f922db
-/
theorem parametricParabola_solvable_parameters :
    {b | ∃ x : ℝ, parametricParabola (x, b) = 0} =
      {b : EuclideanSpace ℝ (Fin 2) | b 1 = (b 0) ^ 2} := by
  ext b
  simp only [mem_setOf_eq, parametricParabola_eq_zero_iff]
  refine ⟨?_, fun hb => ⟨b 0, rfl, hb.symm⟩⟩
  rintro ⟨x, hx, hSquare⟩
  simpa only [hx] using hSquare.symm

theorem parametricParabola_exceptional_eq_solvable_parameters :
    {b | ∃ x : ℝ, parametricParabola (x, b) = 0 ∧
      ¬ Function.Surjective (fderiv ℝ (fun t => parametricParabola (t, b)) x)} =
      {b | ∃ x : ℝ, parametricParabola (x, b) = 0} := by
  ext b
  simp [parametricParabola_section_not_surjective]

theorem volume_parametricParabola_solvable_parameters :
    volume {b | ∃ x : ℝ, parametricParabola (x, b) = 0} = 0 := by
  have hRange : {b | ∃ x : ℝ, parametricParabola (x, b) = 0} = range sardParabola := by
    ext b
    simp only [mem_setOf_eq, parametricParabola, sub_eq_zero, mem_range]
  let coordinate : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hCoordinate : range coordinate = univ := range_eq_univ.mpr (fun t => by
    refine ⟨EuclideanSpace.single (0 : Fin 1) t, ?_⟩
    change (EuclideanSpace.single (0 : Fin 1) t) 0 = t
    simp [EuclideanSpace.single])
  have hPolynomial : ContDiff ℝ 1 (fun t : ℝ => (t, t ^ 2)) :=
    contDiff_id.prodMk (contDiff_id.pow 2)
  have hSmooth : ContDiff ℝ 1 sardParabola :=
    sardPlaneCoordinates.symm.toContinuousLinearMap.contDiff.comp hPolynomial
  have hNull : volume ((sardParabola ∘ coordinate) '' (univ : Set (EuclideanSpace ℝ (Fin 1)))) = 0 :=
    volume_image_eq_zero_of_contDiffOn_one_of_dim_lt (by decide : (1 : ℕ) < 2) isOpen_univ
      (hSmooth.comp coordinate.contDiff).contDiffOn
  rw [image_univ, range_comp, hCoordinate, image_univ] at hNull
  rwa [hRange]

/-- Math Workspace anchor: h-6cbe5a90a0f922db
-/
theorem ae_parametricParabola_no_solution :
    ∀ᵐ b ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), ¬ ∃ x : ℝ, parametricParabola (x, b) = 0 := by
  rw [ae_iff]
  simpa only [not_not] using volume_parametricParabola_solvable_parameters

end MathLibrary.Analysis
