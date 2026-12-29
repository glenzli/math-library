import MathLibrary.GeometricMeasureTheory.ObliqueSquareSections.ObliqueSquareSectionGeometry
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Metric Set WithLp
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

private abbrev SquarePlane := EuclideanSpace ℝ (Fin 2)

/-- The genuine pushforward of planar volume restricted to the closed unit square. -/
noncomputable def obliqueSquarePushforward : Measure ℝ :=
  Measure.map obliqueSquareHeight ((volume : Measure SquarePlane).restrict (euclideanUnitCube 2))

private def squareCoordinates (p : ℝ × ℝ) : SquarePlane := toLp 2 ![p.1, p.2]

private theorem measurePreserving_squareCoordinates : MeasurePreserving squareCoordinates := by
  let split : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have h : squareCoordinates = (toLp 2 : (Fin 2 → ℝ) → SquarePlane) ∘ split.symm := by
    funext p
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  rw [h]
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private theorem volumePreserving_obliqueShear :
    MeasurePreserving (fun p : ℝ × ℝ => (p.1, 2 * p.1 + p.2)) := by
  have hMeas : Measurable (fun p : ℝ × ℝ => (p.1, 2 * p.1 + p.2)) := by fun_prop
  refine ⟨hMeas, ?_⟩
  ext S hS
  rw [Measure.map_apply hMeas hS]
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) ((fun p : ℝ × ℝ => (p.1, 2 * p.1 + p.2)) ⁻¹' S) =
    ((volume : Measure ℝ).prod (volume : Measure ℝ)) S
  rw [Measure.prod_apply (hMeas hS), Measure.prod_apply hS]
  apply lintegral_congr
  intro x
  change volume ((fun y : ℝ => 2 * x + y) ⁻¹' (Prod.mk x ⁻¹' S)) = volume (Prod.mk x ⁻¹' S)
  exact (measurePreserving_add_left (volume : Measure ℝ) (2 * x)).measure_preimage
    (hS.preimage measurable_prodMk_left).nullMeasurableSet

private theorem volumePreserving_obliqueHeightCoordinates :
    MeasurePreserving (fun p : ℝ × ℝ => (2 * p.1 + p.2, p.1)) :=
  (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).comp
    volumePreserving_obliqueShear

private def obliqueHeightWindow (S : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ S ∧ p.2 ∈ Icc (obliqueSectionLower p.1) (obliqueSectionUpper p.1)}

private theorem measurableSet_obliqueHeightWindow {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (obliqueHeightWindow S) := by
  have hLower : Continuous obliqueSectionLower := by unfold obliqueSectionLower; fun_prop
  have hUpper : Continuous obliqueSectionUpper := by unfold obliqueSectionUpper; fun_prop
  exact (measurable_fst hS).inter ((measurableSet_le (hLower.measurable.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hUpper.measurable.comp measurable_fst)))

private theorem measurableSet_obliqueUnitCube : MeasurableSet (euclideanUnitCube 2) := by
  have hCube : euclideanUnitCube 2 =
      (fun p : SquarePlane => p 0) ⁻¹' Icc 0 1 ∩ (fun p : SquarePlane => p 1) ⁻¹' Icc 0 1 :=
    Set.ext mem_obliqueUnitSquare_iff
  rw [hCube]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable) measurableSet_Icc).inter
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable) measurableSet_Icc)

private theorem obliqueHeightWindow_preimage (S : Set ℝ) :
    (fun p : ℝ × ℝ => (2 * p.1 + p.2, p.1)) ⁻¹' obliqueHeightWindow S =
      squareCoordinates ⁻¹' (obliqueSquareHeight ⁻¹' S ∩ euclideanUnitCube 2) := by
  ext p
  obtain ⟨x, y⟩ := p
  change (2 * x + y ∈ S ∧ x ∈ Icc (obliqueSectionLower (2 * x + y)) (obliqueSectionUpper (2 * x + y))) ↔
    (2 * x + y ∈ S ∧ squareCoordinates (x, y) ∈ euclideanUnitCube 2)
  rw [mem_obliqueUnitSquare_iff]
  change (_ ∧ _) ↔ (_ ∧ (x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1))
  simp only [mem_Icc, obliqueSectionLower, obliqueSectionUpper, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨ht, ⟨hx0, hy1⟩, hx1, hy0⟩
    exact ⟨ht, ⟨hx0, hx1⟩, by linarith, by linarith⟩
  · rintro ⟨ht, ⟨hx0, hx1⟩, hy0, hy1⟩
    exact ⟨ht, ⟨hx0, by linarith⟩, hx1, by linarith⟩

/-- The square-volume pushforward has the stated density as a Borel measure on the whole real line.

Math Workspace anchor: h-d97a8b14b41d4b7a
-/
theorem obliqueSquarePushforward_eq_withDensity :
    obliqueSquarePushforward = (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (obliqueSquareDensity t)) := by
  ext S hS
  have hHeight := continuous_obliqueSquareHeight.measurable
  have hSquare := (hHeight hS).inter measurableSet_obliqueUnitCube
  rw [obliqueSquarePushforward, Measure.map_apply hHeight hS, Measure.restrict_apply (hHeight hS),
    withDensity_apply _ hS]
  calc
    volume (obliqueSquareHeight ⁻¹' S ∩ euclideanUnitCube 2) =
        volume (squareCoordinates ⁻¹' (obliqueSquareHeight ⁻¹' S ∩ euclideanUnitCube 2)) :=
      (measurePreserving_squareCoordinates.measure_preimage hSquare.nullMeasurableSet).symm
    _ = volume (obliqueHeightWindow S) := by
      rw [← obliqueHeightWindow_preimage]
      exact volumePreserving_obliqueHeightCoordinates.measure_preimage
        (measurableSet_obliqueHeightWindow hS).nullMeasurableSet
    _ = ∫⁻ t, volume (Prod.mk t ⁻¹' obliqueHeightWindow S) :=
      Measure.prod_apply (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (measurableSet_obliqueHeightWindow hS)
    _ = ∫⁻ t, S.indicator (fun t => ENNReal.ofReal (obliqueSquareDensity t)) t := by
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ S
      · have hSection : Prod.mk t ⁻¹' obliqueHeightWindow S = Icc (obliqueSectionLower t) (obliqueSectionUpper t) := by
          ext x
          change (t ∈ S ∧ x ∈ Icc (obliqueSectionLower t) (obliqueSectionUpper t)) ↔ _
          simp only [ht, true_and]
        rw [hSection, Real.volume_Icc, indicator_of_mem ht, obliqueSquareDensity,
          ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le _)]
      · have hSection : Prod.mk t ⁻¹' obliqueHeightWindow S = ∅ := by
          ext x
          change (t ∈ S ∧ x ∈ Icc (obliqueSectionLower t) (obliqueSectionUpper t)) ↔ x ∈ (∅ : Set ℝ)
          simp only [ht, false_and, mem_empty_iff_false]
        rw [hSection, measure_empty, indicator_of_notMem ht]
    _ = _ := lintegral_indicator hS _

/-- The genuine pushforward of the uniform square distribution has total mass one.

Math Workspace anchor: h-45c3cad2e3a35f07
-/
theorem obliqueSquarePushforward_univ : obliqueSquarePushforward univ = 1 := by
  rw [obliqueSquarePushforward, Measure.map_apply continuous_obliqueSquareHeight.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, euclideanUnitCube_volume]

end MathLibrary.GeometricMeasureTheory
