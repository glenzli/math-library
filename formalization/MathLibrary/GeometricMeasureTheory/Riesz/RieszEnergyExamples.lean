import MathLibrary.GeometricMeasureTheory.Riesz.RieszEnergyDimension
import Mathlib.Geometry.Euclidean.Volume.Measure

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The usual length on the closed unit interval is atomless and has infinite
energy at exponent two. Absence of atoms alone does not make the energy finite.

Math Workspace anchor: h-f960e29963f7d917
-/
theorem rieszEnergy_two_unit_interval_length_eq_top :
    NoAtoms (volume.restrict (Icc (0 : ℝ) 1)) ∧ rieszEnergy (volume.restrict (Icc (0 : ℝ) 1)) 2 = ∞ := by
  refine ⟨inferInstance, ?_⟩
  let E := Icc (0 : ℝ) 1
  let μ : Measure ℝ := volume.restrict E
  change rieszEnergy μ 2 = ∞
  have hE : MeasurableSet E := measurableSet_Icc
  have hμE : μ E = 1 := by simp [μ, E, Measure.restrict_apply hE, Real.volume_Icc]
  letI : IsFiniteMeasure μ := ⟨by
    change volume.restrict E univ < ∞
    rw [Measure.restrict_apply_univ]
    simp [E, Real.volume_Icc]⟩
  have hSupport : μ Eᶜ = 0 := by simp [μ, Measure.restrict_apply hE.compl]
  have hNonzero : μ ≠ 0 := by
    intro h
    simp [h] at hμE
  by_contra h
  have hDim := (hausdorffMeasure_pos_and_le_dimH_of_finite_rieszEnergy μ hE hSupport hNonzero
    (by norm_num : (0 : ℝ) < 2) (lt_top_iff_ne_top.mpr h)).2
  have hLe : dimH E ≤ 1 := (dimH_mono (subset_univ E)).trans_eq Real.dimH_univ
  have hImpossible := hDim.trans hLe
  norm_num at hImpossible

end MathLibrary.GeometricMeasureTheory
