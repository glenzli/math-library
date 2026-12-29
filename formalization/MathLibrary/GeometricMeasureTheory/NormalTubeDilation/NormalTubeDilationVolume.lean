import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-! # Metric tube dilation and its ambient Lebesgue volume -/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

namespace MathLibrary.GeometricMeasureTheory

/-- A positive dilation scales every open metric tube. Metric thickening
gives the ordinary distance sublevel set for nonempty sets and handles an
empty center set as well. -/
theorem metric_thickening_pos_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) (ε : ℝ) (M : Set E) :
    Metric.thickening ε (s • M) = s • Metric.thickening (ε / s) M := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, hDist⟩ := Metric.mem_thickening_iff.mp hx
    obtain ⟨y, hy, rfl⟩ := hz
    have hScaled : dist (s⁻¹ • x) y * s < ε := calc
      _ = dist (s • (s⁻¹ • x)) (s • y) := by
        rw [dist_smul₀, Real.norm_of_nonneg hs.le, mul_comm]
      _ = dist x (s • y) := by rw [smul_inv_smul₀ hs.ne']
      _ < ε := hDist
    refine ⟨s⁻¹ • x, Metric.mem_thickening_iff.mpr ⟨y, hy, (lt_div_iff₀ hs).mpr hScaled⟩,
      smul_inv_smul₀ hs.ne' x⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hDist⟩ := Metric.mem_thickening_iff.mp hy
    refine Metric.mem_thickening_iff.mpr ⟨s • z, ⟨z, hz, rfl⟩, ?_⟩
    rw [dist_smul₀, Real.norm_of_nonneg hs.le, mul_comm]
    exact (lt_div_iff₀ hs).mp hDist

/-- The actual ambient Lebesgue measure of the dilated tube scales by the
ambient-dimensional power. The extended-real equality also covers
unbounded sets. -/
theorem euclidean_thickening_pos_smul_volume {d : ℕ} {s : ℝ}
    (hs : 0 < s) (ε : ℝ) (M : Set (EuclideanSpace ℝ (Fin d))) :
    volume (Metric.thickening ε (s • M)) =
      ENNReal.ofReal (s ^ d) * volume (Metric.thickening (ε / s) M) := by
  rw [metric_thickening_pos_smul hs ε M]
  simpa only [finrank_euclideanSpace_fin] using
    (volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_smul_of_nonneg hs.le
      (Metric.thickening (ε / s) M)

/-- The same dilation identity for the real Lebesgue volume used in the
Euclidean tube formula. In ambient dimension `m + 1` use `d = m + 1`. -/
theorem euclidean_thickening_pos_smul_volume_real {d : ℕ} {s : ℝ}
    (hs : 0 < s) (ε : ℝ) (M : Set (EuclideanSpace ℝ (Fin d))) :
    volume.real (Metric.thickening ε (s • M)) =
      s ^ d * volume.real (Metric.thickening (ε / s) M) := by
  simp only [measureReal_def, euclidean_thickening_pos_smul_volume hs ε M, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hs.le d)]

end MathLibrary.GeometricMeasureTheory
