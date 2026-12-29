import MathLibrary.GeometricMeasureTheory.OpenSetBrunnMinkowski.FiniteBoxVolumeExhaustion
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Set
open scoped Pointwise ENNReal Topology

/-- Passing a geometric volume bound from finite open-coordinate-box unions
to bounded open sets by their actual rational-box exhaustions. -/
theorem open_minkowski_geometric_volume_of_finite_boxes {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hA : IsOpen A) (hB : IsOpen B) (hBoundA : Bornology.IsBounded A) (hBoundB : Bornology.IsBounded B)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hFiniteBox : ∀ {S T : Set (Fin d → ℝ)}, FiniteOpenBoxUnion S → FiniteOpenBoxUnion T →
      (volume S).toReal ^ (1 - t) * (volume T).toReal ^ t ≤ (volume ((1 - t) • S + t • T)).toReal) :
    (volume A).toReal ^ (1 - t) * (volume B).toReal ^ t ≤ (volume ((1 - t) • A + t • B)).toReal := by
  obtain ⟨V, _, hFiniteV, hVSub, _, hVlim⟩ := exists_finite_open_box_volume_exhaustion hA hBoundA
  obtain ⟨W, _, hFiniteW, hWSub, _, hWlim⟩ := exists_finite_open_box_volume_exhaustion hB hBoundB
  let C := (1 - t) • A + t • B
  have hCBound : Bornology.IsBounded C := (hBoundA.smul₀ _).add (hBoundB.smul₀ _)
  have hCFinite : volume C < ∞ := hCBound.measure_lt_top
  have hLimit := (hVlim.rpow_const (Or.inr (sub_nonneg.mpr ht.2.le))).mul
    (hWlim.rpow_const (Or.inr ht.1.le))
  refine le_of_tendsto' hLimit fun n => ?_
  refine (hFiniteBox (hFiniteV n) (hFiniteW n)).trans (ENNReal.toReal_mono hCFinite.ne ?_)
  apply measure_mono
  intro z hz
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_weighted_minkowski_add.mp hz
  exact mem_weighted_minkowski_add.mpr ⟨x, hVSub n hx, y, hWSub n hy, hxy⟩

end MathLibrary.GeometricMeasureTheory
