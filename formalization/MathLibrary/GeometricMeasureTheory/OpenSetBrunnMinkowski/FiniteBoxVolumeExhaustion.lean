import MathLibrary.GeometricMeasureTheory.OpenSetBrunnMinkowski.OpenBoxExhaustion
import MathLibrary.GeometricMeasureTheory.OpenSetBrunnMinkowski.FiniteOpenGridBoxes
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Set
open scoped ENNReal Topology

private theorem finite_open_box_union_of_rational {d : ℕ} {F : Finset (RationalMinkowskiBox d)}
    (hSides : ∀ b ∈ F, ∀ i, b.1 i < b.2 i) : FiniteOpenBoxUnion (minkowskiRationalBoxUnion F) := by
  classical
  let toRealEndpoints (b : RationalMinkowskiBox d) : (Fin d → ℝ) × (Fin d → ℝ) :=
    (fun i => (b.1 i : ℝ), fun i => (b.2 i : ℝ))
  refine ⟨F.image toRealEndpoints, ?_, ?_⟩
  · intro q hq i
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    change (b.1 i : ℝ) < (b.2 i : ℝ)
    exact_mod_cast hSides b hb i
  · ext x
    simp only [minkowskiRationalBoxUnion, mem_iUnion]
    constructor
    · rintro ⟨b, hb, hx⟩
      exact ⟨toRealEndpoints b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, hx⟩
    · rintro ⟨q, hq, hx⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨b, hb, hx⟩

/-- The finite positive-sided rational boxes give actual finite real-box
unions inside the original bounded open set, with convergence of real volume. -/
theorem exists_finite_open_box_volume_exhaustion {d : ℕ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hBounded : Bornology.IsBounded U) :
    ∃ V : ℕ → Set (Fin d → ℝ), Monotone V ∧ (∀ n, FiniteOpenBoxUnion (V n)) ∧
      (∀ n, V n ⊆ U) ∧ (⋃ n, V n) = U ∧
      Tendsto (fun n => (volume (V n)).toReal) atTop (𝓝 (volume U).toReal) := by
  obtain ⟨F, hMono, hInner, hUnion, hMeasure⟩ := exists_minkowski_rational_box_exhaustion hU
  let V n := minkowskiRationalBoxUnion (F n)
  have hVSubset (n : ℕ) : V n ⊆ U := by
    rw [← hUnion]
    exact subset_iUnion V n
  have hFinite : volume U < ∞ := hBounded.measure_lt_top
  refine ⟨V, minkowski_rational_box_union_mono.comp hMono,
    fun n => finite_open_box_union_of_rational fun b hb => (hInner n b hb).1,
    hVSubset, hUnion, ?_⟩
  exact (ENNReal.continuousAt_toReal hFinite.ne).tendsto.comp hMeasure

end MathLibrary.GeometricMeasureTheory
