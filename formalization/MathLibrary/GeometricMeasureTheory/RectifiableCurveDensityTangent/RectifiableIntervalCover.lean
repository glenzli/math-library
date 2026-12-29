import MathLibrary.GeometricMeasureTheory.SmoothGraph.SmoothGraphRectifiability
import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.CurveAreaLineCoordinates
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Pairing

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The real closed-interval formulation of countable one-dimensional
rectifiability. Curves are extended to the whole parameter line while only
the specified closed intervals contribute to the cover.

Math Workspace anchor: h-05a9a0a60e91de23
-/
def CountableIntervalCurveCover {n : ℕ} (E : Set 𝔼[n]) : Prop :=
  ∃ (γ : ℕ → ℝ → 𝔼[n]) (K : ℕ → ℝ≥0) (a b : ℕ → ℝ),
    (∀ i, a i ≤ b i ∧ LipschitzWith (K i) (γ i)) ∧
    (Measure.hausdorffMeasure 1 : Measure 𝔼[n]) (E \ ⋃ i, γ i '' Icc (a i) (b i)) = 0

/-- The genuine closed-interval cover is equivalent to the existing Borel
parameter definition. A finite-dimensional Lipschitz extension first
preserves the original curve on its Borel parameter set, and then finitely
bounded time windows cover the real line as a countable union.

Math Workspace anchor: h-05a9a0a60e91de23
-/
theorem countableIntervalCurveCover_iff_rectifiable {n : ℕ} (E : Set 𝔼[n]) :
    CountableIntervalCurveCover E ↔ countablyEuclideanRectifiable 1 E := by
  classical
  let e := euclideanLineCoordinate
  constructor
  · rintro ⟨γ, K, a, b, hCurves, hNull⟩
    refine ⟨fun i => e ⁻¹' Icc (a i) (b i), fun i => γ i ∘ e, K, ?_, ?_⟩
    · intro i
      refine ⟨measurableSet_Icc.preimage e.continuous.measurable, ?_⟩
      exact (by simpa only [mul_one] using (hCurves i).2.comp e.isometry.lipschitz :
        LipschitzWith (K i) (γ i ∘ e)).lipschitzOnWith
    · simp only [image_comp, image_preimage_eq _ e.surjective,
        normalizedHausdorffMeasure_one_eq_hausdorffMeasure]
      exact hNull
  · rintro ⟨P, g, K, hP, hNull⟩
    choose g' hLip hEq using fun i => (hP i).2.extend_finite_dimension
    let γ (j : ℕ) := g' (Nat.unpair j).1 ∘ e.symm
    let R (j : ℕ) : ℝ := (Nat.unpair j).2
    let L (j : ℕ) := lipschitzExtensionConstant 𝔼[n] * K (Nat.unpair j).1
    refine ⟨γ, L, (fun j => -R j), R, ?_, ?_⟩
    · intro j
      have hR : 0 ≤ R j := Nat.cast_nonneg _
      refine ⟨(neg_nonpos.mpr hR).trans hR, ?_⟩
      simpa only [L, γ, mul_one] using (hLip (Nat.unpair j).1).comp e.symm.isometry.lipschitz
    · rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure] at hNull
      apply measure_mono_null _ hNull
      rintro y ⟨hyE, hy⟩
      refine ⟨hyE, ?_⟩
      intro hyUnion
      obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.mp hyUnion
      obtain ⟨k, hk⟩ := exists_nat_ge |e v|
      apply hy
      refine mem_iUnion.mpr ⟨Nat.pair i k, e v, ?_, ?_⟩
      · simpa only [R, Nat.unpair_pair] using abs_le.mp hk
      · simp only [γ, Nat.unpair_pair, comp_apply, e.symm_apply_apply]
        exact (hEq i hv).symm

end MathLibrary.GeometricMeasureTheory
