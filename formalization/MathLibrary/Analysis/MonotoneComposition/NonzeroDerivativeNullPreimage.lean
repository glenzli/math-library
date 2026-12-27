import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace MathLibrary.Analysis

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

/-- The interior preimage of a null set is null when restricted to points
where the ordinary derivative is nonzero.

Math Workspace anchor: h-310852d2752c6a92
-/
theorem volume_nonzero_deriv_preimage_eq_zero {f : ℝ → ℝ} {N : Set ℝ}
    (hN : volume N = 0) (a b : ℝ) :
    volume {x ∈ Ioo a b | f x ∈ N ∧ deriv f x ≠ 0} = 0 := by
  classical
  let S : Set ℝ := {x ∈ Ioo a b | f x ∈ N ∧ deriv f x ≠ 0}
  let L : ℝ → ℝ →L[ℝ] ℝ := fun x => ContinuousLinearMap.toSpanSingleton ℝ (deriv f x)
  let m : (ℝ →L[ℝ] ℝ) → ℝ≥0 := fun A => (|A.det| / 2).toNNReal
  change volume S = 0
  by_cases hS : S.Nonempty
  · have hDiff : ∀ x ∈ S, HasFDerivWithinAt f (L x) S x := by
      intro x hx
      have hxDiff : DifferentiableAt ℝ f x :=
        not_not.mp (fun h => hx.2.2 (deriv_zero_of_not_differentiableAt h))
      exact hxDiff.hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt
    have hRadius (A : ℝ →L[ℝ] ℝ) :
        ∃ r : ℝ≥0, r ≠ 0 ∧ (A.det ≠ 0 → ∀ T : Set ℝ,
          ApproximatesLinearOn f A T r → (m A : ℝ≥0∞) * volume T ≤ volume (f '' T)) := by
      by_cases hA : A.det = 0
      · exact ⟨1, one_ne_zero, fun h => (h hA).elim⟩
      have hAbs : 0 < |A.det| := abs_pos.mpr hA
      have hLt : (m A : ℝ≥0∞) < ENNReal.ofReal |A.det| := by
        change ENNReal.ofReal (|A.det| / 2) < ENNReal.ofReal |A.det|
        exact ENNReal.ofReal_lt_ofReal_iff hAbs |>.mpr (by linarith)
      obtain ⟨r, hr, hrPos⟩ :=
        ((mul_le_addHaar_image_of_lt_det volume A hLt).and self_mem_nhdsWithin).exists
      have hPos : 0 < r := hrPos
      exact ⟨r, hPos.ne', fun _ T hT => hr T f hT⟩
    choose r hr using hRadius
    obtain ⟨t, A, -, -, hCover, hApprox, hA⟩ :=
      exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f S L hDiff r (fun A => (hr A).1)
    have hPieces (i : ℕ) : volume (S ∩ t i) = 0 := by
      obtain ⟨x, hx, hAx⟩ := hA hS i
      have hDet : (A i).det ≠ 0 := by
        rw [hAx]
        change (ContinuousLinearMap.toSpanSingleton ℝ (deriv f x)).det ≠ 0
        simpa only [ContinuousLinearMap.det_toSpanSingleton] using hx.2.2
      have hMul := (hr (A i)).2 hDet (S ∩ t i) (hApprox i)
      have hSub : f '' (S ∩ t i) ⊆ N := by
        rintro _ ⟨y, hy, rfl⟩
        exact hy.1.2.1
      have hZero := measure_mono_null hSub hN
      rw [hZero] at hMul
      have hm : (m (A i) : ℝ≥0∞) ≠ 0 := by
        change ENNReal.ofReal (|(A i).det| / 2) ≠ 0
        exact (ENNReal.ofReal_pos.mpr (half_pos (abs_pos.mpr hDet))).ne'
      exact (mul_eq_zero.mp (le_antisymm hMul bot_le)).resolve_left hm
    apply measure_mono_null _ (measure_iUnion_null hPieces)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover hx)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  · exact Set.not_nonempty_iff_eq_empty.mp hS ▸ measure_empty

end MathLibrary.Analysis
