import MathLibrary.Analysis.Coarea.LinearScalarCoarea
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MathLibrary.GeometricMeasureTheory

open Function MathLibrary.Analysis MeasureTheory Metric Set Submodule
open scoped ENNReal InnerProductSpace Pointwise

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

private theorem exists_rankDeficient_normal {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (A : E →L[ℝ] 𝔼[k]) (hA : ¬ Surjective A) :
    ∃ a : 𝔼[k], a ≠ 0 ∧ ∀ v : E, ⟪a, A v⟫_ℝ = 0 := by
  let W := A.toLinearMap.range
  have hProper : W ≠ ⊤ := fun h => hA (LinearMap.range_eq_top.mp h)
  have hOrth : Wᗮ ≠ ⊥ := fun h => hProper (W.orthogonal_eq_bot_iff.mp h)
  obtain ⟨a, ha⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hOrth)
  refine ⟨a, fun h => ha (Subtype.ext h), fun v => ?_⟩
  have hv : A v ∈ W := ⟨v, rfl⟩
  exact inner_left_of_mem_orthogonal hv a.property

private def centeredCoordinateCube (n : ℕ) (R : ℝ) : Set 𝔼[n] :=
  WithLp.ofLp ⁻¹' Set.pi univ (fun _ : Fin n => Icc (-R) R)

private theorem centeredCoordinateCube_measurable (n : ℕ) (R : ℝ) :
    MeasurableSet (centeredCoordinateCube n R) := by
  apply MeasurableSet.preimage _ (PiLp.volume_preserving_ofLp (Fin n)).measurable
  exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Icc)

private theorem centeredCoordinateCube_volume (n : ℕ) (R : ℝ) :
    volume (centeredCoordinateCube n R) = (ENNReal.ofReal (2 * R)) ^ n := by
  have hRect : MeasurableSet (Set.pi univ (fun _ : Fin n => Icc (-R) R)) :=
    MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Icc)
  have h := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hRect.nullMeasurableSet
  change volume (centeredCoordinateCube n R) = _ at h
  rw [h, volume_pi_pi]
  simp [Real.volume_Icc, show R - -R = 2 * R by ring]

/-- A rank-deficient linear approximation traps the genuine image in a
rotated, translated rectangular box. Its single thin side has width
2εr and all other sides have width 2(M+1)r.
The exact volume uses the ambient Euclidean Lebesgue measure.

Math Workspace anchor: h-297ae29bdb8cd8d1
-/
theorem exists_rankDeficient_image_mixed_box {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ}
    (f : E → 𝔼[k]) (A : E →L[ℝ] 𝔼[k]) (hA : ¬ Surjective A) (x : E) (S : Set E)
    {M ε r : ℝ} (hM : ‖A‖ ≤ M) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hr : 0 ≤ r)
    (hRadius : ∀ y ∈ S, ‖y - x‖ ≤ r)
    (hError : ∀ y ∈ S, ‖f y - f x - A (y - x)‖ ≤ ε * ‖y - x‖) :
    ∃ B : Set 𝔼[k], MeasurableSet B ∧ f '' S ⊆ B ∧
      volume B = ENNReal.ofReal (2 * ε * r) * (ENNReal.ofReal (2 * (M + 1) * r)) ^ (k - 1) := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  obtain ⟨a, ha, hOrth⟩ := exists_rankDeficient_normal A hA
  obtain ⟨C, hC, _⟩ := exists_linear_inner_normal_coordinates ha
  let coords (z : 𝔼[k]) : ℝ × 𝔼[k - 1] := WithLp.ofLp (C.symm (z - f x))
  let T : Set (ℝ × 𝔼[k - 1]) := Icc (-(ε * r)) (ε * r) ×ˢ centeredCoordinateCube (k - 1) ((M + 1) * r)
  have hPreserving : MeasurePreserving coords volume volume := by
    have hTranslate : MeasurePreserving (fun z : 𝔼[k] => z - f x) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-f x)
    exact (WithLp.volume_preserving_ofLp ℝ 𝔼[k - 1]).comp (C.symm.measurePreserving.comp hTranslate)
  have hRect : MeasurableSet T := measurableSet_Icc.prod (centeredCoordinateCube_measurable _ _)
  refine ⟨coords ⁻¹' T, hRect.preimage hPreserving.measurable, ?_, ?_⟩
  · rintro z ⟨y, hy, rfl⟩
    have hNorm : ‖f y - f x‖ ≤ (M + 1) * r := by
      calc
        _ = ‖(f y - f x - A (y - x)) + A (y - x)‖ := by rw [sub_add_cancel]
        _ ≤ ‖f y - f x - A (y - x)‖ + ‖A (y - x)‖ := norm_add_le _ _
        _ ≤ ε * r + M * r := add_le_add
          ((hError y hy).trans (mul_le_mul_of_nonneg_left (hRadius y hy) hε))
          ((A.le_opNorm _).trans (mul_le_mul hM (hRadius y hy) (norm_nonneg _) hM₀))
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hε₁) hr]
    have hNormSnd : ‖(coords (f y)).2‖ ≤ (M + 1) * r := by
      change ‖(WithLp.ofLp (C.symm (f y - f x))).2‖ ≤ _
      exact (WithLp.norm_snd_le ℝ (C.symm (f y - f x))).trans (by simpa only [C.symm.norm_map] using hNorm)
    have hCoord : ⟪a, f y - f x⟫_ℝ = ‖a‖ * (coords (f y)).1 := by
      have hInverse : C (WithLp.toLp 2 (coords (f y))) = f y - f x := by
        simp [coords]
      simpa only [hInverse] using hC (coords (f y)).1 (coords (f y)).2
    have hInner : |⟪a, f y - f x - A (y - x)⟫_ℝ| ≤ ‖a‖ * (ε * r) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((hError y hy).trans (mul_le_mul_of_nonneg_left (hRadius y hy) hε)) (norm_nonneg _))
    rw [inner_sub_right, hOrth, sub_zero, hCoord, abs_mul, abs_of_nonneg (norm_nonneg a)] at hInner
    have hThin : |(coords (f y)).1| ≤ ε * r :=
      le_of_mul_le_mul_left hInner (norm_pos_iff.mpr ha)
    refine ⟨abs_le.mp hThin, ?_⟩
    intro i _
    exact abs_le.mp ((PiLp.norm_apply_le _ i).trans hNormSnd)
  · rw [hPreserving.measure_preimage hRect.nullMeasurableSet]
    change ((volume : Measure ℝ).prod (volume : Measure 𝔼[k - 1]))
      (Icc (-(ε * r)) (ε * r) ×ˢ centeredCoordinateCube (k - 1) ((M + 1) * r)) = _
    rw [Measure.prod_prod, Real.volume_Icc, centeredCoordinateCube_volume,
      show ε * r - -(ε * r) = 2 * ε * r by ring,
      show 2 * ((M + 1) * r) = 2 * (M + 1) * r by ring]

end MathLibrary.GeometricMeasureTheory
