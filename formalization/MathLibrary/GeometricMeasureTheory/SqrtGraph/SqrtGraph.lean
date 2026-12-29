import MathLibrary.GeometricMeasureTheory.ParabolaArc.ParabolaArcLength

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

noncomputable section

/-- The exact square-root difference quotient against zero at every positive input.

Math Workspace anchor: h-ff264f62324a0b27
-/
theorem sqrt_difference_quotient_of_pos {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t - Real.sqrt 0) / (t - 0) = (Real.sqrt t)⁻¹ := by
  rw [Real.sqrt_zero, sub_zero, sub_zero]
  field_simp [ht.ne', (Real.sqrt_pos.2 ht).ne']
  nlinarith only [Real.sq_sqrt ht.le]

/-- At the test pair `((n+1)⁻², 0)` the square-root difference quotient is `n+1`.

Math Workspace anchor: h-ff264f62324a0b27
-/
theorem sqrt_difference_quotient_reciprocal_square (n : ℕ) :
    let v : ℝ := ((n : ℝ) + 1)⁻¹
    v^2 ∈ Ioc 0 1 ∧ (Real.sqrt (v^2) - Real.sqrt 0) / (v^2 - 0) = (n : ℝ) + 1 := by
  let d := (n : ℝ) + 1
  let v := d⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have hv : 0 < v := inv_pos.mpr hd
  have hv₁ : v ≤ 1 := (inv_le_one₀ hd).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
  change v^2 ∈ Ioc 0 1 ∧ (Real.sqrt (v^2) - Real.sqrt 0) / (v^2 - 0) = d
  refine ⟨⟨pow_pos hv _, pow_le_one₀ hv.le hv₁⟩, ?_⟩
  rw [sqrt_difference_quotient_of_pos (pow_pos hv _), Real.sqrt_sq hv.le]
  exact inv_inv d

/-- No finite Lipschitz constant works for the square root on the closed unit interval.

Math Workspace anchor: h-ff264f62324a0b27
-/
theorem not_lipschitzOnWith_sqrt_unit (K : ℝ≥0) : ¬LipschitzOnWith K Real.sqrt (Icc (0 : ℝ) 1) := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt (K : ℝ)
  let t : ℝ := (((n : ℝ) + 1)⁻¹)^2
  obtain ⟨ht, hquot⟩ : t ∈ Ioc 0 1 ∧
      (Real.sqrt t - Real.sqrt 0) / (t - 0) = (n : ℝ) + 1 :=
    sqrt_difference_quotient_reciprocal_square n
  have hdist := h.dist_le_mul t (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1.le, ht.2⟩) 0
    (left_mem_Icc.2 zero_le_one)
  simp only [Real.dist_eq, Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg t),
    abs_of_nonneg ht.1.le] at hdist hquot
  have hratio := (div_le_iff₀ ht.1).2 hdist
  rw [hquot] at hratio
  linarith only [hn, hratio]

/-- The graph of the actual square-root function in the Euclidean plane. -/
def sqrtGraph : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun t : ℝ => WithLp.toLp 2 ![t, Real.sqrt t]) '' Icc 0 1

/-- Exchange the two Euclidean coordinates using the standard linear isometry. -/
def euclideanPlaneSwap : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

/-- A second coordinate exchange returns each point of the actual Euclidean plane.

Math Workspace anchor: h-ff264f62324a0b27
-/
theorem euclideanPlaneSwap_involutive : Function.Involutive euclideanPlaneSwap := by
  intro z
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private theorem euclideanPlaneSwap_parabola (u : ℝ) :
    euclideanPlaneSwap (parabola u) = WithLp.toLp 2 ![u^2, u] := by
  ext i
  fin_cases i <;> rfl

/-- Exchanging the actual parabola coordinates on the unit interval gives precisely
all points of the square-root graph.

Math Workspace anchor: h-ff264f62324a0b27
-/
theorem sqrtGraph_eq_swap_image_parabola :
    sqrtGraph = euclideanPlaneSwap '' (parabola '' Icc 0 1) := by
  rw [sqrtGraph, image_image]
  apply le_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨Real.sqrt t, ⟨Real.sqrt_nonneg _, ?_⟩, ?_⟩
    · exact Real.sqrt_le_iff.2 ⟨by norm_num, by simpa only [one_pow] using ht.2⟩
    · change euclideanPlaneSwap (parabola (Real.sqrt t)) = WithLp.toLp 2 ![t, Real.sqrt t]
      rw [euclideanPlaneSwap_parabola, Real.sq_sqrt ht.1]
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨u^2, ⟨sq_nonneg _, pow_le_one₀ hu.1 hu.2⟩, ?_⟩
    change WithLp.toLp 2 ![u^2, Real.sqrt (u^2)] = euclideanPlaneSwap (parabola u)
    rw [euclideanPlaneSwap_parabola, Real.sqrt_sq hu.1]

/-- The square-root graph in the actual Euclidean unit square has the same exact
Hausdorff length as the corresponding parabola arc.

Math Workspace anchor: h-ff264f62324a0b27
-/
theorem hausdorffMeasure_sqrtGraph :
    μH[1] sqrtGraph = ENNReal.ofReal (Real.sqrt 5 / 2 + Real.log (2 + Real.sqrt 5) / 4) := by
  rw [sqrtGraph_eq_swap_image_parabola,
    euclideanPlaneSwap.isometry.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_parabola_unit]

end

end MathLibrary.GeometricMeasureTheory
