import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Tactic.Linarith

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {f : E → F} {A : E →L[ℝ] F} {ε : ℝ≥0}

private theorem relative_linear_chord_norm_bounds
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖f y - f x - A (y - x)‖ ≤ (ε : ℝ) * ‖A (y - x)‖)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    (1 - (ε : ℝ)) * ‖A (y - x)‖ ≤ ‖f y - f x‖ ∧
      ‖f y - f x‖ ≤ (1 + (ε : ℝ)) * ‖A (y - x)‖ := by
  have hUpper := norm_add_le (f y - f x - A (y - x)) (A (y - x))
  rw [sub_add_cancel] at hUpper
  have hLower := norm_sub_le (f y - f x) (f y - f x - A (y - x))
  rw [sub_sub_cancel] at hLower
  exact ⟨by linarith only [hLower, h x hx y hy], by linarith only [hUpper, h x hx y hy]⟩

/-- A relative error strictly below one in the chords of an injective linear
map forces injectivity of the approximating map on the comparison set. -/
theorem injOn_of_relative_linear_chord_bound
    (hA : Function.Injective A) (hε : ε < 1)
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖f y - f x - A (y - x)‖ ≤ (ε : ℝ) * ‖A (y - x)‖) :
    InjOn f s := by
  intro x hx y hy hxy
  have hLower := (relative_linear_chord_norm_bounds h hx hy).1
  rw [hxy, sub_self, norm_zero] at hLower
  have hPos : 0 < 1 - (ε : ℝ) := sub_pos.mpr (by exact_mod_cast hε)
  have hZero : A (y - x) = 0 :=
    norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hLower hPos)
  exact (sub_eq_zero.mp (hA (hZero.trans A.map_zero.symm))).symm

private theorem normalized_hausdorff_le_mul_of_hausdorff_le_mul
    {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {u : Set X} {v : Set Y} {m : ℕ} {c : ℝ≥0∞}
    (h : μH[(m : ℝ)] u ≤ c * μH[(m : ℝ)] v) :
    μHE[m] u ≤ c * μHE[m] v := by
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm c]
  gcongr

/-- A Lipschitz map increases normalized Euclidean Hausdorff measure by at
most the Lipschitz constant to the power of the dimension.

Math Workspace anchor: h-ae1b0c5fdd7bd900
-/
theorem euclideanHausdorffMeasure_image_le_of_lipschitzOnWith
    {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {u : Set X} {g : X → Y} {K : ℝ≥0}
    (h : LipschitzOnWith K g u) (m : ℕ) :
    μHE[m] (g '' u) ≤ (K : ℝ≥0∞) ^ m * μHE[m] u := by
  have hRaw := h.hausdorffMeasure_image_le (d := (m : ℝ)) (Nat.cast_nonneg m)
  rw [ENNReal.rpow_natCast] at hRaw
  exact normalized_hausdorff_le_mul_of_hausdorff_le_mul hRaw

variable [MeasurableSpace F] [BorelSpace F]

/-- The relative chord bound compares the normalized Hausdorff measures of
the nonlinear and linear images with the exact two Lipschitz factors. -/
theorem euclideanHausdorffMeasure_image_bounds_of_relative_linear_chord_bound
    (hA : Function.Injective A) (hε : ε < 1)
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖f y - f x - A (y - x)‖ ≤ (ε : ℝ) * ‖A (y - x)‖)
    (m : ℕ) :
    (↑(1 - ε : ℝ≥0) : ℝ≥0∞) ^ m * μHE[m] (A '' s) ≤ μHE[m] (f '' s) ∧
      μHE[m] (f '' s) ≤ (↑(1 + ε : ℝ≥0) : ℝ≥0∞) ^ m * μHE[m] (A '' s) := by
  let e : s ≃ A '' s := Equiv.Set.image A s hA
  let g : (A '' s) → F := fun z => f (e.symm z)
  have hAinv (z : A '' s) : A (e.symm z : E) = (z : F) :=
    congrArg Subtype.val (e.apply_symm_apply z)
  have hDist (u v : A '' s) :
      (1 - (ε : ℝ)) * dist u v ≤ dist (g u) (g v) ∧
        dist (g u) (g v) ≤ (1 + (ε : ℝ)) * dist u v := by
    simp only [Subtype.dist_eq, dist_eq_norm, g]
    simpa only [A.map_sub, hAinv] using
      relative_linear_chord_norm_bounds h (e.symm v).2 (e.symm u).2
  have hL : LipschitzWith (1 + ε) g :=
    LipschitzWith.of_dist_le_mul fun u v => by
      simpa only [NNReal.coe_add, NNReal.coe_one] using (hDist u v).2
  let a : ℝ≥0 := 1 - ε
  have hAcoeff : (a : ℝ) = 1 - (ε : ℝ) := by
    simp only [a, NNReal.coe_sub hε.le, NNReal.coe_one]
  have hApos : 0 < a := tsub_pos_of_lt hε
  have hAnti : AntilipschitzWith a⁻¹ g := AntilipschitzWith.of_le_mul_dist fun u v => by
    have hPos : (0 : ℝ) < a := by exact_mod_cast hApos
    have hBound : (a : ℝ) * dist u v ≤ dist (g u) (g v) :=
      hAcoeff.symm ▸ (hDist u v).1
    rw [NNReal.coe_inv]
    exact (le_inv_mul_iff₀ hPos).2 hBound
  have hImage : g '' (univ : Set (A '' s)) = f '' s := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨e.symm x, (e.symm x).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e ⟨x, hx⟩, mem_univ _, ?_⟩
      simp only [g, Equiv.symm_apply_apply]
  have hSource : (μHE[m] : Measure (A '' s)) univ = μHE[m] (A '' s) := by
    symm
    simpa only [image_univ, Subtype.range_coe] using
      (isometry_subtype_coe (s := A '' s)).euclideanHausdorffMeasure_image
        (d := m) (univ : Set (A '' s))
  have hExpressUpper : μHE[m] (f '' s) ≤
      (↑(1 + ε : ℝ≥0) : ℝ≥0∞) ^ m * μHE[m] (A '' s) := by
    simpa only [hImage, hSource] using
      euclideanHausdorffMeasure_image_le_of_lipschitzOnWith
        (u := univ) hL.lipschitzOnWith m
  have hExpressLower : μHE[m] (A '' s) ≤
      (↑(a⁻¹ : ℝ≥0) : ℝ≥0∞) ^ m * μHE[m] (f '' s) := by
    have hRaw := hAnti.le_hausdorffMeasure_image (d := (m : ℝ)) (Nat.cast_nonneg m) univ
    rw [ENNReal.rpow_natCast] at hRaw
    simpa only [hImage, hSource] using normalized_hausdorff_le_mul_of_hausdorff_le_mul hRaw
  have hCancel : (a : ℝ≥0∞) ^ m * (↑(a⁻¹ : ℝ≥0) : ℝ≥0∞) ^ m = 1 := by
    rw [← mul_pow, ← ENNReal.coe_mul, mul_inv_cancel₀ hApos.ne', ENNReal.coe_one, one_pow]
  refine ⟨?_, hExpressUpper⟩
  change (a : ℝ≥0∞) ^ m * μHE[m] (A '' s) ≤ μHE[m] (f '' s)
  calc
    _ ≤ (a : ℝ≥0∞) ^ m * ((↑(a⁻¹ : ℝ≥0) : ℝ≥0∞) ^ m * μHE[m] (f '' s)) :=
      by gcongr
    _ = μHE[m] (f '' s) := by rw [← mul_assoc, hCancel, one_mul]

end

end MathLibrary.Analysis
