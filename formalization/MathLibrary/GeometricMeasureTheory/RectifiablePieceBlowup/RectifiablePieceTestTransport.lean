import MathLibrary.GeometricMeasureTheory.RectifiablePieceBlowup.RectifiablePieceDensity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

namespace BilipschitzCurvePiece

variable {n : ℕ} {γ : ℝ → 𝔼[n]} {a b : ℝ} {A : Set ℝ}

/-- A continuous test on the image has exactly the speed-weighted parameter integral. -/
theorem integral_image_eq_speedDensity (P : BilipschitzCurvePiece γ a b A) {f : 𝔼[n] → ℝ} (hf : Continuous f) :
    (∫ y in γ '' A, f y ∂(μH[1] : Measure 𝔼[n])) =
      ∫ s : ℝ, curvePieceSpeedDensity γ A s * f (P.clippedCurve s) := by
  rw [← P.map_speedDensity_eq_image_length,
    integral_map_of_stronglyMeasurable P.lipschitz_clippedCurve.continuous.measurable hf.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul P.measurable_speedDensity.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (curvePieceSpeedDensity_nonneg γ A _), smul_eq_mul]

end BilipschitzCurvePiece

/-- The exact linearized test integral at each positive scale is the Hausdorff integral on the tangent line. -/
theorem curveTangentLine_integral_eq_linearized {n : ℕ} {v : 𝔼[n]} (hv : v ≠ 0)
    {φ : 𝔼[n] → ℝ} (hφ : Continuous φ) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ s : ℝ, ‖v‖ * φ (r⁻¹ • ((s - t) • v))) / r =
      ∫ z in (curveTangentLine v : Set 𝔼[n]), φ z ∂(μH[1] : Measure 𝔼[n]) := by
  let q := ‖v‖
  have hq : 0 < q := norm_pos_iff.mpr hv
  let w := q⁻¹ • v
  have hw : ‖w‖ = 1 := by
    change ‖q⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hq.le), inv_mul_cancel₀ hq.ne']
  let e := LinearIsometry.toSpanSingleton ℝ 𝔼[n] hw
  have hValue (s : ℝ) : e s = (s * q⁻¹) • v := by
    change s • (q⁻¹ • v) = _
    rw [smul_smul]
  have hRange : range e = (curveTangentLine v : Set 𝔼[n]) := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      rw [hValue]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
    · intro hz
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hz
      refine ⟨s * q, ?_⟩
      rw [hValue, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one, hs]
  have hMap : Measure.map e volume = (μH[1] : Measure 𝔼[n]).restrict (curveTangentLine v : Set 𝔼[n]) := by
    ext B hB
    rw [Measure.map_apply e.continuous.measurable hB, ← hausdorffMeasure_real,
      ← e.isometry.hausdorffMeasure_image (Or.inl zero_le_one), image_preimage_eq_inter_range,
      hRange, Measure.restrict_apply hB]
  rw [← hMap, integral_map_of_stronglyMeasurable e.continuous.measurable hφ.stronglyMeasurable]
  let g (s : ℝ) := φ (e s)
  let k := q / r
  have hk : 0 < k := div_pos hq hr
  have hLinear (s : ℝ) : φ (r⁻¹ • ((s - t) • v)) = g (k * (s - t)) := by
    change φ (r⁻¹ • ((s - t) • v)) = φ (e (k * (s - t)))
    rw [hValue, smul_smul]
    congr 2
    dsimp only [k]
    field_simp
  have hTranslation : (∫ s : ℝ, g (k * (s - t))) = ∫ s : ℝ, g (k * s) := by
    have hPreserving : MeasurePreserving (MeasurableEquiv.addRight (-t)) (volume : Measure ℝ) volume :=
      measurePreserving_add_right volume (-t)
    simpa only [sub_eq_add_neg, MeasurableEquiv.coe_addRight] using hPreserving.integral_comp' (fun s => g (k * s))
  change (∫ s : ℝ, q * φ (r⁻¹ • ((s - t) • v))) / r = ∫ s : ℝ, g s
  rw [integral_const_mul]
  simp_rw [hLinear]
  rw [hTranslation, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hk),
    smul_eq_mul]
  dsimp only [k]
  field_simp

end MathLibrary.GeometricMeasureTheory
