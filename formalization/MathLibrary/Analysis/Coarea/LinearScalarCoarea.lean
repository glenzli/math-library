import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Prod

namespace MathLibrary.Analysis

open MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem inner_normalize_eq_norm {n : ℕ} (a : 𝔼[n]) (ha : a ≠ 0) :
    inner ℝ a (NormedSpace.normalize a) = ‖a‖ := by
  rw [NormedSpace.normalize, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two,
    ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha), one_mul]

/-- Orthonormal coordinates whose scalar axis is the unit normal to the level
hyperplanes of the map `x ↦ ⟪a,x⟫`. -/
theorem exists_linear_inner_normal_coordinates {n : ℕ} {a : 𝔼[n]} (ha : a ≠ 0) :
    ∃ C : WithLp 2 (ℝ × 𝔼[n - 1]) ≃ₗᵢ[ℝ] 𝔼[n],
      (∀ (s : ℝ) (z : 𝔼[n - 1]), inner ℝ a (C (WithLp.toLp 2 (s, z))) = ‖a‖ * s) ∧
      (∀ s : ℝ, C (WithLp.toLp 2 (s, 0)) = s • NormedSpace.normalize a) := by
  let v := NormedSpace.normalize a
  have hv : ‖v‖ = 1 := NormedSpace.norm_normalize ha
  have hv0 : v ≠ 0 := fun h => ha ((NormedSpace.normalize_eq_zero_iff a).mp h)
  let K : Submodule ℝ 𝔼[n] := ℝ ∙ v
  have hDim : Module.finrank ℝ Kᗮ = n - 1 := by
    have h := K.finrank_add_finrank_orthogonal
    have hK : Module.finrank ℝ K = 1 := finrank_span_singleton hv0
    rw [hK, finrank_euclideanSpace_fin] at h
    omega
  let normal : ℝ ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.toSpanUnitSingleton v hv
  let tangent : 𝔼[n - 1] ≃ₗᵢ[ℝ] Kᗮ :=
    ((stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hDim)).repr.symm
  let C := (LinearIsometryEquiv.withLpProdCongr 2 normal tangent).trans K.orthogonalDecomposition.symm
  have hC (s : ℝ) (z : 𝔼[n - 1]) : C (WithLp.toLp 2 (s, z)) = s • v + (tangent z : Kᗮ).val := by
    rfl
  have hvInner : inner ℝ a v = ‖a‖ := inner_normalize_eq_norm a ha
  have hOrth (z : 𝔼[n - 1]) : inner ℝ v (tangent z : Kᗮ).val = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (tangent z).property
  have hOrthA (z : 𝔼[n - 1]) : inner ℝ a (tangent z : Kᗮ).val = 0 := by
    have heq : ‖a‖ • v = a := NormedSpace.norm_smul_normalize a
    rw [← heq, real_inner_smul_left, hOrth, mul_zero]
  refine ⟨C, ?_, ?_⟩
  · intro s z
    rw [hC, inner_add_right, real_inner_smul_right, hvInner, hOrthA, add_zero, mul_comm]
  · intro s
    rw [hC, tangent.map_zero, Submodule.coe_zero, add_zero]

/-- The gradient of the linear height function is the normal vector `a`. -/
theorem has_gradient_at_linear_inner {n : ℕ} (a x : 𝔼[n]) :
    HasGradientAt (fun z => inner ℝ a z) a x :=
  hasGradientAt_iff_hasFDerivAt.mpr ((innerSL ℝ a).hasFDerivAt)

/-- Moving a signed distance `s` along the unit normal has distance `|s|`
and changes the linear height by `‖a‖ * s`.

Math Workspace anchor: h-8a1371d4de03ee0a
-/
theorem linear_inner_normal_displacement {n : ℕ} {a : 𝔼[n]} (ha : a ≠ 0)
    (x : 𝔼[n]) (s : ℝ) :
    dist (x + s • NormedSpace.normalize a) x = |s| ∧
      inner ℝ a (x + s • NormedSpace.normalize a) - inner ℝ a x = ‖a‖ * s := by
  constructor
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, NormedSpace.norm_normalize ha, mul_one,
      Real.norm_eq_abs]
  · rw [inner_add_right, add_sub_cancel_left, real_inner_smul_right,
      inner_normalize_eq_norm a ha, mul_comm]

/-- The scalar coarea formula for an everywhere linear height, with the level
sets carrying their normalized codimension-one Hausdorff measure. -/
theorem linear_inner_coarea {n : ℕ} {a : 𝔼[n]} (ha : a ≠ 0) (w : 𝔼[n] → ℝ≥0∞)
    (hw : Measurable w) :
    Measurable (fun t : ℝ => ∫⁻ x in {x : 𝔼[n] | inner ℝ a x = t}, w x ∂μHE[n - 1]) ∧
      (∫⁻ x, w x * ENNReal.ofReal ‖a‖) =
        ∫⁻ t : ℝ, ∫⁻ x in {x : 𝔼[n] | inner ℝ a x = t}, w x ∂μHE[n - 1] := by
  obtain ⟨C, hC, _⟩ := exists_linear_inner_normal_coordinates ha
  have hc : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let i (s : ℝ) (z : 𝔼[n - 1]) : 𝔼[n] := C (WithLp.toLp 2 (s, z))
  have hi (s : ℝ) : Isometry (i s) := by
    apply Isometry.of_dist_eq
    intro z u
    change dist (C (WithLp.toLp 2 (s, z))) (C (WithLp.toLp 2 (s, u))) = dist z u
    rw [C.isometry.dist_eq, WithLp.prod_dist_eq_of_L2]
    simp [Real.sqrt_sq dist_nonneg]
  have hLevel (s : ℝ) : Set.range (i s) = {x : 𝔼[n] | inner ℝ a x = ‖a‖ * s} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact hC s z
    · intro hx
      obtain ⟨q, rfl⟩ := C.surjective x
      let p : ℝ × 𝔼[n - 1] := WithLp.ofLp q
      have hq : WithLp.toLp 2 p = q := WithLp.toLp_ofLp 2 q
      have hNormal : inner ℝ a (C (WithLp.toLp 2 p)) = ‖a‖ * p.1 := hC p.1 p.2
      rw [hq] at hNormal
      have hs : p.1 = s := mul_left_cancel₀ hc.ne' (hNormal.symm.trans hx)
      refine ⟨p.2, ?_⟩
      change C (WithLp.toLp 2 (s, p.2)) = C q
      rw [← hs]
  let H (t : ℝ) := ∫⁻ x in {x : 𝔼[n] | inner ℝ a x = t}, w x ∂μHE[n - 1]
  let F (p : ℝ × 𝔼[n - 1]) := w (C (WithLp.toLp 2 p))
  let G (s : ℝ) := ∫⁻ z : 𝔼[n - 1], F (s, z)
  have hPreserving : MeasurePreserving (fun p : ℝ × 𝔼[n - 1] => C (WithLp.toLp 2 p)) volume volume :=
    C.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ 𝔼[n - 1])
  have hF : Measurable F := hw.comp hPreserving.measurable
  have hG : Measurable G := hF.lintegral_prod_right'
  have hTonelli : (∫⁻ x, w x) = ∫⁻ s : ℝ, G s := by
    calc
      (∫⁻ x, w x) = ∫⁻ p, F p := (hPreserving.lintegral_comp hw).symm
      _ = _ := lintegral_prod F hF.aemeasurable
  have hSlices (s : ℝ) : H (‖a‖ * s) = G s := by
    have hμ := (hi s).map_euclideanHausdorffMeasure (d := n - 1)
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hLevel s] at hμ
    change (∫⁻ x in {x : 𝔼[n] | inner ℝ a x = ‖a‖ * s}, w x ∂μHE[n - 1]) =
      ∫⁻ z, w (i s z)
    rw [← hμ, lintegral_map hw (hi s).continuous.measurable]
  have hHeight (t : ℝ) : H t = G (‖a‖⁻¹ * t) := by
    have h := hSlices (‖a‖⁻¹ * t)
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h
    exact h
  have hMeas : Measurable H := by
    rw [show H = fun t => G (‖a‖⁻¹ * t) from funext hHeight]
    exact hG.comp (measurable_const.mul measurable_id)
  have hScale : ENNReal.ofReal ‖a‖ * (∫⁻ s : ℝ, H (‖a‖ * s)) = ∫⁻ t : ℝ, H t := by
    have hMul : Measurable (fun s : ℝ => ‖a‖ * s) := measurable_const.mul measurable_id
    have hMeasure : ENNReal.ofReal ‖a‖ • Measure.map (fun s : ℝ => ‖a‖ * s) volume = volume := by
      simpa only [abs_of_pos hc] using Real.smul_map_volume_mul_left (a := ‖a‖) hc.ne'
    calc
      ENNReal.ofReal ‖a‖ * (∫⁻ s : ℝ, H (‖a‖ * s)) =
          ∫⁻ t, H t ∂(ENNReal.ofReal ‖a‖ • Measure.map (fun s : ℝ => ‖a‖ * s) volume) := by
        rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hMeas hMul]
      _ = _ := by rw [hMeasure]
  refine ⟨hMeas, ?_⟩
  change (∫⁻ x, w x * ENNReal.ofReal ‖a‖) = ∫⁻ t : ℝ, H t
  rw [lintegral_mul_const _ hw, hTonelli, mul_comm]
  simpa only [hSlices] using hScale

/-- Restricting the domain to any Borel set gives the scalar coarea formula
with the norm of the actual gradient and the genuine domain-level fibers.

Math Workspace anchor: h-8a1371d4de03ee0a
-/
theorem linear_inner_coarea_on {n : ℕ} {a : 𝔼[n]} (ha : a ≠ 0) (U : Set 𝔼[n])
    (hU : MeasurableSet U) (w : 𝔼[n] → ℝ≥0∞) (hw : Measurable w) :
    Measurable (fun t : ℝ => ∫⁻ x in U ∩ {x : 𝔼[n] | inner ℝ a x = t}, w x ∂μHE[n - 1]) ∧
      (∫⁻ x in U, w x * ENNReal.ofReal ‖gradient (fun z => inner ℝ a z) x‖) =
        ∫⁻ t : ℝ, ∫⁻ x in U ∩ {x : 𝔼[n] | inner ℝ a x = t}, w x ∂μHE[n - 1] := by
  obtain ⟨hMeas, h⟩ := linear_inner_coarea ha (U.indicator w) (hw.indicator hU)
  have hSlice (t : ℝ) :
      (∫⁻ x in {x : 𝔼[n] | inner ℝ a x = t}, U.indicator w x ∂μHE[n - 1]) =
        ∫⁻ x in U ∩ {x : 𝔼[n] | inner ℝ a x = t}, w x ∂μHE[n - 1] := by
    rw [lintegral_indicator hU, Measure.restrict_restrict hU]
  simp_rw [hSlice] at hMeas h
  refine ⟨hMeas, ?_⟩
  calc
    (∫⁻ x in U, w x * ENNReal.ofReal ‖gradient (fun z => inner ℝ a z) x‖) =
        ∫⁻ x in U, w x * ENNReal.ofReal ‖a‖ := by
      apply lintegral_congr
      intro x
      rw [(has_gradient_at_linear_inner a x).gradient]
    _ = ∫⁻ x, U.indicator w x * ENNReal.ofReal ‖a‖ := by
      rw [← lintegral_indicator hU]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ U <;> simp [hx]
    _ = _ := h

/-- The same coarea formula for a weight defined only on the Borel domain.
On its level fibers the Hausdorff measure uses the inherited Euclidean metric.

Math Workspace anchor: h-8a1371d4de03ee0a
-/
theorem linear_inner_coarea_on_subtype {n : ℕ} {a : 𝔼[n]} (ha : a ≠ 0) (U : Set 𝔼[n])
    (hU : MeasurableSet U) (w : U → ℝ≥0∞) (hw : Measurable w) :
    Measurable (fun t : ℝ => ∫⁻ x in {x : U | inner ℝ a x.val = t}, w x ∂μHE[n - 1]) ∧
      (∫⁻ x : U, w x * ENNReal.ofReal ‖gradient (fun z => inner ℝ a z) x.val‖
        ∂(volume : Measure 𝔼[n]).comap Subtype.val) =
        ∫⁻ t : ℝ, ∫⁻ x in {x : U | inner ℝ a x.val = t}, w x ∂μHE[n - 1] := by
  let W := Function.extend (Subtype.val : U → 𝔼[n]) w (fun _ => 0)
  have hEmb := MeasurableEmbedding.subtype_coe hU
  have hW : Measurable W := hEmb.measurable_extend hw measurable_const
  have hExtension (x : U) : W x.val = w x := hEmb.injective.extend_apply _ _ _
  obtain ⟨hMeas, h⟩ := linear_inner_coarea_on ha U hU W hW
  have hHausdorff : ((μHE[n - 1] : Measure 𝔼[n]).comap (Subtype.val : U → 𝔼[n])) = μHE[n - 1] := by
    apply Measure.ext
    intro s _
    exact (hEmb.comap_apply _ s).trans (isometry_subtype_coe.euclideanHausdorffMeasure_image s)
  have hSlice (t : ℝ) :
      (∫⁻ x in {x : U | inner ℝ a x.val = t}, w x ∂μHE[n - 1]) =
        ∫⁻ x in U ∩ {x : 𝔼[n] | inner ℝ a x = t}, W x ∂μHE[n - 1] := by
    have hImage : Subtype.val '' {x : U | inner ℝ a x.val = t} =
        U ∩ {x : 𝔼[n] | inner ℝ a x = t} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.property, hz⟩
      · rintro ⟨hx, ht⟩
        exact ⟨⟨x, hx⟩, ht, rfl⟩
    calc
      _ = ∫⁻ x in {x : U | inner ℝ a x.val = t}, W x.val
          ∂((μHE[n - 1] : Measure 𝔼[n]).comap Subtype.val) := by
        rw [hHausdorff]
        exact lintegral_congr fun x => (hExtension x).symm
      _ = _ := by rw [setLIntegral_subtype hU, hImage]
  simp_rw [← hSlice] at hMeas h
  refine ⟨hMeas, ?_⟩
  calc
    _ = ∫⁻ x : U, W x.val * ENNReal.ofReal ‖gradient (fun z => inner ℝ a z) x.val‖
        ∂(volume : Measure 𝔼[n]).comap Subtype.val := by
      apply lintegral_congr
      intro x
      rw [hExtension x]
    _ = _ := (lintegral_subtype_comap hU _).trans h

end MathLibrary.Analysis
