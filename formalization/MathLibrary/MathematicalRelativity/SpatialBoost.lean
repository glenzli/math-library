import MathLibrary.MathematicalRelativity.CausalConePaths
import MathLibrary.MathematicalRelativity.Rapidity
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant

/-! # Pure boosts along an arbitrary spatial direction -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev Transverse (e : E) := LinearMap.ker (innerSL ℝ e).toLinearMap

private theorem unit_inner_self {e : E} (he : ‖e‖ = 1) : inner ℝ e e = 1 := by
  rw [real_inner_self_eq_norm_sq, he, one_pow]

private theorem inner_axis_remove {e : E} (he : ‖e‖ = 1) (x : E) :
    x - inner ℝ e x • e ∈ Transverse e := by
  change inner ℝ e (x - inner ℝ e x • e) = 0
  rw [inner_sub_right, real_inner_smul_right, unit_inner_self he, mul_one, sub_self]

private def axisSplit (e : E) (he : ‖e‖ = 1) : (ℝ × E) ≃ₗ[ℝ] MinkowskiPlane × Transverse e where
  toFun w := ((w.1, inner ℝ e w.2), ⟨w.2 - inner ℝ e w.2 • e, inner_axis_remove he w.2⟩)
  invFun p := (p.1.1, p.1.2 • e + p.2)
  left_inv w := Prod.ext rfl (add_sub_cancel _ _)
  right_inv p := by
    have hp : inner ℝ e p.2 = 0 := p.2.property
    have h : inner ℝ e (p.1.2 • e + p.2) = p.1.2 := by
      rw [inner_add_right, real_inner_smul_right, unit_inner_self he, hp, mul_one, add_zero]
    refine Prod.ext (Prod.ext rfl h) (Subtype.ext ?_)
    change p.1.2 • e + p.2 - inner ℝ e (p.1.2 • e + p.2) • e = (p.2 : E)
    rw [h, add_sub_cancel_left]
  map_add' w v := by
    refine Prod.ext (Prod.ext rfl (inner_add_right _ _ _)) (Subtype.ext ?_)
    change w.2 + v.2 - inner ℝ e (w.2 + v.2) • e =
      (w.2 - inner ℝ e w.2 • e) + (v.2 - inner ℝ e v.2 • e)
    rw [inner_add_right, add_smul]
    abel
  map_smul' a w := by
    refine Prod.ext (Prod.ext rfl (real_inner_smul_right e w.2 a)) (Subtype.ext ?_)
    change a • w.2 - inner ℝ e (a • w.2) • e = a • (w.2 - inner ℝ e w.2 • e)
    rw [real_inner_smul_right, smul_sub, smul_smul]

private def axisBoost (e : E) (he : ‖e‖ = 1) (b : ℝ) : (ℝ × E) →ₗ[ℝ] (ℝ × E) :=
  (axisSplit e he).symm.conj (LinearMap.prodMap (velocityMap b) LinearMap.id)

private theorem axisBoost_apply (e : E) (he : ‖e‖ = 1) (b : ℝ) (w : ℝ × E) :
    axisBoost e he b w =
      (velocityFactor b * (w.1 - b * inner ℝ e w.2),
        (velocityFactor b * (inner ℝ e w.2 - b * w.1)) • e + (w.2 - inner ℝ e w.2 • e)) := rfl

private theorem splitting_square (e : E) (he : ‖e‖ = 1) (p : MinkowskiPlane × Transverse e) :
    spacetimeSquare ((axisSplit e he).symm p) = quadraticForm p.1 - ‖(p.2 : E)‖ ^ 2 := by
  have hp : inner ℝ e p.2 = 0 := p.2.property
  rw [spacetimeSquare_eq, quadraticForm_apply]
  change p.1.1 ^ 2 - ‖p.1.2 • e + p.2‖ ^ 2 = p.1.1 ^ 2 - p.1.2 ^ 2 - ‖(p.2 : E)‖ ^ 2
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
    real_inner_smul_left, hp, mul_zero, mul_zero, add_zero]
  ring

private theorem axisBoost_square {e : E} (he : ‖e‖ = 1) {b : ℝ} (hb : |b| < 1) (w : ℝ × E) :
    spacetimeSquare (axisBoost e he b w) = spacetimeSquare w := by
  let X := axisSplit e he w
  have hw : (axisSplit e he).symm X = w := (axisSplit e he).symm_apply_apply w
  change spacetimeSquare ((axisSplit e he).symm (velocityMap b X.1, X.2)) = spacetimeSquare w
  rw [splitting_square, (velocityMap_preserves b hb).1]
  exact (splitting_square e he X).symm.trans (congrArg spacetimeSquare hw)

private theorem normalized_axis {β : E} (h : β ≠ 0) : ‖‖β‖⁻¹ • β‖ = 1 := by
  have hpos := norm_pos_iff.mpr h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- The pure boost specified by the actual spatial velocity ratio `β`, with identity at zero.
Math Workspace anchor: h-3cc43d46fd63b745 -/
def pureSpatialBoost (β : E) : (ℝ × E) →ₗ[ℝ] (ℝ × E) := by
  classical
  exact if h : β = 0 then LinearMap.id else axisBoost _ (normalized_axis h) ‖β‖

/-- The zero velocity convention is the identity in every spatial dimension.
Math Workspace anchor: h-3cc43d46fd63b745 -/
theorem pureSpatialBoost_zero : pureSpatialBoost (0 : E) = LinearMap.id := by
  classical
  simp [pureSpatialBoost]

/-- The three coordinate laws use the axis determined by the velocity itself.
Math Workspace anchor: h-3cc43d46fd63b745 -/
theorem pureSpatialBoost_components {β : E} (hβ : β ≠ 0) (w : ℝ × E) :
    let b := ‖β‖
    let e := b⁻¹ • β
    let x := inner ℝ e w.2
    let W := pureSpatialBoost β w
    W.1 = velocityFactor b * (w.1 - b * x) ∧
    inner ℝ e W.2 = velocityFactor b * (x - b * w.1) ∧
    W.2 - inner ℝ e W.2 • e = w.2 - x • e := by
  classical
  simp only [pureSpatialBoost, dif_neg hβ, axisBoost_apply]
  let e := ‖β‖⁻¹ • β
  let x := inner ℝ e w.2
  let y := velocityFactor ‖β‖ * (x - ‖β‖ * w.1)
  change _ ∧ inner ℝ e (y • e + (w.2 - x • e)) = y ∧
    y • e + (w.2 - x • e) - inner ℝ e (y • e + (w.2 - x • e)) • e = w.2 - x • e
  have hout : inner ℝ e (w.2 - x • e) = 0 := inner_axis_remove (normalized_axis hβ) w.2
  have h : inner ℝ e (y • e + (w.2 - x • e)) = y := by
    rw [inner_add_right, real_inner_smul_right, unit_inner_self (normalized_axis hβ),
      hout, mul_one, add_zero]
  exact ⟨True.intro, h, by rw [h, add_sub_cancel_left]⟩

/-- A pure boost with subluminal velocity preserves the quadratic interval.
Math Workspace anchor: h-d52369ccfcd65434 -/
theorem pureSpatialBoost_preserves_square {β : E} (hb : ‖β‖ < 1) (w : ℝ × E) :
    spacetimeSquare (pureSpatialBoost β w) = spacetimeSquare w := by
  classical
  by_cases h : β = 0
  · subst β
    simp [pureSpatialBoost_zero]
  rw [pureSpatialBoost, dif_neg h]
  exact axisBoost_square (normalized_axis h) (by simpa only [abs_of_nonneg (norm_nonneg β)]) w

private theorem spacetime_polarization (u v : ℝ × E) :
    2 * spacetimePairing u v = spacetimeSquare (u + v) - spacetimeSquare u - spacetimeSquare v := by
  simp only [spacetimePairing, spacetimeSquare_eq, Prod.fst_add, Prod.snd_add, norm_add_sq_real]
  ring

/-- Preservation of the actual Minkowski bilinear pairing follows by polarization.
Math Workspace anchor: h-d52369ccfcd65434 -/
theorem pureSpatialBoost_preserves_pairing {β : E} (hb : ‖β‖ < 1) (u v : ℝ × E) :
    spacetimePairing (pureSpatialBoost β u) (pureSpatialBoost β v) = spacetimePairing u v := by
  have h := spacetime_polarization (pureSpatialBoost β u) (pureSpatialBoost β v)
  rw [← map_add, pureSpatialBoost_preserves_square hb, pureSpatialBoost_preserves_square hb,
    pureSpatialBoost_preserves_square hb, ← spacetime_polarization] at h
  linarith

private theorem velocityBlock_matrix (b : ℝ) :
    LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (velocityMap b) = velocityMatrix b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, velocityMap, velocityMatrix]

private theorem velocityBlock_cancel {b : ℝ} (hb : |b| < 1) :
    (velocityMap (-b)).comp (velocityMap b) = LinearMap.id := by
  let basis := Module.Basis.finTwoProd ℝ
  apply (LinearMap.toMatrix basis basis).injective
  rw [LinearMap.toMatrix_comp basis basis basis, LinearMap.toMatrix_id,
    velocityBlock_matrix, velocityBlock_matrix, ← velocityMatrix_inv hb]
  apply Matrix.nonsing_inv_mul
  rw [velocityMatrix_eq_boost_neg_artanh hb, det_boostMatrix]
  exact isUnit_one

private theorem axisBoost_cancel (e : E) (he : ‖e‖ = 1) {b : ℝ} (hb : |b| < 1) (w : ℝ × E) :
    axisBoost e he (-b) (axisBoost e he b w) = w := by
  let S := axisSplit e he
  change S.symm (LinearMap.prodMap (velocityMap (-b)) LinearMap.id
    (S (S.symm (LinearMap.prodMap (velocityMap b) LinearMap.id (S w))))) = w
  rw [LinearEquiv.apply_symm_apply]
  change S.symm (velocityMap (-b) (velocityMap b (S w).1), (S w).2) = w
  rw [← LinearMap.comp_apply, velocityBlock_cancel hb]
  exact S.symm_apply_apply w

private theorem axisBoost_neg_axis (e : E) (he : ‖e‖ = 1) (hne : ‖-e‖ = 1) (b : ℝ) :
    axisBoost (-e) hne b = axisBoost e he (-b) := by
  apply LinearMap.ext
  intro w
  rw [axisBoost_apply, axisBoost_apply]
  have hf : velocityFactor (-b) = velocityFactor b := by simp [velocityFactor]
  simp only [hf, inner_neg_left]
  refine Prod.ext (by ring) ?_
  have h : -(velocityFactor b * (-inner ℝ e w.2 - b * w.1)) =
      velocityFactor b * (inner ℝ e w.2 - -b * w.1) := by ring
  simp only [smul_neg, neg_smul, neg_neg]
  rw [← neg_smul, h]

/-- Reversing the velocity vector gives the inverse transform on every event.
Math Workspace anchor: h-d52369ccfcd65434 -/
theorem pureSpatialBoost_inverse {β : E} (hb : ‖β‖ < 1) (w : ℝ × E) :
    pureSpatialBoost (-β) (pureSpatialBoost β w) = w := by
  classical
  by_cases h : β = 0
  · simp [h, pureSpatialBoost_zero]
  · simp only [pureSpatialBoost, dif_neg h, dif_neg (neg_ne_zero.mpr h), norm_neg, smul_neg]
    rw [axisBoost_neg_axis _ (normalized_axis h)]
    exact axisBoost_cancel _ (normalized_axis h) (by simpa only [abs_of_nonneg (norm_nonneg β)]) w

/-- In finite spatial dimension the full spacetime determinant of a pure boost is one.
Math Workspace anchor: h-d52369ccfcd65434 -/
theorem pureSpatialBoost_det [FiniteDimensional ℝ E] {β : E} (hb : ‖β‖ < 1) :
    LinearMap.det (pureSpatialBoost β) = 1 := by
  classical
  by_cases h : β = 0
  · simp [h, pureSpatialBoost_zero]
  · have hbn : |‖β‖| < 1 := by simpa only [abs_of_nonneg (norm_nonneg β)]
    rw [pureSpatialBoost, dif_neg h, axisBoost, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
      LinearMap.det_prodMap, LinearMap.det_id, mul_one,
      ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), velocityBlock_matrix,
      velocityMatrix_eq_boost_neg_artanh hbn, det_boostMatrix]

private theorem axisBoost_preserves_future {e : E} (he : ‖e‖ = 1) {b : ℝ} (hb : |b| < 1)
    {w : ℝ × E} (hw : w ∈ futureCausalCone E) : axisBoost e he b w ∈ futureCausalCone E := by
  change ‖w.2‖ ≤ w.1 at hw
  have ht : 0 ≤ w.1 := (norm_nonneg _).trans hw
  have hDot : b * inner ℝ e w.2 ≤ w.1 := calc
    _ ≤ |b * inner ℝ e w.2| := le_abs_self _
    _ = |b| * |inner ℝ e w.2| := abs_mul _ _
    _ ≤ |b| * w.1 := by
      have hd : |inner ℝ e w.2| ≤ ‖w.2‖ := by simpa only [he, one_mul] using abs_real_inner_le_norm e w.2
      exact mul_le_mul_of_nonneg_left (hd.trans hw) (abs_nonneg _)
    _ ≤ w.1 := mul_le_of_le_one_left ht hb.le
  have htime : 0 ≤ (axisBoost e he b w).1 := by
    rw [axisBoost_apply]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sub_nonneg.mpr hDot)
  have hSquare : 0 ≤ spacetimeSquare w := by
    rw [spacetimeSquare_eq, sub_nonneg]
    exact (sq_le_sq₀ (norm_nonneg _) ht).2 hw
  have hSquare' := (axisBoost_square he hb w).symm ▸ hSquare
  rw [spacetimeSquare_eq, sub_nonneg] at hSquare'
  exact (sq_le_sq₀ (norm_nonneg _) htime).1 hSquare'

private theorem pureSpatialBoost_preserves_future {β : E} (hb : ‖β‖ < 1) {w : ℝ × E}
    (hw : w ∈ futureCausalCone E) : pureSpatialBoost β w ∈ futureCausalCone E := by
  classical
  by_cases h : β = 0
  · simpa [h, pureSpatialBoost_zero]
  · rw [pureSpatialBoost, dif_neg h]
    exact axisBoost_preserves_future (normalized_axis h) (by simpa only [abs_of_nonneg (norm_nonneg β)]) hw

/-- A subluminal pure boost maps the full closed future cone onto itself, including its null boundary.
Math Workspace anchor: h-d52369ccfcd65434 -/
theorem pureSpatialBoost_future_cone {β : E} (hb : ‖β‖ < 1) :
    pureSpatialBoost β '' futureCausalCone E = futureCausalCone E := by
  have hneg : ‖-β‖ < 1 := by simpa only [norm_neg]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact pureSpatialBoost_preserves_future hb hw
  · intro w hw
    refine ⟨pureSpatialBoost (-β) w, pureSpatialBoost_preserves_future hneg hw, ?_⟩
    simpa only [neg_neg] using pureSpatialBoost_inverse hneg w

/-- Applying a pure boost and a common translation leaves causal precedence equivalent.
Math Workspace anchor: h-d52369ccfcd65434 -/
theorem pureSpatialBoost_affine_precedes {β : E} (hb : ‖β‖ < 1) (A B d : ℝ × E) :
    CausalPrecedes (pureSpatialBoost β A + d) (pureSpatialBoost β B + d) ↔ CausalPrecedes A B := by
  change (pureSpatialBoost β B + d) - (pureSpatialBoost β A + d) ∈ futureCausalCone E ↔
    B - A ∈ futureCausalCone E
  rw [add_sub_add_right_eq_sub, ← map_sub]
  constructor
  · intro h
    have hneg : ‖-β‖ < 1 := by simpa only [norm_neg]
    simpa only [pureSpatialBoost_inverse hb] using pureSpatialBoost_preserves_future hneg h
  · exact pureSpatialBoost_preserves_future hb

end

end MathLibrary.MathematicalRelativity
