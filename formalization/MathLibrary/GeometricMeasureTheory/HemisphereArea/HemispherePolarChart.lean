import MathLibrary.GeometricMeasureTheory.HemisphereArea.ClosedHemisphereArea

namespace MathLibrary.GeometricMeasureTheory

open Metric Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev asComplex : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private noncomputable def shiftPolarAngle (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 - Real.pi)

/-- The polar chart with the positive horizontal ray at the angle seam.

Math Workspace anchor: h-457ba871783f57ca
-/
noncomputable def hemispherePolarParameter (p : ℝ × ℝ) : Plane :=
  asComplex.symm (-(Complex.polarCoord.symm (shiftPolarAngle p)))

private theorem shifted_mem_polar_target {p : ℝ × ℝ} {R : ℝ}
    (hp : p ∈ Ioo 0 R ×ˢ Ioo 0 (2 * Real.pi)) :
    shiftPolarAngle p ∈ Complex.polarCoord.target := by
  rw [Complex.polarCoord_target]
  refine ⟨hp.1.1, ?_⟩
  change -Real.pi < p.2-Real.pi ∧ p.2-Real.pi < Real.pi
  exact ⟨by linarith only [hp.2.1], by linarith only [hp.2.2]⟩

private theorem neg_asComplex_polar_source_iff {x : Plane} :
    -asComplex x ∈ Complex.polarCoord.source ↔ x 0 < 0 ∨ x 1 ≠ 0 := by
  rw [Complex.polarCoord_source, Complex.mem_slitPlane_iff]
  change 0 < (-Complex.orthonormalBasisOneI.repr.symm x).re ∨
    (-Complex.orthonormalBasisOneI.repr.symm x).im ≠ 0 ↔ _
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

private theorem hemispherePolarParameter_mem_source {R : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Ioo 0 R ×ˢ Ioo 0 (2 * Real.pi)) :
    hemispherePolarParameter p ∈ ball (0 : Plane) R \ hemispherePolarSeam R := by
  have hNorm : ‖hemispherePolarParameter p‖ = p.1 := by
    rw [hemispherePolarParameter, LinearIsometryEquiv.norm_map, norm_neg, Complex.norm_polarCoord_symm]
    exact abs_of_pos hp.1.1
  have hb : hemispherePolarParameter p ∈ ball (0 : Plane) R := by
    rw [mem_ball, dist_zero_right, hNorm]
    exact hp.1.2
  have hs : -asComplex (hemispherePolarParameter p) ∈ Complex.polarCoord.source := by
    simpa only [hemispherePolarParameter, LinearIsometryEquiv.apply_symm_apply, neg_neg] using
      Complex.polarCoord.symm.mapsTo (shifted_mem_polar_target hp)
  refine ⟨hb, ?_⟩
  have hs' := neg_asComplex_polar_source_iff.mp hs
  simpa only [hemispherePolarSeam, mem_inter_iff, hb, true_and, mem_setOf_eq, not_and_or, not_le] using hs'

/-- The two Cartesian coordinates use the ordinary cosine and sine of the
unshifted angle in the book's parameter rectangle.

Math Workspace anchor: h-457ba871783f57ca
-/
theorem hemispherePolarParameter_coordinates (p : ℝ × ℝ) :
    hemispherePolarParameter p 0 = p.1 * Real.cos p.2 ∧
      hemispherePolarParameter p 1 = p.1 * Real.sin p.2 := by
  simp [hemispherePolarParameter, asComplex, shiftPolarAngle,
    Complex.orthonormalBasisOneI_repr_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Real.cos_sub_pi, Real.sin_sub_pi]

/-- The book's polar rectangle parametrizes the open disk away from
the positive horizontal ray and its center.

Math Workspace anchor: h-457ba871783f57ca
-/
theorem hemispherePolarParameter_bijOn (R : ℝ) :
    BijOn hemispherePolarParameter (Ioo 0 R ×ˢ Ioo 0 (2 * Real.pi))
      (ball (0 : Plane) R \ hemispherePolarSeam R) := by
  refine ⟨fun _ hp => hemispherePolarParameter_mem_source hp, ?_, ?_⟩
  · intro p hp q hq hEq
    have hComplex : Complex.polarCoord.symm (shiftPolarAngle p) =
        Complex.polarCoord.symm (shiftPolarAngle q) := neg_injective (asComplex.symm.injective hEq)
    have hShift := Complex.polarCoord.symm.injOn
      (shifted_mem_polar_target hp) (shifted_mem_polar_target hq) hComplex
    have hFirst := congrArg (fun z : ℝ × ℝ => z.1) hShift
    have hSecond := congrArg (fun z : ℝ × ℝ => z.2) hShift
    change p.2 - Real.pi = q.2 - Real.pi at hSecond
    exact Prod.ext hFirst (by linarith only [hSecond])
  · intro x hx
    have hx' : x 0 < 0 ∨ x 1 ≠ 0 := by
      have hxBall := hx.1
      simpa only [hemispherePolarSeam, mem_inter_iff, hxBall, true_and, mem_setOf_eq, not_and_or,
        not_le] using hx.2
    have hxSource := neg_asComplex_polar_source_iff.mpr hx'
    let q := Complex.polarCoord (-asComplex x)
    have hq := Complex.polarCoord_target ▸ Complex.polarCoord.mapsTo hxSource
    let p : ℝ × ℝ := (q.1, q.2 + Real.pi)
    have hRad : p.1 < R := by
      have hBall : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx.1
      simpa only [p, q, Complex.polarCoord_apply, norm_neg, asComplex.norm_map] using hBall
    have hLower : 0 < p.2 := by
      change 0 < q.2 + Real.pi
      linarith only [hq.2.1]
    have hUpper : p.2 < 2 * Real.pi := by
      change q.2 + Real.pi < 2 * Real.pi
      linarith only [hq.2.2]
    have hp : p ∈ Ioo 0 R ×ˢ Ioo 0 (2 * Real.pi) := ⟨⟨hq.1, hRad⟩, hLower, hUpper⟩
    have hShift : shiftPolarAngle p = q := Prod.ext rfl (add_sub_cancel_right _ _)
    refine ⟨p, hp, ?_⟩
    rw [hemispherePolarParameter, hShift, Complex.polarCoord.left_inv hxSource, neg_neg,
      LinearIsometryEquiv.symm_apply_apply]

end MathLibrary.GeometricMeasureTheory
