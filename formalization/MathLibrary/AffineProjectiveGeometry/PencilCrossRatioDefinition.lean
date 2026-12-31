import MathLibrary.AffineProjectiveGeometry.PencilParameterSpaces

namespace MathLibrary.AffineProjectiveGeometry.PencilCrossRatioDefinition

open Module ProjectivePlaneDuality ProjectiveCrossRatio PencilParameterSpaces
open ProjectiveDualTransversal (chartPoint lineCrossRatio lineCrossRatio_equiv)
open scoped Matrix

noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The determinant of the two coordinates columns in a chosen basis of the line space. -/
def lineBracket (b : Basis (Fin 2) ℝ W) (v w : W) : ℝ := bracket (b.equivFun v) (b.equivFun w)

/-- The two-coordinate determinant vanishes exactly when the nonzero representatives give the same point. -/
theorem lineBracket_eq_zero_iff (b : Basis (Fin 2) ℝ W) {v w : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    lineBracket b v w = 0 ↔ Projectivization.mk ℝ v hv = Projectivization.mk ℝ w hw := by
  have h := bracket_eq_zero_iff (b.equivFun.map_ne_zero_iff.mpr hv) (b.equivFun.map_ne_zero_iff.mpr hw)
  unfold lineBracket
  rw [h]
  have he := (Projectivization.map_injective b.equivFun.toLinearMap b.equivFun.injective).eq_iff
    (a := Projectivization.mk ℝ v hv) (b := Projectivization.mk ℝ w hw)
  simpa only [Projectivization.map_mk] using he

/-- Math Workspace anchor: h-0299810e1c717387. The chapter-three convention gives the
stated four determinants in any line space. -/
theorem lineCrossRatio_representatives (b : Basis (Fin 2) ℝ W) (v : Fin 4 → W) (hv : ∀ i, v i ≠ 0)
    (hP : Function.Injective fun i => Projectivization.mk ℝ (v i) (hv i)) :
    lineCrossRatio b (fun i => Projectivization.mk ℝ (v i) (hv i)) hP =
      lineBracket b (v 0) (v 2) * lineBracket b (v 1) (v 3) /
        (lineBracket b (v 0) (v 3) * lineBracket b (v 1) (v 2)) := by
  unfold lineCrossRatio lineBracket chartPoint
  simp only [Projectivization.map_mk]
  apply crossRatio_mk

/-- For distinct points the denominator of the representative formula is nonzero. -/
theorem lineCrossRatio_denominator (b : Basis (Fin 2) ℝ W) (v : Fin 4 → W) (hv : ∀ i, v i ≠ 0)
    (hP : Function.Injective fun i => Projectivization.mk ℝ (v i) (hv i)) :
    lineBracket b (v 0) (v 3) * lineBracket b (v 1) (v 2) ≠ 0 := by
  rw [mul_ne_zero_iff, ne_eq, ne_eq, lineBracket_eq_zero_iff b (hv 0) (hv 3), lineBracket_eq_zero_iff b (hv 1) (hv 2)]
  exact ⟨hP.ne (by decide), hP.ne (by decide)⟩

/-- Changing the chosen basis of the same two-dimensional space preserves the cross ratio. -/
theorem lineCrossRatio_basis (b c : Basis (Fin 2) ℝ W) (P : Fin 4 → Projectivization ℝ W)
    (hP : Function.Injective P) : lineCrossRatio c P hP = lineCrossRatio b P hP := by
  simpa only [LinearEquiv.refl_toLinearMap, Projectivization.map_id, id_eq] using
    lineCrossRatio_equiv b c (LinearEquiv.refl ℝ W) P hP

/-- Scaling each representative by a nonzero scalar leaves the determinant ratio unchanged. -/
theorem lineCrossRatio_rescale (b : Basis (Fin 2) ℝ W) (u v w z : W) {a c d e : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    lineBracket b (a • u) (d • w) * lineBracket b (c • v) (e • z) /
        (lineBracket b (a • u) (e • z) * lineBracket b (c • v) (d • w)) =
      lineBracket b u w * lineBracket b v z / (lineBracket b u z * lineBracket b v w) := by
  simpa only [crossRatioOfVectors, lineBracket, map_smul] using
    crossRatioOfVectors_scale ha hc hd he (b.equivFun u) (b.equivFun v) (b.equivFun w) (b.equivFun z)

/-- Representatives of two distinct points in a two-dimensional space form a basis. -/
theorem exists_basis_of_distinct (hDim : finrank ℝ W = 2) {v w : W} (hv : v ≠ 0) (hw : w ≠ 0)
    (hne : Projectivization.mk ℝ v hv ≠ Projectivization.mk ℝ w hw) :
    ∃ b : Basis (Fin 2) ℝ W, b 0 = v ∧ b 1 = w := by
  have hLI : LinearIndependent ℝ (![v, w] : Fin 2 → W) := (LinearIndependent.pair_iff' hv).mpr (fun a ha =>
    hne ((Projectivization.mk_eq_mk_iff' ℝ w v hw hv).mpr ⟨a, ha⟩).symm)
  have hCard : Fintype.card (Fin 2) = finrank ℝ W := by rw [Fintype.card_fin, hDim]
  let b := basisOfLinearIndependentOfCardEqFinrank hLI hCard
  have h := coe_basisOfLinearIndependentOfCardEqFinrank hLI hCard
  exact ⟨b, congrFun h 0, congrFun h 1⟩

/-- In a point row the formula is taken in the underlying two-dimensional vector space. -/
def pointRowCrossRatio (L : Line W) (b : Basis (Fin 2) ℝ L.val) (P : Fin 4 → PointRow L)
    (hP : Function.Injective P) : ℝ :=
  lineCrossRatio b (fun i => (pointRowParameters L).symm (P i)) ((pointRowParameters L).symm.injective.comp hP)

/-- For a pencil the formula uses the two-dimensional space of its actual functionals. -/
def pencilCrossRatio [FiniteDimensional ℝ W] (hDim : finrank ℝ W = 3) (C : Projectivization ℝ W)
    (b : Basis (Fin 2) ℝ (dualLine hDim C).val) (M : Fin 4 → PencilAt C) (hM : Function.Injective M) : ℝ :=
  lineCrossRatio b (fun i => pencilParameters hDim C (M i)) ((pencilParameters hDim C).injective.comp hM)

/-- The determinant of finite affine representatives is the difference of their finite coordinates. -/
theorem bracket_finite_coordinates (s t : ℝ) : bracket ![s, 1] ![t, 1] = s - t := by simp [bracket]

end

end MathLibrary.AffineProjectiveGeometry.PencilCrossRatioDefinition
