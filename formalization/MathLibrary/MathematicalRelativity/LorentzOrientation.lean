import MathLibrary.MathematicalRelativity.LorentzBoost
import MathLibrary.MathematicalRelativity.MinkowskiOrthogonal
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Classification of the proper, time-orientation-preserving Lorentz transformations -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

/-- The matrix of a linear equivalence in the ordered standard time-space basis.
Math Workspace anchor: h-5d4fe6755a2a5f99 -/
def minkowskiMatrix (L : MinkowskiPlane ≃ₗ[ℝ] MinkowskiPlane) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) L.toLinearMap

/-- Both columns of the actual standard matrix are the images of the coordinate vectors.
Math Workspace anchor: h-5d4fe6755a2a5f99 -/
theorem minkowskiMatrix_entries (L : MinkowskiPlane ≃ₗ[ℝ] MinkowskiPlane) :
    minkowskiMatrix L = !![(L (1, 0)).1, (L (0, 1)).1; (L (1, 0)).2, (L (0, 1)).2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiMatrix, LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr]

/-- A Lorentz transformation of determinant one and positive time direction has a boost matrix.
Math Workspace anchor: h-5d4fe6755a2a5f99 -/
theorem lorentz_matrix_eq_boost_of_positive {L : MinkowskiPlane ≃ₗ[ℝ] MinkowskiPlane}
    (hL : IsLorentz L) (hdet : (minkowskiMatrix L).det = 1) (ht : 0 < (L (1, 0)).1) :
    minkowskiMatrix L = boostMatrix (Real.log ((L (1, 0)).1 + (L (1, 0)).2)) := by
  let u := L (1, 0)
  let w := L (0, 1)
  have htime : 0 < u.1 := ht
  have huq : quadraticForm u = 1 := (hL (1, 0)).trans quadraticForm_on_axes.1
  have hsq : u.1 ^ 2 - u.2 ^ 2 = 1 := (quadraticForm_apply u).symm.trans huq
  have habs : |u.2| < u.1 := by
    have hs : u.2 ^ 2 < u.1 ^ 2 := by linarith
    have ha := sq_lt_sq.mp hs
    rwa [abs_of_pos htime] at ha
  have hplus : 0 < u.1 + u.2 := by linarith [(abs_lt.mp habs).1]
  let η := Real.log (u.1 + u.2)
  have he : Real.exp η = u.1 + u.2 := Real.exp_log hplus
  have hen : Real.exp (-η) = u.1 - u.2 := by
    rw [Real.exp_neg, he, ← one_div]
    apply (div_eq_iff hplus.ne').2
    nlinarith
  have hfirst : u = (Real.cosh η, Real.sinh η) := by
    refine Prod.ext ?_ ?_
    · change u.1 = Real.cosh η
      rw [Real.cosh_eq, he, hen]
      ring
    · change u.2 = Real.sinh η
      rw [Real.sinh_eq, he, hen]
      ring
  have hu : u ≠ 0 := by
    intro hz
    simp [hz] at htime
  have hpair : pairing u w = 0 := by
    calc
      _ = pairing (1, 0) (0, 1) := hL.preserves_pairing (1, 0) (0, 1)
      _ = _ := by norm_num [pairing_apply]
  obtain ⟨r, hr⟩ := (pairing_eq_zero_iff_smul_swap u w hu).1 hpair
  have hd : (minkowskiMatrix L).det = r := by
    rw [minkowskiMatrix_entries, Matrix.det_fin_two_of]
    change u.1 * w.2 - w.1 * u.2 = r
    rw [← hr]
    calc
      _ = r * (u.1 ^ 2 - u.2 ^ 2) := by
        simp [Prod.smul_def, smul_eq_mul]
        ring
      _ = _ := by rw [hsq, mul_one]
  have hone : r = 1 := hd.symm.trans hdet
  have hsecond : w = (u.2, u.1) := by simpa only [hone, one_smul] using hr.symm
  rw [minkowskiMatrix_entries]
  change !![u.1, w.1; u.2, w.2] = boostMatrix η
  rw [hsecond, hfirst, boostMatrix]

/-- The two orientation conditions are equivalent to a unique real boost parameter.
Math Workspace anchor: h-5d4fe6755a2a5f99 -/
theorem lorentz_matrix_boost_existsUnique_iff {L : MinkowskiPlane ≃ₗ[ℝ] MinkowskiPlane}
    (hL : IsLorentz L) :
    (∃! η : ℝ, minkowskiMatrix L = boostMatrix η) ↔
      (minkowskiMatrix L).det = 1 ∧ 0 < (L (1, 0)).1 := by
  constructor
  · rintro ⟨η, hη, _⟩
    refine ⟨by rw [hη, det_boostMatrix], ?_⟩
    have hentry := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hη
    rw [minkowskiMatrix_entries] at hentry
    change (L (1, 0)).1 = Real.cosh η at hentry
    rw [hentry]
    exact Real.cosh_pos η
  · rintro ⟨hd, ht⟩
    have he := lorentz_matrix_eq_boost_of_positive hL hd ht
    exact ⟨_, he, fun _ h => boostMatrix_injective (h.symm.trans he)⟩

/-- Negate the space coordinate and keep the time coordinate.
Math Workspace anchor: h-5d4fe6755a2a5f99 -/
def minkowskiSpaceReflection : MinkowskiPlane ≃ₗ[ℝ] MinkowskiPlane :=
  (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ)

/-- Negate both coordinates.
Math Workspace anchor: h-5d4fe6755a2a5f99 -/
def minkowskiSignReversal : MinkowskiPlane ≃ₗ[ℝ] MinkowskiPlane :=
  LinearEquiv.neg ℝ

/-- The two named Lorentz maps witness the independence of the orientation conditions.
Math Workspace anchor: h-5d4fe6755a2a5f99 -/
theorem lorentz_orientation_counterexamples :
    (IsLorentz minkowskiSpaceReflection ∧ (minkowskiSpaceReflection (1, 0)).1 = 1 ∧
      (minkowskiMatrix minkowskiSpaceReflection).det = -1) ∧
    (IsLorentz minkowskiSignReversal ∧ (minkowskiSignReversal (1, 0)).1 = -1 ∧
      (minkowskiMatrix minkowskiSignReversal).det = 1) := by
  refine ⟨⟨?_, rfl, ?_⟩, ⟨?_, rfl, ?_⟩⟩
  · intro v
    change quadraticForm (v.1, -v.2) = quadraticForm v
    simp [quadraticForm_apply]
  · rw [minkowskiMatrix_entries, Matrix.det_fin_two_of]
    norm_num [minkowskiSpaceReflection, LinearEquiv.prodCongr_apply, LinearEquiv.neg_apply]
  · exact fun v => quadraticForm.map_neg v
  · rw [minkowskiMatrix_entries, Matrix.det_fin_two_of]
    norm_num [minkowskiSignReversal, LinearEquiv.neg_apply]

end

end MathLibrary.MathematicalRelativity
