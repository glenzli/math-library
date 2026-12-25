import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

namespace MathLibrary.Geometry

open MeasureTheory
open scoped BigOperators InnerProductSpace Matrix

noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gram volume of a finite family of vectors. -/
def realGramVolume [Fintype I] [DecidableEq I] (w : I → E) : ℝ :=
  Real.sqrt (Matrix.gram ℝ w).det

private theorem gram_perpendicular_entry (v : E) (hv : v ≠ 0) (x y : E) :
    ⟪(ℝ ∙ v)ᗮ.orthogonalProjection x, (ℝ ∙ v)ᗮ.orthogonalProjection y⟫_ℝ =
      ⟪x, y⟫_ℝ - ⟪x, v⟫_ℝ * ⟪v, y⟫_ℝ / ‖v‖ ^ 2 := by
  change ⟪(ℝ ∙ v)ᗮ.starProjection x, (ℝ ∙ v)ᗮ.starProjection y⟫_ℝ = _
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, Submodule.starProjection_singleton]
  change ⟪x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v, y - (⟪v, y⟫_ℝ / ‖v‖ ^ 2) • v⟫_ℝ = _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm v x]
  field_simp [norm_ne_zero_iff.mpr hv]
  ring

variable [Fintype I] [DecidableEq I]

/-- The Gram determinant of the family with the last vector appended factors
into its squared length and the Gram determinant of the orthogonal projections. -/
theorem real_gram_perpendicular_det (w : I → E) (v : E) (hv : v ≠ 0) :
    (Matrix.gram ℝ (Sum.elim w (fun _ : Unit => v))).det =
      ‖v‖ ^ 2 * (Matrix.gram ℝ ((ℝ ∙ v)ᗮ.orthogonalProjection ∘ w)).det := by
  let c : ℝ := ‖v‖ ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  let B : Matrix I Unit ℝ := fun i _ => ⟪w i, v⟫_ℝ
  let C : Matrix Unit I ℝ := fun _ j => ⟪v, w j⟫_ℝ
  let D : Matrix Unit Unit ℝ := fun _ _ => c
  let Dinv : Matrix Unit Unit ℝ := fun _ _ => c⁻¹
  haveI : Invertible D :=
    { invOf := Dinv
      invOf_mul_self := by
        ext i j
        cases i
        cases j
        simp [Matrix.mul_apply, D, Dinv, hc]
      mul_invOf_self := by
        ext i j
        cases i
        cases j
        simp [Matrix.mul_apply, D, Dinv, hc] }
  have hblock : Matrix.gram ℝ (Sum.elim w (fun _ : Unit => v)) =
      Matrix.fromBlocks (Matrix.gram ℝ w) B C D := by
    ext i j
    cases i <;> cases j <;> simp [B, C, D, c]
  have hD : D.det = c := by simp [D, Matrix.det_unique]
  have hSchur : (Matrix.gram ℝ w) - B * ⅟D * C =
      Matrix.gram ℝ ((ℝ ∙ v)ᗮ.orthogonalProjection ∘ w) := by
    have hinv : ⅟D = Dinv := invOf_eq_right_inv (by
      ext i j
      cases i
      cases j
      simp [Matrix.mul_apply, D, Dinv, hc])
    rw [hinv]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.gram_apply, B, C, Dinv,
      Fintype.sum_unique, Function.comp_apply, gram_perpendicular_entry v hv, c]
    ring
  rw [hblock, Matrix.det_fromBlocks₂₂, hD, hSchur]

/-- An appended nonzero vector contributes its length after projecting all
other vectors to its orthogonal complement. -/
theorem real_gram_perpendicular_volume (w : I → E) (v : E) (hv : v ≠ 0) :
    realGramVolume (Sum.elim w (fun _ : Unit => v)) =
      ‖v‖ * realGramVolume ((ℝ ∙ v)ᗮ.orthogonalProjection ∘ w) := by
  rw [realGramVolume, real_gram_perpendicular_det w v hv, Real.sqrt_mul (sq_nonneg ‖v‖), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg v)]
  rfl

/-- The Gram volume is zero for a linearly dependent family. -/
theorem real_gram_volume_eq_zero_of_dependent (w : I → E) (hdep : ¬ LinearIndependent ℝ w) :
    realGramVolume w = 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨a, ha, i, hi⟩ := hdep
  have hne : a ≠ 0 := by
    intro h
    exact hi (congrFun h i)
  have hz : (Matrix.gram ℝ w) *ᵥ a = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.gram_apply, Pi.zero_apply]
    have h := congrArg (fun y => ⟪w j, y⟫_ℝ) ha
    simp only [inner_sum, real_inner_smul_right, inner_zero_right] at h
    simpa only [mul_comm] using h
  rw [realGramVolume, Matrix.exists_mulVec_eq_zero_iff.mp ⟨a, hne, hz⟩, Real.sqrt_zero]

theorem real_gram_volume_empty [IsEmpty I] (w : I → E) : realGramVolume w = 1 := by
  simp [realGramVolume]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- In a full orthonormal coordinate frame, the Gram volume is the absolute
value of the determinant of the columns of coordinates. -/
theorem real_gram_volume_eq_abs_det (b : OrthonormalBasis I ℝ E) (w : I → E) :
    realGramVolume w = |(Matrix.of fun i j => b.repr (w j) i).det| := by
  let A : Matrix I I ℝ := Matrix.of fun i j => b.repr (w j) i
  have hGram : Matrix.gram ℝ w = Aᴴ * A := Matrix.gram_eq_conjTranspose_mul b w
  rw [realGramVolume, hGram, Matrix.det_mul, Matrix.det_conjTranspose]
  change Real.sqrt (A.det * A.det) = |A.det|
  rw [← pow_two, Real.sqrt_sq_eq_abs]

/-- In orthonormal coordinates the Gram volume equals the Lebesgue volume
of the actual parallelepiped spanned by the family. -/
theorem real_gram_volume_eq_parallelepiped_volume (b : OrthonormalBasis I ℝ E) (w : I → E) :
    realGramVolume w = (volume (parallelepiped w)).toReal := by
  let A : Matrix I I ℝ := Matrix.of fun i j => b.repr (w j) i
  have hA : b.toBasis.det w = A.det := by
    rw [Module.Basis.det_apply]
    rfl
  rw [← b.addHaar_eq_volume, Measure.addHaar_parallelepiped, ENNReal.toReal_ofReal (abs_nonneg _),
    real_gram_volume_eq_abs_det b, hA]

omit [MeasurableSpace E] [BorelSpace E] in
/-- An independent family has its intrinsic parallelepiped volume in its span,
measured using orthonormal coordinates. -/
theorem real_gram_volume_intrinsic (w : I → E) (hw : LinearIndependent ℝ w) :
    ∃ f : Submodule.span ℝ (Set.range w) ≃ₗᵢ[ℝ] EuclideanSpace ℝ I,
      realGramVolume w = (volume (parallelepiped (fun i =>
        f ⟨w i, Submodule.subset_span (Set.mem_range_self i)⟩))).toReal := by
  let S := Submodule.span ℝ (Set.range w)
  have hcard : Module.finrank ℝ S = Fintype.card I := finrank_span_eq_card hw
  let b : OrthonormalBasis I ℝ S :=
    (stdOrthonormalBasis ℝ S).reindex (Fintype.equivFinOfCardEq hcard.symm).symm
  let lifted (i : I) : S := ⟨w i, Submodule.subset_span (Set.mem_range_self i)⟩
  let w' (i : I) := b.repr (lifted i)
  refine ⟨b.repr, ?_⟩
  change realGramVolume w = (volume (parallelepiped w')).toReal
  have hGram : Matrix.gram ℝ w' = Matrix.gram ℝ w := by
    ext i j
    exact b.repr.inner_map_map (lifted i) (lifted j)
  calc
    _ = realGramVolume w' := by rw [realGramVolume, realGramVolume, hGram]
    _ = _ := real_gram_volume_eq_parallelepiped_volume (EuclideanSpace.basisFun I ℝ) w'

end
end MathLibrary.Geometry
