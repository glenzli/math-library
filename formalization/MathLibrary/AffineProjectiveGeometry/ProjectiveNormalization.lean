import MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatio

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveNormalization

open ProjectiveCrossRatio
open scoped Matrix

noncomputable section

/-- The domain for normalization of an ordered triple of projective points. -/
def TripleDistinct (A B C : Point) : Prop := A ≠ B ∧ A ≠ C ∧ B ≠ C

private theorem bracket_mk_ne {u v : Coordinates} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv) : bracket u v ≠ 0 :=
  fun hdet => h ((bracket_eq_zero_iff hu hv).mp hdet)

private def normalizationEntries (u v w : Coordinates) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-bracket u w * v 1, bracket u w * v 0;
    -bracket v w * u 1, bracket v w * u 0]

private theorem normalizationEntries_det (u v w : Coordinates) :
    (normalizationEntries u v w).det = -(bracket u w * bracket v w * bracket u v) := by
  rw [normalizationEntries, Matrix.det_fin_two_of]
  unfold bracket
  ring

/-- The invertible normalization matrix for three nonproportional homogeneous representatives. -/
def normalizationFromVectors (u v w : Coordinates) (huv : bracket u v ≠ 0)
    (huw : bracket u w ≠ 0) (hvw : bracket v w ≠ 0) : ProjectiveMatrix :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (normalizationEntries u v w) (by
    rw [normalizationEntries_det]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero huw hvw) huv))

/-- Matrix multiplication gives the two determinants in the normalization formula. -/
theorem normalizationFromVectors_mulVec (u v w z : Coordinates) (huv : bracket u v ≠ 0)
    (huw : bracket u w ≠ 0) (hvw : bracket v w ≠ 0) :
    (normalizationFromVectors u v w huv huw hvw : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z =
      ![bracket u w * bracket v z, bracket v w * bracket u z] := by
  funext i
  fin_cases i <;>
    simp [normalizationFromVectors, normalizationEntries, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bracket] <;> ring

/-- Formula (3.2) evaluated at any nonzero homogeneous representative. -/
theorem normalizationFromVectors_rep (u v w z : Coordinates) (huv : bracket u v ≠ 0)
    (huw : bracket u w ≠ 0) (hvw : bracket v w ≠ 0) (hz : z ≠ 0) :
    ∃ h : (![bracket u w * bracket v z, bracket v w * bracket u z] : Coordinates) ≠ 0,
      transform (normalizationFromVectors u v w huv huw hvw) (Projectivization.mk ℝ z hz) =
        Projectivization.mk ℝ ![bracket u w * bracket v z, bracket v w * bracket u z] h := by
  let M := normalizationFromVectors u v w huv huw hvw
  let f := (Matrix.GeneralLinearGroup.toLin M).toLinearEquiv
  have hn : f z ≠ 0 := fun h => hz (f.injective (h.trans f.map_zero.symm))
  have he : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z = ![bracket u w * bracket v z, bracket v w * bracket u z] :=
    normalizationFromVectors_mulVec u v w z huv huw hvw
  have he' : f z = _ := he
  refine ⟨fun h => hn (he'.trans h), ?_⟩
  simpa only [he] using transform_mk M hz

private theorem normalizationFromVectors_standard (u v w : Coordinates) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : bracket u v ≠ 0) (huw : bracket u w ≠ 0) (hvw : bracket v w ≠ 0) :
    transform (normalizationFromVectors u v w huv huw hvw) (Projectivization.mk ℝ u hu) = infinity ∧
      transform (normalizationFromVectors u v w huv huw hvw) (Projectivization.mk ℝ v hv) = finite 0 ∧
      transform (normalizationFromVectors u v w huv huw hvw) (Projectivization.mk ℝ w hw) = finite 1 := by
  obtain ⟨hn₁, h₁⟩ := normalizationFromVectors_rep u v w u huv huw hvw hu
  obtain ⟨hn₂, h₂⟩ := normalizationFromVectors_rep u v w v huv huw hvw hv
  obtain ⟨hn₃, h₃⟩ := normalizationFromVectors_rep u v w w huv huw hvw hw
  refine ⟨?_, ?_, ?_⟩
  · rw [h₁, mk_eq_infinity_iff]
    simp [bracket]
  · have hn₂' : (![bracket u w * bracket v v, bracket v w * bracket u v] : Coordinates) 1 ≠ 0 :=
      mul_ne_zero hvw huv
    rw [h₂, mk_eq_finite hn₂ hn₂']
    simp [bracket]
  · have hn₃' : (![bracket u w * bracket v w, bracket v w * bracket u w] : Coordinates) 1 ≠ 0 :=
      mul_ne_zero hvw huw
    rw [h₃, mk_eq_finite hn₃ hn₃']
    change finite ((bracket u w * bracket v w) / (bracket v w * bracket u w)) = finite 1
    rw [mul_comm (bracket u w) (bracket v w), div_self (mul_ne_zero hvw huw)]

private theorem eigencolumn_of_fixed (M : ProjectiveMatrix) (z : Coordinates) (hz : z ≠ 0)
    (h : transform M (Projectivization.mk ℝ z hz) = Projectivization.mk ℝ z hz) :
    ∃ a : ℝˣ, a • z = (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z := by
  rw [transform_mk] at h
  exact (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mp h

/-- A projective transformation fixing infinity, zero, and one fixes every point. -/
theorem transform_eq_id_of_fixes_standard (M : ProjectiveMatrix) (hInfinity : transform M infinity = infinity)
    (h₀ : transform M (finite 0) = finite 0) (h₁ : transform M (finite 1) = finite 1) : transform M = id := by
  obtain ⟨a, ha⟩ := eigencolumn_of_fixed M ![1, 0] infinityRep_ne_zero hInfinity
  obtain ⟨b, hb⟩ := eigencolumn_of_fixed M ![0, 1] (finiteRep_ne_zero 0) h₀
  obtain ⟨c, hc⟩ := eigencolumn_of_fixed M ![1, 1] (finiteRep_ne_zero 1) h₁
  let E : Matrix (Fin 2) (Fin 2) ℝ := M
  have ha₀ : (a : ℝ) = E 0 0 := by
    simpa [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Units.smul_def, smul_eq_mul] using congrFun ha 0
  have ha₁ : E 1 0 = 0 := by
    simpa [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Units.smul_def, smul_eq_mul] using (congrFun ha 1).symm
  have hb₀ : E 0 1 = 0 := by
    simpa [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Units.smul_def, smul_eq_mul] using (congrFun hb 0).symm
  have hc₀ : (c : ℝ) = E 0 0 := by
    simpa [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Units.smul_def, smul_eq_mul, hb₀] using congrFun hc 0
  have hc₁ : (c : ℝ) = E 1 1 := by
    simpa [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Units.smul_def, smul_eq_mul, ha₁] using congrFun hc 1
  have ha₂ : E 1 1 = (a : ℝ) := hc₁.symm.trans (hc₀.trans ha₀.symm)
  funext P
  induction P using Projectivization.ind with
  | h z hz =>
    rw [transform_mk, id_eq]
    apply (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mpr
    refine ⟨a, funext fun i => ?_⟩
    change (a • z) i = (E *ᵥ z) i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Units.smul_def, smul_eq_mul, ← ha₀, ha₁, hb₀, ha₂]

/-- Scaling an invertible matrix by a nonzero number preserves its point map. -/
theorem transform_eq_of_smul_matrix (M N : ProjectiveMatrix) {k : ℝ} (hk : k ≠ 0)
    (h : (M : Matrix (Fin 2) (Fin 2) ℝ) = k • (N : Matrix (Fin 2) (Fin 2) ℝ)) : transform M = transform N := by
  funext P
  induction P using Projectivization.ind with
  | h z hz =>
    rw [transform_mk, transform_mk]
    apply (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mpr
    refine ⟨Units.mk0 k hk, ?_⟩
    change k • ((N : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z) = (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z
    rw [h, Matrix.smul_mulVec]

/-- Two invertible matrices that normalize the same triple induce the same point map. -/
theorem transforms_eq_of_same_standard {A B C : Point} (M N : ProjectiveMatrix)
    (hM : transform M A = infinity ∧ transform M B = finite 0 ∧ transform M C = finite 1)
    (hN : transform N A = infinity ∧ transform N B = finite 0 ∧ transform N C = finite 1) :
    transform M = transform N := by
  have hInfinity : transform (M * N⁻¹) infinity = infinity := by
    nth_rw 1 [← hN.1]
    rw [transform_mul, transform_inv_left, hM.1]
  have h₀ : transform (M * N⁻¹) (finite 0) = finite 0 := by
    nth_rw 1 [← hN.2.1]
    rw [transform_mul, transform_inv_left, hM.2.1]
  have h₁ : transform (M * N⁻¹) (finite 1) = finite 1 := by
    nth_rw 1 [← hN.2.2]
    rw [transform_mul, transform_inv_left, hM.2.2]
  have he := transform_eq_id_of_fixes_standard (M * N⁻¹) hInfinity h₀ h₁
  funext P
  calc
    transform M P = transform (M * N⁻¹) (transform N P) := by rw [transform_mul, transform_inv_left]
    _ = transform N P := by rw [he, id_eq]

private theorem bracket_rep_ne {A B : Point} (h : A ≠ B) : bracket A.rep B.rep ≠ 0 := by
  apply bracket_mk_ne A.rep_nonzero B.rep_nonzero
  simpa only [Projectivization.mk_rep] using h

/-- The normalization matrix chosen from arbitrary representatives of the three points. -/
def normalizationMatrix (A B C : Point) (h : TripleDistinct A B C) : ProjectiveMatrix :=
  normalizationFromVectors A.rep B.rep C.rep (bracket_rep_ne h.1) (bracket_rep_ne h.2.1) (bracket_rep_ne h.2.2)

/-- The normalization sends the three specified points to infinity, zero, and one. -/
theorem normalization_standard {A B C : Point} (h : TripleDistinct A B C) :
    transform (normalizationMatrix A B C h) A = infinity ∧ transform (normalizationMatrix A B C h) B = finite 0 ∧
      transform (normalizationMatrix A B C h) C = finite 1 := by
  simpa only [normalizationMatrix, Projectivization.mk_rep] using
    normalizationFromVectors_standard A.rep B.rep C.rep A.rep_nonzero B.rep_nonzero C.rep_nonzero
      (bracket_rep_ne h.1) (bracket_rep_ne h.2.1) (bracket_rep_ne h.2.2)

/-- Math Workspace anchor: h-087023401d865bb1. Every distinct triple has a unique projective normalization. -/
theorem exists_unique_normalization {A B C : Point} (h : TripleDistinct A B C) :
    ∃! F : Point → Point, (∃ M : ProjectiveMatrix, F = transform M) ∧ F A = infinity ∧ F B = finite 0 ∧ F C = finite 1 := by
  refine ⟨transform (normalizationMatrix A B C h), ⟨⟨normalizationMatrix A B C h, rfl⟩, normalization_standard h⟩, ?_⟩
  rintro _ ⟨⟨M, rfl⟩, hM⟩
  exact transforms_eq_of_same_standard M (normalizationMatrix A B C h) hM (normalization_standard h)

/-- Formula (3.2) computes the unique normalization using any nonzero representatives of the three points. -/
theorem normalization_formula {A B C : Point} (h : TripleDistinct A B C) {u v w z : Coordinates}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0)
    (hA : Projectivization.mk ℝ u hu = A) (hB : Projectivization.mk ℝ v hv = B) (hC : Projectivization.mk ℝ w hw = C) :
    ∃ hn : (![bracket u w * bracket v z, bracket v w * bracket u z] : Coordinates) ≠ 0,
      transform (normalizationMatrix A B C h) (Projectivization.mk ℝ z hz) =
        Projectivization.mk ℝ ![bracket u w * bracket v z, bracket v w * bracket u z] hn := by
  have huv := bracket_mk_ne hu hv (by simpa only [hA, hB] using h.1)
  have huw := bracket_mk_ne hu hw (by simpa only [hA, hC] using h.2.1)
  have hvw := bracket_mk_ne hv hw (by simpa only [hB, hC] using h.2.2)
  have hstd := normalizationFromVectors_standard u v w hu hv hw huv huw hvw
  rw [hA, hB, hC] at hstd
  rw [transforms_eq_of_same_standard _ _ (normalization_standard h) hstd]
  exact normalizationFromVectors_rep u v w z huv huw hvw hz

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveNormalization
