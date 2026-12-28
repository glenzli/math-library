import MathLibrary.LinearAlgebra.SchurForms
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Seminorm
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Classical Matrix Polynomial Set Filter
open scoped BigOperators Matrix.Norms.Operator Topology ENNReal

/-- A Schur basis followed by a geometric positive diagonal scaling gives an
infinity operator norm arbitrarily close to the spectral radius.
Math Workspace anchor: h-b74a17b3091862d0 -/
theorem exists_similarity_near_spectral_radius {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (spectralRadius ℂ A).toReal ≤ ‖(↑(P⁻¹) : Matrix (Fin n) (Fin n) ℂ) * A * (↑P : Matrix (Fin n) (Fin n) ℂ)‖ ∧
      ‖(↑(P⁻¹) : Matrix (Fin n) (Fin n) ℂ) * A * (↑P : Matrix (Fin n) (Fin n) ℂ)‖ ≤ (spectralRadius ℂ A).toReal + ε := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : NormOneClass (Matrix (Fin n) (Fin n) ℂ) := Matrix.linfty_opNormOneClass
  obtain ⟨Q, T, hQ, _, hT, hTri, hChar⟩ := complex_schur A
  let M := Matrix (Fin n) (Fin n) ℂ
  let R := (spectralRadius ℂ A).toReal
  let scaled (t : ℝ) : M := Matrix.of fun i j => T i j * (t : ℂ) ^ (j.val - i.val)
  have hCont : Continuous scaled := by
    apply continuous_matrix
    intro i j
    exact continuous_const.mul (Complex.continuous_ofReal.pow _)
  have hAtZero : scaled 0 = diagonal T.diag := by
    ext i j
    change T i j * ((0 : ℝ) : ℂ) ^ (j.val - i.val) = diagonal T.diag i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Complex.ofReal_zero, zero_pow (by omega), mul_zero, Matrix.diagonal_apply_ne _ h.ne]
    · simp
    · rw [hTri h, zero_mul, Matrix.diagonal_apply_ne _ h.ne']
  have hFinite : spectralRadius ℂ A ≠ ⊤ :=
    ((spectrum.spectralRadius_le_nnnorm A).trans_lt ENNReal.coe_lt_top).ne
  have hDiag (i : Fin n) : ‖T i i‖ ≤ R := by
    have hRoot : A.charpoly.IsRoot (T i i) := by
      rw [hChar, Polynomial.IsRoot, Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    have hz : T i i ∈ spectrum ℂ A := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hRoot
    have hr : (‖T i i‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A :=
      le_iSup_of_le (T i i) (le_iSup_of_le hz le_rfl)
    simpa only [R, ENNReal.coe_toReal, coe_nnnorm] using ENNReal.toReal_mono hFinite hr
  have hZeroNorm : ‖scaled 0‖ ≤ R := by
    rw [hAtZero, Matrix.linfty_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr hDiag
  have hNear : {t : ℝ | ‖scaled t‖ < R + ε} ∈ 𝓝 (0 : ℝ) :=
    hCont.norm.continuousAt.eventually (gt_mem_nhds (hZeroNorm.trans_lt (lt_add_of_pos_right R hε)))
  obtain ⟨η, hη, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let δ := min η 1 / 2
  have hδ : 0 < δ := div_pos (lt_min hη zero_lt_one) zero_lt_two
  have hδε : δ < η := (half_lt_self (lt_min hη zero_lt_one)).trans_le (min_le_left _ _)
  have hNorm : ‖scaled δ‖ < R + ε := hBall (by simpa [Real.dist_eq, abs_of_nonneg hδ.le] using hδε)
  let t : ℂ := (δ : ℂ)
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  let d (i : Fin n) : ℂ := t ^ i.val
  let D := diagonal d
  have hD : IsUnit D := Matrix.isUnit_diagonal.mpr <|
    Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (pow_ne_zero i.val ht)
  have hDInv : D⁻¹ = diagonal fun i => (d i)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    change diagonal d * diagonal (fun i => (d i)⁻¹) = 1
    have hOne : (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℂ) :=
      funext fun i => mul_inv_cancel₀ (pow_ne_zero i.val ht)
    rw [Matrix.diagonal_mul_diagonal, hOne, Matrix.diagonal_one]
  let u : Mˣ := ⟨Q, Qᴴ, Matrix.mem_unitaryGroup_iff.mp hQ, Matrix.mem_unitaryGroup_iff'.mp hQ⟩
  let P := u * hD.unit
  have hConjugate : (↑(P⁻¹) : M) * A * (↑P : M) = D⁻¹ * T * D := by
    change (↑(hD.unit⁻¹ * u⁻¹) : M) * A * (↑(u * hD.unit) : M) = _
    simp only [Units.val_mul, Matrix.coe_units_inv hD.unit, hD.unit_spec]
    change (D⁻¹ * Qᴴ) * A * (Q * D) = _
    rw [hT]
    noncomm_ring
  have hScaled : D⁻¹ * T * D = scaled δ := by
    ext i j
    change (D⁻¹ * T * diagonal d) i j = T i j * t ^ (j.val - i.val)
    rw [hDInv, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases le_or_gt i j with hij | hij
    · have hPow : d j = d i * t ^ (j.val - i.val) := by
        change t ^ j.val = t ^ i.val * t ^ (j.val - i.val)
        rw [← pow_add, Nat.add_sub_of_le hij]
      rw [hPow]
      field_simp [show d i ≠ 0 from pow_ne_zero _ ht]
    · rw [hTri hij, mul_zero, zero_mul, zero_mul]
  have hLower : R ≤ ‖(↑(P⁻¹) : M) * A * (↑P : M)‖ := by
    have hRadius : spectralRadius ℂ ((↑(P⁻¹) : M) * A * (↑P : M)) = spectralRadius ℂ A := by
      simp only [spectralRadius, spectrum.units_conjugate' (u := P)]
    have hUpper := spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) ((↑(P⁻¹) : M) * A * (↑P : M))
    rw [hRadius] at hUpper
    simpa only [R, ENNReal.coe_toReal, coe_nnnorm] using ENNReal.toReal_mono ENNReal.coe_ne_top hUpper
  refine ⟨P, hLower, ?_⟩
  rw [hConjugate, hScaled]
  exact hNorm.le

/-- The induced matrix norm is the supremum of the norm ratios over nonzero vectors.
We use an extended nonnegative codomain for the supremum.
Math Workspace anchor: h-24e2d4d61084c157 -/
noncomputable def inducedMatrixNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (N : Seminorm ℂ (Fin n → ℂ)) : ENNReal :=
  ⨆ x : {x : Fin n → ℂ // x ≠ 0}, ENNReal.ofReal (N (A *ᵥ x.val) / N x.val)

/-- The eigenvector ratio proves the spectral-radius lower bound for any genuine norm.
Math Workspace anchor: h-24e2d4d61084c157 -/
theorem spectral_radius_le_induced_matrix_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (N : Seminorm ℂ (Fin n → ℂ)) (hN : ∀ x ≠ 0, 0 < N x) :
    spectralRadius ℂ A ≤ inducedMatrixNorm A N := by
  refine iSup₂_le fun z hz => ?_
  have hEig : Module.End.HasEigenvalue A.toLin' z := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly A.toLin' z).mpr
    rw [Matrix.charpoly_toLin']
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
  obtain ⟨x, hx, hx0⟩ := hEig.exists_hasEigenvector
  have hAction := Module.End.mem_eigenspace_iff.mp hx
  change A *ᵥ x = z • x at hAction
  have hRatio : ENNReal.ofReal (N (A *ᵥ x) / N x) = (‖z‖₊ : ENNReal) := by
    rw [hAction, map_smul_eq_mul, mul_div_cancel_right₀ _ (hN x hx0).ne']
    exact ENNReal.ofReal_coe_nnreal (p := ‖z‖₊)
  rw [← hRatio]
  exact le_iSup (fun y : {y : Fin n → ℂ // y ≠ 0} => ENNReal.ofReal (N (A *ᵥ y.val) / N y.val)) ⟨x, hx0⟩

/-- The adapted vector norm is the infinity norm in the coordinates given by `P`.
Math Workspace anchor: h-cb16007842a7b828 -/
noncomputable def adaptedVectorNorm {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Seminorm ℂ (Fin n → ℂ) :=
  (normSeminorm ℂ (Fin n → ℂ)).comp ((↑(P⁻¹) : Matrix (Fin n) (Fin n) ℂ).toLin')

private theorem adapted_vector_norm_pos {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (x : Fin n → ℂ) (hx : x ≠ 0) : 0 < adaptedVectorNorm P x := by
  let M := Matrix (Fin n) (Fin n) ℂ
  change 0 < ‖(↑(P⁻¹) : M) *ᵥ x‖
  apply norm_pos_iff.mpr
  intro h
  have hAction := congrArg (fun v => (↑P : M) *ᵥ v) h
  change (↑P : M) *ᵥ ((↑(P⁻¹) : M) *ᵥ x) = (↑P : M) *ᵥ 0 at hAction
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hAction
  exact hx hAction

/-- The exact induced norm of the original matrix under the adapted norm equals the
Mathlib infinity operator norm of the similar matrix.
Math Workspace anchor: h-cb16007842a7b828 -/
theorem induced_adapted_norm_similarity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    inducedMatrixNorm A (adaptedVectorNorm P) =
      (‖(↑(P⁻¹) : Matrix (Fin n) (Fin n) ℂ) * A * (↑P : Matrix (Fin n) (Fin n) ℂ)‖₊ : ENNReal) := by
  let M := Matrix (Fin n) (Fin n) ℂ
  let B : M := (↑(P⁻¹) : M) * A * (↑P : M)
  let C := inducedMatrixNorm A (adaptedVectorNorm P)
  have hPP : (↑P : M) * (↑(P⁻¹) : M) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hInvP : (↑(P⁻¹) : M) * (↑P : M) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hSubst (x : Fin n → ℂ) : B *ᵥ ((↑(P⁻¹) : M) *ᵥ x) = (↑(P⁻¹) : M) *ᵥ (A *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hMul : B * (↑(P⁻¹) : M) = (↑(P⁻¹) : M) * A := by
      change ((↑(P⁻¹) : M) * A * (↑P : M)) * (↑(P⁻¹) : M) = _
      rw [mul_assoc, hPP, mul_one]
    rw [hMul]
  have hUpper : C ≤ (‖B‖₊ : ENNReal) := by
    refine iSup_le fun x => ENNReal.ofReal_le_coe.mpr ?_
    apply (div_le_iff₀ (adapted_vector_norm_pos P x.val x.property)).mpr
    change ‖(↑(P⁻¹) : M) *ᵥ (A *ᵥ x.val)‖ ≤ ‖B‖ * ‖(↑(P⁻¹) : M) *ᵥ x.val‖
    rw [← hSubst]
    exact Matrix.linfty_opNorm_mulVec B _
  have hFinite : C ≠ ⊤ := (hUpper.trans_lt ENNReal.coe_lt_top).ne
  have hLower : ‖B‖ ≤ C.toReal := by
    rw [Matrix.linfty_opNorm_eq_opNorm]
    apply ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg
    intro y
    by_cases hy : y = 0
    · subst y
      simp
    let x := (↑P : M) *ᵥ y
    have hBack : (↑(P⁻¹) : M) *ᵥ x = y := by
      change (↑(P⁻¹) : M) *ᵥ ((↑P : M) *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, hInvP, Matrix.one_mulVec]
    have hx : x ≠ 0 := by
      intro hz
      rw [hz, Matrix.mulVec_zero] at hBack
      exact hy hBack.symm
    have hRatio : ENNReal.ofReal (‖B *ᵥ y‖ / ‖y‖) ≤ C := by
      calc
        _ = ENNReal.ofReal (adaptedVectorNorm P (A *ᵥ x) / adaptedVectorNorm P x) := by
          change _ = ENNReal.ofReal (‖(↑(P⁻¹) : M) *ᵥ (A *ᵥ x)‖ / ‖(↑(P⁻¹) : M) *ᵥ x‖)
          rw [← hSubst, hBack]
        _ ≤ C := le_iSup (fun v : {v : Fin n → ℂ // v ≠ 0} =>
          ENNReal.ofReal (adaptedVectorNorm P (A *ᵥ v.val) / adaptedVectorNorm P v.val)) ⟨x, hx⟩
    have hReal := ENNReal.toReal_mono hFinite hRatio
    rw [ENNReal.toReal_ofReal (by positivity)] at hReal
    exact (div_le_iff₀ (norm_pos_iff.mpr hy)).mp hReal
  apply le_antisymm hUpper
  have : ENNReal.ofReal ‖B‖ ≤ ENNReal.ofReal C.toReal := ENNReal.ofReal_le_ofReal hLower
  have hNB : ENNReal.ofReal ‖B‖ = (‖B‖₊ : ENNReal) := ENNReal.ofReal_coe_nnreal
  rwa [hNB, ENNReal.ofReal_toReal hFinite] at this

/-- In finite dimension the induced norm of a positive seminorm is finite.
Math Workspace anchor: h-24e2d4d61084c157 -/
theorem induced_matrix_norm_ne_top {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (N : Seminorm ℂ (Fin n → ℂ)) (hN : ∀ x ≠ 0, 0 < N x) : inducedMatrixNorm A N ≠ ⊤ := by
  let V := Fin n → ℂ
  let e (i : Fin n) : V := Pi.single i 1
  let K := ∑ i : Fin n, N (e i)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => apply_nonneg N _
  have hEstimate (x : V) : N x ≤ K * ‖x‖ := by
    have hx : (∑ i : Fin n, x i • e i) = x := by
      have he (i : Fin n) : x i • e i = Pi.single i (x i) := by
        simpa [e, smul_eq_mul] using (Pi.single_smul' i (x i) (1 : ℂ)).symm
      rw [Finset.sum_congr rfl (fun i _ => he i), Finset.univ_sum_single]
    calc
      N x = N (∑ i : Fin n, x i • e i) := congrArg N hx.symm
      _ ≤ ∑ i : Fin n, N (x i • e i) :=
        Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
      _ ≤ ∑ i : Fin n, N (e i) * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_smul_eq_mul, mul_comm ‖x i‖]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (apply_nonneg N _)
      _ = K * ‖x‖ := by rw [Finset.sum_mul]
  let S := K.toNNReal • normSeminorm ℂ V
  have hNS : N ≤ S := by
    intro x
    change N x ≤ (K.toNNReal : ℝ) * ‖x‖
    rw [Real.coe_toNNReal _ hK]
    exact hEstimate x
  have hS : Continuous S := by
    change Continuous fun x : V => (K.toNNReal : ℝ) * ‖x‖
    exact continuous_const.mul continuous_norm
  have hNCont : Continuous N := Seminorm.continuous_of_le hS hNS
  let unitSphere := Metric.sphere (0 : V) 1
  let ratio (x : V) := N (A *ᵥ x) / N x
  have hLinear : Continuous fun x : V => A *ᵥ x := (ContinuousLinearMap.mk (A.mulVecLin)).continuous
  have hRatio : ContinuousOn ratio unitSphere := by
    apply (hNCont.comp hLinear).continuousOn.div hNCont.continuousOn
    intro x hx
    have hxNorm : ‖x‖ = 1 := by simpa only [unitSphere, Metric.mem_sphere, dist_zero_right] using hx
    have hx0 : x ≠ 0 := by intro h; subst x; norm_num at hxNorm
    exact (hN x hx0).ne'
  have hCompact : IsCompact unitSphere := isCompact_sphere _ _
  obtain ⟨C, hC⟩ := (hCompact.image_of_continuousOn hRatio).bddAbove
  have hBound (x : V) (hx : x ≠ 0) : ratio x ≤ C := by
    let c : ℂ := (‖x‖⁻¹ : ℝ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hx))
    let y := c • x
    have hy : y ∈ unitSphere := by
      change dist (c • x) 0 = 1
      rw [dist_zero_right, norm_smul]
      change ‖((‖x‖⁻¹ : ℝ) : ℂ)‖ * ‖x‖ = 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hMul : A *ᵥ y = c • (A *ᵥ x) := by
      change A.mulVecLin (c • x) = c • A.mulVecLin x
      rw [map_smul]
    have hEqual : ratio y = ratio x := by
      change N (A *ᵥ y) / N (c • x) = N (A *ᵥ x) / N x
      rw [hMul, map_smul_eq_mul, map_smul_eq_mul]
      field_simp [norm_ne_zero_iff.mpr hc, (hN x hx).ne']
    rw [← hEqual]
    exact hC ⟨y, hy, rfl⟩
  have hb : inducedMatrixNorm A N ≤ ENNReal.ofReal C :=
    iSup_le fun x => ENNReal.ofReal_le_ofReal (hBound x.val x.property)
  exact (hb.trans_lt ENNReal.ofReal_lt_top).ne

/-- The spectral radius is the infimum over the induced norms of all complex vector norms.
For each positive error the pullback of the infinity norm by an invertible similarity
realizes an induced norm within that error.
Math Workspace anchor: h-b74a17b3091862d0 -/
theorem adapted_matrix_norm_spectral_radius {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (∀ ε : ℝ, 0 < ε → ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (spectralRadius ℂ A).toReal ≤ (inducedMatrixNorm A (adaptedVectorNorm P)).toReal ∧
      (inducedMatrixNorm A (adaptedVectorNorm P)).toReal ≤ (spectralRadius ℂ A).toReal + ε) ∧
    (⨅ N : {N : Seminorm ℂ (Fin n → ℂ) // ∀ x ≠ 0, 0 < N x}, (inducedMatrixNorm A N.val).toReal) =
      (spectralRadius ℂ A).toReal := by
  let Norms := {N : Seminorm ℂ (Fin n → ℂ) // ∀ x ≠ 0, 0 < N x}
  let val (N : Norms) := (inducedMatrixNorm A N.val).toReal
  have hApprox (ε : ℝ) (hε : 0 < ε) : ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (spectralRadius ℂ A).toReal ≤ (inducedMatrixNorm A (adaptedVectorNorm P)).toReal ∧
      (inducedMatrixNorm A (adaptedVectorNorm P)).toReal ≤ (spectralRadius ℂ A).toReal + ε := by
    obtain ⟨P, hl, hu⟩ := exists_similarity_near_spectral_radius hn A ε hε
    exact ⟨P, by simpa only [induced_adapted_norm_similarity, ENNReal.coe_toReal, coe_nnnorm] using hl,
      by simpa only [induced_adapted_norm_similarity, ENNReal.coe_toReal, coe_nnnorm] using hu⟩
  refine ⟨hApprox, ?_⟩
  change (⨅ N : Norms, val N) = (spectralRadius ℂ A).toReal
  letI : Nonempty Norms := ⟨⟨adaptedVectorNorm 1, adapted_vector_norm_pos 1⟩⟩
  have hBelow : BddBelow (Set.range val) := ⟨0, by rintro _ ⟨N, rfl⟩; exact ENNReal.toReal_nonneg⟩
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨P, _, hP⟩ := hApprox ε hε
    exact (ciInf_le hBelow ⟨adaptedVectorNorm P, adapted_vector_norm_pos P⟩).trans hP
  · exact le_ciInf fun N => ENNReal.toReal_mono (induced_matrix_norm_ne_top A N.val N.property)
      (spectral_radius_le_induced_matrix_norm A N.val N.property)

end MathLibrary.LinearAlgebra
