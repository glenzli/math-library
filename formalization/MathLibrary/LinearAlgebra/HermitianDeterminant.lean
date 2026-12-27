import MathLibrary.LinearAlgebra.SpectralTraceConvexity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Filter Matrix
open scoped Matrix MatrixOrder ComplexOrder Topology

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Math Workspace anchor: h-6f9c99bf50328697
Logarithm of the determinant on the positive definite cone. -/
noncomputable def hermitian_log_det (A : Matrix (Fin n) (Fin n) 𝕜) : ℝ :=
  Real.log (RCLike.re A.det)

private noncomputable def spectrum_label_equiv (n : ℕ) : Equiv.Perm (Fin n) :=
  ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))) :
    Fin (Fintype.card (Fin n)) ≃ Fin n).symm.trans (finCongr (Fintype.card_fin n))

private theorem eigenvalues_cast {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {a b : ℕ}
    (ha : Module.finrank 𝕜 E = a) (hb : Module.finrank 𝕜 E = b) (e : a = b) (i : Fin a) :
    hT.eigenvalues ha i = hT.eigenvalues hb (Fin.cast e i) := by
  cases e
  rfl

private theorem matrix_eigenvalues_eq_ordered {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (i : Fin n) :
    hA.eigenvalues i = hermitian_ordered_spectrum hA (spectrum_label_equiv n i) := by
  unfold Matrix.IsHermitian.eigenvalues Matrix.IsHermitian.eigenvalues₀ hermitian_ordered_spectrum
  exact eigenvalues_cast _ finrank_euclideanSpace finrank_euclideanSpace_fin (Fintype.card_fin n) _

private theorem hermitian_det_eq_ordered_product {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) :
    A.det = ((∏ i, hermitian_ordered_spectrum hA i : ℝ) : 𝕜) := by
  rw [hA.det_eq_prod_eigenvalues, RCLike.ofReal_prod]
  simp_rw [matrix_eigenvalues_eq_ordered]
  exact Equiv.prod_comp (spectrum_label_equiv n) (fun i => (hermitian_ordered_spectrum hA i : 𝕜))

private theorem hermitian_posDef_iff_ordered_positive {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ i, 0 < hermitian_ordered_spectrum hA i := by
  rw [hA.posDef_iff_eigenvalues_pos]
  constructor
  · intro h i
    have hp := h ((spectrum_label_equiv n).symm i)
    rw [matrix_eigenvalues_eq_ordered, Equiv.apply_symm_apply] at hp
    exact hp
  · intro h i
    rw [matrix_eigenvalues_eq_ordered]
    exact h _

private theorem posDef_eq_positive_spectral_domain :
    hermitian_spectral_domain (𝕜 := 𝕜) (n := n) (Set.Ioi (0 : ℝ)) =
      {A | A.PosDef} := by
  ext A
  constructor
  · rintro ⟨hA, hPos⟩
    exact (hermitian_posDef_iff_ordered_positive hA).mpr hPos
  · intro hA
    exact ⟨hA.isHermitian, (hermitian_posDef_iff_ordered_positive hA.isHermitian).mp hA⟩

private theorem hermitian_log_det_eq_spectrum {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) :
    hermitian_log_det A = ∑ i, Real.log (hermitian_ordered_spectrum hA.isHermitian i) := by
  unfold hermitian_log_det
  rw [hermitian_det_eq_ordered_product hA.isHermitian, RCLike.ofReal_re, Real.log_prod]
  exact fun i _ => ((hermitian_posDef_iff_ordered_positive hA.isHermitian).mp hA i).ne'

/-- Math Workspace anchor: h-6f9c99bf50328697
Log-determinant is strictly concave on the Hermitian positive definite cone. -/
theorem hermitian_log_det_strictConcave :
    StrictConcaveOn ℝ {A : Matrix (Fin n) (Fin n) 𝕜 | A.PosDef} hermitian_log_det := by
  have h := (strictConvexOn_hermitian_spectral_sum (𝕜 := 𝕜) (n := n)
    (StrictConcaveOn.neg strictConcaveOn_log_Ioi)).neg
  rw [posDef_eq_positive_spectral_domain] at h
  apply h.congr
  intro A hA
  change A.PosDef at hA
  rw [hermitian_log_det_eq_spectrum hA]
  classical
  simp [hermitian_spectral_sum, hA.isHermitian, Pi.neg_apply, Finset.sum_neg_distrib]

/-- Math Workspace anchor: h-6f9c99bf50328697
Log-determinant is affine in an interior mixture exactly when the matrices coincide. -/
theorem hermitian_log_det_combo_eq_iff {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    hermitian_log_det (s • A + t • B) = s * hermitian_log_det A + t * hermitian_log_det B ↔ A = B := by
  constructor
  · intro heq
    by_contra hne
    have h := (hermitian_log_det_strictConcave (𝕜 := 𝕜) (n := n)).2 hA hB hne hs ht hst
    change s * hermitian_log_det A + t * hermitian_log_det B <
      hermitian_log_det (s • A + t • B) at h
    exact (ne_of_lt h) heq.symm
  · rintro rfl
    rw [← add_smul, hst, one_smul, ← add_mul, hst, one_mul]

/-- Math Workspace anchor: h-499cdf84c2acc13b
The dimension-normalized determinant of a positive semidefinite matrix. -/
noncomputable def hermitian_det_root (A : Matrix (Fin n) (Fin n) 𝕜) : ℝ :=
  (RCLike.re A.det) ^ (n : ℝ)⁻¹

private theorem det_root_pos {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) :
    0 < hermitian_det_root A :=
  Real.rpow_pos_of_pos (RCLike.pos_iff.mp hA.det_pos).1 _

private theorem log_det_root {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) :
    Real.log (hermitian_det_root A) = hermitian_log_det A * (n : ℝ)⁻¹ := by
  rw [hermitian_det_root, hermitian_log_det, Real.log_rpow (RCLike.pos_iff.mp hA.det_pos).1,
    mul_comm]

/-- Math Workspace anchor: h-499cdf84c2acc13b
The determinant root is nonnegative on the positive semidefinite cone. -/
theorem hermitian_det_root_nonneg {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) :
    0 ≤ hermitian_det_root A :=
  Real.rpow_nonneg (RCLike.nonneg_iff.mp hA.det_nonneg).1 _

/-- Math Workspace anchor: h-499cdf84c2acc13b
The determinant root is positively homogeneous on the positive semidefinite cone. -/
theorem hermitian_det_root_smul (hn : 0 < n) {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : hermitian_det_root (c • A) = c * hermitian_det_root A := by
  have hDet : 0 ≤ RCLike.re A.det := (RCLike.nonneg_iff.mp hA.det_nonneg).1
  unfold hermitian_det_root
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), Matrix.det_smul, ← RCLike.ofReal_pow,
    RCLike.re_ofReal_mul, Real.mul_rpow (pow_nonneg hc _) hDet]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc, Fintype.card_fin, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),
    Real.rpow_one]

private theorem logdet_eq_zero_of_det_root_eq_one (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) (h : hermitian_det_root A = 1) :
    hermitian_log_det A = 0 := by
  have e := log_det_root hA
  rw [h, Real.log_one] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))

/-- Math Workspace anchor: h-499cdf84c2acc13b
Positive definite Minkowski inequality with equality precisely on a common positive ray. -/
theorem hermitian_det_root_posDef_minkowski (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    hermitian_det_root A + hermitian_det_root B ≤ hermitian_det_root (A + B) ∧
      (hermitian_det_root (A + B) = hermitian_det_root A + hermitian_det_root B ↔
        ∃ c : ℝ, 0 < c ∧ B = c • A) := by
  let a := hermitian_det_root A
  let b := hermitian_det_root B
  let r := a + b
  have ha : 0 < a := det_root_pos hA
  have hb : 0 < b := det_root_pos hB
  have hr : 0 < r := add_pos ha hb
  let X := a⁻¹ • A
  let Y := b⁻¹ • B
  let C := r⁻¹ • (A + B)
  let s := a / r
  let t := b / r
  have hs : 0 < s := div_pos ha hr
  have ht : 0 < t := div_pos hb hr
  have hst : s + t = 1 := by
    change a / r + b / r = 1
    rw [← add_div]
    exact div_self hr.ne'
  have hX : X.PosDef := hA.smul (inv_pos.mpr ha)
  have hY : Y.PosDef := hB.smul (inv_pos.mpr hb)
  have hC : C.PosDef := (hA.add hB).smul (inv_pos.mpr hr)
  have hNormX : hermitian_det_root X = 1 := by
    change hermitian_det_root (a⁻¹ • A) = 1
    rw [hermitian_det_root_smul hn hA.posSemidef (inv_nonneg.mpr ha.le)]
    exact inv_mul_cancel₀ ha.ne'
  have hNormY : hermitian_det_root Y = 1 := by
    change hermitian_det_root (b⁻¹ • B) = 1
    rw [hermitian_det_root_smul hn hB.posSemidef (inv_nonneg.mpr hb.le)]
    exact inv_mul_cancel₀ hb.ne'
  have hMix : s • X + t • Y = C := by
    change (a / r) • (a⁻¹ • A) + (b / r) • (b⁻¹ • B) = r⁻¹ • (A + B)
    rw [smul_smul, smul_smul, smul_add]
    have haCancel : a / r * a⁻¹ = r⁻¹ := by field_simp
    have hbCancel : b / r * b⁻¹ = r⁻¹ := by field_simp
    rw [haCancel, hbCancel]
  have hLogX := logdet_eq_zero_of_det_root_eq_one hn hX hNormX
  have hLogY := logdet_eq_zero_of_det_root_eq_one hn hY hNormY
  have hLogC : 0 ≤ hermitian_log_det C := by
    have h := (hermitian_log_det_strictConcave (𝕜 := 𝕜) (n := n)).concaveOn.2
      hX hY hs.le ht.le hst
    simpa only [hMix, hLogX, hLogY, smul_zero, add_zero] using h
  have hD : 1 ≤ hermitian_det_root C := by
    apply (Real.log_le_log_iff zero_lt_one (det_root_pos hC)).mp
    rw [Real.log_one, log_det_root hC]
    exact mul_nonneg hLogC (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hDFormula : hermitian_det_root C = r⁻¹ * hermitian_det_root (A + B) :=
    hermitian_det_root_smul hn (hA.posSemidef.add hB.posSemidef) (inv_nonneg.mpr hr.le)
  constructor
  · rw [hDFormula, mul_comm, ← div_eq_mul_inv] at hD
    simpa only [one_mul] using (le_div_iff₀ hr).mp hD
  · constructor
    · intro h
      have hRootC : hermitian_det_root C = 1 := by
        rw [hDFormula, h]
        exact inv_mul_cancel₀ hr.ne'
      have hZero := logdet_eq_zero_of_det_root_eq_one hn hC hRootC
      have hXY : X = Y := by
        by_contra hne
        have hslt := (hermitian_log_det_strictConcave (𝕜 := 𝕜) (n := n)).2
          hX hY hne hs ht hst
        simp only [hMix, hZero, hLogX, hLogY, smul_zero, add_zero, lt_irrefl] at hslt
      refine ⟨b / a, div_pos hb ha, ?_⟩
      calc
        B = b • Y := by simp [Y, smul_smul, mul_inv_cancel₀ hb.ne']
        _ = b • X := congrArg (b • ·) hXY.symm
        _ = (b / a) • A := by rw [div_eq_mul_inv, smul_smul]
    · rintro ⟨c, hc, rfl⟩
      have he : A + c • A = (1 + c) • A := by rw [add_smul, one_smul]
      rw [he, hermitian_det_root_smul hn hA.posSemidef (by positivity),
        hermitian_det_root_smul hn hA.posSemidef hc.le, add_mul, one_mul]

/-- Math Workspace anchor: h-499cdf84c2acc13b
Minkowski's determinant inequality on the closed positive semidefinite cone. -/
theorem hermitian_det_root_minkowski (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    hermitian_det_root A + hermitian_det_root B ≤ hermitian_det_root (A + B) := by
  let eps (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  let aSeq (j : ℕ) := A + eps j • (1 : Matrix (Fin n) (Fin n) 𝕜)
  let bSeq (j : ℕ) := B + eps j • (1 : Matrix (Fin n) (Fin n) 𝕜)
  have hEps : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hEpsPos (j : ℕ) : 0 < eps j := by
    dsimp [eps]
    positivity
  have hASeq : Tendsto aSeq atTop (𝓝 A) := by
    have hConst : Tendsto (fun _ : ℕ => A) atTop (𝓝 A) := tendsto_const_nhds
    simpa only [aSeq, zero_smul, add_zero] using
      hConst.add (hEps.smul_const (1 : Matrix (Fin n) (Fin n) 𝕜))
  have hBSeq : Tendsto bSeq atTop (𝓝 B) := by
    have hConst : Tendsto (fun _ : ℕ => B) atTop (𝓝 B) := tendsto_const_nhds
    simpa only [bSeq, zero_smul, add_zero] using
      hConst.add (hEps.smul_const (1 : Matrix (Fin n) (Fin n) 𝕜))
  have hCont : Continuous (hermitian_det_root : Matrix (Fin n) (Fin n) 𝕜 → ℝ) :=
    (Real.continuous_rpow_const (inv_nonneg.mpr (Nat.cast_nonneg n))).comp
      (RCLike.continuous_re.comp (continuous_id.matrix_det))
  refine le_of_tendsto_of_tendsto'
    ((hCont.tendsto A).comp hASeq |>.add ((hCont.tendsto B).comp hBSeq))
    ((hCont.tendsto (A + B)).comp (hASeq.add hBSeq)) ?_
  intro j
  have hI : (eps j • (1 : Matrix (Fin n) (Fin n) 𝕜)).PosDef :=
    Matrix.PosDef.one.smul (hEpsPos j)
  have hAj : (aSeq j).PosDef := by simpa only [aSeq, add_comm] using hI.add_posSemidef hA
  have hBj : (bSeq j).PosDef := by simpa only [bSeq, add_comm] using hI.add_posSemidef hB
  exact (hermitian_det_root_posDef_minkowski hn hAj hBj).1


/-- Math Workspace anchor: h-2cb8aeb4dc49fcc3
The determinant root is concave on the closed positive semidefinite cone. -/
theorem hermitian_det_root_concave (hn : 0 < n) :
    ConcaveOn ℝ {A : Matrix (Fin n) (Fin n) 𝕜 | A.PosSemidef} hermitian_det_root := by
  constructor
  · intro A hA B hB s t hs ht _
    exact (Matrix.PosSemidef.smul hA hs).add (Matrix.PosSemidef.smul hB ht)
  · intro A hA B hB s t hs ht _
    have h := hermitian_det_root_minkowski hn (Matrix.PosSemidef.smul hA hs)
      (Matrix.PosSemidef.smul hB ht)
    simpa only [hermitian_det_root_smul hn hA hs, hermitian_det_root_smul hn hB ht,
      smul_eq_mul] using h

/-- Math Workspace anchor: h-2cb8aeb4dc49fcc3
Equality for an interior mixture of positive definite matrices characterizes positive rays. -/
theorem hermitian_det_root_combo_eq_iff (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    hermitian_det_root (s • A + t • B) = s * hermitian_det_root A + t * hermitian_det_root B ↔
      ∃ c : ℝ, 0 < c ∧ B = c • A := by
  rw [← hermitian_det_root_smul hn hA.posSemidef hs.le,
    ← hermitian_det_root_smul hn hB.posSemidef ht.le]
  rw [(hermitian_det_root_posDef_minkowski hn (hA.smul hs) (hB.smul ht)).2]
  constructor
  · rintro ⟨c, hc, he⟩
    refine ⟨t⁻¹ * (c * s), mul_pos (inv_pos.mpr ht) (mul_pos hc hs), ?_⟩
    calc
      B = t⁻¹ • (t • B) := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      _ = (t⁻¹ * (c * s)) • A := by rw [he, smul_smul c s, smul_smul]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨t * c / s, div_pos (mul_pos ht hc) hs, ?_⟩
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ hs.ne']


/-- Math Workspace anchor: h-e3f0f47ca11e8b1c
The specified singular matrices attain equality without positive proportionality. -/
theorem singular_det_root_equality_not_proportional :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A.PosSemidef ∧ B.PosSemidef ∧
      A.det = 0 ∧ B.det = 0 ∧ (A + B).det = 0 ∧
      hermitian_det_root (A + B) = hermitian_det_root A + hermitian_det_root B ∧
      ¬ ∃ c : ℝ, 0 < c ∧ B = c • A := by
  let d : Fin 3 → ℂ := ![1, 0, 0]
  let e : Fin 3 → ℂ := ![0, 2, 0]
  let A := diagonal d
  let B := diagonal e
  have hA : A.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [d]
  have hB : B.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [e]
  have hDetA : A.det = 0 := by simp [A, d, det_diagonal, Fin.prod_univ_three]
  have hDetB : B.det = 0 := by simp [B, e, det_diagonal, Fin.prod_univ_three]
  have hDetSum : (A + B).det = 0 := by
    change (diagonal d + diagonal e).det = 0
    rw [diagonal_add, det_diagonal, Fin.prod_univ_three]
    norm_num [d, e]
    change (0 : ℂ) + 0 = 0
    exact add_zero 0
  have hRoot (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : M.det = 0) : hermitian_det_root M = 0 := by
    rw [hermitian_det_root, hM, map_zero, Real.zero_rpow (by norm_num)]
  refine ⟨A, B, hA, hB, hDetA, hDetB, hDetSum, ?_, ?_⟩
  · simp only [hRoot (A + B) hDetSum, hRoot A hDetA, hRoot B hDetB, add_zero]
  · rintro ⟨c, _, he⟩
    have hc := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 1 1) he
    norm_num [A, B, e, d] at hc

end MathLibrary.LinearAlgebra
