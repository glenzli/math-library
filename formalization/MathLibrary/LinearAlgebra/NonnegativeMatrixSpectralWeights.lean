import MathLibrary.LinearAlgebra.GeneralizedDiagonalDominance
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix Finset Filter Set
open scoped Matrix.Norms.Operator ENNReal NNReal Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Math Workspace anchor: h-bc5dd0faa6d68471

Spectral radius of the entrywise complexification of the given real square matrix. -/
def realMatrixSpectralRadius (B : Matrix n n ℝ) : ℝ :=
  (spectralRadius ℂ (B.map Complex.ofReal)).toReal

/-- Math Workspace anchor: h-bc5dd0faa6d68471

The largest of the actual coordinates (Bw)ᵢ/wᵢ. -/
def weightedRowRatioMax [Nonempty n] (B : Matrix n n ℝ) (w : n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => (B *ᵥ w) i / w i

omit [DecidableEq n] in
private theorem weighted_row_ratio_lt_iff [Nonempty n] {B : Matrix n n ℝ} {w : n → ℝ}
    (hw : ∀ i, 0 < w i) {t : ℝ} :
    weightedRowRatioMax B w < t ↔ ∀ i, (B *ᵥ w) i < t * w i := by
  constructor
  · intro h i
    exact (div_lt_iff₀ (hw i)).mp ((Finset.le_sup' _ (Finset.mem_univ i)).trans_lt h)
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => (B *ᵥ w) i / w i)
    rw [weightedRowRatioMax, hi]
    exact (div_lt_iff₀ (hw i)).mpr (h i)

private theorem radius_le_weighted_row_ratio [Nonempty n] {B : Matrix n n ℝ}
    (hB : ∀ i j, 0 ≤ B i j) {w : n → ℝ} (hw : ∀ i, 0 < w i) :
    realMatrixSpectralRadius B ≤ weightedRowRatioMax B w := by
  let C := B.map Complex.ofReal
  let W : Matrix n n ℂ := diagonal fun i => (w i : ℂ)
  let W' : Matrix n n ℂ := diagonal fun i => (w i : ℂ)⁻¹
  have hWW' : W * W' = 1 := by
    dsimp only [W, W']
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hw i).ne')
  have hW'W : W' * W = 1 := by
    dsimp only [W, W']
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hw i).ne')
  let U : (Matrix n n ℂ)ˣ := ⟨W, W', hWW', hW'W⟩
  let M := W' * C * W
  have hSpec : spectrum ℂ M = spectrum ℂ C := spectrum.units_conjugate' (u := U)
  have hRad : spectralRadius ℂ C = spectralRadius ℂ M := by
    unfold spectralRadius
    rw [hSpec]
  have hEntry (i j : n) : ‖M i j‖ = B i j * w j / w i := by
    simp only [M, W, W', C, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw i),
      abs_of_pos (hw j), abs_of_nonneg (hB i j), div_eq_mul_inv]
    ring
  let row (i : n) : ℝ≥0 := ∑ j, ‖M i j‖₊
  have hRow (i : n) : (row i : ℝ) = (B *ᵥ w) i / w i := by
    simp only [row, NNReal.coe_sum, coe_nnnorm, hEntry, Matrix.mulVec, dotProduct, Finset.sum_div]
  have hNorm : ‖M‖ = weightedRowRatioMax B w := by
    rw [Matrix.linfty_opNorm_def, weightedRowRatioMax, ← Finset.sup'_eq_sup Finset.univ_nonempty]
    change ((Finset.univ.sup' Finset.univ_nonempty row : ℝ≥0) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun i => (B *ᵥ w) i / w i)
    obtain ⟨i, hi, hMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty row
    apply le_antisymm
    · rw [hMax, hRow]
      exact Finset.le_sup' (fun j : n => (B *ᵥ w) j / w j) hi
    · apply Finset.sup'_le
      intro j hj
      rw [← hRow]
      exact_mod_cast (Finset.le_sup' row hj)
  have hOp : weighted_operator_norm w C = ‖M‖ := rfl
  change (spectralRadius ℂ C).toReal ≤ weightedRowRatioMax B w
  calc
    _ = (spectralRadius ℂ M).toReal := congrArg ENNReal.toReal hRad
    _ ≤ weighted_operator_norm w C := by
      rw [hOp]
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm M)
    _ = _ := hOp.trans hNorm

private theorem entry_nonnegative_pow {D : Matrix n n ℝ}
    (hD : ∀ i j, 0 ≤ D i j) (m : ℕ) (i j : n) : 0 ≤ (D ^ m) i j := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | succ m hm =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun l _ => mul_nonneg (hm l) (hD l j))

private theorem positive_weight_below_rate [Nonempty n] {B : Matrix n n ℝ}
    (hB : ∀ i j, 0 ≤ B i j) {t : ℝ} (ht : realMatrixSpectralRadius B < t) :
    ∃ w : n → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (B *ᵥ w) i < t * w i := by
  let C := B.map Complex.ofReal
  have htPos : 0 < t := ENNReal.toReal_nonneg.trans_lt ht
  have hFinite : spectralRadius ℂ C < ⊤ := (spectrum.spectralRadius_le_nnnorm C).trans_lt ENNReal.coe_lt_top
  have hRad : spectralRadius ℂ C < ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal hFinite.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff htPos).mpr ht
  have h := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius C).eventually (gt_mem_nhds hRad)
  obtain ⟨m, hm, hmPos⟩ := (h.and (eventually_gt_atTop (0 : ℕ))).exists
  have hmReal : 0 < (m : ℝ) := Nat.cast_pos.mpr hmPos
  have hRoot : (‖C ^ m‖ : ℝ) ^ (1 / (m : ℝ)) < t := (ENNReal.ofReal_lt_ofReal_iff htPos).mp hm
  have hNormPow := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hRoot hmReal
  rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hmReal.ne', Real.rpow_one,
    Real.rpow_natCast] at hNormPow
  let D := t⁻¹ • B
  have hD (i j : n) : 0 ≤ D i j := mul_nonneg (inv_nonneg.mpr htPos.le) (hB i j)
  have hComplex : D.map Complex.ofReal = (↑(t⁻¹ : ℝ) : ℂ) • C := by
    ext i j
    exact Complex.ofReal_mul _ _
  have hMapPow : (D ^ m).map Complex.ofReal = (D.map Complex.ofReal) ^ m :=
    map_pow (Complex.ofRealHom.mapMatrix (m := n)) D m
  have hSmall : ‖(D ^ m).map Complex.ofReal‖ < 1 := by
    rw [hMapPow, hComplex, smul_pow, norm_smul, norm_pow, Complex.norm_real, norm_inv,
      Real.norm_of_nonneg htPos.le, inv_pow, inv_mul_lt_iff₀ (pow_pos htPos m), mul_one]
    exact hNormPow
  let e : n → ℝ := fun _ => 1
  have hTail (i : n) : ((D ^ m) *ᵥ e) i < 1 := by
    calc
      _ = ∑ j, (D ^ m) i j := by simp [e, Matrix.mulVec, dotProduct]
      _ = ((∑ j, ‖((D ^ m).map Complex.ofReal) i j‖₊ : ℝ≥0) : ℝ) := by
        simp only [NNReal.coe_sum, coe_nnnorm, Matrix.map_apply, Complex.norm_real]
        exact Finset.sum_congr rfl (fun j _ => (Real.norm_of_nonneg (entry_nonnegative_pow hD m i j)).symm)
      _ ≤ ‖(D ^ m).map Complex.ofReal‖ := by
        rw [Matrix.linfty_opNorm_def]
        exact_mod_cast (Finset.le_sup (f := fun i => ∑ j, ‖((D ^ m).map Complex.ofReal) i j‖₊) (Finset.mem_univ i))
      _ < _ := hSmall
  let W := ∑ p ∈ Finset.range m, D ^ p
  let w := W *ᵥ e
  have hW (i j : n) : (1 : Matrix n n ℝ) i j ≤ W i j := by
    dsimp only [W]
    rw [Matrix.sum_apply]
    simpa only [pow_zero] using
      (Finset.single_le_sum (f := fun p => (D ^ p) i j)
        (fun p _ => entry_nonnegative_pow hD p i j) (Finset.mem_range.mpr hmPos))
  have hw (i : n) : 0 < w i := by
    have hOne : 1 ≤ w i := by
      calc
        _ = ((1 : Matrix n n ℝ) *ᵥ e) i := by simp [e]
        _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hW i j) zero_le_one
    exact zero_lt_one.trans_le hOne
  have hGeom : (1 - D) * W = 1 - D ^ m := mul_neg_geom_sum D m
  rw [sub_mul, one_mul] at hGeom
  have hDW : D * W = W - 1 + D ^ m := by
    calc
      _ = W - (W - D * W) := by abel
      _ = _ := by rw [hGeom]; abel
  refine ⟨w, hw, fun i => ?_⟩
  have hDw : (D *ᵥ w) i < w i := by
    change (D *ᵥ W *ᵥ e) i < w i
    rw [Matrix.mulVec_mulVec, hDW, Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply,
      Matrix.one_mulVec]
    change w i - 1 + ((D ^ m) *ᵥ e) i < w i
    linarith [hTail i]
  have hRescale := mul_lt_mul_of_pos_left hDw htPos
  simpa only [D, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ htPos.ne', one_mul] using hRescale

/-- Math Workspace anchor: h-bc5dd0faa6d68471

The positive-weight criterion for actual real nonnegative matrices, with the
spectral radius taken after entrywise complexification. -/
theorem nonnegative_matrix_positive_weight_iff_radius_lt_one {B : Matrix n n ℝ}
    (hB : ∀ i j, 0 ≤ B i j) :
    (∃ w : n → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (B *ᵥ w) i < w i) ↔
      realMatrixSpectralRadius B < 1 := by
  cases isEmpty_or_nonempty n with
  | inl hn =>
    constructor
    · intro _
      simp [realMatrixSpectralRadius]
    · intro _
      exact ⟨fun _ => 1, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  | inr hn =>
    constructor
    · rintro ⟨w, hw, hBw⟩
      have hRate : weightedRowRatioMax B w < 1 :=
        (weighted_row_ratio_lt_iff hw).mpr (by simpa only [one_mul] using hBw)
      exact (radius_le_weighted_row_ratio hB hw).trans_lt hRate
    · intro h
      obtain ⟨w, hw, hBw⟩ := positive_weight_below_rate hB h
      exact ⟨w, hw, by simpa only [one_mul] using hBw⟩

/-- Math Workspace anchor: h-bc5dd0faa6d68471

The spectral radius is the infimum, over all strictly positive real weight vectors,
of the actual maximum weighted row ratio. -/
theorem nonnegative_matrix_radius_eq_inf_weighted_row_ratio [Nonempty n]
    {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    realMatrixSpectralRadius B =
      sInf (Set.range fun w : { w : n → ℝ // ∀ i, 0 < w i } => weightedRowRatioMax B w) := by
  let W := { w : n → ℝ // ∀ i, 0 < w i }
  let rates := Set.range fun w : W => weightedRowRatioMax B w
  have hNonempty : rates.Nonempty := ⟨_, ⟨⟨fun _ => 1, fun _ => zero_lt_one⟩, rfl⟩⟩
  have hLower : ∀ r ∈ rates, realMatrixSpectralRadius B ≤ r := by
    rintro _ ⟨w, rfl⟩
    exact radius_le_weighted_row_ratio hB w.property
  have hBdd : BddBelow rates := ⟨_, hLower⟩
  change realMatrixSpectralRadius B = sInf rates
  apply le_antisymm (le_csInf hNonempty hLower)
  by_contra h
  let t := (realMatrixSpectralRadius B + sInf rates) / 2
  have ht₀ : realMatrixSpectralRadius B < t := by
    dsimp [t]
    linarith [lt_of_not_ge h]
  have ht₁ : t < sInf rates := by
    dsimp [t]
    linarith [lt_of_not_ge h]
  obtain ⟨w, hw, hBw⟩ := positive_weight_below_rate hB ht₀
  have hRate : weightedRowRatioMax B w < t := (weighted_row_ratio_lt_iff hw).mpr hBw
  have hInf : sInf rates ≤ weightedRowRatioMax B w := csInf_le hBdd ⟨⟨w, hw⟩, rfl⟩
  exact (not_lt_of_ge hInf) (hRate.trans ht₁)

end

end MathLibrary.LinearAlgebra
