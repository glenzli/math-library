import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open scoped InnerProductSpace ComplexOrder ComplexConjugate Matrix
open Finset
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

def headSum {m : ℕ} (h : ℕ) (w : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, if (i : ℕ) < h then w i else 0

def tailSum {m : ℕ} (h : ℕ) (w : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, if h ≤ (i : ℕ) then w i else 0

theorem head_add_tail {m : ℕ} (h : ℕ) (w : Fin m → ℝ) :
    headSum h w + tailSum h w = ∑ i, w i := by
  rw [headSum, tailSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (i : ℕ) < h
  · simp [hi, Nat.not_le.mpr hi]
  · simp [hi, Nat.le_of_not_lt hi]

private def headEquiv {m h : ℕ} (hh : h ≤ m) : {i : Fin m // (i : ℕ) < h} ≃ Fin h where
  toFun i := ⟨i.1.val, i.2⟩
  invFun i := ⟨Fin.castLE hh i, i.isLt⟩
  left_inv i := by apply Subtype.ext; apply Fin.ext; rfl
  right_inv i := by apply Fin.ext; rfl

theorem headSum_castLE {m h : ℕ} (hh : h ≤ m) (w : Fin m → ℝ) :
    headSum h w = ∑ i : Fin h, w (Fin.castLE hh i) := by
  rw [headSum, ← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun i : Fin m => (i : ℕ) < h) _ (by intro i; simp)]
  exact Fintype.sum_equiv (headEquiv hh) _ _ (fun _ => rfl)

theorem headSum_one {m h : ℕ} (hh : h ≤ m) :
    headSum h (fun _ : Fin m => 1) = h := by
  rw [headSum_castLE hh]
  simp

-- Fractional weights cannot improve on the first h decreasing nonnegative entries.
theorem decreasing_weight_bound {m h : ℕ} (hh : h ≤ m)
    (w u : Fin m → ℝ) (hn : ∀ i, 0 ≤ w i) (hw : Antitone w)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hs : ∑ i, u i ≤ (h : ℝ)) :
    ∑ i, w i * u i ≤ headSum h w := by
  let t : ℝ := if hm : h < m then w ⟨h, hm⟩ else 0
  have ht : 0 ≤ t := by
    dsimp only [t]
    split <;> rename_i hm
    · exact hn _
    · exact le_rfl
  have hp (i : Fin m) :
      w i * u i ≤ (if (i : ℕ) < h then w i else 0) +
        t * (u i - (if (i : ℕ) < h then 1 else 0)) := by
    by_cases hi : (i : ℕ) < h
    · have hti : t ≤ w i := by
        dsimp only [t]
        split
        · exact hw (show i ≤ ⟨h, ‹h < m›⟩ from hi.le)
        · exact hn i
      simp only [if_pos hi]
      nlinarith [mul_nonneg (sub_nonneg.mpr hti) (sub_nonneg.mpr (hu i).2)]
    · have hm : h < m := (Nat.le_of_not_lt hi).trans_lt i.isLt
      have hti : w i ≤ t := by
        dsimp only [t]; rw [dif_pos hm]
        exact hw (show (⟨h, hm⟩ : Fin m) ≤ i from Nat.le_of_not_lt hi)
      simp only [if_neg hi, zero_add, sub_zero]
      exact mul_le_mul_of_nonneg_right hti (hu i).1
  calc
    ∑ i, w i * u i ≤ ∑ i : Fin m, ((if (i : ℕ) < h then w i else 0) +
        t * (u i - (if (i : ℕ) < h then 1 else 0))) := Finset.sum_le_sum (fun i _ => hp i)
    _ = headSum h w + t * ((∑ i, u i) - h) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, headSum, ← headSum_one hh]
      rfl
    _ ≤ headSum h w := by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hs)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem norm_sum_basis_independent {m n : ℕ} (b : OrthonormalBasis (Fin m) ℂ E)
    (c : OrthonormalBasis (Fin n) ℂ E) (T : E →ₗ[ℂ] E) :
    ∑ i, ‖T (b i)‖ ^ 2 = ∑ i, ‖T (c i)‖ ^ 2 := by
  have he {q : ℕ} (d : OrthonormalBasis (Fin q) ℂ E) :
      (∑ i, ‖T (d i)‖ ^ 2) = ∑ j, ‖LinearMap.adjoint T (b j)‖ ^ 2 := by
    calc
      _ = ∑ i, ∑ j, ‖inner ℂ (b j) (T (d i))‖ ^ 2 := by
        exact Finset.sum_congr rfl (fun i _ => (b.sum_sq_norm_inner_right (T (d i))).symm)
      _ = ∑ j, ∑ i, ‖inner ℂ (LinearMap.adjoint T (b j)) (d i)‖ ^ 2 := by
        simp_rw [LinearMap.adjoint_inner_left]
        exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun j _ => d.sum_sq_norm_inner_left _)
  exact (he b).trans (he c).symm

theorem projection_weights {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ E)
    (S : Submodule ℂ E) :
    (∀ i, 0 ≤ ‖S.starProjection (b i)‖ ^ 2 ∧ ‖S.starProjection (b i)‖ ^ 2 ≤ 1) ∧
      ∑ i, ‖S.starProjection (b i)‖ ^ 2 = (Module.finrank ℂ S : ℝ) := by
  let P : E →ₗ[ℂ] E := S.starProjection
  have hP : LinearMap.IsProj S P := by
    rw [← S.range_starProjection]
    apply LinearMap.IsIdempotentElem.isProj_range
    apply LinearMap.ext
    intro x
    change S.starProjection (S.starProjection x) = S.starProjection x
    exact S.starProjection_eq_self_iff.mpr (S.orthogonalProjection x).2
  have htr := hP.trace (R := ℂ)
  refine ⟨fun i => ⟨sq_nonneg _, ?_⟩, ?_⟩
  · have hn := S.norm_starProjection_apply_le (b i)
    rw [b.orthonormal.1 i] at hn
    nlinarith [norm_nonneg (S.starProjection (b i))]
  · rw [LinearMap.trace_eq_sum_inner P b] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.re_sum] at hre
    simp only [Complex.natCast_re] at hre
    rw [← hre]
    apply Finset.sum_congr rfl
    intro i _
    change ‖S.starProjection (b i)‖ ^ 2 = (inner ℂ (b i) (S.starProjection (b i))).re
    rw [← S.inner_starProjection_left_eq_right]
    exact (S.re_inner_starProjection_eq_normSq _).symm

theorem operator_low_rank_lower {m h : ℕ} (hh : h ≤ m)
    (b : OrthonormalBasis (Fin m) ℂ E) (lam : Fin m → ℝ)
    (hn : ∀ i, 0 ≤ lam i) (hs : Antitone lam)
    (K B : E →ₗ[ℂ] E) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i)
    (hB : Module.finrank ℂ (LinearMap.range B) ≤ h) :
    tailSum h (fun i => lam i ^ 2) ≤ ∑ i, ‖(K - B) (b i)‖ ^ 2 := by
  let S := LinearMap.range B
  let u (i : Fin m) := ‖S.starProjection (b i)‖ ^ 2
  obtain ⟨hu, hsum⟩ := projection_weights b S
  have hs' : ∑ i, u i ≤ h := by
    rw [show (∑ i, u i) = (Module.finrank ℂ S : ℝ) from hsum]
    exact_mod_cast hB
  have hw := decreasing_weight_bound hh (fun i => lam i ^ 2) u (fun _ => sq_nonneg _) 
    (fun i j hij => by nlinarith [hs hij, hn i, hn j]) hu hs'
  have hpoint (i : Fin m) :
      lam i ^ 2 * (1 - u i) ≤ ‖(K - B) (b i)‖ ^ 2 := by
    have hmem : B (b i) ∈ S := LinearMap.mem_range_self B _
    -- projection kills any vector in S
    have hP : Sᗮ.starProjection (B (b i)) = 0 := by
      rw [Submodule.starProjection_orthogonal]; simp [S.starProjection_eq_self_iff.mpr hmem]
    have hnorm : ‖Sᗮ.starProjection (b i)‖ ^ 2 = 1 - u i := by
      have H := S.norm_sq_eq_add_norm_sq_starProjection (b i)
      rw [b.orthonormal.1 i] at H
      dsimp only [u]
      linarith
    have hp := Sᗮ.norm_starProjection_apply_le ((K - B) (b i))
    have he : Sᗮ.starProjection ((K - B) (b i)) =
        (lam i : ℂ) • Sᗮ.starProjection (b i) := by
      simp only [LinearMap.sub_apply, map_sub, hK, hP, sub_zero, map_smul]
    rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn i)] at hp
    calc
      _ = ‖Sᗮ.starProjection (b i)‖ ^ 2 * lam i ^ 2 := by rw [hnorm]; ring
      _ = (lam i * ‖Sᗮ.starProjection (b i)‖) ^ 2 := by ring
      _ ≤ _ := by nlinarith [mul_nonneg (hn i) (norm_nonneg (Sᗮ.starProjection (b i)))]
  have Hsum : (∑ i, lam i ^ 2 * (1-u i)) = (∑ i, lam i ^ 2) - ∑ i, lam i ^ 2 * u i := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  have hsumLower := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hpoint i)
  rw [Hsum] at hsumLower
  linarith [head_add_tail h (fun i => lam i ^ 2)]


omit [FiniteDimensional ℂ E] in
theorem quadratic_eigenbasis {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ E)
    (lam : Fin m → ℝ) (K : E →ₗ[ℂ] E)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (x : E) :
    (inner ℂ x (K x)).re = ∑ i, lam i * ‖inner ℂ (b i) x‖ ^ 2 := by
  have hb : K x = ∑ i, ((lam i : ℂ) * inner ℂ (b i) x) • b i := by
    conv_lhs => rw [← b.sum_repr' x]
    simp only [map_sum, map_smul, hK, smul_smul]
    exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm])
  rw [hb, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right, ← inner_conj_symm (b i) x, mul_assoc, ← Complex.normSq_eq_conj_mul_self]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_eq_norm_sq, Complex.ofReal_re, zero_mul, sub_zero]
  rw [RCLike.norm_conj]

omit [FiniteDimensional ℂ E] in
theorem orthonormal_energy_bound {m h : ℕ} (hh : h ≤ m)
    (b : OrthonormalBasis (Fin m) ℂ E) (lam : Fin m → ℝ)
    (hn : ∀ i, 0 ≤ lam i) (hs : Antitone lam)
    (K : E →ₗ[ℂ] E) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i)
    (N : Fin h → E) (hN : Orthonormal ℂ N) :
    ∑ j, (inner ℂ (N j) (K (N j))).re ≤ headSum h lam := by
  let u (i : Fin m) : ℝ := ∑ j : Fin h, ‖inner ℂ (b i) (N j)‖ ^ 2
  have hu (i : Fin m) : 0 ≤ u i ∧ u i ≤ 1 := by
    refine ⟨Finset.sum_nonneg fun j _ => sq_nonneg _, ?_⟩
    have H := hN.sum_inner_products_le (s := Finset.univ) (b i)
    rw [b.orthonormal.1 i, one_pow] at H
    simpa only [u, ← inner_conj_symm (N _) (b i), RCLike.norm_conj] using H
  have hs' : ∑ i, u i ≤ h := by
    dsimp only [u]
    rw [Finset.sum_comm]
    simp_rw [b.sum_sq_norm_inner_right, hN.1, one_pow]
    simp
  calc
    _ = ∑ i, lam i * u i := by
      simp_rw [quadratic_eigenbasis b lam K hK, u, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := decreasing_weight_bound hh lam u hn hs hu hs'

omit [FiniteDimensional ℂ E] in
theorem leading_energy {m h : ℕ} (hh : h ≤ m)
    (b : OrthonormalBasis (Fin m) ℂ E) (lam : Fin m → ℝ)
    (K : E →ₗ[ℂ] E) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) :
    Orthonormal ℂ (fun i : Fin h => b (Fin.castLE hh i)) ∧
      ∑ i : Fin h, (inner ℂ (b (Fin.castLE hh i)) (K (b (Fin.castLE hh i)))).re
      = headSum h lam := by
  refine ⟨b.orthonormal.comp (Fin.castLE hh) (Fin.castLEEmb hh).injective, ?_⟩
  rw [headSum_castLE hh]
  simp only [hK, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1, one_pow, map_one, mul_one,
    Complex.ofReal_re]

variable {m : ℕ}

def frobeniusSq (A : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem frobeniusSq_in_basis (A : Matrix (Fin m) (Fin m) ℂ)
    (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m))) :
    frobeniusSq A = ∑ i, ‖A.toEuclideanLin (b i)‖ ^ 2 := by
  rw [← norm_sum_basis_independent (EuclideanSpace.basisFun (Fin m) ℂ) b A.toEuclideanLin]
  unfold frobeniusSq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply, PiLp.ofLp_single,
    Matrix.mulVec_single_one, PiLp.norm_sq_eq_of_L2]
  rfl

def basisMatrix (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m))) :
    Matrix (Fin m) (Fin m) ℂ := (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.toMatrix b

theorem basisMatrix_apply (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)))
    (i j : Fin m) : basisMatrix b i j = b j i := by
  simp [basisMatrix, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]

theorem basisMatrix_mul_single (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)))
    (i : Fin m) : basisMatrix b *ᵥ Pi.single i 1 = (b i).ofLp := by
  rw [Matrix.mulVec_single_one]
  funext j
  exact basisMatrix_apply b j i

def truncateModeMatrix (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)))
    (lam : Fin m → ℝ) (h : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  basisMatrix b * Matrix.diagonal (fun i : Fin m => if (i : ℕ) < h then (lam i : ℂ) else 0) *
    (basisMatrix b)ᴴ

theorem truncateModeMatrix_entries (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)))
    (lam : Fin m → ℝ) (h : ℕ) (i j : Fin m) :
    truncateModeMatrix b lam h i j =
    ∑ k : Fin m, if (k : ℕ) < h then (lam k : ℂ) * b k i * conj (b k j) else 0 := by
  rw [truncateModeMatrix, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, basisMatrix_apply, starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro k _
  split <;> rename_i hd
  · ring
  · simp

theorem truncateModeMatrix_apply_basis
    (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)))
    (lam : Fin m → ℝ) (h : ℕ) (i : Fin m) :
    (truncateModeMatrix b lam h).toEuclideanLin (b i) =
      (if (i : ℕ) < h then (lam i : ℂ) else 0) • b i := by
  have hU : (basisMatrix b)ᴴ * basisMatrix b = 1 :=
    (EuclideanSpace.basisFun (Fin m) ℂ).toMatrix_orthonormalBasis_conjTranspose_mul_self b
  rw [Matrix.toLpLin_apply, truncateModeMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hu : (basisMatrix b)ᴴ *ᵥ (b i).ofLp = Pi.single i 1 := by
    rw [← basisMatrix_mul_single b i, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [hu, Matrix.diagonal_mulVec_single, mul_one]
  rw [Matrix.mulVec_single]
  apply PiLp.ext
  intro j
  by_cases hi : (i : ℕ) < h
  · simp only [if_pos hi, PiLp.smul_apply]
    change basisMatrix b j i * (lam i : ℂ) = (lam i : ℂ) * b i j
    rw [basisMatrix_apply, mul_comm]
  · simp [basisMatrix_apply, hi]

theorem truncateModeMatrix_psd_rank (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)))
    (lam : Fin m → ℝ) (hn : ∀ i, 0 ≤ lam i) (h : ℕ) :
    (truncateModeMatrix b lam h).PosSemidef ∧ (truncateModeMatrix b lam h).rank ≤ h := by
  let D := Matrix.diagonal (fun i : Fin m => if (i : ℕ) < h then (lam i : ℂ) else 0)
  have hd : D.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    dsimp only
    split
    · rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨hn i, rfl⟩
    · exact le_rfl
  refine ⟨hd.mul_mul_conjTranspose_same (basisMatrix b), ?_⟩
  change (basisMatrix b * D * (basisMatrix b)ᴴ).rank ≤ h
  apply (Matrix.rank_mul_le_left _ _).trans
  apply (Matrix.rank_mul_le_right _ _).trans
  rw [Matrix.rank_diagonal]
  let f (i : {i : Fin m // (if (i : ℕ) < h then (lam i : ℂ) else 0) ≠ 0}) : Fin h :=
    ⟨i.1.val, by by_contra hn'; exact i.2 (if_neg hn')⟩
  have hf : Function.Injective f := by
    intro i j hij; apply Subtype.ext; apply Fin.ext
    exact congrArg (fun q : Fin h => q.val) hij
  simpa using Fintype.card_le_of_injective f hf

theorem exact_truncation_error (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)))
    (lam : Fin m → ℝ) (hn : ∀ i, 0 ≤ lam i)
    (K : Matrix (Fin m) (Fin m) ℂ)
    (hK : ∀ i, K.toEuclideanLin (b i) = (lam i : ℂ) • b i) (h : ℕ) :
    frobeniusSq (K - truncateModeMatrix b lam h) = tailSum h (fun i => lam i ^ 2) := by
  rw [frobeniusSq_in_basis _ b, tailSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sub, LinearMap.sub_apply, hK, truncateModeMatrix_apply_basis]
  by_cases hi : (i : ℕ) < h
  · simp [hi, Nat.not_le.mpr hi]
  · simp [hi, Nat.le_of_not_lt hi, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hn i), b.orthonormal.1 i]

theorem matrix_low_rank_lower {h : ℕ} (hh : h ≤ m)
    (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)))
    (lam : Fin m → ℝ) (hn : ∀ i, 0 ≤ lam i) (hs : Antitone lam)
    (K B : Matrix (Fin m) (Fin m) ℂ)
    (hK : ∀ i, K.toEuclideanLin (b i) = (lam i : ℂ) • b i)
    (hB : B.rank ≤ h) :
    tailSum h (fun i => lam i ^ 2) ≤ frobeniusSq (K - B) := by
  rw [frobeniusSq_in_basis _ b, map_sub]
  apply operator_low_rank_lower hh b lam hn hs K.toEuclideanLin B.toEuclideanLin hK
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← Matrix.rank_eq_finrank_range_toLin]
  exact hB


def columnVector {h : ℕ} (N : Matrix (Fin m) (Fin h) ℂ) (i : Fin h) :
    EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (N.col i)

theorem column_inner {h : ℕ} (N : Matrix (Fin m) (Fin h) ℂ) (i j : Fin h) :
    inner ℂ (columnVector N i) (columnVector N j) = (Nᴴ * N) i j := by
  simp only [columnVector, PiLp.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.inner_apply, Matrix.col_apply, mul_comm, starRingEnd_apply]

theorem gain_columns_orthonormal {h : ℕ} (N : Matrix (Fin m) (Fin h) ℂ) :
    Orthonormal ℂ (columnVector N) ↔ Nᴴ * N = 1 := by
  rw [orthonormal_iff_ite]
  constructor
  · intro H
    ext i j; rw [← column_inner, H, Matrix.one_apply]
  · intro H i j
    rw [column_inner, H, Matrix.one_apply]

theorem trace_gain_quadratic {h : ℕ} (K : Matrix (Fin m) (Fin m) ℂ)
    (N : Matrix (Fin m) (Fin h) ℂ) :
    (Matrix.trace (Nᴴ * K * N)).re =
      ∑ j : Fin h, (inner ℂ (columnVector N j) (K.toEuclideanLin (columnVector N j))).re := by
  rw [Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_assoc, Matrix.toLpLin_apply]
  congr 1
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, columnVector,
    PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm, starRingEnd_apply]

/-- Math Workspace anchor: h-a17fa4b82f548a7f。实际正半定增益输出的迹为非负实数。 -/
theorem trace_gain_real {h : ℕ} (K : Matrix (Fin m) (Fin m) ℂ)
    (hK : K.PosSemidef) (N : Matrix (Fin m) (Fin h) ℂ) :
    0 ≤ (Matrix.trace (Nᴴ * K * N)).re ∧ (Matrix.trace (Nᴴ * K * N)).im = 0 :=
  let hr := Complex.nonneg_iff.mp (hK.conjTranspose_mul_mul_same N).trace_nonneg
  ⟨hr.1, hr.2.symm⟩

theorem best_gain_trace {h : ℕ} (hh : h ≤ m)
    (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)))
    (lam : Fin m → ℝ) (hn : ∀ i, 0 ≤ lam i) (hs : Antitone lam)
    (K : Matrix (Fin m) (Fin m) ℂ)
    (hK : ∀ i, K.toEuclideanLin (b i) = (lam i : ℂ) • b i) :
    (∀ N : Matrix (Fin m) (Fin h) ℂ, Nᴴ * N = 1 →
      (Matrix.trace (Nᴴ * K * N)).re ≤ headSum h lam) ∧
    ∃ N : Matrix (Fin m) (Fin h) ℂ, Nᴴ * N = 1 ∧
      (Matrix.trace (Nᴴ * K * N)).re = headSum h lam := by
  refine ⟨fun N hN => ?_, ?_⟩
  · rw [trace_gain_quadratic]
    exact orthonormal_energy_bound hh b lam hn hs K.toEuclideanLin hK (columnVector N)
      ((gain_columns_orthonormal N).2 hN)
  · let N : Matrix (Fin m) (Fin h) ℂ := Matrix.of fun i j => b (Fin.castLE hh j) i
    have e : columnVector N = fun j : Fin h => b (Fin.castLE hh j) := by
      funext j; apply PiLp.ext; intro i; rfl
    obtain ⟨ho, ht⟩ := leading_energy hh b lam K.toEuclideanLin hK
    refine ⟨N, (gain_columns_orthonormal N).1 (e.symm ▸ ho), ?_⟩
    rw [trace_gain_quadratic, e]
    exact ht

def sortedModes (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.PosSemidef) :
    OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)) :=
  (Matrix.isPositive_toEuclideanLin_iff.mpr hK).isSymmetric.eigenvectorBasis (by simp)

def sortedEnergies (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.PosSemidef) : Fin m → ℝ :=
  (Matrix.isPositive_toEuclideanLin_iff.mpr hK).isSymmetric.eigenvalues (by simp)

theorem sorted_eigensystem (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.PosSemidef) :
    (∀ i, 0 ≤ sortedEnergies K hK i) ∧ Antitone (sortedEnergies K hK) ∧
      ∀ i, K.toEuclideanLin (sortedModes K hK i) = (sortedEnergies K hK i : ℂ) • sortedModes K hK i := by
  let p := Matrix.isPositive_toEuclideanLin_iff.mpr hK
  exact ⟨p.nonneg_eigenvalues (by simp), p.isSymmetric.eigenvalues_antitone _,
    p.isSymmetric.apply_eigenvectorBasis _⟩

/-- Math Workspace anchor: h-a17fa4b82f548a7f。实际复矩阵最优截断及保留强度的最大化。 -/
theorem optimal_finite_mode_truncation (K : Matrix (Fin m) (Fin m) ℂ)
    (hK : K.PosSemidef) {h : ℕ} (hh : h ≤ m) :
    let b := sortedModes K hK
    let lam := sortedEnergies K hK
    let Kh := truncateModeMatrix b lam h
    (∀ i j, Kh i j = ∑ a : Fin m,
      if (a : ℕ) < h then (lam a : ℂ) * b a i * conj (b a j) else 0) ∧
    Kh.PosSemidef ∧ Kh.rank ≤ h ∧
    frobeniusSq (K - Kh) = tailSum h (fun i => lam i ^ 2) ∧
    (∀ B : Matrix (Fin m) (Fin m) ℂ, B.rank ≤ h →
      tailSum h (fun i => lam i ^ 2) ≤ frobeniusSq (K - B)) ∧
    (∀ N : Matrix (Fin m) (Fin h) ℂ, Nᴴ * N = 1 →
      (Matrix.trace (Nᴴ * K * N)).re ≤ headSum h lam) ∧
    (∃ N : Matrix (Fin m) (Fin h) ℂ, Nᴴ * N = 1 ∧
      (Matrix.trace (Nᴴ * K * N)).re = headSum h lam) := by
  dsimp only
  obtain ⟨hn, hs, he⟩ := sorted_eigensystem K hK
  let b := sortedModes K hK
  let lam := sortedEnergies K hK
  obtain ⟨hp, hr⟩ := truncateModeMatrix_psd_rank b lam hn h
  obtain ⟨hb, ha⟩ := best_gain_trace hh b lam hn hs K he
  exact ⟨truncateModeMatrix_entries b lam h, hp, hr,
    exact_truncation_error b lam hn K he h,
    fun B hB => matrix_low_rank_lower hh b lam hn hs K B he hB, hb, ha⟩


def weakModeMatrix : Matrix (Fin 3) (Fin 3) ℂ := !![5,2,0;2,5,0;0,0,4]

def weakModeTruncation : Matrix (Fin 3) (Fin 3) ℂ := !![7/2,7/2,0;7/2,7/2,0;0,0,4]

def weakModeScalar : ℝ := Real.sqrt 2 / 2

def weakModeVectors : Matrix (Fin 3) (Fin 3) ℂ :=
  !![↑weakModeScalar,0,↑weakModeScalar; ↑weakModeScalar,0,-↑weakModeScalar; 0,1,0]

def weakModeEnergy : Fin 3 → ℝ := ![7,4,3]

theorem weakModeScalar_sq : weakModeScalar ^ 2 = 1/2 := by
  unfold weakModeScalar
  rw [div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  norm_num

theorem weakModeScalar_equiv : weakModeScalar = 1 / Real.sqrt 2 := by
  have h : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  unfold weakModeScalar
  apply (eq_div_iff h).mpr
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]

theorem weakModeVectors_unit : weakModeVectorsᴴ * weakModeVectors = 1 := by
  have hsq := weakModeScalar_sq
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [weakModeVectors, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
      Matrix.one_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im] <;> nlinarith

def weakModeBasis : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  let h := (gain_columns_orthonormal weakModeVectors).2 weakModeVectors_unit
  OrthonormalBasis.mk h (h.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge

theorem weakModeBasis_eq : ⇑weakModeBasis = columnVector weakModeVectors := by
  unfold weakModeBasis
  exact OrthonormalBasis.coe_mk _ _

/-- Math Workspace anchor: h-ec47d09717c21be3。具体三个归一化特征方向。 -/
theorem weakModeBasis_eigen (i : Fin 3) :
    weakModeMatrix.toEuclideanLin (weakModeBasis i) = (weakModeEnergy i : ℂ) • weakModeBasis i := by
  rw [weakModeBasis_eq, Matrix.toLpLin_apply]
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [weakModeMatrix, weakModeVectors, weakModeEnergy, columnVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, PiLp.smul_apply] <;> ring

theorem weakModeTruncation_eq :
    truncateModeMatrix weakModeBasis weakModeEnergy 2 = weakModeTruncation := by
  have hsq := weakModeScalar_sq
  ext i j
  rw [truncateModeMatrix_entries, weakModeBasis_eq]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [weakModeTruncation, weakModeEnergy, weakModeVectors, columnVector, Fin.sum_univ_three,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> nlinarith

theorem weakModeTruncation_rank : weakModeTruncation.rank = 2 := by
  let U := basisMatrix weakModeBasis
  let D := Matrix.diagonal (fun i : Fin 3 => if (i : ℕ) < 2 then (weakModeEnergy i : ℂ) else 0)
  have hU : Uᴴ * U = 1 :=
    (EuclideanSpace.basisFun (Fin 3) ℂ).toMatrix_orthonormalBasis_conjTranspose_mul_self weakModeBasis
  have ha := Matrix.isUnit_det_of_left_inverse hU
  have hb := Matrix.isUnit_det_of_right_inverse hU
  rw [← weakModeTruncation_eq]
  change (U * D * Uᴴ).rank = 2
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hb,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ha, Matrix.rank_diagonal,
    Fintype.card_subtype]
  have H : (Finset.univ.filter (fun i : Fin 3 => (if (i : ℕ) < 2 then (weakModeEnergy i : ℂ) else 0) ≠ 0)) = {0,1} := by
    ext i; fin_cases i <;> norm_num [weakModeEnergy]
  rw [H]; norm_num

/-- Math Workspace anchor: h-ec47d09717c21be3。具体秩二最优截断及误差、强度与方向读数。 -/
theorem weak_mode_exercise :
    weakModeTruncation.PosSemidef ∧ weakModeTruncation.rank = 2 ∧
    frobeniusSq (weakModeMatrix - weakModeTruncation) = 9 ∧
    Real.sqrt (frobeniusSq (weakModeMatrix - weakModeTruncation)) = 3 ∧
    (∀ B : Matrix (Fin 3) (Fin 3) ℂ, B.rank ≤ 2 →
      9 ≤ frobeniusSq (weakModeMatrix - B)) ∧
    weakModeTruncation.trace = 11 ∧ weakModeMatrix.trace = 14 ∧
    (inner ℂ (weakModeBasis 2) (weakModeMatrix.toEuclideanLin (weakModeBasis 2))).re = 3 ∧
    (inner ℂ (weakModeBasis 2) (weakModeTruncation.toEuclideanLin (weakModeBasis 2))).re = 0 := by
  have hn (i : Fin 3) : 0 ≤ weakModeEnergy i := by fin_cases i <;> norm_num [weakModeEnergy]
  have hs : Antitone weakModeEnergy := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [weakModeEnergy, Fin.le_def] at *
  have ht : tailSum 2 (fun i => weakModeEnergy i ^ 2) = 9 := by
    norm_num [tailSum, Fin.sum_univ_succ, weakModeEnergy]
  have hp := (truncateModeMatrix_psd_rank weakModeBasis weakModeEnergy hn 2).1
  rw [weakModeTruncation_eq] at hp
  have he := exact_truncation_error weakModeBasis weakModeEnergy hn weakModeMatrix weakModeBasis_eigen 2
  rw [weakModeTruncation_eq, ht] at he
  refine ⟨hp, weakModeTruncation_rank, he, by rw [he, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    have H := matrix_low_rank_lower (by decide : 2 ≤ 3) weakModeBasis weakModeEnergy
      hn hs weakModeMatrix B weakModeBasis_eigen hB
    rwa [ht] at H
  · norm_num [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ, weakModeTruncation]
  · norm_num [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ, weakModeMatrix]
  · rw [weakModeBasis_eigen, inner_smul_right, inner_self_eq_norm_sq_to_K,
      weakModeBasis.orthonormal.1]
    have H : weakModeEnergy 2 = 3 := rfl
    rw [H]
    norm_num
  · rw [← weakModeTruncation_eq, truncateModeMatrix_apply_basis]
    norm_num

end MathLibrary.OpticalCoherence
