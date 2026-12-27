import MathLibrary.LinearAlgebra.SchurHorn
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Module
open scoped Matrix InnerProductSpace
open Majorization

variable {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}

private def matrix_frame (P : Matrix (Fin n) (Fin k) 𝕜) (j : Fin k) : EuclideanSpace 𝕜 (Fin n) :=
  WithLp.toLp 2 fun i => P i j

private theorem matrix_frame_compression_entry (A : Matrix (Fin n) (Fin n) 𝕜)
    (P : Matrix (Fin n) (Fin k) 𝕜) (i j : Fin k) :
    (Pᴴ * A * P) i j = ⟪matrix_frame P i, A.toEuclideanLin (matrix_frame P j)⟫_𝕜 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  change star (P l i) * (∑ s, A l s * P s j) = (∑ s, A l s * P s j) * star (P l i)
  exact mul_comm _ _

private theorem matrix_frame_gram_iff (P : Matrix (Fin n) (Fin k) 𝕜) :
    Pᴴ * P = 1 ↔ Orthonormal 𝕜 (matrix_frame P) := by
  have hOne (x : EuclideanSpace 𝕜 (Fin n)) :
      (1 : Matrix (Fin n) (Fin n) 𝕜).toEuclideanLin x = x := by
    simp only [Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp]
  rw [orthonormal_iff_ite]
  constructor
  · intro h i j
    simpa only [Matrix.mul_one, hOne, h, Matrix.one_apply] using
      (matrix_frame_compression_entry (1 : Matrix (Fin n) (Fin n) 𝕜) P i j).symm
  · intro h
    ext i j
    simpa only [Matrix.mul_one, hOne, h i j, Matrix.one_apply] using
      matrix_frame_compression_entry (1 : Matrix (Fin n) (Fin n) 𝕜) P i j

noncomputable def hermitian_ordered_spectrum {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) : Fin n → ℝ :=
  (Matrix.isHermitian_iff_isSymmetric.1 hA).eigenvalues finrank_euclideanSpace_fin

private noncomputable def hermitian_ordered_basis {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
  (Matrix.isHermitian_iff_isSymmetric.1 hA).eigenvectorBasis finrank_euclideanSpace_fin

private theorem hermitian_ordered_basis_apply {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (i : Fin n) :
    A.toEuclideanLin (hermitian_ordered_basis hA i) =
      (hermitian_ordered_spectrum hA i : 𝕜) • hermitian_ordered_basis hA i :=
  (Matrix.isHermitian_iff_isSymmetric.1 hA).apply_eigenvectorBasis finrank_euclideanSpace_fin i

private theorem hermitian_rayleigh_sum {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 (Fin n)) :
    ⟪x, A.toEuclideanLin x⟫_𝕜 =
      ((∑ i : Fin n, hermitian_ordered_spectrum hA i *
        ‖⟪hermitian_ordered_basis hA i, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  let b := hermitian_ordered_basis hA
  have hApply : A.toEuclideanLin x = ∑ i,
      ⟪b i, x⟫_𝕜 • A.toEuclideanLin (b i) := by
    calc
      _ = A.toEuclideanLin (∑ i, ⟪b i, x⟫_𝕜 • b i) := by rw [b.sum_repr']
      _ = _ := by simp only [map_sum, map_smul]
  rw [hApply, inner_sum, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right]
  change ⟪b i, x⟫_𝕜 * ⟪x, A.toEuclideanLin (hermitian_ordered_basis hA i)⟫_𝕜 = _
  rw [hermitian_ordered_basis_apply, inner_smul_right]
  change ⟪b i, x⟫_𝕜 * ((hermitian_ordered_spectrum hA i : 𝕜) * ⟪x, b i⟫_𝕜) = _
  rw [← inner_conj_symm, RCLike.ofReal_mul, mul_left_comm, RCLike.conj_mul, RCLike.norm_conj, RCLike.ofReal_pow]

private theorem hermitian_trace_weights {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (P : Matrix (Fin n) (Fin k) 𝕜) (hP : Pᴴ * P = 1) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ (∑ i, w i) = k ∧
      (Pᴴ * A * P).trace = ((∑ i, hermitian_ordered_spectrum hA i * w i : ℝ) : 𝕜) := by
  let b := hermitian_ordered_basis hA
  let v := matrix_frame P
  have hv : Orthonormal 𝕜 v := (matrix_frame_gram_iff P).mp hP
  let w (i : Fin n) := ∑ j, ‖⟪b i, v j⟫_𝕜‖ ^ 2
  have h0 (i : Fin n) : 0 ≤ w i := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 (i : Fin n) : w i ≤ 1 := by
    have h := hv.sum_inner_products_le (s := Finset.univ) (b i)
    change (∑ j, ‖⟪b i, v j⟫_𝕜‖ ^ 2) ≤ 1
    simpa only [norm_inner_symm (b i), b.orthonormal.norm_eq_one, one_pow] using h
  have hSum : (∑ i, w i) = k := by
    change (∑ i, ∑ j, ‖⟪b i, v j⟫_𝕜‖ ^ 2) = _
    rw [Finset.sum_comm]
    simp only [b.sum_sq_norm_inner_right, hv.norm_eq_one, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  refine ⟨w, h0, h1, hSum, ?_⟩
  have hTrace : (Pᴴ * A * P).trace = ∑ j, ⟪v j, A.toEuclideanLin (v j)⟫_𝕜 :=
    Finset.sum_congr rfl fun j _ => matrix_frame_compression_entry A P j j
  rw [hTrace]
  simp_rw [hermitian_rayleigh_sum hA, ← RCLike.ofReal_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [w, b, Finset.mul_sum]

private theorem prefix_sum_eq_initial_slots (d : Fin n → ℝ) (hk : k ≤ n) :
    prefix_sum d k = ∑ i : Fin k, d (Fin.castLE hk i) := by
  have hFilter :
      Finset.univ.filter (fun i : Fin n => i.val < k) = Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [prefix_sum, hFilter, Finset.sum_map]
  rfl

private theorem hermitian_selected_compression {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (e : Fin k ↪ Fin n) :
    ∃ P : Matrix (Fin n) (Fin k) 𝕜, Pᴴ * P = 1 ∧
      (Pᴴ * A * P).trace = ((∑ i : Fin k, hermitian_ordered_spectrum hA (e i) : ℝ) : 𝕜) := by
  let b := hermitian_ordered_basis hA
  let P : Matrix (Fin n) (Fin k) 𝕜 := Matrix.of fun i j => b (e j) i
  have hFrame : matrix_frame P = b ∘ e := by
    funext j
    rfl
  have hP : Pᴴ * P = 1 := (matrix_frame_gram_iff P).mpr
    (hFrame ▸ b.orthonormal.comp _ e.injective)
  refine ⟨P, hP, ?_⟩
  rw [RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Pᴴ * A * P) i i = _
  rw [matrix_frame_compression_entry, hFrame, Function.comp_apply,
    hermitian_ordered_basis_apply, inner_smul_right]
  change (hermitian_ordered_spectrum hA (e i) : 𝕜) * ⟪b (e i), b (e i)⟫_𝕜 =
    (hermitian_ordered_spectrum hA (e i) : 𝕜)
  simp only [orthonormal_iff_ite.mp b.orthonormal (e i) (e i), if_true, mul_one]

private theorem hermitian_ordered_spectrum_antitone {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) : Antitone (hermitian_ordered_spectrum hA) :=
  (Matrix.isHermitian_iff_isSymmetric.1 hA).eigenvalues_antitone finrank_euclideanSpace_fin

/-- Math Workspace anchor: h-1baf06213047861f
Every orthonormal compression of a Hermitian matrix has real trace. -/
theorem hermitian_compression_trace_real {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (P : Matrix (Fin n) (Fin k) 𝕜) (hP : Pᴴ * P = 1) :
    (Pᴴ * A * P).trace = (RCLike.re (Pᴴ * A * P).trace : 𝕜) := by
  obtain ⟨_, _, _, _, h⟩ := hermitian_trace_weights hA P hP
  rw [h, RCLike.ofReal_re]

def hermitian_compression_traces (A : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) : Set ℝ :=
  {t | ∃ P : Matrix (Fin n) (Fin k) 𝕜, Pᴴ * P = 1 ∧ (Pᴴ * A * P).trace = (t : 𝕜)}

/-- Math Workspace anchor: h-1baf06213047861f
The real compression traces attain the leading and trailing eigenvalue sums. -/
theorem hermitian_ky_fan_trace_variational {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hk0 : 0 < k) (hk : k ≤ n) :
    IsGreatest (hermitian_compression_traces A k) (prefix_sum (hermitian_ordered_spectrum hA) k) ∧
    IsLeast (hermitian_compression_traces A k)
      (prefix_sum (fun i => hermitian_ordered_spectrum hA i.rev) k) := by
  let d := hermitian_ordered_spectrum hA
  have hd : Antitone d := hermitian_ordered_spectrum_antitone hA
  have hValue (t : ℝ) (ht : t ∈ hermitian_compression_traces A k) :
      ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ (∑ i, w i) = k ∧
        t = ∑ i, d i * w i := by
    obtain ⟨P, hP, hTrace⟩ := ht
    obtain ⟨w, h0, h1, hSum, hEq⟩ := hermitian_trace_weights hA P hP
    refine ⟨w, h0, h1, hSum, ?_⟩
    simpa only [RCLike.ofReal_re] using congrArg RCLike.re (hTrace.symm.trans hEq)
  constructor
  · constructor
    · rw [prefix_sum_eq_initial_slots d hk]
      exact hermitian_selected_compression hA (Fin.castLEEmb hk)
    · intro t ht
      obtain ⟨w, h0, h1, hSum, rfl⟩ := hValue t ht
      exact (SchurHorn.weighted_bound_eq_iff d w hd hk0 hk h0 h1 hSum).1
  · constructor
    · rw [prefix_sum_eq_initial_slots _ hk]
      exact hermitian_selected_compression hA ((Fin.castLEEmb hk).trans (Fin.revPerm.toEmbedding))
    · intro t ht
      obtain ⟨w, h0, h1, hSum, hEquation⟩ := hValue t ht
      let a (i : Fin n) := -d i.rev
      let v (i : Fin n) := w i.rev
      have ha : Antitone a := fun i j hij => neg_le_neg (hd (Fin.rev_le_rev.mpr hij))
      have hv : (∑ i, v i) = k := (Equiv.sum_comp Fin.revPerm w).trans hSum
      have hNeg : (∑ i, a i * v i) = -t := calc
        _ = -(∑ i : Fin n, d i.rev * w i.rev) := by simp only [a, v, neg_mul, Finset.sum_neg_distrib]
        _ = -(∑ i, d i * w i) := congrArg Neg.neg (Equiv.sum_comp Fin.revPerm (fun i => d i * w i))
        _ = _ := by rw [hEquation]
      have hPrefix : prefix_sum a k = -(prefix_sum (fun i => d i.rev) k) := by
        simp only [prefix_sum, a, Finset.sum_neg_distrib]
      have h := (SchurHorn.weighted_bound_eq_iff a v ha hk0 hk
        (fun i => h0 i.rev) (fun i => h1 i.rev) hv).1
      rw [hNeg, hPrefix] at h
      exact le_of_neg_le_neg h


private theorem trace_eq_sum_hermitian_ordered_spectrum {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) :
    A.trace = ∑ i, (hermitian_ordered_spectrum hA i : 𝕜) := by
  let b := hermitian_ordered_basis hA
  have hMatrix : LinearMap.toMatrix b.toBasis b.toBasis A.toEuclideanLin =
      Matrix.diagonal (fun i : Fin n => (hermitian_ordered_spectrum hA i : 𝕜)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.toBasis.repr (A.toEuclideanLin (hermitian_ordered_basis hA j)) i = _
    rw [hermitian_ordered_basis_apply]
    change b.toBasis.repr ((hermitian_ordered_spectrum hA j : 𝕜) • b.toBasis j) i = _
    simp only [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, Ne.symm hij]
  have hTrace :
      LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin n)) A.toEuclideanLin = A.trace := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.trace_eq_matrix_trace 𝕜 (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis,
      LinearMap.toMatrix_toLin]
  rw [← hTrace, LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis, hMatrix, Matrix.trace_diagonal]

/-- Math Workspace anchor: h-e62b79a60c249a1c
Hermitian addition is majorized by the pointwise sum of the two ordered spectra. -/
theorem hermitian_eigenvalues_add_majorized {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Majorized (hermitian_ordered_spectrum (hA.add hB))
      (fun i => hermitian_ordered_spectrum hA i + hermitian_ordered_spectrum hB i) := by
  rw [majorized_iff_of_antitone (hermitian_ordered_spectrum_antitone (hA.add hB))
    (fun _ _ h => add_le_add (hermitian_ordered_spectrum_antitone hA h)
      (hermitian_ordered_spectrum_antitone hB h))]
  constructor
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    obtain ⟨P, hP, hEq⟩ := (hermitian_ky_fan_trace_variational (hA.add hB) hk0 hk).1.1
    have hFirst : RCLike.re (Pᴴ * A * P).trace ≤ prefix_sum (hermitian_ordered_spectrum hA) k :=
      (hermitian_ky_fan_trace_variational hA hk0 hk).1.2
        ⟨P, hP, hermitian_compression_trace_real hA P hP⟩
    have hSecond : RCLike.re (Pᴴ * B * P).trace ≤ prefix_sum (hermitian_ordered_spectrum hB) k :=
      (hermitian_ky_fan_trace_variational hB hk0 hk).1.2
        ⟨P, hP, hermitian_compression_trace_real hB P hP⟩
    have hLeft : prefix_sum (hermitian_ordered_spectrum (hA.add hB)) k =
        RCLike.re (Pᴴ * A * P).trace + RCLike.re (Pᴴ * B * P).trace := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, map_add, RCLike.ofReal_re]
        using (congrArg RCLike.re hEq).symm
    rw [hLeft]
    exact (add_le_add hFirst hSecond).trans_eq (by simp only [prefix_sum, Finset.sum_add_distrib])
  · have hTotal {C : Matrix (Fin n) (Fin n) 𝕜} (hC : C.IsHermitian) :
        (∑ i, hermitian_ordered_spectrum hC i) = RCLike.re C.trace := by
      rw [trace_eq_sum_hermitian_ordered_spectrum hC, ← RCLike.ofReal_sum, RCLike.ofReal_re]
    simp only [Finset.sum_add_distrib, hTotal, Matrix.trace_add, map_add]

end MathLibrary.LinearAlgebra
