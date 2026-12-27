import MathLibrary.LinearAlgebra.HermitianKyFan
import Mathlib.Analysis.Convex.Jensen

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Module
open scoped Matrix InnerProductSpace Set
open Majorization

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

def hermitian_spectral_domain (I : Set ℝ) : Set (Matrix (Fin n) (Fin n) 𝕜) :=
  {A | ∃ h : A.IsHermitian, ∀ i, hermitian_ordered_spectrum h i ∈ I}

noncomputable def hermitian_spectral_sum (f : ℝ → ℝ) (A : Matrix (Fin n) (Fin n) 𝕜) : ℝ := by
  classical
  exact if h : A.IsHermitian then ∑ i, f (hermitian_ordered_spectrum h i) else 0

private theorem hermitian_spectral_sum_eq (f : ℝ → ℝ) {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) :
    hermitian_spectral_sum f A = ∑ i, f (hermitian_ordered_spectrum hA i) := by
  rw [hermitian_spectral_sum, dif_pos hA]

private theorem hermitian_real_combo {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (s t : ℝ) :
    (s • A + t • B).IsHermitian :=
  (hA.smul (show IsSelfAdjoint s from rfl)).add (hB.smul (show IsSelfAdjoint t from rfl))

private theorem hermitian_spectrum_antitone {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) : Antitone (hermitian_ordered_spectrum hA) :=
  (Matrix.isHermitian_iff_isSymmetric.mp hA).eigenvalues_antitone finrank_euclideanSpace_fin

private theorem hermitian_trace_spectrum_total {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) :
    (∑ i, hermitian_ordered_spectrum hA i) = RCLike.re A.trace := by
  by_cases hn : n = 0
  · subst n
    simp [Matrix.trace]
  · obtain ⟨P, hP, h⟩ := (hermitian_ky_fan_trace_variational hA (Nat.pos_of_ne_zero hn) le_rfl).1.1
    have hP' : P * Pᴴ = 1 := mul_eq_one_comm.mp hP
    have hTrace : (Pᴴ * A * P).trace = A.trace := by
      rw [Matrix.trace_mul_cycle, hP', Matrix.one_mul]
    change (Pᴴ * A * P).trace = ((prefix_sum (hermitian_ordered_spectrum hA) n : ℝ) : 𝕜) at h
    simpa only [hTrace, prefix_sum_full, RCLike.ofReal_re] using congrArg RCLike.re h.symm

private theorem hermitian_weighted_eigenvalues_majorized {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Majorized (hermitian_ordered_spectrum (hermitian_real_combo hA hB s t))
      (fun i => s * hermitian_ordered_spectrum hA i + t * hermitian_ordered_spectrum hB i) := by
  let hC := hermitian_real_combo hA hB s t
  rw [majorized_iff_of_antitone (hermitian_spectrum_antitone hC)
    (fun _ _ hij => add_le_add
      (mul_le_mul_of_nonneg_left (hermitian_spectrum_antitone hA hij) hs)
      (mul_le_mul_of_nonneg_left (hermitian_spectrum_antitone hB hij) ht))]
  constructor
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    obtain ⟨P, hP, hSum⟩ := (hermitian_ky_fan_trace_variational hC hk0 hk).1.1
    have hLeft : prefix_sum (hermitian_ordered_spectrum hC) k =
        s * RCLike.re (Pᴴ * A * P).trace + t * RCLike.re (Pᴴ * B * P).trace := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, map_add, RCLike.smul_re, RCLike.ofReal_re]
        using (congrArg RCLike.re hSum).symm
    have h₁ : RCLike.re (Pᴴ * A * P).trace ≤ prefix_sum (hermitian_ordered_spectrum hA) k :=
      (hermitian_ky_fan_trace_variational hA hk0 hk).1.2
        ⟨P, hP, hermitian_compression_trace_real hA P hP⟩
    have h₂ : RCLike.re (Pᴴ * B * P).trace ≤ prefix_sum (hermitian_ordered_spectrum hB) k :=
      (hermitian_ky_fan_trace_variational hB hk0 hk).1.2
        ⟨P, hP, hermitian_compression_trace_real hB P hP⟩
    rw [hLeft]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hs)
      (mul_le_mul_of_nonneg_left h₂ ht)).trans_eq
        (by simp only [prefix_sum, Finset.sum_add_distrib, Finset.mul_sum])
  · have h := hermitian_trace_spectrum_total hC
    rw [h, Matrix.trace_add, map_add, Matrix.trace_smul, Matrix.trace_smul]
    simp only [RCLike.smul_re, Finset.sum_add_distrib, ← Finset.mul_sum,
      hermitian_trace_spectrum_total]

private theorem hermitian_spectral_domain_combo {I : Set ℝ} (hI : Convex ℝ I)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ha : ∀ i, hermitian_ordered_spectrum hA i ∈ I) (hb : ∀ i, hermitian_ordered_spectrum hB i ∈ I)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) :
    ∀ i, hermitian_ordered_spectrum (hermitian_real_combo hA hB s t) i ∈ I := by
  let y (i : Fin n) := s * hermitian_ordered_spectrum hA i + t * hermitian_ordered_spectrum hB i
  have hy (i : Fin n) : y i ∈ I := hI (ha i) (hb i) hs ht hst
  obtain ⟨D, hD, hEq⟩ := (majorized_iff_exists_doubly_stochastic _ y).mp
    (hermitian_weighted_eigenvalues_majorized hA hB hs ht)
  rw [← hEq]
  intro i
  simpa only [Matrix.mulVec, dotProduct, smul_eq_mul] using
    hI.sum_mem (t := Finset.univ) (w := D i) (z := y)
      (fun _ _ => nonneg_of_mem_doublyStochastic hD) (sum_row_of_mem_doublyStochastic hD i)
      (fun j _ => hy j)

private theorem convex_hermitian_spectral_domain {I : Set ℝ} (hI : Convex ℝ I) :
    Convex ℝ (hermitian_spectral_domain (𝕜 := 𝕜) (n := n) I) := by
  rintro A ⟨hA, ha⟩ B ⟨hB, hb⟩ s t hs ht hst
  exact ⟨hermitian_real_combo hA hB s t, hermitian_spectral_domain_combo hI hA hB ha hb hs ht hst⟩

/-- Math Workspace anchor: h-95fbfda0c7d694d7
The scalar spectral trace is convex on its Hermitian spectral domain. -/
theorem convexOn_hermitian_spectral_sum {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) :
    ConvexOn ℝ (hermitian_spectral_domain (𝕜 := 𝕜) (n := n) I) (hermitian_spectral_sum f) := by
  refine ⟨convex_hermitian_spectral_domain hf.1, ?_⟩
  rintro A ⟨hA, ha⟩ B ⟨hB, hb⟩ s t hs ht hst
  let hC := hermitian_real_combo hA hB s t
  simp only [hermitian_spectral_sum_eq f hA, hermitian_spectral_sum_eq f hB,
    hermitian_spectral_sum_eq f hC, smul_eq_mul]
  calc
    _ ≤ ∑ i, f (s * hermitian_ordered_spectrum hA i + t * hermitian_ordered_spectrum hB i) :=
      sum_convex_le_of_majorized (hermitian_weighted_eigenvalues_majorized hA hB hs ht) hf
        (fun i => hf.1 (ha i) (hb i) hs ht hst)
    _ ≤ ∑ i, (s * f (hermitian_ordered_spectrum hA i) + t * f (hermitian_ordered_spectrum hB i)) :=
      Finset.sum_le_sum fun i _ => hf.2 (ha i) (hb i) hs ht hst
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private noncomputable def trace_square (A : Matrix (Fin n) (Fin n) 𝕜) : ℝ :=
  RCLike.re (A * A).trace

private theorem trace_square_eq_sum_eigenvalue_sq {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) :
    trace_square A = ∑ i, hermitian_ordered_spectrum hA i ^ 2 := by
  let hT := Matrix.isHermitian_iff_isSymmetric.mp hA
  let b := hT.eigenvectorBasis (finrank_euclideanSpace_fin : finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n)
  have hValue (i : Fin n) :
      A.toEuclideanLin (b i) = (hermitian_ordered_spectrum hA i : 𝕜) • b i :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  have hMul : (A * A).toEuclideanLin = A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
    simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_mul _ _ _ A A
  have hSquare (i : Fin n) : (A * A).toEuclideanLin (b i) =
      ((hermitian_ordered_spectrum hA i ^ 2 : ℝ) : 𝕜) • b i := by
    rw [hMul, LinearMap.comp_apply, hValue, map_smul, hValue, smul_smul, RCLike.ofReal_pow, pow_two]
  have hMat : LinearMap.toMatrix b.toBasis b.toBasis (A * A).toEuclideanLin =
      Matrix.diagonal (fun i : Fin n => ((hermitian_ordered_spectrum hA i ^ 2 : ℝ) : 𝕜)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.toBasis.repr ((A * A).toEuclideanLin (b j)) i = _
    rw [hSquare]
    change b.toBasis.repr (((hermitian_ordered_spectrum hA j ^ 2 : ℝ) : 𝕜) • b.toBasis j) i = _
    simp only [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, Ne.symm hij]
  have hTrace : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin n)) (A * A).toEuclideanLin =
      (A * A).trace := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.trace_eq_matrix_trace 𝕜 (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis,
      LinearMap.toMatrix_toLin]
  rw [trace_square, ← hTrace, LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis, hMat, Matrix.trace_diagonal,
    ← RCLike.ofReal_sum, RCLike.ofReal_re]

private theorem trace_square_pos {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hne : A ≠ 0) : 0 < trace_square A := by
  have hEntries : trace_square A = ∑ i : Fin n, ∑ j : Fin n, ‖A j i‖ ^ 2 := by
    rw [trace_square, show A * A = Aᴴ * A from congrArg (fun B => B * A) hA.eq.symm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      map_sum, RCLike.star_def, RCLike.conj_mul, RCLike.re_ofReal_pow]
  rw [hEntries]
  apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro h
  apply hne
  ext j i
  have hCol := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j _ => sq_nonneg ‖A j i‖)).mp
      h.symm i (Finset.mem_univ i)
  have hEntry := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖A j i‖)).mp hCol j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hEntry)

private theorem trace_square_combo {s t : ℝ} (hst : s + t = 1)
    (A B : Matrix (Fin n) (Fin n) 𝕜) :
    trace_square (s • A + t • B) + s * t * trace_square (A-B) =
      s * trace_square A + t * trace_square B := by
  simp only [trace_square, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    map_add, map_sub, RCLike.smul_re]
  rw [show t = 1 - s by linarith]
  ring

/-- Math Workspace anchor: h-95fbfda0c7d694d7
Strict scalar convexity gives strict spectral trace convexity for distinct matrices. -/
theorem strictConvexOn_hermitian_spectral_sum {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) :
    StrictConvexOn ℝ (hermitian_spectral_domain (𝕜 := 𝕜) (n := n) I)
      (hermitian_spectral_sum f) := by
  refine ⟨convex_hermitian_spectral_domain hf.convexOn.1, ?_⟩
  rintro A ⟨hA, ha⟩ B ⟨hB, hb⟩ hAB s t hs ht hst
  let hC := hermitian_real_combo hA hB s t
  let a := hermitian_ordered_spectrum hA
  let b := hermitian_ordered_spectrum hB
  let x := hermitian_ordered_spectrum hC
  let y (i : Fin n) := s * a i + t * b i
  have hy (i : Fin n) : y i ∈ I := hf.convexOn.1 (ha i) (hb i) hs.le ht.le hst
  have hMajor : Majorized x y := hermitian_weighted_eigenvalues_majorized hA hB hs.le ht.le
  have hSum :
      (∑ i, (s * f (a i) + t * f (b i))) = s * (∑ i, f (a i)) + t * (∑ i, f (b i)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [hermitian_spectral_sum_eq f hA, hermitian_spectral_sum_eq f hB,
    hermitian_spectral_sum_eq f hC, smul_eq_mul]
  change (∑ i, f (x i)) < s * (∑ i, f (a i)) + t * (∑ i, f (b i))
  rw [← hSum]
  have hJensen (i : Fin n) : f (y i) ≤ s * f (a i) + t * f (b i) :=
    hf.convexOn.2 (ha i) (hb i) hs.le ht.le hst
  by_cases hSame : ∀ i, b i = a i
  · have hY (i : Fin n) : y i = a i := by
      change s * a i + t * b i = a i
      rw [hSame i, ← add_mul, hst, one_mul]
    have hNotPermutation : ¬ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ := by
      rintro ⟨σ, hσ⟩
      have hCA : trace_square (s • A + t • B) = trace_square A := by
        rw [trace_square_eq_sum_eigenvalue_sq hC, trace_square_eq_sum_eigenvalue_sq hA]
        change (∑ i, x i ^ 2) = ∑ i, a i ^ 2
        rw [hσ]
        exact (Equiv.sum_comp σ (fun i => y i ^ 2)).trans (by simp only [hY])
      have hBA : trace_square B = trace_square A := by
        rw [trace_square_eq_sum_eigenvalue_sq hB, trace_square_eq_sum_eigenvalue_sq hA]
        change (∑ i, b i ^ 2) = ∑ i, a i ^ 2
        simp only [hSame]
      have hIdentity := trace_square_combo hst A B
      rw [hCA, hBA, ← add_mul, hst, one_mul] at hIdentity
      have hPositive : 0 < s * t * trace_square (A - B) :=
        mul_pos (mul_pos hs ht) (trace_square_pos (hA.sub hB) (sub_ne_zero.mpr hAB))
      linarith
    exact (sum_strictConvex_lt_of_majorized hMajor hf hy hNotPermutation).trans_le
      (Finset.sum_le_sum fun i _ => hJensen i)
  · obtain ⟨i, hi⟩ := not_forall.mp hSame
    have hStrict : f (y i) < s * f (a i) + t * f (b i) :=
      hf.2 (ha i) (hb i) (Ne.symm hi) hs ht hst
    exact (sum_convex_le_of_majorized hMajor hf.convexOn hy).trans_lt
      (Finset.sum_lt_sum (fun j _ => hJensen j) ⟨i, Finset.mem_univ i, hStrict⟩)

end MathLibrary.LinearAlgebra
