import MathLibrary.LinearAlgebra.VonNeumannTraceEquality

namespace MathLibrary.LinearAlgebra

open Module InnerProductSpace
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private noncomputable def rank_one_sum {r : ℕ} (a : Fin r → ℝ) (u : Fin r → F) (v : Fin r → E) :
    E →ₗ[ℂ] F :=
  ∑ i, (a i : ℂ) • (rankOne ℂ (u i) (v i)).toLinearMap

private theorem exists_singular_expansion_at {r : ℕ}
    (hr : min (finrank ℂ F) (finrank ℂ E) = r) (T : E →ₗ[ℂ] F) :
    ∃ (u : Fin r → F) (v : Fin r → E), Orthonormal ℂ u ∧ Orthonormal ℂ v ∧
      T = rank_one_sum (fun i => T.singularValues i) u v := by
  have h := exists_thin_singular_expansion T
  change ∃ (u : Fin (min (finrank ℂ F) (finrank ℂ E)) → F)
    (v : Fin (min (finrank ℂ F) (finrank ℂ E)) → E),
    Orthonormal ℂ u ∧ Orthonormal ℂ v ∧ T = rank_one_sum (fun i => T.singularValues i) u v at h
  rw [hr] at h
  exact h

private theorem trace_aligned {r : ℕ} {S T : E →ₗ[ℂ] F}
    {a b : Fin r → ℝ} {u : Fin r → F} {v : Fin r → E}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hS : S = rank_one_sum a u v) (hT : T = rank_one_sum b u v) :
    LinearMap.trace ℂ E (S.adjoint ∘ₗ T) = ((∑ i, a i * b i : ℝ) : ℂ) := by
  classical
  rw [trace_adjoint_comp_of_expansions (a := a) (b := b) hS hT, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · have hx : ⟪u i, u i⟫_ℂ = 1 := by rw [orthonormal_iff_ite.mp hu, if_pos rfl]
    have hy : ⟪v i, v i⟫_ℂ = 1 := by rw [orthonormal_iff_ite.mp hv, if_pos rfl]
    simp only [hx, hy, mul_one, Complex.ofReal_mul]
    rfl
  · intro j _ hji
    have hx : ⟪u i, u j⟫_ℂ = 0 := by rw [orthonormal_iff_ite.mp hu, if_neg hji.symm]
    rw [hx, zero_mul, mul_zero]
  · exact fun hi => (hi (Finset.mem_univ _)).elim

private theorem trace_le_of_expansions {r : ℕ} {S T : E →ₗ[ℂ] F}
    {a b : Fin r → ℝ} {u p : Fin r → F} {v q : Fin r → E}
    (ha : Antitone a) (hb : Antitone b) (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ i, 0 ≤ b i)
    (hu : Orthonormal ℂ u) (hp : Orthonormal ℂ p) (hv : Orthonormal ℂ v) (hq : Orthonormal ℂ q)
    (hS : S = rank_one_sum a u v) (hT : T = rank_one_sum b p q) :
    (LinearMap.trace ℂ E (S.adjoint ∘ₗ T)).re ≤ ∑ i, a i * b i := by
  let D : Matrix (Fin r) (Fin r) ℝ := fun i j ↦ ‖⟪u i, p j⟫_ℂ‖ * ‖⟪q j, v i⟫_ℂ‖
  calc
    _ ≤ ‖LinearMap.trace ℂ E (S.adjoint ∘ₗ T)‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖(a i : ℂ) * (b j : ℂ) * (⟪u i, p j⟫_ℂ * ⟪q j, v i⟫_ℂ)‖ := by
      rw [trace_adjoint_comp_of_expansions (a := a) (b := b) hS hT]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ = ∑ i, ∑ j, a i * b j * D i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [D, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha₀ i),
        abs_of_nonneg (hb₀ j)]
    _ ≤ _ := doubly_substochastic_rearrangement (overlap_doubly_substochastic hu hp hv hq)
      ha hb ha₀ hb₀

private theorem sum_squared_difference {r : ℕ} (a b : Fin r → ℝ) :
    ∑ i, (a i - b i) ^ 2 = (∑ i, a i ^ 2) + (∑ i, b i ^ 2) - 2 * (∑ i, a i * b i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem singular_values_of_rank_one_sum {r : ℕ} {b : Fin r → ℝ}
    {u : Fin r → F} {v : Fin r → E}
    (hr : min (finrank ℂ F) (finrank ℂ E) = r)
    (hb : Antitone b) (hb₀ : ∀ i, 0 ≤ b i) (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    ∀ i : Fin r, (rank_one_sum b u v).singularValues i = b i := by
  let C := rank_one_sum b u v
  let s (i : Fin r) := C.singularValues i
  obtain ⟨p, q, hp, hq, hC⟩ := exists_singular_expansion_at hr C
  change C = rank_one_sum s p q at hC
  have hGiven : C = rank_one_sum b u v := rfl
  have hbSq : (LinearMap.trace ℂ E (C.adjoint ∘ₗ C)).re = ∑ i, b i ^ 2 := by
    simpa only [pow_two, Complex.ofReal_re] using congrArg Complex.re (trace_aligned hu hv hGiven hGiven)
  have hsSq : (LinearMap.trace ℂ E (C.adjoint ∘ₗ C)).re = ∑ i, s i ^ 2 := by
    simpa only [pow_two, Complex.ofReal_re] using congrArg Complex.re (trace_aligned hp hq hC hC)
  have hLe := trace_le_of_expansions hb (fun _ _ h => C.singularValues_antitone h) hb₀
    (fun i => C.singularValues_nonneg i) hu hp hv hq hGiven hC
  -- Both expansions have the same Gram trace, so their nonnegative weights agree term by term.
  have hZero : (∑ i, (b i - s i) ^ 2) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [sum_squared_difference]
    linarith only [hbSq, hsSq, hLe]
  intro i
  have hTerm := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg _)).mp
    hZero i (Finset.mem_univ i)
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hTerm)).symm

private theorem euclidean_finranks (m n : ℕ) :
    min (finrank ℂ (EuclideanSpace ℂ (Fin m))) (finrank ℂ (EuclideanSpace ℂ (Fin n))) = min m n := by
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

private theorem trace_euclidean_adjoint_comp {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n))
      (A.toEuclideanLin.adjoint ∘ₗ B.toEuclideanLin) = (Aᴴ * B).trace := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp_rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rw [← Matrix.toLin_mul, LinearMap.trace_eq_matrix_trace ℂ
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis, LinearMap.toMatrix_toLin]

private theorem frobenius_sq_eq_gram_trace_matrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖A‖ ^ 2 = ((Aᴴ * A).trace).re := by
  rw [← LowRankApproximation.frobenius_sq_to_euclidean_lin A,
    LowRankApproximation.frobenius_sq_eq_gram_trace, trace_euclidean_adjoint_comp]
  rfl

private theorem frobenius_sq_eq_singular_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖A‖ ^ 2 = ∑ i : Fin (min m n), A.toEuclideanLin.singularValues i ^ 2 := by
  obtain ⟨u, v, hu, hv, hA⟩ := exists_singular_expansion_at (euclidean_finranks m n) A.toEuclideanLin
  rw [frobenius_sq_eq_gram_trace_matrix, ← trace_euclidean_adjoint_comp]
  simpa only [pow_two, Complex.ofReal_re] using congrArg Complex.re (trace_aligned hu hv hA hA)

/-- Squared Frobenius distance expands into the two squared singular-value sums and the real
trace pairing. Math Workspace anchor: h-8f09ffc8032bae0d -/
theorem frobenius_distance_sq_eq_singular_sums {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    ‖A - B‖ ^ 2 =
      (∑ i : Fin (min m n), A.toEuclideanLin.singularValues i ^ 2) +
      (∑ i : Fin (min m n), B.toEuclideanLin.singularValues i ^ 2) -
        2 * ((Aᴴ * B).trace).re := by
  have hCross : ((Bᴴ * A).trace).re = ((Aᴴ * B).trace).re := by
    rw [show Bᴴ * A = (Aᴴ * B)ᴴ by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose],
      Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [← frobenius_sq_eq_singular_sum, ← frobenius_sq_eq_singular_sum]
  simp only [frobenius_sq_eq_gram_trace_matrix, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub, Complex.sub_re, hCross]
  ring

/-- Matrices of the given shape with the specified ordered singular values. -/
def matrices_with_singular_values {m n : ℕ} (b : Fin (min m n) → ℝ) :
    Set (Matrix (Fin m) (Fin n) ℂ) :=
  {B | ∀ i, B.toEuclideanLin.singularValues (i : Fin (min m n)) = b i}

private theorem real_trace_le_prescribed {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    {b : Fin (min m n) → ℝ} {B : Matrix (Fin m) (Fin n) ℂ}
    (hB : B ∈ matrices_with_singular_values b) :
    ((Aᴴ * B).trace).re ≤ ∑ i : Fin (min m n), A.toEuclideanLin.singularValues i * b i := by
  have h := (Complex.re_le_norm (Aᴴ * B).trace).trans (von_neumann_trace_inequality A B)
  exact h.trans_eq (Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (hB i))

private theorem frobenius_distance_sq_prescribed {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) {b : Fin (min m n) → ℝ} {B : Matrix (Fin m) (Fin n) ℂ}
    (hB : B ∈ matrices_with_singular_values b) :
    ‖A - B‖ ^ 2 =
      (∑ i : Fin (min m n), A.toEuclideanLin.singularValues i ^ 2) + (∑ i, b i ^ 2) -
        2 * ((Aᴴ * B).trace).re := by
  change ∀ i : Fin (min m n), B.toEuclideanLin.singularValues i = b i at hB
  rw [frobenius_distance_sq_eq_singular_sums]
  simp_rw [hB]

private theorem euclideanLin_rank_one_sum {m n r : ℕ} (a : Fin r → ℝ)
    (u : Fin r → EuclideanSpace ℂ (Fin m)) (v : Fin r → EuclideanSpace ℂ (Fin n)) :
    (∑ i, (a i : ℂ) • Matrix.vecMulVec (u i : Fin m → ℂ) (star (v i : Fin n → ℂ))).toEuclideanLin =
      rank_one_sum a u v := by
  simp only [map_sum, map_smul, rank_one_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  apply Matrix.toEuclideanLin.symm.injective
  rw [LinearEquiv.symm_apply_apply, InnerProductSpace.symm_toEuclideanLin_rankOne]

/-- Reconstruction in any fixed thin singular frame gives the requested spectrum and attains
both optimum values. Math Workspace anchor: h-8f09ffc8032bae0d -/
theorem fixed_singular_spectrum_alignment {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {b : Fin (min m n) → ℝ} (hb : Antitone b) (hb₀ : ∀ i, 0 ≤ b i)
    {u : Fin (min m n) → EuclideanSpace ℂ (Fin m)}
    {v : Fin (min m n) → EuclideanSpace ℂ (Fin n)}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hA : A = ∑ i : Fin (min m n), (A.toEuclideanLin.singularValues i : ℂ) •
      Matrix.vecMulVec (u i : Fin m → ℂ) (star (v i : Fin n → ℂ))) :
    let B := ∑ i : Fin (min m n), (b i : ℂ) •
      Matrix.vecMulVec (u i : Fin m → ℂ) (star (v i : Fin n → ℂ))
    B ∈ matrices_with_singular_values b ∧
      (Aᴴ * B).trace = ((∑ i : Fin (min m n), A.toEuclideanLin.singularValues i * b i : ℝ) : ℂ) ∧
      ‖A - B‖ ^ 2 = ∑ i : Fin (min m n), (A.toEuclideanLin.singularValues i - b i) ^ 2 := by
  let B := ∑ i : Fin (min m n), (b i : ℂ) •
    Matrix.vecMulVec (u i : Fin m → ℂ) (star (v i : Fin n → ℂ))
  have hAmap : A.toEuclideanLin = rank_one_sum (fun i => A.toEuclideanLin.singularValues i) u v := by
    simpa only [euclideanLin_rank_one_sum] using
      congrArg (fun M : Matrix (Fin m) (Fin n) ℂ => M.toEuclideanLin) hA
  have hBmap : B.toEuclideanLin = rank_one_sum b u v := euclideanLin_rank_one_sum b u v
  have hB : B ∈ matrices_with_singular_values b := by
    change ∀ i : Fin (min m n), B.toEuclideanLin.singularValues i = b i
    rw [hBmap]
    exact singular_values_of_rank_one_sum (euclidean_finranks m n) hb hb₀ hu hv
  have hTrace : (Aᴴ * B).trace =
      ((∑ i : Fin (min m n), A.toEuclideanLin.singularValues i * b i : ℝ) : ℂ) := by
    rw [← trace_euclidean_adjoint_comp]
    exact trace_aligned hu hv hAmap hBmap
  refine ⟨hB, hTrace, ?_⟩
  rw [frobenius_distance_sq_prescribed A hB, hTrace, Complex.ofReal_re, sum_squared_difference]

/-- The greatest real trace pairing and the least squared Frobenius distance are attained on
the prescribed singular-spectrum class. Math Workspace anchor: h-8f09ffc8032bae0d -/
theorem fixed_singular_spectrum_optima {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    {b : Fin (min m n) → ℝ} (hb : Antitone b) (hb₀ : ∀ i, 0 ≤ b i) :
    IsGreatest ((fun B => ((Aᴴ * B).trace).re) '' matrices_with_singular_values b)
      (∑ i : Fin (min m n), A.toEuclideanLin.singularValues i * b i) ∧
    IsLeast ((fun B => ‖A - B‖ ^ 2) '' matrices_with_singular_values b)
      (∑ i : Fin (min m n), (A.toEuclideanLin.singularValues i - b i) ^ 2) := by
  obtain ⟨u, v, hu, hv, hAmap⟩ := exists_singular_expansion_at (euclidean_finranks m n) A.toEuclideanLin
  have hA : A = ∑ i : Fin (min m n), (A.toEuclideanLin.singularValues i : ℂ) •
      Matrix.vecMulVec (u i : Fin m → ℂ) (star (v i : Fin n → ℂ)) := by
    apply Matrix.toEuclideanLin.injective
    rwa [euclideanLin_rank_one_sum]
  obtain ⟨hB, hTrace, hDistance⟩ := fixed_singular_spectrum_alignment hb hb₀ hu hv hA
  refine ⟨⟨⟨_, hB, ?_⟩, ?_⟩, ⟨⟨_, hB, hDistance⟩, ?_⟩⟩
  · simpa only [Complex.ofReal_re] using congrArg Complex.re hTrace
  · rintro _ ⟨C, hC, rfl⟩
    exact real_trace_le_prescribed A hC
  · rintro _ ⟨C, hC, rfl⟩
    change _ ≤ ‖A - C‖ ^ 2
    rw [sum_squared_difference, frobenius_distance_sq_prescribed A hC]
    linarith only [real_trace_le_prescribed A hC]

/-- For simple, positive spectra a real-trace maximizer has phase one relative to the fixed
thin singular frame. Math Workspace anchor: h-8f09ffc8032bae0d -/
theorem fixed_singular_spectrum_strict_alignment {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A B : Matrix (Fin m) (Fin n) ℂ} {b : Fin (min m n) → ℝ}
    (hB : B ∈ matrices_with_singular_values b)
    {u : Fin (min m n) → EuclideanSpace ℂ (Fin m)}
    {v : Fin (min m n) → EuclideanSpace ℂ (Fin n)}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (ha : StrictAnti (fun i : Fin (min m n) => A.toEuclideanLin.singularValues i))
    (hb : StrictAnti b) (ha₀ : ∀ i : Fin (min m n), 0 < A.toEuclideanLin.singularValues i)
    (hb₀ : ∀ i, 0 < b i)
    (hA : A = ∑ i : Fin (min m n), (A.toEuclideanLin.singularValues i : ℂ) •
      Matrix.vecMulVec (u i : Fin m → ℂ) (star (v i : Fin n → ℂ))) :
    ((Aᴴ * B).trace).re = (∑ i : Fin (min m n), A.toEuclideanLin.singularValues i * b i) ↔
      B = ∑ i : Fin (min m n), (b i : ℂ) •
        Matrix.vecMulVec (u i : Fin m → ℂ) (star (v i : Fin n → ℂ)) := by
  letI : Nonempty (Fin (min m n)) := ⟨⟨0, lt_min hm hn⟩⟩
  let B₀ := ∑ i : Fin (min m n), (b i : ℂ) •
    Matrix.vecMulVec (u i : Fin m → ℂ) (star (v i : Fin n → ℂ))
  let w : ℝ := ∑ i : Fin (min m n), A.toEuclideanLin.singularValues i * b i
  have hw : 0 < w := Finset.sum_pos (fun i _ => mul_pos (ha₀ i) (hb₀ i)) Finset.univ_nonempty
  change ((Aᴴ * B).trace).re = w ↔ B = B₀
  have hTrace₀ : (Aᴴ * B₀).trace = (w : ℂ) :=
    (fixed_singular_spectrum_alignment hb.antitone (fun i => (hb₀ i).le) hu hv hA).2.1
  change ∀ i : Fin (min m n), B.toEuclideanLin.singularValues i = b i at hB
  constructor
  · intro hMax
    have hLower := Complex.re_le_norm (Aᴴ * B).trace
    rw [hMax] at hLower
    have hUpper := von_neumann_trace_inequality A B
    simp_rw [hB] at hUpper
    have hAbs : ‖(Aᴴ * B).trace‖ =
        ∑ i : Fin (min m n), A.toEuclideanLin.singularValues i * B.toEuclideanLin.singularValues i := by
      simpa only [hB] using le_antisymm hUpper hLower
    have hbActual : StrictAnti (fun i : Fin (min m n) => B.toEuclideanLin.singularValues i) := by
      simpa only [hB] using hb
    have hbActual₀ (i : Fin (min m n)) : 0 < B.toEuclideanLin.singularValues i := by rw [hB]; exact hb₀ i
    obtain ⟨ζ, hζ, hPhase⟩ :=
      (von_neumann_trace_equality_iff hm hn hu hv ha hbActual ha₀ hbActual₀ hA).mp hAbs
    have hB₀ : B = ζ • B₀ := by simpa only [B₀, hB] using hPhase
    have hTrace : (Aᴴ * B).trace = ζ * (w : ℂ) := by
      rw [hB₀, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hTrace₀]
    have hReal := congrArg Complex.re hTrace
    simp only [hMax, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hReal
    have hζre : ζ.re = 1 := mul_right_cancel₀ hw.ne' (hReal.symm.trans (one_mul w).symm)
    have hζim : ζ.im = 0 := Complex.abs_re_eq_norm.mp (by rw [hζre, hζ, abs_one])
    have hζone : ζ = 1 := Complex.ext hζre hζim
    simpa only [hζone, one_smul] using hB₀
  · intro hAlign
    rw [hAlign, hTrace₀, Complex.ofReal_re]

end MathLibrary.LinearAlgebra
