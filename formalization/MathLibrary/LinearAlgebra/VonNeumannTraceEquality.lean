import MathLibrary.LinearAlgebra.VonNeumannTraceInequality

namespace MathLibrary.LinearAlgebra

open Module
open InnerProductSpace
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

private theorem unit_vector_align {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ‖⟪x, y⟫_ℂ‖ = 1) :
    y = ⟪x, y⟫_ℂ • x := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have hself : ⟪x, x⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hx]
  have heq : ‖⟪x, y⟫_ℂ‖ = ‖x‖ * ‖y‖ := by rw [hx, hy, one_mul, hxy]
  rcases ((norm_inner_eq_norm_tfae ℂ x y).out 0 1).mp heq with h | h
  · exact (hx0 h).elim
  · simpa only [hself, div_one] using h

private theorem same_phase_of_weighted_norm_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} {c : ι → ℂ} (hw : ∀ i, 0 < w i) (hc : ∀ i, ‖c i‖ = 1)
    (heq : ‖∑ i, (w i : ℂ) * c i‖ = ∑ i, w i) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ i, c i = ζ := by
  classical
  let W : ℝ := ∑ i, w i
  let z : ℂ := ∑ i, (w i : ℂ) * c i
  have hW : 0 < W := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  let ζ := z / (W : ℂ)
  have hζ : ‖ζ‖ = 1 := by
    change ‖z / (W : ℂ)‖ = 1
    change ‖z‖ = W at heq
    rw [norm_div, heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW, div_self hW.ne']
  have hζ₀ : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  have hζW : ζ * (W : ℂ) = z := div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hW.ne')
  have hsum : ∑ i, (w i : ℂ) * (ζ⁻¹ * c i) = (W : ℂ) := by
    calc
      _ = ζ⁻¹ * z := by
        change _ = ζ⁻¹ * ∑ i, (w i : ℂ) * c i
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [← hζW, ← mul_assoc, inv_mul_cancel₀ hζ₀, one_mul]
  have hsumRe := congrArg Complex.re hsum
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hsumRe
  have hnorm (i : ι) : ‖ζ⁻¹ * c i‖ = 1 := by rw [norm_mul, norm_inv, hζ, hc, inv_one, one_mul]
  have hle (i : ι) : w i * (ζ⁻¹ * c i).re ≤ w i := by
    calc
      _ ≤ w i * 1 := mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans_eq (hnorm i)) (hw i).le
      _ = _ := mul_one _
  have hre (i : ι) : (ζ⁻¹ * c i).re = 1 := by
    by_contra hne
    have hlt : (ζ⁻¹ * c i).re < 1 :=
      lt_of_le_of_ne ((Complex.re_le_norm _).trans_eq (hnorm i)) hne
    have hltSum := Finset.sum_lt_sum (fun j _ => hle j)
      ⟨i, Finset.mem_univ _, (mul_lt_mul_of_pos_left hlt (hw i)).trans_eq (mul_one _)⟩
    exact hltSum.ne hsumRe
  refine ⟨ζ, hζ, fun i => ?_⟩
  have hrot : ζ⁻¹ * c i = 1 := by
    apply Complex.ext
    · simpa only [Complex.one_re] using hre i
    · rw [Complex.one_im]
      exact Complex.abs_re_eq_norm.mp (by rw [hre, hnorm, abs_one])
  calc
    c i = ζ * (ζ⁻¹ * c i) := by rw [← mul_assoc, mul_inv_cancel₀ hζ₀, one_mul]
    _ = ζ := by rw [hrot, mul_one]

private theorem rankOne_of_unit_alignment {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {u p : F} {v q : E}
    (hleft : p = ⟪u, p⟫_ℂ • u) (hright : q = ⟪v, q⟫_ℂ • v) :
    (rankOne ℂ p q).toLinearMap =
      (⟪u, p⟫_ℂ * ⟪q, v⟫_ℂ) • (rankOne ℂ u v).toLinearMap := by
  ext x
  change ⟪q, x⟫_ℂ • p = (⟪u, p⟫_ℂ * ⟪q, v⟫_ℂ) • (⟪v, x⟫_ℂ • u)
  calc
    _ = (⟪u, p⟫_ℂ * conj ⟪v, q⟫_ℂ) • (⟪v, x⟫_ℂ • u) := by
      conv_lhs => rw [hleft, hright, inner_smul_left, starRingEnd_apply]
      simp only [smul_smul, Complex.star_def]
      congr 1
      ring
    _ = _ := by rw [inner_conj_symm]

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private theorem aligned_rank_ones_of_weighted_equality {r : ℕ} [Nonempty (Fin r)]
    {u p : Fin r → F} {v q : Fin r → E} {a b : Fin r → ℝ}
    (hu : Orthonormal ℂ u) (hp : Orthonormal ℂ p)
    (hv : Orthonormal ℂ v) (hq : Orthonormal ℂ q)
    (ha : StrictAnti a) (hb : StrictAnti b) (ha₀ : ∀ i, 0 < a i) (hb₀ : ∀ i, 0 < b i)
    (hD : DoublySubstochastic (fun i j ↦ ‖⟪u i, p j⟫_ℂ‖ * ‖⟪q j, v i⟫_ℂ‖))
    (heq : ‖∑ i, ∑ j, (a i : ℂ) * (b j : ℂ) * (⟪u i, p j⟫_ℂ * ⟪q j, v i⟫_ℂ)‖ =
      ∑ i, a i * b i) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ i,
      (rankOne ℂ (p i) (q i)).toLinearMap = ζ • (rankOne ℂ (u i) (v i)).toLinearMap := by
  classical
  let D : Matrix (Fin r) (Fin r) ℝ := fun i j ↦ ‖⟪u i, p j⟫_ℂ‖ * ‖⟪q j, v i⟫_ℂ‖
  let term (i j : Fin r) := (a i : ℂ) * (b j : ℂ) * (⟪u i, p j⟫_ℂ * ⟪q j, v i⟫_ℂ)
  change DoublySubstochastic D at hD
  change ‖∑ i, ∑ j, term i j‖ = _ at heq
  have hnorm (i j : Fin r) : ‖term i j‖ = a i * b j * D i j := by
    simp only [term, D, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (ha₀ i), abs_of_pos (hb₀ j)]
  have htriangle : ‖∑ i, ∑ j, term i j‖ ≤ ∑ i, ∑ j, a i * b j * D i j := by
    simp_rw [← hnorm]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  rw [heq] at htriangle
  have hrearrange := doubly_substochastic_rearrangement hD ha.antitone hb.antitone
    (fun i => (ha₀ i).le) (fun i => (hb₀ i).le)
  have hId : D = (1 : Matrix (Fin r) (Fin r) ℝ) :=
    (doubly_substochastic_rearrangement_eq_iff hD ha hb ha₀ hb₀).mp
      (hrearrange.antisymm htriangle)
  have hdiag (i : Fin r) : ‖⟪u i, p i⟫_ℂ‖ * ‖⟪q i, v i⟫_ℂ‖ = 1 := by
    change D i i = 1
    rw [hId, Matrix.one_apply_eq]
  have hleft (i : Fin r) : ‖⟪u i, p i⟫_ℂ‖ = 1 := by
    have hx : ‖⟪u i, p i⟫_ℂ‖ ≤ 1 := by
      simpa only [hu.norm_eq_one, hp.norm_eq_one, one_mul] using norm_inner_le_norm (u i) (p i)
    have hy : ‖⟪q i, v i⟫_ℂ‖ ≤ 1 := by
      simpa only [hq.norm_eq_one, hv.norm_eq_one, one_mul] using norm_inner_le_norm (q i) (v i)
    exact hx.antisymm (calc
      1 = _ := (hdiag i).symm
      _ ≤ ‖⟪u i, p i⟫_ℂ‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ = _ := mul_one _)
  have hright (i : Fin r) : ‖⟪q i, v i⟫_ℂ‖ = 1 := by simpa only [hleft, one_mul] using hdiag i
  let c (i : Fin r) := ⟪u i, p i⟫_ℂ * ⟪q i, v i⟫_ℂ
  have hc (i : Fin r) : ‖c i‖ = 1 := by simpa only [c, norm_mul] using hdiag i
  have hsum : ∑ i, ∑ j, term i j = ∑ i, ((a i * b i : ℝ) : ℂ) * c i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [term, c, Complex.ofReal_mul]
    · intro j _ hji
      apply norm_eq_zero.mp
      rw [hnorm, hId, Matrix.one_apply_ne hji.symm, mul_zero]
    · simp
  rw [hsum] at heq
  obtain ⟨ζ, hζ, hphase⟩ := same_phase_of_weighted_norm_eq
    (fun i => mul_pos (ha₀ i) (hb₀ i)) hc heq
  refine ⟨ζ, hζ, fun i => ?_⟩
  have hlu := unit_vector_align (hu.norm_eq_one i) (hp.norm_eq_one i) (hleft i)
  have hrv := unit_vector_align (hv.norm_eq_one i) (hq.norm_eq_one i)
    ((norm_inner_symm (v i) (q i)).trans (hright i))
  exact (rankOne_of_unit_alignment hlu hrv).trans
    (congrArg (fun z : ℂ => z • (rankOne ℂ (u i) (v i)).toLinearMap) (hphase i))

private theorem toEuclideanLin_vecMulVec {m n : ℕ}
    (x : EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin n)) :
    (Matrix.vecMulVec (x : Fin m → ℂ) (star (y : Fin n → ℂ))).toEuclideanLin =
      (rankOne ℂ x y).toLinearMap := by
  apply Matrix.toEuclideanLin.symm.injective
  rw [LinearEquiv.symm_apply_apply, InnerProductSpace.symm_toEuclideanLin_rankOne]

private theorem trace_euclideanLin_product {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n))
      (A.toEuclideanLin.adjoint ∘ₗ B.toEuclideanLin) = (Aᴴ * B).trace := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp_rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rw [← Matrix.toLin_mul, LinearMap.trace_eq_matrix_trace ℂ
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis, LinearMap.toMatrix_toLin]

private theorem matrix_sum_coords {m n r : ℕ}
    (w : Fin r → ℝ) (u : Fin r → EuclideanSpace ℂ (Fin m)) (v : Fin r → EuclideanSpace ℂ (Fin n)) :
    (∑ i, (w i : ℂ) • Matrix.vecMulVec (u i : Fin m → ℂ) (star (v i : Fin n → ℂ))).toEuclideanLin =
      ∑ i, (w i : ℂ) • (rankOne ℂ (u i) (v i)).toLinearMap := by
  simp only [map_sum, map_smul, toEuclideanLin_vecMulVec]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

private theorem trace_equality_iff_common_phase {r : ℕ} [Nonempty (Fin r)]
    (hr : min (finrank ℂ F) (finrank ℂ E) = r) {S T : E →ₗ[ℂ] F}
    {u : Fin r → F} {v : Fin r → E} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (ha : StrictAnti (fun i : Fin r => S.singularValues i))
    (hb : StrictAnti (fun i : Fin r => T.singularValues i))
    (ha₀ : ∀ i : Fin r, 0 < S.singularValues i) (hb₀ : ∀ i : Fin r, 0 < T.singularValues i)
    (hS : S = ∑ i : Fin r, (S.singularValues i : ℂ) • (rankOne ℂ (u i) (v i)).toLinearMap) :
    ‖LinearMap.trace ℂ E (S.adjoint ∘ₗ T)‖ = ∑ i : Fin r, S.singularValues i * T.singularValues i ↔
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      T = ζ • ∑ i : Fin r, (T.singularValues i : ℂ) • (rankOne ℂ (u i) (v i)).toLinearMap := by
  let a (i : Fin r) := S.singularValues i
  let b (i : Fin r) := T.singularValues i
  change S = ∑ i, (a i : ℂ) • (rankOne ℂ (u i) (v i)).toLinearMap at hS
  change ‖LinearMap.trace ℂ E (S.adjoint ∘ₗ T)‖ = ∑ i, a i * b i ↔
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ T = ζ • ∑ i, (b i : ℂ) • (rankOne ℂ (u i) (v i)).toLinearMap
  constructor
  · intro heq
    have hTexp :
        ∃ (p : Fin r → F) (q : Fin r → E), Orthonormal ℂ p ∧ Orthonormal ℂ q ∧
          T = ∑ i : Fin r, (T.singularValues i : ℂ) • (rankOne ℂ (p i) (q i)).toLinearMap := by
      have hexp := exists_thin_singular_expansion T
      change ∃ (p : Fin (min (finrank ℂ F) (finrank ℂ E)) → F)
        (q : Fin (min (finrank ℂ F) (finrank ℂ E)) → E),
        Orthonormal ℂ p ∧ Orthonormal ℂ q ∧
          T = ∑ i : Fin (min (finrank ℂ F) (finrank ℂ E)),
            (T.singularValues i : ℂ) • (rankOne ℂ (p i) (q i)).toLinearMap at hexp
      rw [hr] at hexp
      exact hexp
    obtain ⟨p, q, hp, hq, hT⟩ := hTexp
    change T = ∑ i, (b i : ℂ) • (rankOne ℂ (p i) (q i)).toLinearMap at hT
    rw [trace_adjoint_comp_of_expansions (a := a) (b := b) hS hT] at heq
    obtain ⟨ζ, hζ, halign⟩ := aligned_rank_ones_of_weighted_equality hu hp hv hq ha hb ha₀ hb₀
      (overlap_doubly_substochastic hu hp hv hq) heq
    refine ⟨ζ, hζ, ?_⟩
    calc
      T = ∑ i, (b i : ℂ) • (rankOne ℂ (p i) (q i)).toLinearMap := hT
      _ = ∑ i, ζ • ((b i : ℂ) • (rankOne ℂ (u i) (v i)).toLinearMap) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [halign, smul_smul, smul_smul, mul_comm (b i : ℂ) ζ]
      _ = _ := (Finset.smul_sum ..).symm
  · rintro ⟨ζ, hζ, hT⟩
    let T₀ := ∑ i, (b i : ℂ) • (rankOne ℂ (u i) (v i)).toLinearMap
    change T = ζ • T₀ at hT
    have hT₀ : T₀ = ∑ i, (b i : ℂ) • (rankOne ℂ (u i) (v i)).toLinearMap := rfl
    have htrace : LinearMap.trace ℂ E (S.adjoint ∘ₗ T₀) = ((∑ i, a i * b i : ℝ) : ℂ) := by
      rw [trace_adjoint_comp_of_expansions (a := a) (b := b) hS hT₀, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · have hx : ⟪u i, u i⟫_ℂ = 1 := by rw [orthonormal_iff_ite.mp hu, if_pos rfl]
        have hy : ⟪v i, v i⟫_ℂ = 1 := by rw [orthonormal_iff_ite.mp hv, if_pos rfl]
        simp only [hx, hy, mul_one, Complex.ofReal_mul]
        rfl
      · intro j _ hji
        have hx : ⟪u i, u j⟫_ℂ = 0 := by rw [orthonormal_iff_ite.mp hu, if_neg hji.symm]
        rw [hx, zero_mul, mul_zero]
      · exact fun hi => (hi (Finset.mem_univ _)).elim
    have hnonneg : 0 ≤ ∑ i, a i * b i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha₀ i).le (hb₀ i).le
    calc
      ‖LinearMap.trace ℂ E (S.adjoint ∘ₗ T)‖ =
          ‖ζ * LinearMap.trace ℂ E (S.adjoint ∘ₗ T₀)‖ := by
        rw [hT, LinearMap.comp_smul, map_smul, smul_eq_mul]
      _ = _ := by
        rw [norm_mul, hζ, one_mul, htrace, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]

/-- Strictly decreasing positive singular values force one common unit phase
relative to any fixed ordered thin singular value decomposition of the first matrix.
Math Workspace anchor: h-97f0ff3475c1abdf -/
theorem von_neumann_trace_equality_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A B : Matrix (Fin m) (Fin n) ℂ}
    {u : Fin (min m n) → EuclideanSpace ℂ (Fin m)}
    {v : Fin (min m n) → EuclideanSpace ℂ (Fin n)}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (ha : StrictAnti (fun i : Fin (min m n) => A.toEuclideanLin.singularValues i))
    (hb : StrictAnti (fun i : Fin (min m n) => B.toEuclideanLin.singularValues i))
    (ha₀ : ∀ i : Fin (min m n), 0 < A.toEuclideanLin.singularValues i)
    (hb₀ : ∀ i : Fin (min m n), 0 < B.toEuclideanLin.singularValues i)
    (hA : A = ∑ i : Fin (min m n), (A.toEuclideanLin.singularValues i : ℂ) •
      Matrix.vecMulVec (u i : Fin m → ℂ) (star (v i : Fin n → ℂ))) :
    ‖(Aᴴ * B).trace‖ = ∑ i : Fin (min m n),
      A.toEuclideanLin.singularValues i * B.toEuclideanLin.singularValues i ↔
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      B = ζ • ∑ i : Fin (min m n), (B.toEuclideanLin.singularValues i : ℂ) •
        Matrix.vecMulVec (u i : Fin m → ℂ) (star (v i : Fin n → ℂ)) := by
  letI : Nonempty (Fin (min m n)) := ⟨⟨0, lt_min hm hn⟩⟩
  let φ : Matrix (Fin m) (Fin n) ℂ ≃ₗ[ℂ]
      EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) := Matrix.toEuclideanLin
  have hAmap : φ A = ∑ i : Fin (min m n), (A.toEuclideanLin.singularValues i : ℂ) •
      (rankOne ℂ (u i) (v i)).toLinearMap := by
    simpa only [φ, matrix_sum_coords] using congrArg φ hA
  have hr : min (finrank ℂ (EuclideanSpace ℂ (Fin m))) (finrank ℂ (EuclideanSpace ℂ (Fin n))) =
      min m n := by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  rw [← trace_euclideanLin_product A B,
    trace_equality_iff_common_phase hr hu hv ha hb ha₀ hb₀ hAmap]
  constructor
  · rintro ⟨ζ, hζ, hB⟩
    refine ⟨ζ, hζ, φ.injective ?_⟩
    simpa only [φ, map_smul, matrix_sum_coords] using hB
  · rintro ⟨ζ, hζ, hB⟩
    refine ⟨ζ, hζ, ?_⟩
    simpa only [φ, map_smul, matrix_sum_coords] using congrArg φ hB

end MathLibrary.LinearAlgebra
