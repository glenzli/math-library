import MathLibrary.LinearAlgebra.SingularValues

namespace MathLibrary.LinearAlgebra.SingularValueTruncationExamples

open Module
open MathLibrary.LinearAlgebra.SingularValues
open scoped Matrix

private theorem orthonormal_matrix_columns {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ * Q = 1) :
    Orthonormal ℝ (fun i ↦ (WithLp.toLp 2 (Qᵀ i) : EuclideanSpace ℝ (Fin n))) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  calc
    inner ℝ (WithLp.toLp 2 (Qᵀ i) : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 (Qᵀ j)) =
        (Qᴴ * Q) i j := inner_matrix_col_col Q Q i j
    _ = _ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hQ, Matrix.one_apply]

private noncomputable def column_basis {n : ℕ} [NeZero n] (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ * Q = 1) : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  let h := orthonormal_matrix_columns Q hQ
  OrthonormalBasis.mk h (h.linearIndependent.span_eq_top_of_card_eq_finrank
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).ge

private theorem column_basis_apply {n : ℕ} [NeZero n] (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ * Q = 1) (i : Fin n) :
    column_basis Q hQ i = WithLp.toLp 2 (Qᵀ i) := by
  simp [column_basis]

private theorem action_of_matrix_product {n : ℕ} [NeZero n] (A U V : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (s : Fin n → ℝ)
    (hprod : A * V = U * Matrix.diagonal s) (j : Fin n) :
    A.toEuclideanLin (column_basis V hV j) = s j • column_basis U hU j := by
  rw [column_basis_apply, column_basis_apply, Matrix.toLpLin_apply]
  ext i
  have he := congrArg (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ Q i j) hprod
  change (A * V) i j = (U * Matrix.diagonal s) i j at he
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at he
  change (A *ᵥ (Vᵀ j)) i = s j * (Uᵀ j) i
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm (s j)] using he

private theorem gram_of_column_images {n : ℕ} (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n)) (b c : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (s : Fin n → ℝ) (h : ∀ i, T (b i) = s i • c i) (j : Fin n) :
    (T.adjoint ∘ₗ T) (b j) = (s j ^ 2) • b j := by
  apply InnerProductSpace.ext_inner_left_basis b.toBasis
  intro i
  change inner ℝ (b i) ((T.adjoint ∘ₗ T) (b j)) = inner ℝ (b i) ((s j ^ 2) • b j)
  rw [LinearMap.comp_apply, T.adjoint_inner_right, h i, h j,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  by_cases hij : i = j
  · subst i
    rw [orthonormal_iff_ite.mp b.orthonormal, orthonormal_iff_ite.mp c.orthonormal]
    simp [pow_two]
  · rw [b.orthonormal.2 hij, c.orthonormal.2 hij]
    simp


/-- 三维中压没一个方向. The displayed matrices give a full singular value decomposition,
and the last right direction spans the entire kernel. On the first two right directions,
the matrix multiplies inner products by four. -/
theorem compressed_matrix_full_svd :
    let q : ℝ := (√2)⁻¹
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 0, 2], ![1, 1, 0]]
    let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![q, 0, q], ![0, 1, 0], ![q, 0, -q]]
    let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![q, 0, q], ![q, 0, -q], ![0, 1, 0]]
    let s : Fin 3 → ℝ := ![2, 2, 0]
    let T := B.toEuclideanLin
    Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ B = U * Matrix.diagonal s * Vᵀ ∧
      Bᵀ * B = Matrix.of ![![2, 2, 0], ![2, 2, 0], ![0, 0, 4]] ∧
      (∀ i : Fin 3, T.singularValues i = s i) ∧
      T.ker = Submodule.span ℝ {WithLp.toLp 2 ![q, -q, 0]} ∧
      ∀ x y : EuclideanSpace ℝ (Fin 3),
        y ∈ Submodule.span ℝ ({WithLp.toLp 2 ![q, q, 0],
          WithLp.toLp 2 ![0, 0, 1]} : Set (EuclideanSpace ℝ (Fin 3))) →
        inner ℝ (T x) (T y) = 4 * inner ℝ x y := by
  intro q B U V s T
  have hq : q * q = 1 / 2 := by
    dsimp [q]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  have hUT : Uᵀ = U := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hVT : Vᵀ = Matrix.of ![![q, q, 0], ![0, 0, 1], ![q, -q, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hU : Uᵀ * U = 1 := by
    rw [hUT]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.sum_univ_three, Matrix.cons_val_two, hq]
  have hV : Vᵀ * V = 1 := by
    rw [hVT]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.sum_univ_three, Matrix.cons_val_two, hq]
  have hVV : V * Vᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hV
  have product : B * V = U * Matrix.diagonal s := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      norm_num [B, U, V, s, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_two]
    all_goals ring
  have factor : B = U * Matrix.diagonal s * Vᵀ := by
    calc
      B = B * (V * Vᵀ) := by rw [hVV, Matrix.mul_one]
      _ = B * V * Vᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = U * Matrix.diagonal s * Vᵀ := by rw [product]
  have gram_matrix : Bᵀ * B = Matrix.of ![![2, 2, 0], ![2, 2, 0], ![0, 0, 4]] := by
    have hBT : Bᵀ = Matrix.of ![![1, 0, 1], ![1, 0, 1], ![0, 2, 0]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hBT]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  let right := column_basis V hV
  let left := column_basis U hU
  have gram := gram_of_column_images T right left s (action_of_matrix_product B U V hU hV s product)
  have ordered : Antitone (fun i ↦ s i ^ 2) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [s, Matrix.cons_val_two] at *
    change (2 : ℕ) ≤ 1 at h
    omega
  have singular (i : Fin 3) : T.singularValues i = s i := by
    have hn : 0 ≤ s i := by fin_cases i <;> norm_num [s, Matrix.cons_val_two]
    rw [singular_values_of_ordered_gram_eigenbasis T right _ ordered gram, Real.sqrt_sq hn]
  have eigen (i : Fin 3) : (T.adjoint ∘ₗ T) (right i) = (T.singularValues i ^ 2) • right i := by
    rw [singular, gram]
  have rank_eq : finrank ℝ T.range = 2 := by
    have h1 : T.singularValues 1 = 2 := singular 1
    have hz : T.singularValues 2 = 0 := singular 2
    have hp : 0 < T.singularValues 1 := h1.symm ▸ (by norm_num : 0 < (2 : ℝ))
    have hl := T.singularValues_pos_iff_lt_finrank_range.mp hp
    have hu := T.singularValues_eq_zero_iff_le_finrank_range.mp hz
    omega
  have right0 : right 0 = WithLp.toLp 2 ![q, q, 0] := by
    rw [column_basis_apply, hVT]
    ext i
    fin_cases i <;> rfl
  have right1 : right 1 = WithLp.toLp 2 ![0, 0, 1] := by
    rw [column_basis_apply, hVT]
    ext i
    fin_cases i <;> rfl
  have right2 : right 2 = WithLp.toLp 2 ![q, -q, 0] := by
    rw [column_basis_apply, hVT]
    ext i
    fin_cases i <;> rfl
  refine ⟨hU, hV, factor, gram_matrix, singular, ?_, ?_⟩
  · rw [kernel_eq_span_zero_singular_directions T right eigen, rank_eq, ← right2]
    congr 1
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h : i = 2 := Fin.ext (by have := i.isLt; change 2 ≤ i.val at hi; omega)
      simp [h]
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      exact ⟨2, by decide, hx.symm⟩
  · intro x y hy
    rw [← right0, ← right1] at hy
    obtain ⟨a, c, rfl⟩ := Submodule.mem_span_pair.mp hy
    rw [← T.adjoint_inner_right, ← LinearMap.comp_apply]
    rw [map_add, map_smul, map_smul, gram, gram]
    simp only [inner_add_right, real_inner_smul_right, s, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring


/-- For the displayed parameterized matrix, the exact and strict-threshold ranks,
threshold truncation, and an attaining unit input are all given by the stated formulas. -/
theorem parameter_matrix_threshold_truncation (s : ℝ) (hs : 0 < s) (hs₁ : s < 1) :
    let q : ℝ := (√2)⁻¹
    let M : Matrix (Fin 2) (Fin 2) ℝ := q • Matrix.of ![![1, 1], ![s, -s]]
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := q • Matrix.of ![![1, 1], ![0, 0]]
    let T := M.toEuclideanLin
    let T₁ := M₁.toEuclideanLin
    let w : EuclideanSpace ℝ (Fin 2) := q • WithLp.toLp 2 ![1, -1]
    (∀ i : Fin 2, T.singularValues i = (![1, s] : Fin 2 → ℝ) i) ∧
      finrank ℝ T.range = 2 ∧ numerical_rank T (s / 2) = 2 ∧
      numerical_rank T s = 1 ∧ numerical_rank T 1 = 0 ∧
      (∃ b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
        (∀ i, (T.adjoint ∘ₗ T) (b i) = (T.singularValues i ^ 2) • b i) ∧
        T₁ = truncate_singular_map T b (numerical_rank T s)) ∧
      ‖(T - T₁).toContinuousLinearMap‖ = s ∧ ‖w‖ = 1 ∧
      T₁ w = 0 ∧ T w = WithLp.toLp 2 ![0, s] ∧ ‖(T - T₁) w‖ = s := by
  intro q M M₁ T T₁ w
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V : Matrix (Fin 2) (Fin 2) ℝ := q • Matrix.of ![![1, 1], ![1, -1]]
  let values : Fin 2 → ℝ := ![1, s]
  let kept : Fin 2 → ℝ := ![1, 0]
  have hq : q * q = 1 / 2 := by
    dsimp [q]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  have hqs : q * q * s = s / 2 := by rw [hq]; ring
  have hVt : Vᵀ = V := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hV : Vᵀ * V = 1 := by
    rw [hVt]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, hq]
  have hU : Uᵀ * U = 1 := by simp [U]
  have product : M * V = U * Matrix.diagonal values := by
    rw [show U = 1 from rfl, Matrix.one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, V, values, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
    all_goals nlinarith only [hq, hqs]
  have kept_product : M₁ * V = U * Matrix.diagonal kept := by
    rw [show U = 1 from rfl, Matrix.one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M₁, V, kept, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
    all_goals nlinarith only [hq]
  let b := column_basis V hV
  let c := column_basis U hU
  have action := action_of_matrix_product M U V hU hV values product
  have kept_action := action_of_matrix_product M₁ U V hU hV kept kept_product
  have gram := gram_of_column_images T b c values action
  have ordered : Antitone (fun i ↦ values i ^ 2) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact (sq_le_sq₀ hs.le zero_le_one).mpr hs₁.le
    · norm_num at hij
    · exact le_rfl
  have singular (i : Fin 2) : T.singularValues i = values i := by
    have hn : 0 ≤ values i := by fin_cases i <;> simp [values, hs.le]
    rw [singular_values_of_ordered_gram_eigenbasis T b _ ordered gram, Real.sqrt_sq hn]
  have eigen (i : Fin 2) : (T.adjoint ∘ₗ T) (b i) = (T.singularValues i ^ 2) • b i := by
    rw [singular, gram]
  have h0 : T.singularValues 0 = 1 := singular 0
  have h1 : T.singularValues 1 = s := singular 1
  have rank_eq : finrank ℝ T.range = 2 := by
    have hl := T.singularValues_pos_iff_lt_finrank_range.mp (h1.symm ▸ hs)
    have hu := T.range.finrank_le
    rw [finrank_euclideanSpace_fin] at hu
    omega
  have hs_low : numerical_rank T (s / 2) = 2 := by
    have hl := (lt_singular_value_iff_index_lt_numerical_rank T
      (by positivity : 0 ≤ s / 2) 1).mp (by rw [h1]; linarith)
    have hu : numerical_rank T (s / 2) ≤ 2 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
        (T.card_support_singularValues.trans rank_eq)
    omega
  have hs_eq : numerical_rank T s = 1 := by
    have hl := (lt_singular_value_iff_index_lt_numerical_rank T hs.le 0).mp (h0.symm ▸ hs₁)
    have hu := not_congr (lt_singular_value_iff_index_lt_numerical_rank T hs.le 1) |>.mp
      (by rw [h1]; exact lt_irrefl _)
    omega
  have h1_eq : numerical_rank T 1 = 0 := by
    have hu := not_congr (lt_singular_value_iff_index_lt_numerical_rank T zero_le_one 0) |>.mp
      (by rw [h0]; exact lt_irrefl _)
    omega
  have truncate_eq : T₁ = truncate_singular_map T b 1 := by
    apply b.toBasis.ext
    intro i
    change T₁ (b i) = truncate_singular_map T b 1 (b i)
    rw [truncate_singular_map_apply, Fin.sum_univ_two]
    change M₁.toEuclideanLin (b i) = _
    rw [kept_action]
    fin_cases i
    · simp [kept, b.repr_self]
      have hfirst : T (b 0) = c 0 := by
        simpa [T, b, c, values] using action 0
      exact hfirst.symm
    · simp [kept, b.repr_self]
  have right2 : b 1 = w := by
    rw [column_basis_apply, hVt]
    ext i
    fin_cases i <;> rfl
  have left2 : c 1 = WithLp.toLp 2 ![0, 1] := by
    rw [column_basis_apply]
    ext i
    fin_cases i <;> norm_num [U, Matrix.transpose_apply, Matrix.one_apply]
  have hz : T₁ w = 0 := by
    rw [← right2]
    change M₁.toEuclideanLin (b 1) = _
    rw [kept_action]
    simp [kept]
  have hw : T w = WithLp.toLp 2 ![0, s] := by
    rw [← right2]
    change M.toEuclideanLin (b 1) = _
    rw [action, left2]
    ext i
    fin_cases i <;> simp [values]
  have hnorm : ‖(T - T₁).toContinuousLinearMap‖ = s := by
    rw [truncate_eq, op_norm_truncate_singular_map_error T b eigen, h1]
  refine ⟨singular, rank_eq, hs_low, hs_eq, h1_eq, ⟨b, eigen, hs_eq.symm ▸ truncate_eq⟩,
    hnorm, right2 ▸ b.orthonormal.1 1, hz, hw, ?_⟩
  change ‖T w - T₁ w‖ = s
  rw [hz, sub_zero, ← right2, action, norm_smul, c.orthonormal.1, Real.norm_eq_abs]
  simp [values, abs_of_pos hs]

end MathLibrary.LinearAlgebra.SingularValueTruncationExamples
