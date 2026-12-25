import MathLibrary.LinearAlgebra.PerronFrobenius
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Perron eigenvector exercises

The computations use the actual matrices and normalization in the chapter.
-/

open scoped BigOperators Matrix ENNReal
open Matrix Finset Filter Topology Polynomial

namespace MathLibrary.LinearAlgebra.PerronFrobenius

/-- The matrix in the first two exercises. -/
noncomputable def trial_matrix : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 3, 4]

/-- The chosen positive right eigenvector for the first two exercises. -/
noncomputable def trial_right : Fin 2 → ℝ := ![1, 3]

/-- The normalized left eigenvector for the same matrix. -/
noncomputable def trial_left : Fin 2 → ℝ := ![1 / 4, 1 / 4]

private theorem trial_pos (i j : Fin 2) : 0 < trial_matrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [trial_matrix]

private theorem trial_right_pos (i : Fin 2) : 0 < trial_right i := by
  fin_cases i <;> norm_num [trial_right]

private theorem trial_right_eq : trial_matrix *ᵥ trial_right = (5 : ℝ) • trial_right := by
  funext i
  fin_cases i <;> norm_num [trial_matrix, trial_right, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem trial_left_eq : trial_left ᵥ* trial_matrix = (5 : ℝ) • trial_left := by
  funext i
  fin_cases i <;> norm_num [trial_matrix, trial_left, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem trial_pairing : trial_left ⬝ᵥ trial_right = 1 := by
  norm_num [trial_left, trial_right, dotProduct, Fin.sum_univ_two]

/-- The actual row sums, characteristic polynomial, spectral radius, right
Perron vector and two endpoint ratios of the first exercise. -/
theorem trial_matrix_perron :
    (fun i => ∑ j, trial_matrix i j) = ![3, 7] ∧ (3 : ℝ) < 5 ∧ (5 : ℝ) < 7 ∧
      trial_matrix.charpoly = (X - C (1 : ℝ)) * (X - C (5 : ℝ)) ∧
      spectralRadius ℂ (trial_matrix.map Complex.ofReal) = ENNReal.ofReal 5 ∧
      (∀ i, 0 < trial_right i) ∧ trial_matrix *ᵥ trial_right = (5 : ℝ) • trial_right ∧
      lower_ratio trial_matrix trial_right = 5 ∧ upper_ratio trial_matrix trial_right = 5 := by
  have hl (i : Fin 2) : 0 < trial_left i := by fin_cases i <;> norm_num [trial_left]
  have hr : (0 : ℝ) < 5 := by norm_num
  obtain ⟨_, _, hrl, hru⟩ := collatz_wielandt_bounds hl trial_left_eq trial_right_pos
  have hrow (i : Fin 2) : (∑ j, trial_matrix i j) = (![3, 7] : Fin 2 → ℝ) i := by
    fin_cases i <;> norm_num [trial_matrix, Fin.sum_univ_two]
  have hmin : univ.inf' univ_nonempty (fun i => ∑ j, trial_matrix i j) = 3 := by
    apply le_antisymm
    · simpa only [hrow, Matrix.cons_val_zero] using
        inf'_le (fun i => ∑ j, trial_matrix i j) (mem_univ (0 : Fin 2))
    · apply le_inf' univ_nonempty _
      intro i _
      rw [hrow]
      fin_cases i <;> norm_num
  have hmax : univ.sup' univ_nonempty (fun i => ∑ j, trial_matrix i j) = 7 := by
    apply le_antisymm
    · apply sup'_le univ_nonempty _
      intro i _
      rw [hrow]
      fin_cases i <;> norm_num
    · simpa only [hrow, Matrix.cons_val_one, Matrix.cons_val_zero] using
        le_sup' (fun i => ∑ j, trial_matrix i j) (mem_univ (1 : Fin 2))
  obtain ⟨hlower, hupper⟩ := (row_sum_bounds hl trial_left_eq).2.2 ⟨0, 1, by norm_num [hrow]⟩
  rw [hmin] at hlower
  rw [hmax] at hupper
  refine ⟨funext hrow, hlower, hupper, ?_, (perron_spectrum trial_pos hr trial_right_pos trial_right_eq).2.1,
    trial_right_pos, trial_right_eq, hrl.mpr trial_right_eq, hru.mpr trial_right_eq⟩
  · have htr : trial_matrix.trace = 6 := by norm_num [Matrix.trace, trial_matrix, Fin.sum_univ_two]
    have hdet : trial_matrix.det = 5 := by norm_num [trial_matrix, Matrix.det_fin_two_of]
    rw [Matrix.charpoly_fin_two, htr, hdet, map_one]
    rw [show C (6 : ℝ) = 1 + C 5 by
      calc C (6 : ℝ) = C (1 + 5) := by norm_num
           _ = _ := by rw [map_add, map_one]]
    ring

/-- The left vector in the second exercise is uniquely fixed by its eigenvector
and pairing equations. -/
theorem trial_left_iff (z : Fin 2 → ℝ) :
    z ᵥ* trial_matrix = (5 : ℝ) • z ∧ z ⬝ᵥ trial_right = 1 ↔ z = trial_left := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hz, hpair⟩
    have he := congrFun hz (0 : Fin 2)
    norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, trial_matrix] at he
    norm_num [trial_right, dotProduct, Fin.sum_univ_two] at hpair
    funext i
    fin_cases i <;> norm_num [trial_left] <;> linarith
  · rintro rfl
    exact ⟨trial_left_eq, trial_pairing⟩

/-- The exact matrix of the normalized limit and the exact error at every
iteration in the second exercise. -/
theorem trial_matrix_power :
    Matrix.vecMulVec trial_right trial_left = (1 / 4 : ℝ) • (!![1, 1; 3, 3] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      Tendsto (fun k : ℕ => (5 : ℝ)⁻¹ ^ k • trial_matrix ^ k) atTop
        (𝓝 ((1 / 4 : ℝ) • (!![1, 1; 3, 3] : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      ∀ k : ℕ, (5 : ℝ)⁻¹ ^ k • trial_matrix ^ k - Matrix.vecMulVec trial_right trial_left =
        (5 : ℝ)⁻¹ ^ k • (1 - Matrix.vecMulVec trial_right trial_left) := by
  let P := Matrix.vecMulVec trial_right trial_left
  let Q := (1 : Matrix (Fin 2) (Fin 2) ℝ) - P
  have hP : P = (1 / 4 : ℝ) • (!![1, 1; 3, 3] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.vecMulVec, trial_right, trial_left]
  have hρ : (0 : ℝ) < 5 := by norm_num
  have hPP : P * P = P :=
    (perron_residual_decomposition hρ.ne' trial_right_eq trial_left_eq trial_pairing).1
  have hQQ : Q * Q = Q := by
    simp only [Q, sub_mul, mul_sub, one_mul, mul_one, hPP, sub_self, sub_zero]
  have hQpow (n : ℕ) : Q ^ (n + 1) = Q := by
    induction n with
    | zero => exact pow_one _
    | succ n ih => rw [pow_succ Q (n + 1), ih, hQQ]
  have hsmall : (5 : ℝ)⁻¹ • trial_matrix - P = (5 : ℝ)⁻¹ • Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.vecMulVec, trial_matrix, trial_right, trial_left, Matrix.one_apply]
  refine ⟨hP, ?_, ?_⟩
  · rw [← hP]
    exact tendsto_normalized_perron_power trial_pos hρ trial_right_pos trial_right_eq trial_left_eq trial_pairing
  · intro k
    cases k with
    | zero => simp
    | succ n =>
      change (5 : ℝ)⁻¹ ^ (n + 1) • trial_matrix ^ (n + 1) - P = (5 : ℝ)⁻¹ ^ (n + 1) • Q
      rw [perron_power_decomposition hρ.ne' trial_right_eq trial_left_eq trial_pairing,
        add_sub_cancel_left]
      change ((5 : ℝ)⁻¹ • trial_matrix - P) ^ (n + 1) = _
      rw [hsmall, smul_pow, hQpow]

/-- For the positive doubly stochastic case, the uniform probability vector is
stationary and every entry of the matrix power converges to its coordinate. -/
theorem doubly_stochastic_perron_limit {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ doublyStochastic ℝ ι) (hp : ∀ i j, 0 < P i j) :
    spectralRadius ℂ (P.map Complex.ofReal) = 1 ∧
      (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) ᵥ* P = (fun _ => (Fintype.card ι : ℝ)⁻¹) ∧
      ∀ i j, Tendsto (fun k : ℕ => (P ^ k) i j) atTop (𝓝 ((Fintype.card ι : ℝ)⁻¹)) := by
  let π : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hπsum : ∑ i, π i = 1 := by simp [π, nsmul_eq_mul, hc]
  have hπP : π ᵥ* P = π := by
    have hπeq : π = (Fintype.card ι : ℝ)⁻¹ • (1 : ι → ℝ) := by funext i; exact (mul_one _).symm
    rw [hπeq, Matrix.smul_vecMul, one_vecMul_of_mem_doublyStochastic hP]
  have h₁ : P *ᵥ (fun _ : ι => (1 : ℝ)) = (1 : ℝ) • (fun _ : ι => (1 : ℝ)) := by
    simpa only [one_smul] using mulVec_one_of_mem_doublyStochastic hP
  have h := tendsto_positive_stochastic_power (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hP).1
    hp hπP hπsum
  refine ⟨?_, hπP, fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j⟩
  simpa only [ENNReal.ofReal_one] using (perron_spectrum hp zero_lt_one (fun _ => zero_lt_one) h₁).2.1

/-- The symmetric entrywise-positive matrix that fails to be positive definite. -/
noncomputable def positive_indefinite_matrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]

/-- The fourth exercise has the actual eigenvectors `(1,1)` and `(1,-1)`. The
second gives a quadratic-form value of `-2` and the eigenvalues are `3,-1`. -/
theorem positive_indefinite_matrix_perron :
    (∀ i j, 0 < positive_indefinite_matrix i j) ∧ positive_indefinite_matrix.IsSymm ∧
      positive_indefinite_matrix *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1] ∧
      positive_indefinite_matrix *ᵥ ![1, -1] = (-1 : ℝ) • ![1, -1] ∧
      ![1, -1] ⬝ᵥ (positive_indefinite_matrix *ᵥ ![1, -1]) = -2 ∧
      ¬ positive_indefinite_matrix.PosDef ∧
      positive_indefinite_matrix.charpoly = (X - C (3 : ℝ)) * (X - C (-1 : ℝ)) ∧
      spectralRadius ℂ (positive_indefinite_matrix.map Complex.ofReal) = ENNReal.ofReal 3 ∧
      positive_indefinite_matrix.charpoly.rootMultiplicity 3 = 1 ∧ ‖(-1 : ℂ)‖ < 3 := by
  have hp (i j : Fin 2) : 0 < positive_indefinite_matrix i j := by
    fin_cases i <;> fin_cases j <;> norm_num [positive_indefinite_matrix]
  have hs : positive_indefinite_matrix.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [positive_indefinite_matrix]
  have hv : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hplus : positive_indefinite_matrix *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1] := by
    funext i
    fin_cases i <;> norm_num [positive_indefinite_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hminus : positive_indefinite_matrix *ᵥ ![1, -1] = (-1 : ℝ) • ![1, -1] := by
    funext i
    fin_cases i <;> norm_num [positive_indefinite_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hquad : ![1, -1] ⬝ᵥ (positive_indefinite_matrix *ᵥ ![1, -1]) = -2 := by
    rw [hminus]
    norm_num [dotProduct, Fin.sum_univ_two]
  have hw : ![1, 1] ᵥ* positive_indefinite_matrix = (3 : ℝ) • ![1, 1] := by
    rw [← Matrix.mulVec_transpose, hs.eq]
    exact hplus
  have hρ : (0 : ℝ) < 3 := by norm_num
  refine ⟨hp, hs, hplus, hminus, hquad, ?_, ?_, (perron_spectrum hp hρ hv hplus).2.1,
    perron_algebraically_simple hp hρ hv hv hplus hw, by norm_num⟩
  · intro hpd
    have hne : (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
      intro h
      have hc := congrFun h (0 : Fin 2)
      norm_num at hc
    have h := hpd.dotProduct_mulVec_pos hne
    have hstar : star (![1, -1] : Fin 2 → ℝ) = ![1, -1] := by
      funext i
      fin_cases i <;> norm_num
    rw [hstar, hquad] at h
    norm_num at h
  · have htr : positive_indefinite_matrix.trace = 2 := by
      norm_num [Matrix.trace, positive_indefinite_matrix, Fin.sum_univ_two]
    have hdet : positive_indefinite_matrix.det = -3 := by
      norm_num [positive_indefinite_matrix, Matrix.det_fin_two_of]
    rw [Matrix.charpoly_fin_two, htr, hdet, map_neg, map_neg, map_one]
    rw [show C (2 : ℝ) = C 3 - 1 by
      calc C (2 : ℝ) = C (3 - 1) := by norm_num
           _ = _ := by rw [map_sub, map_one]]
    ring

/-- Strict inequalities in a positive trial-vector comparison propagate to
strict bounds relative to the threshold two, in either direction. -/
theorem perron_strict_two_certificate {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    ∃ r : ℝ, 0 < r ∧ spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r ∧
      ((∀ i, (A *ᵥ x) i ≤ 2 * x i) → (∃ i, (A *ᵥ x) i < 2 * x i) → r < 2) ∧
      ((∀ i, 2 * x i ≤ (A *ᵥ x) i) → (∃ i, 2 * x i < (A *ᵥ x) i) → 2 < r) := by
  obtain ⟨r, hr, v, w, hv, hw, hAv, hwA⟩ := exists_positive_perron_pair A hA
  obtain ⟨hl, hu, heq₁, heq₂⟩ := collatz_wielandt_bounds hw hwA hx
  refine ⟨r, hr, (perron_spectrum hA hr hv hAv).2.1, ?_, ?_⟩
  · intro hall hstrict
    have hupper : upper_ratio A x ≤ 2 :=
      sup'_le univ_nonempty _ fun i _ => (div_le_iff₀ (hx i)).mpr (hall i)
    refine lt_of_le_of_ne (hu.trans hupper) fun h => ?_
    have heig := heq₂.mp (le_antisymm (hupper.trans h.ge) hu)
    obtain ⟨i, hi⟩ := hstrict
    rw [heig, h] at hi
    exact (lt_irrefl _) hi
  · intro hall hstrict
    have hlower : 2 ≤ lower_ratio A x :=
      le_inf' univ_nonempty _ fun i _ => (le_div_iff₀ (hx i)).mpr (hall i)
    refine lt_of_le_of_ne (hlower.trans hl) fun h => ?_
    have heig := heq₁.mp (le_antisymm hl (h.ge.trans hlower))
    obtain ⟨i, hi⟩ := hstrict
    rw [heig, ← h] at hi
    exact (lt_irrefl _) hi

end MathLibrary.LinearAlgebra.PerronFrobenius
