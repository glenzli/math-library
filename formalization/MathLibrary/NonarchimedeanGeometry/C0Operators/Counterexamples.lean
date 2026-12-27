import MathLibrary.NonarchimedeanGeometry.C0OperatorTails.GeometricRankOne

/-!
# Independence of the two matrix conditions on `c₀`

Lean coordinate `j` corresponds to textbook coordinate `j + 1`.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.C0Matrix

universe u

variable {K : Type u} [NontriviallyNormedField K]

/-- The matrix whose entries are all one. -/
def constantOneMatrix : ℕ → ℕ → K := fun _ _ => 1

private theorem not_tendsto_const_one : ¬ Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

private theorem no_null_sequence_all_one :
    ¬ ∃ f : RestrictedCoefficients K, ∀ i, f i = 1 := by
  rintro ⟨f, hf⟩
  exact not_tendsto_const_one (by
    simpa only [hf, norm_one] using tendsto_zero_iff_norm_tendsto_zero.mp f.tendsto_zero)

/--
Math Workspace anchor: #h-be00789168e7f25e

The matrix of ones has exact entry bound one, but each column fails to tend to zero. -/
theorem constantOneMatrix_conditions :
    EntriesBounded (constantOneMatrix (K := K)) ∧
      entrySup (constantOneMatrix (K := K)) = 1 ∧
      (∀ j, ¬ Tendsto (fun i => ‖constantOneMatrix (K := K) i j‖) atTop (𝓝 0)) := by
  refine ⟨⟨1, ?_⟩, ?_, fun j h => ?_⟩
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    simp [constantOneMatrix]
  · simp [entrySup, constantOneMatrix]
  · exact not_tendsto_const_one (by simpa only [constantOneMatrix, norm_one] using h)

theorem constantOneMatrix_column_not_c0 (j : ℕ) :
    ¬ ∃ f : RestrictedCoefficients K, ∀ i, f i = constantOneMatrix i j :=
  no_null_sequence_all_one

theorem constantOneMatrix_no_operator :
    ¬ ∃ T : RestrictedCoefficients K →L[K] RestrictedCoefficients K, matrix T = constantOneMatrix := by
  rintro ⟨T,hT⟩
  have h := matrix_column_norm_tendsto_zero T 0
  rw [hT] at h
  exact (constantOneMatrix_conditions (K := K)).2.2 0 h

/-- The diagonal with textbook diagonal entry `π ^ (-j)`. -/
def expandingDiagonal (π : K) (i j : ℕ) : K :=
  if i = j then (π ^ (j + 1))⁻¹ else 0

theorem expandingDiagonal_apply_zpow (π : K) (i j : ℕ) :
    expandingDiagonal π i j = if i = j then π ^ (-((j + 1 : ℕ) : ℤ)) else 0 := by
  simp only [expandingDiagonal, zpow_neg, zpow_natCast]

theorem expandingDiagonal_eventually_zero (π : K) (j : ℕ) :
    ∀ᶠ i in atTop, expandingDiagonal π i j = 0 := by
  filter_upwards [eventually_ge_atTop (j + 1)] with i hi
  simp [expandingDiagonal, show i ≠ j by omega]

/--
Math Workspace anchor: #h-be00789168e7f25e

Each column is eventually zero, but the diagonal entry norms have no uniform bound. -/
theorem expandingDiagonal_conditions (π : K) (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) :
    (∀ j, Tendsto (fun i => ‖expandingDiagonal π i j‖) atTop (𝓝 0)) ∧
      ¬ EntriesBounded (expandingDiagonal π) := by
  constructor
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [expandingDiagonal_eventually_zero π j] with i hi
    simp [hi]
  · rintro ⟨M, hM⟩
    have hinv := (one_lt_inv₀ (norm_pos_iff.mpr hπ₀)).mpr hπ
    have hdiv : Tendsto (fun j => ‖expandingDiagonal π j j‖) atTop atTop := by
      simpa only [Function.comp_def, expandingDiagonal, if_pos rfl, if_true, norm_inv, norm_pow, inv_pow] using
        (tendsto_pow_atTop_atTop_of_one_lt hinv).comp (tendsto_add_atTop_nat 1)
    obtain ⟨j, hj⟩ := (tendsto_atTop.mp hdiv (M + 1)).exists
    exact (not_le_of_gt (lt_add_of_pos_right M zero_lt_one)) (hj.trans (hM ⟨(j, j), rfl⟩))

theorem expandingDiagonal_no_operator (π : K) (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) :
    ¬ ∃ T : RestrictedCoefficients K →L[K] RestrictedCoefficients K, matrix T = expandingDiagonal π := by
  rintro ⟨T,hT⟩
  have h := matrix_entriesBounded T
  rw [hT] at h
  exact (expandingDiagonal_conditions π hπ₀ hπ).2 h

/--
Math Workspace anchor: #h-be00789168e7f25e

The actual geometric input gives row sum one in every row of the expanding diagonal. -/
theorem expandingDiagonal_row_hasSum (π : K) (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) (i : ℕ) :
    HasSum (fun j => expandingDiagonal π i j * C0OperatorTails.geometricVector π hπ j) 1 := by
  have hterm : ∀ j, j ≠ i →
      expandingDiagonal π i j * C0OperatorTails.geometricVector π hπ j = 0 := by
    intro j hji
    simp [expandingDiagonal, Ne.symm hji]
  simpa only [expandingDiagonal, if_pos rfl, if_true, C0OperatorTails.geometricVector_apply,
    inv_mul_cancel₀ (pow_ne_zero (i + 1) hπ₀)] using hasSum_single i hterm

/--
Math Workspace anchor: #h-be00789168e7f25e

The coordinatewise sum on that input fails to define a vector in `c₀`. -/
theorem expandingDiagonal_row_output_not_c0 (π : K) (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) :
    ¬ ∃ y : RestrictedCoefficients K, ∀ i,
      HasSum (fun j => expandingDiagonal π i j * C0OperatorTails.geometricVector π hπ j) (y i) := by
  rintro ⟨y,hy⟩
  exact no_null_sequence_all_one ⟨y,fun i => (hy i).unique (expandingDiagonal_row_hasSum π hπ₀ hπ i)⟩

end MathLibrary.NonarchimedeanGeometry.C0Matrix
