import MathLibrary.NonarchimedeanGeometry.RestrictedSeries
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Matrix operators on non-Archimedean `c₀`

The coefficient-space model of `c₀` uses Lean index `n` for textbook index `n + 1`.
A column is the image of the corresponding coordinate vector. Its norm is the
supremum of the norms of its entries.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.C0Matrix

universe u

variable {K : Type u} [NontriviallyNormedField K]

/-- The coordinate vector with its only nonzero entry at `j`. -/
noncomputable def coordinateVector (j : ℕ) : RestrictedCoefficients K :=
  RestrictedCoefficients.ofPolynomial (Polynomial.monomial j 1)

@[simp] theorem coordinateVector_apply (j i : ℕ) :
    coordinateVector (K := K) j i = if j = i then 1 else 0 := by
  simp [coordinateVector, Polynomial.coeff_monomial]

@[simp] theorem norm_coordinateVector (j : ℕ) : ‖coordinateVector (K := K) j‖ = 1 := by
  apply le_antisymm
  · refine (RestrictedCoefficients.norm_le_iff _ zero_le_one).2 fun i => ?_
    by_cases h : j = i <;> simp [h]
  · simpa using (coordinateVector (K := K) j).norm_apply_le_norm j

private noncomputable def coordinate (i : ℕ) : RestrictedCoefficients K →L[K] K :=
  LinearMap.mkContinuous
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by simpa using x.norm_apply_le_norm i)

@[simp] private theorem coordinate_apply (i : ℕ) (x : RestrictedCoefficients K) :
    coordinate (K := K) i x = x i := rfl

/-- The `(i,j)` entry of a continuous linear operator on `c₀`. -/
noncomputable def matrix (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) :
    ℕ → ℕ → K :=
  fun i j => T (coordinateVector j) i

/-- The norms of all matrix entries have one real upper bound. -/
def EntriesBounded (A : ℕ → ℕ → K) : Prop :=
  BddAbove (Set.range fun p : ℕ × ℕ => ‖A p.1 p.2‖)

/-- The supremum of all matrix-entry norms. -/
noncomputable def entrySup (A : ℕ → ℕ → K) : ℝ :=
  ⨆ p : ℕ × ℕ, ‖A p.1 p.2‖

private theorem entry_norm_le_sup {A : ℕ → ℕ → K} (hA : EntriesBounded A) (i j : ℕ) :
    ‖A i j‖ ≤ entrySup A :=
  le_ciSup hA (i, j)

private theorem entrySup_nonneg {A : ℕ → ℕ → K} (hA : EntriesBounded A) :
    0 ≤ entrySup A :=
  (norm_nonneg (A 0 0)).trans (entry_norm_le_sup hA 0 0)

private theorem coordinateVector_image_norm_le
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) (j : ℕ) :
    ‖T (coordinateVector j)‖ ≤ ‖T‖ := by
  simpa only [norm_coordinateVector, mul_one] using T.le_opNorm (coordinateVector j)

private theorem matrix_entry_norm_le
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) (i j : ℕ) :
    ‖matrix T i j‖ ≤ ‖T‖ :=
  ((T (coordinateVector j)).norm_apply_le_norm i).trans (coordinateVector_image_norm_le T j)

theorem matrix_entriesBounded
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) :
    EntriesBounded (matrix T) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact matrix_entry_norm_le T i j

theorem matrix_column_norm_tendsto_zero
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) (j : ℕ) :
    Tendsto (fun i => ‖matrix T i j‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp (T (coordinateVector j)).tendsto_zero

private noncomputable def column (A : ℕ → ℕ → K)
    (hA : ∀ j, Tendsto (fun i => ‖A i j‖) atTop (𝓝 0)) (j : ℕ) : RestrictedCoefficients K :=
  RestrictedCoefficients.ofPowerSeries (PowerSeries.mk fun i => A i j) (by
    simpa only [PowerSeries.coeff_mk] using tendsto_zero_iff_norm_tendsto_zero.mpr (hA j))

@[simp] private theorem column_apply (A : ℕ → ℕ → K)
    (hA : ∀ j, Tendsto (fun i => ‖A i j‖) atTop (𝓝 0)) (j i : ℕ) :
    column A hA j i = A i j := by
  simp [column]

private theorem norm_column_le {A : ℕ → ℕ → K} (hA : EntriesBounded A)
    (hcol : ∀ j, Tendsto (fun i => ‖A i j‖) atTop (𝓝 0)) (j : ℕ) :
    ‖column A hcol j‖ ≤ entrySup A := by
  refine (RestrictedCoefficients.norm_le_iff _ (entrySup_nonneg hA)).2 fun i => ?_
  rw [column_apply]
  exact entry_norm_le_sup hA i j

variable [IsUltrametricDist K]

private theorem norm_add_le_max (x y : RestrictedCoefficients K) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  refine (RestrictedCoefficients.norm_le_iff _ ((norm_nonneg x).trans (le_max_left _ _))).2 ?_
  intro i
  change ‖x i + y i‖ ≤ max ‖x‖ ‖y‖
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (x.norm_apply_le_norm i) (y.norm_apply_le_norm i))

local instance : IsUltrametricDist (RestrictedCoefficients K) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm norm_add_le_max

variable [CompleteSpace K]

private theorem summable_smul_columns (v : ℕ → RestrictedCoefficients K) {M : ℝ}
    (hv : ∀ j, ‖v j‖ ≤ M) (x : RestrictedCoefficients K) :
    Summable (fun j => x j • v j) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun j => ‖x j‖ * M) (fun j => norm_nonneg _) (fun j => ?_) ?_
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)
  · simpa only [zero_mul] using
      (tendsto_zero_iff_norm_tendsto_zero.mp x.tendsto_zero).mul_const M

private theorem norm_tsum_smul_columns_le
    (v : ℕ → RestrictedCoefficients K) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ j, ‖v j‖ ≤ M) (x : RestrictedCoefficients K) :
    ‖∑' j, x j • v j‖ ≤ M * ‖x‖ := by
  apply le_of_tendsto (summable_smul_columns v hv x).hasSum.tendsto_sum_nat.norm
  refine Eventually.of_forall fun n => ?_
  induction n with
  | zero => simpa using mul_nonneg hM (norm_nonneg x)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (norm_add_le_max _ _).trans (max_le ih ?_)
    rw [norm_smul, mul_comm M]
    exact mul_le_mul (x.norm_apply_le_norm n) (hv n) (norm_nonneg _) (norm_nonneg x)

private noncomputable def sumColumns (v : ℕ → RestrictedCoefficients K) {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ j, ‖v j‖ ≤ M) :
    RestrictedCoefficients K →L[K] RestrictedCoefficients K :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' j, x j • v j
      map_add' := fun x y => by
        change (∑' j, (x j + y j) • v j) = (∑' j, x j • v j) + ∑' j, y j • v j
        simp only [add_smul]
        exact (summable_smul_columns v hv x).tsum_add (summable_smul_columns v hv y)
      map_smul' := fun c x => by
        change (∑' j, (c * x j) • v j) = c • ∑' j, x j • v j
        simp only [mul_smul]
        exact Summable.tsum_const_smul c (summable_smul_columns v hv x) }
    M (norm_tsum_smul_columns_le v hM hv)

private theorem sumColumns_coordinateVector (v : ℕ → RestrictedCoefficients K) {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ j, ‖v j‖ ≤ M) (j : ℕ) :
    sumColumns v hM hv (coordinateVector j) = v j := by
  change (∑' k, coordinateVector (K := K) j k • v k) = v j
  rw [tsum_eq_single j]
  · simp
  · intro k hk
    simp [Ne.symm hk]

private theorem coordinate_expansion (x : RestrictedCoefficients K) :
    (∑' j, x j • coordinateVector (K := K) j) = x := by
  apply ZeroAtInftyContinuousMap.ext
  intro i
  change coordinate i (∑' j, x j • coordinateVector (K := K) j) = x i
  rw [(coordinate i).map_tsum
    (summable_smul_columns coordinateVector (fun j => (norm_coordinateVector j).le) x)]
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

private theorem apply_eq_sum_columns
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) (x : RestrictedCoefficients K) :
    T x = ∑' j, x j • T (coordinateVector j) := by
  calc
    T x = T (∑' j, x j • coordinateVector (K := K) j) :=
      congrArg T (coordinate_expansion x).symm
    _ = _ := by
      rw [T.map_tsum
        (summable_smul_columns coordinateVector (fun j => (norm_coordinateVector j).le) x)]
      simp only [map_smul]

private theorem operator_ext_of_matrix
    {S T : RestrictedCoefficients K →L[K] RestrictedCoefficients K}
    (h : matrix S = matrix T) : S = T := by
  have hcolumns (j : ℕ) : S (coordinateVector j) = T (coordinateVector j) :=
    ZeroAtInftyContinuousMap.ext fun i => congrFun (congrFun h i) j
  apply ContinuousLinearMap.ext
  intro x
  rw [apply_eq_sum_columns S x, apply_eq_sum_columns T x]
  simp only [hcolumns]

/-- Construct the continuous linear map by summing its scaled columns in `c₀`. -/
noncomputable def matrixOperator (A : ℕ → ℕ → K) (hA : EntriesBounded A)
    (hcol : ∀ j, Tendsto (fun i => ‖A i j‖) atTop (𝓝 0)) :
    RestrictedCoefficients K →L[K] RestrictedCoefficients K :=
  sumColumns (column A hcol) (entrySup_nonneg hA) (norm_column_le hA hcol)

@[simp] theorem matrix_matrixOperator (A : ℕ → ℕ → K) (hA : EntriesBounded A)
    (hcol : ∀ j, Tendsto (fun i => ‖A i j‖) atTop (𝓝 0)) :
    matrix (matrixOperator A hA hcol) = A := by
  funext i j
  change sumColumns (column A hcol) (entrySup_nonneg hA) (norm_column_le hA hcol)
    (coordinateVector j) i = A i j
  rw [sumColumns_coordinateVector, column_apply]

/--
Math Workspace anchor: #h-7f4b2dddd9629d53

A matrix is the matrix of a unique bounded linear operator on `c₀` exactly
when its entries are uniformly bounded and each column tends to zero. -/
theorem matrix_criterion (A : ℕ → ℕ → K) :
    (∃! T : RestrictedCoefficients K →L[K] RestrictedCoefficients K, matrix T = A) ↔
      EntriesBounded A ∧ (∀ j, Tendsto (fun i => ‖A i j‖) atTop (𝓝 0)) := by
  constructor
  · rintro ⟨T, rfl, _⟩
    exact ⟨matrix_entriesBounded T, matrix_column_norm_tendsto_zero T⟩
  · rintro ⟨hA, hcol⟩
    refine ⟨matrixOperator A hA hcol, matrix_matrixOperator A hA hcol, ?_⟩
    intro T hT
    exact operator_ext_of_matrix (hT.trans (matrix_matrixOperator A hA hcol).symm)

/--
Math Workspace anchor: #h-7f4b2dddd9629d53

The actual operator norm equals the supremum of the matrix-entry norms. -/
theorem norm_eq_entrySup
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) :
    ‖T‖ = entrySup (matrix T) := by
  refine le_antisymm ?_ (ciSup_le fun ⟨i, j⟩ => matrix_entry_norm_le T i j)
  have hA : EntriesBounded (matrix T) := matrix_entriesBounded T
  refine T.opNorm_le_bound (entrySup_nonneg hA) fun x => ?_
  rw [apply_eq_sum_columns T x]
  apply norm_tsum_smul_columns_le _ (entrySup_nonneg hA)
  intro j
  refine (RestrictedCoefficients.norm_le_iff _ (entrySup_nonneg hA)).2 fun i => ?_
  exact entry_norm_le_sup hA i j

/--
Math Workspace anchor: #h-7f4b2dddd9629d53

Each row series converges to the corresponding output coordinate. -/
theorem hasSum_matrix_row
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K)
    (x : RestrictedCoefficients K) (i : ℕ) :
    HasSum (fun j => matrix T i j * x j) (T x i) := by
  have h := (coordinate (K := K) i).hasSum
    (summable_smul_columns (fun j => T (coordinateVector j))
      (coordinateVector_image_norm_le T) x).hasSum
  simpa only [coordinate_apply, map_smul, smul_eq_mul, mul_comm (x _),
    ← apply_eq_sum_columns T x, matrix] using h

theorem apply_eq_tsum_matrix_row
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K)
    (x : RestrictedCoefficients K) (i : ℕ) :
    T x i = ∑' j, matrix T i j * x j :=
  (hasSum_matrix_row T x i).tsum_eq.symm

/--
Math Workspace anchor: #h-7f4b2dddd9629d53

The matrix criterion together with the exact norm and convergent row formula. -/
theorem matrix_criterion_with_norm_and_rows (A : ℕ → ℕ → K) :
    (EntriesBounded A ∧ (∀ j, Tendsto (fun i => ‖A i j‖) atTop (𝓝 0))) ↔
      ∃! T : RestrictedCoefficients K →L[K] RestrictedCoefficients K,
        matrix T = A ∧ ‖T‖ = entrySup A ∧
          (∀ (x : RestrictedCoefficients K) (i : ℕ),
            HasSum (fun j => A i j * x j) (T x i)) := by
  constructor
  · intro h
    obtain ⟨T, hmatrix, hunique⟩ := (matrix_criterion A).2 h
    refine ⟨T, ⟨hmatrix, ?_, ?_⟩, fun S hS => hunique S hS.1⟩
    · rw [← hmatrix]
      exact norm_eq_entrySup T
    · rw [← hmatrix]
      exact hasSum_matrix_row T
  · rintro ⟨T, ⟨hmatrix, _, _⟩, _⟩
    rw [← hmatrix]
    exact ⟨matrix_entriesBounded T, matrix_column_norm_tendsto_zero T⟩

end MathLibrary.NonarchimedeanGeometry.C0Matrix
