import MathLibrary.NonarchimedeanGeometry.C0OperatorTails.OutputTruncation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A geometric rank-one matrix on non-Archimedean `c₀`

Lean indices `i` and `j` stand for textbook indices `i + 1` and `j + 1`.
The vector with textbook coefficients `π ^ i` therefore has Lean coefficient
`π ^ (i + 1)`.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.C0OperatorTails

universe u

variable {K : Type u} [NontriviallyNormedField K]

/-- The matrix with textbook entry `π ^ (i + j)`. -/
def geometricMatrix (π : K) (i j : ℕ) : K :=
  π ^ (i + (j + 2))

theorem geometricMatrix_textbook_index (π : K) (i j : ℕ) :
    geometricMatrix π i j = π ^ ((i + 1) + (j + 1)) := by
  unfold geometricMatrix
  congr 1
  omega

theorem geometricMatrix_factor (π : K) (i j : ℕ) :
    geometricMatrix π i j = π ^ (i + 1) * π ^ (j + 1) := by
  rw [geometricMatrix_textbook_index, pow_add]

private theorem norm_pow_le (π : K) (hπ : ‖π‖ < 1) {m n : ℕ} (hmn : m ≤ n) :
    ‖π ^ n‖ ≤ ‖π‖ ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [norm_pow, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg π) _) (pow_le_one₀ (norm_nonneg π) hπ.le)

theorem geometricMatrix_entry_norm_le (π : K) (hπ : ‖π‖ < 1) (i j : ℕ) :
    ‖geometricMatrix π i j‖ ≤ ‖π‖ ^ 2 :=
  norm_pow_le π hπ (by omega)

private theorem geometricMatrix_entriesBounded (π : K) (hπ : ‖π‖ < 1) :
    C0Matrix.EntriesBounded (geometricMatrix π) := by
  refine ⟨‖π‖ ^ 2, ?_⟩
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact geometricMatrix_entry_norm_le π hπ i j

theorem geometricMatrix_column_norm_tendsto (π : K) (hπ : ‖π‖ < 1) (j : ℕ) :
    Tendsto (fun i => ‖geometricMatrix π i j‖) atTop (𝓝 0) := by
  simpa only [geometricMatrix, norm_pow, pow_add, norm_mul, zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg π) hπ).mul_const (‖π‖ ^ (j + 2))

theorem entrySup_geometricMatrix (π : K) (hπ : ‖π‖ < 1) :
    C0Matrix.entrySup (geometricMatrix π) = ‖π‖ ^ 2 := by
  refine le_antisymm (ciSup_le fun ⟨i, j⟩ => geometricMatrix_entry_norm_le π hπ i j) ?_
  have h := le_ciSup (geometricMatrix_entriesBounded π hπ) (0, 0)
  change ‖geometricMatrix π 0 0‖ ≤ C0Matrix.entrySup (geometricMatrix π) at h
  simpa only [geometricMatrix, Nat.zero_add, norm_pow] using h

/-- The null sequence whose first coordinate is `π` and whose terms are its successive powers. -/
noncomputable def geometricVector (π : K) (hπ : ‖π‖ < 1) : RestrictedCoefficients K :=
  RestrictedCoefficients.ofPowerSeries (PowerSeries.mk fun i => π ^ (i + 1)) (by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [PowerSeries.coeff_mk, norm_pow, pow_succ, norm_mul, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg π) hπ).mul_const ‖π‖)

@[simp] theorem geometricVector_apply (π : K) (hπ : ‖π‖ < 1) (i : ℕ) :
    geometricVector π hπ i = π ^ (i + 1) := by
  simp only [geometricVector, RestrictedCoefficients.ofPowerSeries_apply, PowerSeries.coeff_mk]

theorem norm_geometricVector (π : K) (hπ : ‖π‖ < 1) :
    ‖geometricVector π hπ‖ = ‖π‖ := by
  refine le_antisymm ((RestrictedCoefficients.norm_le_iff _ (norm_nonneg π)).2 fun i => ?_) ?_
  · rw [geometricVector_apply]
    simpa only [pow_one] using norm_pow_le π hπ (m := 1) (n := i + 1) (by omega)
  · simpa only [geometricVector_apply, Nat.zero_add, pow_one] using
      (geometricVector π hπ).norm_apply_le_norm 0

theorem finrank_geometricVector_span (π : K) (hπ : ‖π‖ < 1) (hπpos : 0 < ‖π‖) :
    Module.finrank K (Submodule.span K ({geometricVector π hπ} : Set (RestrictedCoefficients K))) = 1 := by
  let v := geometricVector π hπ
  let line := LinearMap.toSpanSingleton K (RestrictedCoefficients K) v
  have hl : Function.Injective line := by
    intro a b hab
    have hc := congrArg (fun f : RestrictedCoefficients K => f 0) hab
    change a * v 0 = b * v 0 at hc
    have hv : v 0 ≠ 0 := by
      simpa only [v, geometricVector_apply, Nat.zero_add, pow_one] using (norm_pos_iff.mp hπpos)
    exact mul_right_cancel₀ hv hc
  have hrank := (LinearEquiv.ofInjective line hl).finrank_eq
  change Module.finrank K K = Module.finrank K (LinearMap.toSpanSingleton K _ v).range at hrank
  rw [LinearMap.range_toSpanSingleton, Module.finrank_self] at hrank
  exact hrank.symm

private theorem norm_sq_lt_one (π : K) (hπ : ‖π‖ < 1) : ‖π ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg π) hπ (by decide)

/-- The actual geometric series indexed by the positive textbook column numbers. -/
theorem hasSum_geometric_squared (π : K) (hπ : ‖π‖ < 1) :
    HasSum (fun j : ℕ => π ^ (2 * (j + 1))) (π ^ 2 / (1 - π ^ 2)) := by
  have hterms : (fun j : ℕ => π ^ (2 * (j + 1))) = fun j => π ^ 2 * (π ^ 2) ^ j := by
    funext j
    rw [pow_mul, pow_succ']
  rw [hterms, div_eq_mul_inv]
  exact (hasSum_geometric_of_norm_lt_one (norm_sq_lt_one π hπ)).mul_left (π ^ 2)

private theorem tsum_geometricVector_scalar (π : K) (hπ : ‖π‖ < 1) :
    (∑' j, π ^ (j + 1) * geometricVector π hπ j) = π ^ 2 / (1 - π ^ 2) := by
  have hterms (j : ℕ) : π ^ (j + 1) * geometricVector π hπ j = π ^ (2 * (j + 1)) := by
    rw [geometricVector_apply, ← pow_add, two_mul]
  simp only [hterms, (hasSum_geometric_squared π hπ).tsum_eq]

variable [IsUltrametricDist K] [CompleteSpace K]

/--
Math Workspace anchor: #h-4094ca8de08ce604

The continuous linear operator given by the geometric matrix. -/
noncomputable def geometricOperator (π : K) (hπ : ‖π‖ < 1) :
    RestrictedCoefficients K →L[K] RestrictedCoefficients K :=
  C0Matrix.matrixOperator (geometricMatrix π) (geometricMatrix_entriesBounded π hπ)
    (geometricMatrix_column_norm_tendsto π hπ)

@[simp] theorem matrix_geometricOperator (π : K) (hπ : ‖π‖ < 1) :
    C0Matrix.matrix (geometricOperator π hπ) = geometricMatrix π :=
  C0Matrix.matrix_matrixOperator _ _ _

theorem norm_geometricOperator (π : K) (hπ : ‖π‖ < 1) :
    ‖geometricOperator π hπ‖ = ‖π‖ ^ 2 := by
  rw [C0Matrix.norm_eq_entrySup, matrix_geometricOperator, entrySup_geometricMatrix π hπ]

/--
Math Workspace anchor: #h-4094ca8de08ce604

For every input the output is a scalar multiple of the geometric coefficient vector. -/
theorem geometricOperator_apply (π : K) (hπ : ‖π‖ < 1) (x : RestrictedCoefficients K) :
    geometricOperator π hπ x = (∑' j, π ^ (j + 1) * x j) • geometricVector π hπ := by
  apply ZeroAtInftyContinuousMap.ext
  intro i
  calc
    geometricOperator π hπ x i = ∑' j, C0Matrix.matrix (geometricOperator π hπ) i j * x j :=
      C0Matrix.apply_eq_tsum_matrix_row _ _ _
    _ = π ^ (i + 1) * ∑' j, π ^ (j + 1) * x j := by
      simp only [matrix_geometricOperator, geometricMatrix_factor, mul_assoc, tsum_mul_left]
    _ = ((∑' j, π ^ (j + 1) * x j) • geometricVector π hπ) i := by
      rw [ZeroAtInftyContinuousMap.smul_apply, geometricVector_apply, smul_eq_mul, mul_comm]

theorem geometricOperator_mem_span (π : K) (hπ : ‖π‖ < 1) (x : RestrictedCoefficients K) :
    geometricOperator π hπ x ∈ Submodule.span K {geometricVector π hπ} := by
  rw [geometricOperator_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

omit [CompleteSpace K] in
theorem norm_one_sub_sq (π : K) (hπ : ‖π‖ < 1) :
    ‖1 - π ^ 2‖ = 1 := by
  have hlt := norm_sq_lt_one π hπ
  have hne : ‖(1 : K)‖ ≠ ‖-(π ^ 2)‖ := by
    simpa only [norm_one, norm_neg] using hlt.ne'
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one,
    norm_neg, max_eq_left hlt.le]

/--
Math Workspace anchor: #h-4094ca8de08ce604

The output on the geometric input is the shifted geometric-series sum. -/
theorem geometricOperator_apply_geometricVector (π : K) (hπ : ‖π‖ < 1) (i : ℕ) :
    geometricOperator π hπ (geometricVector π hπ) i = π ^ (i + 3) / (1 - π ^ 2) := by
  rw [geometricOperator_apply, tsum_geometricVector_scalar, ZeroAtInftyContinuousMap.smul_apply,
    geometricVector_apply, smul_eq_mul, div_mul_eq_mul_div, ← pow_add,
    show 2 + (i + 1) = i + 3 by omega]

theorem norm_geometricOperator_geometricVector (π : K) (hπ : ‖π‖ < 1) :
    ‖geometricOperator π hπ (geometricVector π hπ)‖ = ‖π‖ ^ 3 := by
  rw [geometricOperator_apply, tsum_geometricVector_scalar, norm_smul, norm_div,
    norm_one_sub_sq π hπ, div_one, norm_pow, norm_geometricVector π hπ, ← pow_succ]

theorem geometricVector_attains_geometricOperator_norm (π : K) (hπ : ‖π‖ < 1) :
    ‖geometricOperator π hπ (geometricVector π hπ)‖ =
      ‖geometricOperator π hπ‖ * ‖geometricVector π hπ‖ := by
  rw [norm_geometricOperator_geometricVector, norm_geometricOperator, norm_geometricVector, ← pow_succ]

/--
Math Workspace anchor: #h-4094ca8de08ce604

The first omitted row and first column attain the exact output tail supremum. -/
theorem norm_sub_outputTruncation_geometricOperator (π : K) (hπ : ‖π‖ < 1) (N : ℕ) :
    ‖geometricOperator π hπ - outputTruncation N (geometricOperator π hπ)‖ = ‖π‖ ^ (N + 2) := by
  rw [norm_sub_outputTruncation_eq_tailEntrySup]
  letI : Nonempty (Set.Ici N) := ⟨⟨N, Set.mem_Ici.mpr le_rfl⟩⟩
  have hbound (p : Set.Ici N × ℕ) :
      ‖C0Matrix.matrix (geometricOperator π hπ) p.1.val p.2‖ ≤ ‖π‖ ^ (N + 2) := by
    rw [matrix_geometricOperator]
    have hi : N ≤ p.1.val := Set.mem_Ici.mp p.1.property
    exact norm_pow_le π hπ (by omega)
  refine le_antisymm (ciSup_le hbound) ?_
  have hb : BddAbove (Set.range fun p : Set.Ici N × ℕ =>
      ‖C0Matrix.matrix (geometricOperator π hπ) p.1.val p.2‖) := by
    refine ⟨‖π‖ ^ (N + 2), ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hbound p
  have h := le_ciSup hb ((⟨N, Set.mem_Ici.mpr le_rfl⟩ : Set.Ici N), 0)
  change ‖C0Matrix.matrix (geometricOperator π hπ) N 0‖ ≤ tailEntrySup N (geometricOperator π hπ) at h
  simpa only [matrix_geometricOperator, geometricMatrix, Nat.zero_add, norm_pow] using h

theorem tendsto_geometricOperator_output_error (π : K) (hπ : ‖π‖ < 1) :
    Tendsto (fun N => ‖geometricOperator π hπ - outputTruncation N (geometricOperator π hπ)‖)
      atTop (𝓝 0) := by
  simpa only [norm_sub_outputTruncation_geometricOperator, pow_add, zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg π) hπ).mul_const (‖π‖ ^ 2)

end MathLibrary.NonarchimedeanGeometry.C0OperatorTails
