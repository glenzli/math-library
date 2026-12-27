import MathLibrary.NonarchimedeanGeometry.C0Coordinates.Truncation
import MathLibrary.NonarchimedeanGeometry.C0Operators.MatrixCriterion

/-!
# Output truncation of a non-Archimedean `c₀` matrix operator

Lean coordinate `i` represents textbook coordinate `i + 1`. Thus retaining the
first `N` output coordinates keeps the rows `i < N` and leaves the error in the
rows `N ≤ i`.
-/

namespace MathLibrary.NonarchimedeanGeometry.C0OperatorTails

universe u

variable {K : Type u} [NontriviallyNormedField K]

/-- Apply the first-`N` coordinate projection after the operator. -/
noncomputable def outputTruncation (N : ℕ)
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) :
    RestrictedCoefficients K →L[K] RestrictedCoefficients K :=
  (C0Coordinates.coordinate_truncation N).comp T

@[simp] theorem outputTruncation_apply (N : ℕ)
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K)
    (x : RestrictedCoefficients K) (i : ℕ) :
    outputTruncation N T x i = if i < N then T x i else 0 :=
  C0Coordinates.coordinate_truncation_apply N i (T x)

theorem outputTruncation_eq_sum (N : ℕ)
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K)
    (x : RestrictedCoefficients K) :
    outputTruncation N T x = ∑ j ∈ Finset.range N, T x j • C0Matrix.coordinateVector j := by
  have basis_eq (j : ℕ) :
      C0Dual.coordinateVector (K := K) j = C0Matrix.coordinateVector j :=
    ZeroAtInftyContinuousMap.ext fun i => by
      simp only [C0Dual.coordinateVector_apply, C0Matrix.coordinateVector_apply]
  change C0Coordinates.coordinate_truncation N (T x) = _
  simpa only [basis_eq] using C0Coordinates.coordinate_truncation_eq_sum N (T x)

/--
Math Workspace anchor: #h-12339f6464f19d1a

The truncated output belongs to the span of the first `N` coordinate vectors. -/
theorem outputTruncation_mem_span (N : ℕ)
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K)
    (x : RestrictedCoefficients K) :
    outputTruncation N T x ∈ Submodule.span K (C0Matrix.coordinateVector '' Set.Iio N) := by
  rw [outputTruncation_eq_sum]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨j, Set.mem_Iio.mpr (Finset.mem_range.mp hj), rfl⟩

@[simp] theorem outputTruncation_zero
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) :
    outputTruncation 0 T = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  exact C0Coordinates.coordinate_truncation_zero (T x)

theorem matrix_outputTruncation (N : ℕ)
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) (i j : ℕ) :
    C0Matrix.matrix (outputTruncation N T) i j = if i < N then C0Matrix.matrix T i j else 0 :=
  outputTruncation_apply N T (C0Matrix.coordinateVector j) i

/--
Math Workspace anchor: #h-12339f6464f19d1a

The difference matrix preserves exactly the rows beyond the truncation. -/
theorem matrix_sub_outputTruncation (N : ℕ)
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) (i j : ℕ) :
    C0Matrix.matrix (T - outputTruncation N T) i j =
      if i < N then 0 else C0Matrix.matrix T i j := by
  change T (C0Matrix.coordinateVector j) i - outputTruncation N T (C0Matrix.coordinateVector j) i = _
  rw [outputTruncation_apply]
  split_ifs <;> simp only [C0Matrix.matrix, sub_self, sub_zero]

/-- The supremum of entry norms over output rows with Lean index at least `N`. -/
noncomputable def tailEntrySup (N : ℕ) (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) :
    ℝ :=
  ⨆ p : Set.Ici N × ℕ, ‖C0Matrix.matrix T p.1.val p.2‖

private theorem tail_entry_norm_le (N : ℕ)
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) (i : Set.Ici N) (j : ℕ) :
    ‖C0Matrix.matrix T i.val j‖ ≤ tailEntrySup N T := by
  have hbounded : BddAbove (Set.range fun p : Set.Ici N × ℕ => ‖C0Matrix.matrix T p.1.val p.2‖) := by
    refine BddAbove.mono ?_ (C0Matrix.matrix_entriesBounded T)
    rintro _ ⟨⟨k, l⟩, rfl⟩
    exact ⟨(k.val, l), rfl⟩
  exact le_ciSup hbounded (i, j)

private theorem tailEntrySup_nonneg (N : ℕ)
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) :
    0 ≤ tailEntrySup N T :=
  (norm_nonneg _).trans (tail_entry_norm_le N T ⟨N, Set.mem_Ici.mpr le_rfl⟩ 0)

variable [IsUltrametricDist K] [CompleteSpace K]

/--
Math Workspace anchor: #h-12339f6464f19d1a

The output truncation error has operator norm exactly the supremum over its tail rows. -/
theorem norm_sub_outputTruncation_eq_tailEntrySup (N : ℕ)
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) :
    ‖T - outputTruncation N T‖ = tailEntrySup N T := by
  rw [C0Matrix.norm_eq_entrySup]
  apply le_antisymm
  · refine ciSup_le fun ⟨i, j⟩ => ?_
    change ‖C0Matrix.matrix (T - outputTruncation N T) i j‖ ≤ tailEntrySup N T
    rw [matrix_sub_outputTruncation]
    by_cases hi : i < N
    · simpa only [if_pos hi, norm_zero] using tailEntrySup_nonneg N T
    · rw [if_neg hi]
      exact tail_entry_norm_le N T ⟨i, Set.mem_Ici.mpr (Nat.le_of_not_gt hi)⟩ j
  · letI : Nonempty (Set.Ici N) := ⟨⟨N, Set.mem_Ici.mpr le_rfl⟩⟩
    change (⨆ p : Set.Ici N × ℕ, ‖C0Matrix.matrix T p.1.val p.2‖) ≤ _
    refine ciSup_le fun ⟨i, j⟩ => ?_
    have hi : N ≤ i.val := Set.mem_Ici.mp i.property
    have h := le_ciSup (C0Matrix.matrix_entriesBounded (T - outputTruncation N T)) (i.val, j)
    change ‖C0Matrix.matrix (T - outputTruncation N T) i.val j‖ ≤
      C0Matrix.entrySup (C0Matrix.matrix (T - outputTruncation N T)) at h
    rw [matrix_sub_outputTruncation, if_neg (not_lt_of_ge hi)] at h
    exact h

/-- With no retained coordinates, the tail supremum is the full operator norm. -/
theorem tailEntrySup_zero
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) :
    tailEntrySup 0 T = ‖T‖ := by
  rw [← norm_sub_outputTruncation_eq_tailEntrySup, outputTruncation_zero, sub_zero]

end MathLibrary.NonarchimedeanGeometry.C0OperatorTails
