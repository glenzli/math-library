import MathLibrary.NonarchimedeanGeometry.C0OperatorTails.OutputTruncation

/-!
# Input and output truncation can have different operator-norm errors

The first textbook coordinate is Lean coordinate zero. Keeping the first `N`
coordinates means retaining precisely the indices less than `N`.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.C0OperatorTails

universe u

variable {K : Type u} [NontriviallyNormedField K]

private theorem coordinate_truncation_coordinateVector (N j : ℕ) :
    C0Coordinates.coordinate_truncation N (C0Matrix.coordinateVector (K := K) j) =
      if j < N then C0Matrix.coordinateVector j else 0 := by
  apply ZeroAtInftyContinuousMap.ext
  intro i
  by_cases hji : j = i
  · subst i
    by_cases hj : j < N <;> simp [hj]
  · by_cases hi : i < N <;> by_cases hj : j < N <;> simp [hi, hj, hji]

private def ones : BoundedContinuousFunction ℕ K :=
  BoundedContinuousFunction.const ℕ 1

@[simp] private theorem ones_apply (j : ℕ) : ones (K := K) j = 1 := rfl

variable [IsUltrametricDist K] [CompleteSpace K]

/--
Math Workspace anchor: #h-500f20892984ca73

The continuous linear operator that writes the sum of the input in coordinate zero. -/
noncomputable def firstRowSum : RestrictedCoefficients K →L[K] RestrictedCoefficients K :=
  (C0Dual.pairing (ones (K := K))).smulRight (C0Matrix.coordinateVector 0)

theorem firstRowSum_apply (x : RestrictedCoefficients K) :
    firstRowSum x = (∑' j, x j) • C0Matrix.coordinateVector 0 := by
  rw [firstRowSum, ContinuousLinearMap.smulRight_apply, C0Dual.pairing_apply]
  simp only [ones_apply, one_mul]

theorem hasSum_firstRowSum (x : RestrictedCoefficients K) :
    HasSum (fun j => x j) (firstRowSum x 0) := by
  simpa [firstRowSum_apply] using (C0Dual.summable_pairing (ones (K := K)) x).hasSum

theorem matrix_firstRowSum (i j : ℕ) :
    C0Matrix.matrix (firstRowSum (K := K)) i j = if i = 0 then 1 else 0 := by
  change (C0Dual.pairing (ones (K := K)) (C0Dual.coordinateVector j) •
    C0Matrix.coordinateVector 0) i = _
  rw [C0Dual.pairing_coordinateVector, ones_apply, one_smul]
  simp only [C0Matrix.coordinateVector_apply, eq_comm]

/--
Math Workspace anchor: #h-500f20892984ca73

Every positive cutoff keeps the entire output of the first-row sum operator. -/
theorem outputTruncation_firstRowSum (N : ℕ) (hN : 0 < N) :
    outputTruncation N (firstRowSum (K := K)) = firstRowSum := by
  apply ContinuousLinearMap.ext
  intro x
  apply ZeroAtInftyContinuousMap.ext
  intro i
  rw [outputTruncation_apply]
  by_cases hi : i = 0
  · subst i
    simp [hN]
  · have hzero : firstRowSum x i = 0 := by
      simp [firstRowSum_apply, Ne.symm hi]
    simp [hzero]

/--
Math Workspace anchor: #h-500f20892984ca73

The input error matrix has ones exactly in the omitted columns of row zero. -/
theorem matrix_firstRowSum_sub_inputTruncation (N i j : ℕ) :
    C0Matrix.matrix (firstRowSum (K := K) -
      firstRowSum.comp (C0Coordinates.coordinate_truncation N)) i j =
      if i = 0 ∧ N ≤ j then 1 else 0 := by
  change firstRowSum (K := K) (C0Matrix.coordinateVector j) i -
    firstRowSum (C0Coordinates.coordinate_truncation N (C0Matrix.coordinateVector j)) i = _
  rw [coordinate_truncation_coordinateVector]
  by_cases hj : j < N
  · rw [if_pos hj, sub_self]
    simp [not_le_of_gt hj]
  · rw [if_neg hj, map_zero]
    change C0Matrix.matrix (firstRowSum (K := K)) i j - 0 = _
    simp only [sub_zero, matrix_firstRowSum, Nat.le_of_not_gt hj, and_true]

/--
Math Workspace anchor: #h-500f20892984ca73

The input truncation error has norm one for every cutoff, including zero. -/
theorem norm_firstRowSum_sub_inputTruncation (N : ℕ) :
    ‖firstRowSum (K := K) - firstRowSum.comp (C0Coordinates.coordinate_truncation N)‖ = 1 := by
  rw [C0Matrix.norm_eq_entrySup]
  apply le_antisymm
  · refine ciSup_le fun ⟨i, j⟩ => ?_
    change ‖C0Matrix.matrix (firstRowSum (K := K) -
      firstRowSum.comp (C0Coordinates.coordinate_truncation N)) i j‖ ≤ 1
    rw [matrix_firstRowSum_sub_inputTruncation]
    split_ifs <;> simp
  · have h := le_ciSup (C0Matrix.matrix_entriesBounded (firstRowSum (K := K) -
      firstRowSum.comp (C0Coordinates.coordinate_truncation N))) (0, N)
    change ‖C0Matrix.matrix (firstRowSum (K := K) -
      firstRowSum.comp (C0Coordinates.coordinate_truncation N)) 0 N‖ ≤ _ at h
    have hindex : (0 : ℕ) = 0 ∧ N ≤ N := ⟨rfl, le_rfl⟩
    rw [matrix_firstRowSum_sub_inputTruncation, if_pos hindex, norm_one] at h
    exact h

/--
Math Workspace anchor: #h-d210975a76a42a30

Output truncation converges in operator norm exactly when the entries in the tail
rows tend to zero uniformly in the column index. -/
theorem tendsto_norm_sub_outputTruncation_iff_uniform_columns
    (T : RestrictedCoefficients K →L[K] RestrictedCoefficients K) :
    Tendsto (fun N => ‖T - outputTruncation N T‖) atTop (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
        ∀ i j : ℕ, N ≤ i → ‖C0Matrix.matrix T i j‖ < ε := by
  rw [Metric.tendsto_atTop (u := fun N => ‖T - outputTruncation N T‖)]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun i j hi => ?_⟩
    have hnonneg := (T - outputTruncation N T).opNorm_nonneg
    have herror : ‖T - outputTruncation N T‖ < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hN N le_rfl
    have hentry := le_ciSup (C0Matrix.matrix_entriesBounded (T - outputTruncation N T)) (i, j)
    change ‖C0Matrix.matrix (T - outputTruncation N T) i j‖ ≤
      C0Matrix.entrySup (C0Matrix.matrix (T - outputTruncation N T)) at hentry
    rw [← C0Matrix.norm_eq_entrySup, matrix_sub_outputTruncation, if_neg (not_lt_of_ge hi)] at hentry
    exact hentry.trans_lt herror
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have hnonneg := (T - outputTruncation n T).opNorm_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, norm_sub_outputTruncation_eq_tailEntrySup]
    letI : Nonempty (Set.Ici n) := ⟨⟨n, Set.mem_Ici.mpr le_rfl⟩⟩
    change (⨆ p : Set.Ici n × ℕ, ‖C0Matrix.matrix T p.1.val p.2‖) < ε
    refine (ciSup_le ?_).trans_lt (half_lt_self hε)
    rintro ⟨i, j⟩
    exact (hN i.val j (hn.trans (Set.mem_Ici.mp i.property))).le

end MathLibrary.NonarchimedeanGeometry.C0OperatorTails
