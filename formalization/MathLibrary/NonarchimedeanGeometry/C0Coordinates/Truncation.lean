import MathLibrary.NonarchimedeanGeometry.C0Dual.Duality

/-!
# Coordinate truncations in the null sequence space

The textbook's coordinate `n` is Lean's coordinate `n - 1`. Thus keeping its
first `N` coordinates means keeping the Lean indices less than `N`.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.C0Coordinates

universe u

variable {K : Type u} [NontriviallyNormedField K]

private noncomputable def cutoff (N : ℕ) (x : RestrictedCoefficients K) :
    RestrictedCoefficients K :=
  RestrictedCoefficients.ofPolynomial (x.toPowerSeries.trunc N)

private theorem cutoff_apply (N j : ℕ) (x : RestrictedCoefficients K) :
    cutoff N x j = if j < N then x j else 0 := by
  rw [cutoff, RestrictedCoefficients.ofPolynomial_apply, PowerSeries.coeff_trunc,
    RestrictedCoefficients.coeff_toPowerSeries]

private theorem norm_cutoff_le (N : ℕ) (x : RestrictedCoefficients K) :
    ‖cutoff N x‖ ≤ ‖x‖ := by
  apply (RestrictedCoefficients.norm_le_iff _ (norm_nonneg x)).2
  intro j
  rw [cutoff_apply]
  split_ifs
  · exact x.norm_apply_le_norm j
  · simpa only [norm_zero] using norm_nonneg x

/--
Math Workspace anchor: #h-bc0e3f83e81da1cf

The continuous linear map retaining the first `N` coordinates of a null sequence.
-/
noncomputable def coordinate_truncation (N : ℕ) :
    RestrictedCoefficients K →L[K] RestrictedCoefficients K :=
  (show RestrictedCoefficients K →ₗ[K] RestrictedCoefficients K from
    { toFun := cutoff N
      map_add' := fun x y => by
        apply ZeroAtInftyContinuousMap.ext
        intro j
        simp only [cutoff_apply, ZeroAtInftyContinuousMap.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x => by
        apply ZeroAtInftyContinuousMap.ext
        intro j
        simp only [cutoff_apply, ZeroAtInftyContinuousMap.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }).mkContinuous 1 (fun x => by
    simpa only [one_mul] using norm_cutoff_le N x)

@[simp] theorem coordinate_truncation_apply (N j : ℕ) (x : RestrictedCoefficients K) :
    coordinate_truncation N x j = if j < N then x j else 0 :=
  cutoff_apply N j x

/-- Coordinate truncation does not increase the supremum norm. -/
theorem norm_coordinate_truncation_le (N : ℕ) (x : RestrictedCoefficients K) :
    ‖coordinate_truncation N x‖ ≤ ‖x‖ :=
  norm_cutoff_le N x

/-- Truncation to no coordinates gives the zero vector. -/
@[simp] theorem coordinate_truncation_zero (x : RestrictedCoefficients K) :
    coordinate_truncation 0 x = 0 := by
  apply ZeroAtInftyContinuousMap.ext
  intro j
  simp

/--
Math Workspace anchor: #h-bc0e3f83e81da1cf

The truncated vector is the finite linear combination of the actual unit coordinate vectors.
-/
theorem coordinate_truncation_eq_sum (N : ℕ) (x : RestrictedCoefficients K) :
    coordinate_truncation N x = ∑ j ∈ Finset.range N, x j • C0Dual.coordinateVector j := by
  apply ZeroAtInftyContinuousMap.ext
  intro n
  let ev : RestrictedCoefficients K →+ K :=
    { toFun := fun y => y n
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change coordinate_truncation N x n = ev (∑ j ∈ Finset.range N, x j • C0Dual.coordinateVector j)
  rw [map_sum]
  change coordinate_truncation N x n = ∑ j ∈ Finset.range N, (x j • C0Dual.coordinateVector j) n
  simp only [coordinate_truncation_apply, ZeroAtInftyContinuousMap.smul_apply,
    C0Dual.coordinateVector_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range]

/--
Math Workspace anchor: #h-bc0e3f83e81da1cf

The supremum norm of the truncation error is exactly the supremum over the omitted coordinates.
-/
theorem norm_sub_coordinate_truncation_eq_iSup (N : ℕ) (x : RestrictedCoefficients K) :
    ‖x - coordinate_truncation N x‖ = ⨆ j : Set.Ici N, ‖x (j : ℕ)‖ := by
  letI : Nonempty (Set.Ici N) := ⟨⟨N, Set.mem_Ici.mpr le_rfl⟩⟩
  have hbounded : BddAbove (Set.range fun j : Set.Ici N => ‖x (j : ℕ)‖) := by
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact x.norm_apply_le_norm j
  have hnonneg : 0 ≤ ⨆ j : Set.Ici N, ‖x (j : ℕ)‖ :=
    (norm_nonneg (x N)).trans (le_ciSup hbounded ⟨N, Set.mem_Ici.mpr le_rfl⟩)
  apply le_antisymm
  · apply (RestrictedCoefficients.norm_le_iff _ hnonneg).2
    intro j
    by_cases hj : j < N
    · simpa [ZeroAtInftyContinuousMap.sub_apply, coordinate_truncation_apply, hj] using hnonneg
    · simpa [ZeroAtInftyContinuousMap.sub_apply, coordinate_truncation_apply, hj] using
        le_ciSup hbounded (⟨j, Nat.le_of_not_gt hj⟩ : Set.Ici N)
  · apply ciSup_le
    intro j
    have hj : N ≤ (j : ℕ) := Set.mem_Ici.mp j.property
    simpa [ZeroAtInftyContinuousMap.sub_apply, coordinate_truncation_apply, not_lt_of_ge hj]
      using (x - coordinate_truncation N x).norm_apply_le_norm j

/--
Math Workspace anchor: #h-bc0e3f83e81da1cf

The norm of the error tends to zero as the cutoff increases.
-/
theorem tendsto_norm_sub_coordinate_truncation (x : RestrictedCoefficients K) :
    Tendsto (fun N => ‖x - coordinate_truncation N x‖) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp x.tendsto_zero (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_coordinate_truncation_eq_iSup]
  letI : Nonempty (Set.Ici n) := ⟨⟨n, Set.mem_Ici.mpr le_rfl⟩⟩
  refine (ciSup_le ?_).trans_lt (half_lt_self hε)
  intro j
  simpa only [dist_zero_right] using (hN j (hn.trans (Set.mem_Ici.mp j.property))).le

/--
Math Workspace anchor: #h-bc0e3f83e81da1cf

The coordinate partial sums converge in the supremum norm to the original null sequence.
-/
theorem tendsto_coordinate_truncation (x : RestrictedCoefficients K) :
    Tendsto (fun N => coordinate_truncation N x) atTop (𝓝 x) := by
  have hdist : (fun N => dist (coordinate_truncation N x) x) =
      fun N => ‖x - coordinate_truncation N x‖ := by
    funext N
    rw [dist_comm, dist_eq_norm]
  rw [tendsto_iff_dist_tendsto_zero, hdist]
  exact tendsto_norm_sub_coordinate_truncation x

/-- Each truncation has finite coordinate support. -/
theorem support_coordinate_truncation_finite (N : ℕ) (x : RestrictedCoefficients K) :
    (Function.support (fun j => coordinate_truncation N x j)).Finite := by
  refine (Finset.range N).finite_toSet.subset ?_
  intro j hj
  by_contra h
  have hn : ¬ j < N := by simpa only [Finset.mem_coe, Finset.mem_range] using h
  exact hj (by simp [coordinate_truncation_apply, hn])

/--
Math Workspace anchor: #h-bc0e3f83e81da1cf

The set of null sequences with finite coordinate support is dense in the actual null sequence space.
-/
theorem dense_finitely_supported :
    Dense {x : RestrictedCoefficients K | (Function.support (fun j => x j)).Finite} := by
  intro x
  apply mem_closure_of_tendsto (tendsto_coordinate_truncation x)
  exact Eventually.of_forall (fun N => support_coordinate_truncation_finite N x)

section Ultrametric

variable [IsUltrametricDist K]

theorem boundedSequences_isUltrametric : IsUltrametricDist (BoundedContinuousFunction ℕ K) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => by
    apply (BoundedContinuousFunction.norm_le ((norm_nonneg x).trans (le_max_left _ _))).2
    intro n
    change ‖x n + y n‖ ≤ max ‖x‖ ‖y‖
    exact (IsUltrametricDist.isNonarchimedean_norm (x n) (y n)).trans
      (max_le_max (x.norm_coe_le_norm n) (y.norm_coe_le_norm n))

theorem nullSequences_isUltrametric : IsUltrametricDist (RestrictedCoefficients K) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => by
    letI : IsUltrametricDist (BoundedContinuousFunction ℕ K) := boundedSequences_isUltrametric
    simpa only [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
      (IsUltrametricDist.isNonarchimedean_norm x.toBCF y.toBCF)

end Ultrametric

end MathLibrary.NonarchimedeanGeometry.C0Coordinates
