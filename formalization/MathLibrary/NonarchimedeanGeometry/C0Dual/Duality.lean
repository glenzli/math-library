import MathLibrary.NonarchimedeanGeometry.RestrictedSeries
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The continuous dual of the nonarchimedean null sequence space

The two actual spaces are bounded continuous sequences and the continuous
linear dual of null sequences. The textbook's coordinate j corresponds to
Lean's natural number j − 1.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.C0Dual

universe u

variable {K : Type u} [NontriviallyNormedField K]

/-- The null sequence with a single unit coordinate. -/
noncomputable def coordinateVector (j : ℕ) : RestrictedCoefficients K :=
  RestrictedCoefficients.ofPolynomial (Polynomial.monomial j 1)

@[simp] theorem coordinateVector_apply (j i : ℕ) :
    coordinateVector (K := K) j i = if j = i then 1 else 0 := by
  rw [coordinateVector, RestrictedCoefficients.ofPolynomial_apply, Polynomial.coeff_monomial]

theorem norm_coordinateVector (j : ℕ) : ‖coordinateVector (K := K) j‖ = 1 := by
  apply le_antisymm
  · exact (RestrictedCoefficients.norm_le_iff _ zero_le_one).2 (fun i => by
      rw [coordinateVector_apply]
      split <;> simp)
  · simpa [coordinateVector_apply] using
      (coordinateVector (K := K) j).norm_apply_le_norm j

variable [IsUltrametricDist K] [CompleteSpace K]

/-- A bounded coefficient sequence paired with a null input gives an unconditionally summable series. -/
theorem summable_pairing (a : BoundedContinuousFunction ℕ K) (x : RestrictedCoefficients K) :
    Summable (fun n => a n * x n) := by
  letI := IsUltrametricDist.nonarchimedeanAddGroup (M := K)
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  have hzero : Tendsto (fun i => ‖a‖ * ‖x i‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using x.tendsto_zero.norm.const_mul ‖a‖
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hzero
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm i) (norm_nonneg _)

omit [CompleteSpace K] in
private theorem norm_pairing_le (a : BoundedContinuousFunction ℕ K) (x : RestrictedCoefficients K) :
    ‖∑' n, a n * x n‖ ≤ ‖a‖ * ‖x‖ :=
  (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun n => by
    rw [norm_mul]
    exact mul_le_mul (a.norm_coe_le_norm n) (x.norm_apply_le_norm n)
      (norm_nonneg _) (norm_nonneg _))

/-- The functional represented by a bounded sequence via its actual infinite-sum pairing. -/
noncomputable def pairing (a : BoundedContinuousFunction ℕ K) : RestrictedCoefficients K →L[K] K :=
  (show RestrictedCoefficients K →ₗ[K] K from
    { toFun := fun x => ∑' n, a n * x n
      map_add' := fun x y => by
        simp only [ZeroAtInftyContinuousMap.add_apply, mul_add]
        exact (summable_pairing a x).tsum_add (summable_pairing a y)
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (a _) c, tsum_mul_left] }).mkContinuous ‖a‖ (norm_pairing_le a)

@[simp] theorem pairing_apply (a : BoundedContinuousFunction ℕ K) (x : RestrictedCoefficients K) :
    pairing a x = ∑' n, a n * x n := rfl

theorem pairing_coordinateVector (a : BoundedContinuousFunction ℕ K) (j : ℕ) :
    pairing a (coordinateVector j) = a j := by
  rw [pairing_apply, tsum_eq_single j]
  · simp
  · intro i hi
    simp [coordinateVector_apply, Ne.symm hi]

private theorem norm_pairing (a : BoundedContinuousFunction ℕ K) : ‖pairing a‖ = ‖a‖ := by
  apply le_antisymm
  · exact (pairing a).opNorm_le_bound (norm_nonneg a) (norm_pairing_le a)
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg (pairing a))).2
    intro i
    simpa only [pairing_coordinateVector, norm_coordinateVector, mul_one] using
      (pairing a).le_opNorm (coordinateVector i)

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- The coefficients of a continuous linear functional are its values on the coordinate vectors. -/
noncomputable def coefficientSequence (F : RestrictedCoefficients K →L[K] K) : BoundedContinuousFunction ℕ K :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun i => F (coordinateVector i))
    continuous_of_discreteTopology ‖F‖ (fun i => by
      simpa only [norm_coordinateVector, mul_one] using F.le_opNorm (coordinateVector i))

omit [IsUltrametricDist K] [CompleteSpace K] in
@[simp] theorem coefficientSequence_apply (F : RestrictedCoefficients K →L[K] K) (i : ℕ) :
    coefficientSequence F i = F (coordinateVector i) := rfl

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem coordinate_sum_apply (s : Finset ℕ) (f : ℕ → RestrictedCoefficients K) (i : ℕ) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih => simp [Finset.sum_insert, hjs, ZeroAtInftyContinuousMap.add_apply, ih]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem trunc_coefficients_eq_sum (x : RestrictedCoefficients K) (n : ℕ) :
    RestrictedCoefficients.ofPolynomial (x.truncPolynomial n) =
      ∑ j ∈ Finset.range (n + 1), x j • coordinateVector j := by
  apply ZeroAtInftyContinuousMap.ext
  intro i
  rw [coordinate_sum_apply, RestrictedCoefficients.ofPolynomial_apply,
    RestrictedCoefficients.truncPolynomial, PowerSeries.coeff_trunc]
  simp only [RestrictedCoefficients.coeff_toPowerSeries, ZeroAtInftyContinuousMap.smul_apply,
    coordinateVector_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range]

private theorem pairing_coefficientSequence (F : RestrictedCoefficients K →L[K] K) :
    pairing (coefficientSequence F) = F := by
  apply ContinuousLinearMap.ext
  intro x
  have hF := F.continuous.continuousAt.tendsto.comp x.tendsto_polynomial_truncations
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    refine tendsto_atTop.2 (fun k => (eventually_ge_atTop k).mono (fun n hn => ?_))
    exact hn.trans (Nat.le_succ n)
  have hs := (summable_pairing (coefficientSequence F) x).hasSum.tendsto_sum_nat.comp hshift
  have heq : (fun n => F (RestrictedCoefficients.ofPolynomial (x.truncPolynomial n))) =
      (fun n => ∑ i ∈ Finset.range (n + 1), coefficientSequence F i * x i) := by
    funext n
    rw [trunc_coefficients_eq_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [smul_eq_mul, mul_comm]
  change Tendsto (fun n => F (RestrictedCoefficients.ofPolynomial (x.truncPolynomial n))) atTop
    (𝓝 (F x)) at hF
  rw [heq] at hF
  exact tendsto_nhds_unique hs hF

private noncomputable def isometricPairing :
    (BoundedContinuousFunction ℕ K) →ₗᵢ[K] (RestrictedCoefficients K →L[K] K) where
  toFun := pairing
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [pairing_apply, ContinuousLinearMap.add_apply, BoundedContinuousFunction.add_apply, add_mul]
    exact (summable_pairing a x).tsum_add (summable_pairing b x)
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [pairing_apply, RingHom.id_apply, ContinuousLinearMap.smul_apply,
      BoundedContinuousFunction.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  norm_map' := norm_pairing

/--
Math Workspace anchor: #h-560cfb999754bc92

The bounded coefficient sequences are linearly isometric to the continuous
dual of the null sequence space under the infinite-sum pairing.
-/
noncomputable def c0DualEquiv :
    (BoundedContinuousFunction ℕ K) ≃ₗᵢ[K] (RestrictedCoefficients K →L[K] K) :=
  LinearIsometryEquiv.ofSurjective isometricPairing
    (fun F => ⟨coefficientSequence F, pairing_coefficientSequence F⟩)

@[simp] theorem c0DualEquiv_apply (a : BoundedContinuousFunction ℕ K) (x : RestrictedCoefficients K) :
    (c0DualEquiv (K := K)) a x = ∑' n, a n * x n := rfl

/--
Math Workspace anchor: #h-560cfb999754bc92

The inverse of the isometric duality reads off the values on the unit
coordinate vectors.
-/
theorem c0DualEquiv_symm_apply (F : RestrictedCoefficients K →L[K] K) (j : ℕ) :
    (c0DualEquiv (K := K)).symm F j = F (coordinateVector j) := by
  have h := DFunLike.congr_fun ((c0DualEquiv (K := K)).apply_symm_apply F) (coordinateVector j)
  change pairing ((c0DualEquiv (K := K)).symm F) (coordinateVector j) = F (coordinateVector j) at h
  rwa [pairing_coordinateVector] at h

end MathLibrary.NonarchimedeanGeometry.C0Dual
