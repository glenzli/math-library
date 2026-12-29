import MathLibrary.GeometricMeasureTheory.CompactFrostman.DyadicApproximationMeasures

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

private theorem exists_dyadic_side_near_radius {L r : ℝ} (hr : 0 < r) (hInside : r ≤ L) :
    ∃ j : ℕ, r ≤ L*(2⁻¹ : ℝ)^j ∧ L*(2⁻¹ : ℝ)^j < 2*r := by
  classical
  let δ (n : ℕ) := L*(2⁻¹ : ℝ)^n
  have hTend : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul L
  have hSmall : ∃ n, δ n < r := (hTend.eventually (Iio_mem_nhds hr)).exists
  let n := Nat.find hSmall
  have hnSmall : δ n < r := Nat.find_spec hSmall
  have hnPos : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hZero
    exact (show L < r by simpa [δ,hZero] using hnSmall).not_ge hInside
  have hLower : r ≤ δ (n-1) :=
    le_of_not_gt (Nat.find_min hSmall (Nat.sub_lt hnPos (by decide)))
  have hDouble : δ (n-1) = 2*δ n := by
    have hStep : n = n-1+1 := by omega
    rw [show δ n = δ (n-1+1) from congrArg δ hStep]
    simp only [δ,pow_succ]
    ring
  exact ⟨n-1,hLower,hDouble.trans_lt (mul_lt_mul_of_pos_left hnSmall (by norm_num))⟩

/-- Finite-depth realizations of a fixed root mass obey the desired
closed-ball bound at every fixed positive radius at all sufficiently
large depths.

Math Workspace anchor: h-4d74a853257db385
-/
theorem exists_approximate_dyadic_measures {d : ℕ} {s : ℝ} (hs : 0 < s)
    (q : DyadicEuclideanCube d) {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ q.cell)
    {M : ℝ} (hM : 0 ≤ M)
    (hCapacity : ∀ N, M ≤ (DyadicEuclideanCube.partition s).capacity E N q) :
    ∃ μ : ℕ → Measure E, (∀ N, μ N univ = ENNReal.ofReal M) ∧
      ∀ x r, 0 < r → ∀ᶠ N in atTop,
        μ N (Subtype.val ⁻¹' closedBall x r) ≤ ENNReal.ofReal (((5 : ℝ)^d*(2 : ℝ)^s)*r^s) := by
  choose μ hMass hCells using fun N =>
    exists_dyadic_measure_at_depth s q E N hM (hCapacity N)
  refine ⟨μ,hMass,?_⟩
  intro x r hr
  by_cases hInside : r ≤ q.side
  · obtain ⟨j,hL,hU⟩ := exists_dyadic_side_near_radius hr hInside
    filter_upwards [eventually_ge_atTop j] with N hN
    refine (dyadic_measure_closedBall_bound_at_level s q hE (μ N) hN x hL (hCells N)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hPow3 : (3 : ℝ)^d ≤ (5 : ℝ)^d :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hPow2 : 0 ≤ (2 : ℝ)^s := Real.rpow_nonneg (by norm_num) _
    have hPowR : 0 ≤ r^s := Real.rpow_nonneg hr.le _
    calc
      _ ≤ (3 : ℝ)^d*(2*r)^s := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg q.side_pos.le (pow_nonneg (by norm_num) _)) hU.le hs.le) (by positivity)
      _ = ((3 : ℝ)^d*(2 : ℝ)^s)*r^s := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow3 hPow2) hPowR
  · have hMUpper : M ≤ q.side^s := by
      refine (hCapacity 0).trans ?_
      rw [FinitePartition.capacity]
      split
      · exact le_rfl
      · exact Real.rpow_nonneg q.side_pos.le _
    have hFactor : 1 ≤ (5 : ℝ)^d*(2 : ℝ)^s :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (Real.one_le_rpow (by norm_num) hs.le)
    exact Eventually.of_forall fun N => calc
      _ ≤ μ N univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal M := hMass N
      _ ≤ ENNReal.ofReal (r^s) := ENNReal.ofReal_le_ofReal
        (hMUpper.trans (Real.rpow_le_rpow q.side_pos.le (le_of_not_ge hInside) hs.le))
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (Real.rpow_nonneg hr.le _) hFactor)

end MathLibrary.GeometricMeasureTheory
