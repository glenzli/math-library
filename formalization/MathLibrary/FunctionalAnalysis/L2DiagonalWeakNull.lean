import MathLibrary.FunctionalAnalysis.WeakLimitEstimates
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology ENNReal BigOperators InnerProductSpace

namespace MathLibrary.FunctionalAnalysis
variable {𝕜 : Type*} [RCLike 𝕜]
local notation "ℓ₂" => lp (fun _ : ℕ => 𝕜) 2

theorem l2SquaredCoordinates_summable (x : ℓ₂) :
    Summable (fun j : ℕ => ‖x j‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

theorem l2Norm_sq_eq_tsum (x : ℓ₂) :
    ‖x‖ ^ 2 = ∑' j : ℕ, ‖x j‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x)

private theorem scalar_mul_sq_le (s u : 𝕜) (M : ℝ) (hM : ‖s‖ ≤ M) :
    ‖s * u‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg s) hM 2) (sq_nonneg _)

/-- The coordinatewise product belongs to actual square-summable sequence space. -/
def l2DiagonalValue (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M) (x : ℓ₂) : ℓ₂ := by
  refine ⟨fun j => s j * x j, memℓp_gen ?_⟩
  have h : Summable (fun j : ℕ => ‖s j * x j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => scalar_mul_sq_le _ _ _ (hs j))
      ((l2SquaredCoordinates_summable x).mul_left (M ^ 2))
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

theorem l2DiagonalValue_apply (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (x : ℓ₂) (j : ℕ) : l2DiagonalValue s M hs x j = s j * x j := rfl

theorem l2DiagonalValue_norm_le (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (x : ℓ₂) : ‖l2DiagonalValue s M hs x‖ ≤ M * ‖x‖ := by
  have hnonneg : 0 ≤ M := (norm_nonneg (s 0)).trans (hs 0)
  have hsq : ‖l2DiagonalValue s M hs x‖ ^ 2 ≤ (M*‖x‖)^2 := by
    rw [l2Norm_sq_eq_tsum, mul_pow, l2Norm_sq_eq_tsum x, ← tsum_mul_left]
    exact (l2SquaredCoordinates_summable (l2DiagonalValue s M hs x)).tsum_le_tsum
      (fun j => scalar_mul_sq_le _ _ _ (hs j)) ((l2SquaredCoordinates_summable x).mul_left (M ^ 2))
  have hab := sq_le_sq.mp hsq
  simpa only [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hnonneg (norm_nonneg x))] using hab

/-- The true bounded linear diagonal operator.
Math Workspace anchor: h-15439ee7cbeefd78 削弱高坐标 -/
def l2DiagonalOperator (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M) : ℓ₂ →L[𝕜] ℓ₂ :=
  ({
    toFun := l2DiagonalValue s M hs
    map_add' := by
      intro x y
      apply lp.ext
      funext j
      change s j * (x j + y j) = s j * x j + s j * y j
      exact mul_add _ _ _
    map_smul' := by
      intro c x
      apply lp.ext
      funext j
      change s j * (c * x j) = c * (s j * x j)
      ring
  } : ℓ₂ →ₗ[𝕜] ℓ₂).mkContinuous M (l2DiagonalValue_norm_le s M hs)

theorem l2DiagonalOperator_apply (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (x : ℓ₂) (j : ℕ) : l2DiagonalOperator s M hs x j = s j * x j := rfl

theorem l2DiagonalOperator_coordinateVector (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (n : ℕ) :
    l2DiagonalOperator s M hs (l2CoordinateVector n) = lp.single 2 n (s n) := by
  apply lp.ext
  funext j
  rw [l2DiagonalOperator_apply, l2CoordinateVector, lp.single_apply, lp.single_apply]
  by_cases h : j = n
  · subst j; simp
  · simp [Pi.single_eq_of_ne h]

/-- The explicit finite head plus uniformly small tail estimate, for any tail bound.
Math Workspace anchor: h-4936b1f4e3789a22 有限坐标和余项估计 -/
theorem l2DiagonalOperator_head_tail (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (x : ℓ₂) (N : ℕ) (d : ℝ) (hd : ∀ j, N ≤ j → ‖s j‖ ≤ d) :
    ‖l2DiagonalOperator s M hs x‖ ^ 2 ≤
      (∑ j ∈ Finset.range N, ‖s j * x j‖ ^ 2) + d^2 * ‖x‖^2 := by
  let y := l2DiagonalOperator s M hs x
  have hy := l2SquaredCoordinates_summable y
  have hx := l2SquaredCoordinates_summable x
  have hsumY := hy.sum_add_tsum_nat_add N
  have hsumX := hx.sum_add_tsum_nat_add N
  have htailY := (summable_nat_add_iff N).mpr hy
  have htailX := (summable_nat_add_iff N).mpr hx
  have htail : (∑' j : ℕ, ‖y (j+N)‖^2) ≤ d^2 * ∑' j : ℕ, ‖x (j+N)‖^2 := by
    rw [← tsum_mul_left]
    exact htailY.tsum_le_tsum (fun j => scalar_mul_sq_le _ _ d (hd _ (Nat.le_add_left N j)))
      (htailX.mul_left (d^2))
  have hxTail : (∑' j : ℕ, ‖x (j+N)‖^2) ≤ ‖x‖^2 := by
    rw [l2Norm_sq_eq_tsum x, ← hsumX]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  change ‖y‖ ^ 2 ≤ _
  rw [l2Norm_sq_eq_tsum y, ← hsumY]
  have hhead : (∑ j ∈ Finset.range N, ‖y j‖^2) =
      ∑ j ∈ Finset.range N, ‖s j * x j‖^2 := rfl
  rw [hhead]
  exact add_le_add le_rfl (htail.trans (mul_le_mul_of_nonneg_left hxTail (sq_nonneg _)))

/-- A fixed coordinate on l2 is a bounded linear readout. -/
def l2DiagonalCoord (j : ℕ) : ℓ₂ →L[𝕜] 𝕜 :=
  ({ toFun := fun x : ℓ₂ => x j,
     map_add' := by intro x y; rfl,
     map_smul' := by intro c x; rfl } : ℓ₂ →ₗ[𝕜] 𝕜).mkContinuous 1 (fun x => by
        simpa only [one_mul] using lp.norm_apply_le_norm (p := 2) (by norm_num) x j)

/-- Direct finite-coordinate and tail proof of weak-null to strong-null.
Math Workspace anchor: h-4936b1f4e3789a22 有限坐标和余项估计 -/
theorem l2DiagonalOperator_weakNull_to_normNull (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (hs0 : Tendsto s atTop (𝓝 0)) (u : ℕ → ℓ₂)
    (hu : Tendsto (fun n => toWeakSpace 𝕜 ℓ₂ (u n)) atTop (𝓝 (toWeakSpace 𝕜 ℓ₂ 0))) :
    Tendsto (fun n => l2DiagonalOperator s M hs (u n)) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := weakSeq_bddAbove_norm u 0 hu
  have hbound (n : ℕ) : ‖u n‖ ≤ R := hR (Set.mem_range_self n)
  have hR0 : 0 ≤ R := (norm_nonneg (u 0)).trans (hbound 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  let d := ε / (2*(R+1))
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hdR : d * R ≤ ε / 2 := by
    have he : d * (R+1) = ε/2 := by dsimp [d]; field_simp
    nlinarith
  have hdR2 : d^2 * R^2 ≤ ε^2/4 := by
    have h := pow_le_pow_left₀ (mul_nonneg hdpos.le hR0) hdR 2
    rw [mul_pow] at h
    nlinarith
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hs0 d hdpos
  have htail (j : ℕ) (hj : N ≤ j) : ‖s j‖ ≤ d := by
    simpa only [dist_zero_right] using (hN j hj).le
  have hcoord (j : ℕ) : Tendsto (fun n => u n j) atTop (𝓝 (0 : 𝕜)) := by
    have h := (weakSeq_iff_dual (𝕜 := 𝕜) _ _).mp hu (l2DiagonalCoord j)
    change Tendsto (fun n => u n j) atTop (𝓝 (0 : 𝕜)) at h
    exact h
  have hhead : Tendsto (fun n => ∑ j ∈ Finset.range N, ‖s j * u n j‖^2)
      atTop (𝓝 0) := by
    have h := tendsto_finset_sum (Finset.range N) (fun j _ =>
      (((tendsto_const_nhds (x := s j)).mul (hcoord j)).norm).pow 2)
    simpa using h
  obtain ⟨L,hL⟩ := Metric.tendsto_atTop.mp hhead (ε^2/2) (by positivity)
  refine ⟨L, fun n hn => ?_⟩
  have hH : (∑ j ∈ Finset.range N, ‖s j * u n j‖^2) < ε^2/2 := by
    have h := hL n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    exact h
  have hT := l2DiagonalOperator_head_tail s M hs (u n) N d htail
  have hB : d^2 * ‖u n‖^2 ≤ d^2*R^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbound n) 2) (sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg (l2DiagonalOperator s M hs (u n))]

/-- Necessity tests the actual weakly null coordinate sequence.
Math Workspace anchor: h-15439ee7cbeefd78 削弱高坐标 -/
theorem l2DiagonalOperator_weakNull_iff (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M) :
    (∀ u : ℕ → ℓ₂, Tendsto (fun n => toWeakSpace 𝕜 ℓ₂ (u n)) atTop (𝓝 (toWeakSpace 𝕜 ℓ₂ 0)) →
      Tendsto (fun n => l2DiagonalOperator s M hs (u n)) atTop (𝓝 0)) ↔ Tendsto s atTop (𝓝 0) := by
  constructor
  · intro h
    have hu := h l2CoordinateVector l2CoordinateVector_weak_not_strong.1
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hnorm (n : ℕ) : ‖l2DiagonalOperator s M hs (l2CoordinateVector n)‖ = ‖s n‖ := by
      rw [l2DiagonalOperator_coordinateVector, lp.norm_single (by norm_num)]
    simpa only [hnorm, norm_zero] using hu.norm
  · intro hs0 u hu
    exact l2DiagonalOperator_weakNull_to_normNull s M hs hs0 u hu

end MathLibrary.FunctionalAnalysis
