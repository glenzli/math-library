import MathLibrary.FunctionalAnalysis.CompactWeakConvergence
import MathLibrary.FunctionalAnalysis.L2DiagonalWeakNull

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology ENNReal BigOperators
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "ℓ₂" => lp (fun _ : ℕ => 𝕜) 2

/-- Zero-based indices: the first N coordinates are exactly j < N,
so the remaining source one-based indices j > N correspond to j ≥ N. -/
def l2DiagonalHead (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M) (N : ℕ) :
    ℓ₂ →L[𝕜] ℓ₂ :=
  l2DiagonalOperator (fun j => if j < N then s j else 0) M
    (fun j => by
      by_cases hj : j < N
      · simpa [hj] using hs j
      · simpa [hj] using (norm_nonneg (s 0)).trans (hs 0))

theorem l2DiagonalHead_apply (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (N : ℕ) (x : ℓ₂) (j : ℕ) :
    l2DiagonalHead s M hs N x j = if j < N then s j*x j else 0 := by
  unfold l2DiagonalHead
  rw [l2DiagonalOperator_apply]
  split <;> simp_all

theorem l2DiagonalHead_finiteRank (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M) (N : ℕ) :
    FiniteDimensional 𝕜 (LinearMap.range (l2DiagonalHead s M hs N).toLinearMap) := by
  classical
  let S : Finset ℓ₂ := (Finset.range N).image (l2CoordinateVector (𝕜 := 𝕜))
  let V := Submodule.span 𝕜 (S : Set ℓ₂)
  letI : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 S.finite_toSet
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  rintro _ ⟨x,rfl⟩
  change l2DiagonalHead s M hs N x ∈ V
  have he : l2DiagonalHead s M hs N x =
      ∑ j ∈ Finset.range N, lp.single 2 j (s j * x j) := by
    apply lp.ext
    funext j
    rw [l2DiagonalHead_apply]
    simp only [lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single,
      Finset.mem_range]
  rw [he]
  apply Submodule.sum_mem V
  intro j hj
  have hv : l2CoordinateVector (𝕜 := 𝕜) j ∈ V :=
    Submodule.subset_span (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  have hsc : (s j * x j) • l2CoordinateVector (𝕜 := 𝕜) j =
      lp.single 2 j (s j * x j) := by
    rw [l2CoordinateVector, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [← hsc]
  exact V.smul_mem _ hv

/-- The genuine tail supremum over all remaining infinitely many coordinates. -/
def l2DiagonalTailSup (s : ℕ → 𝕜) (N : ℕ) : ℝ :=
  sSup (range fun j : ℕ => ‖s (j+N)‖)

theorem l2DiagonalTail_bdd (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M) (N : ℕ) :
    BddAbove (range fun j : ℕ => ‖s (j+N)‖) := ⟨M,by rintro _ ⟨j,rfl⟩; exact hs _⟩

theorem l2DiagonalTail_le_sup (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (N j : ℕ) (hj : N ≤ j) : ‖s j‖ ≤ l2DiagonalTailSup s N := by
  apply le_csSup (l2DiagonalTail_bdd s M hs N)
  exact ⟨j-N,by change ‖s (j-N+N)‖ = ‖s j‖; rw [Nat.sub_add_cancel hj]⟩

theorem l2DiagonalTail_nonneg (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M) (N : ℕ) :
    0 ≤ l2DiagonalTailSup s N :=
  (norm_nonneg (s N)).trans (l2DiagonalTail_le_sup s M hs N N le_rfl)

def l2DiagonalTail (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M) (N : ℕ) :
    ℓ₂ →L[𝕜] ℓ₂ :=
  l2DiagonalOperator (fun j => if j < N then 0 else s j) (l2DiagonalTailSup s N)
    (fun j => by
      by_cases hj : j < N
      · simpa [hj] using l2DiagonalTail_nonneg s M hs N
      · simpa [hj] using l2DiagonalTail_le_sup s M hs N j (Nat.le_of_not_gt hj))

theorem l2Diagonal_sub_head (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M) (N : ℕ) :
    l2DiagonalOperator s M hs - l2DiagonalHead s M hs N = l2DiagonalTail s M hs N := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change l2DiagonalOperator s M hs x j - l2DiagonalHead s M hs N x j =
    l2DiagonalTail s M hs N x j
  rw [l2DiagonalOperator_apply,l2DiagonalHead_apply,l2DiagonalTail,l2DiagonalOperator_apply]
  split <;> simp_all

/-- Formula (12.1): exact norm of the actual entire tail, not a maximum
or finite surrogate.
Math Workspace anchor: h-a09ea473c93b7eb2 数列对角算子的判据 -/
theorem l2Diagonal_tail_norm (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M) (N : ℕ) :
    ‖l2DiagonalOperator s M hs - l2DiagonalHead s M hs N‖ = l2DiagonalTailSup s N := by
  rw [l2Diagonal_sub_head]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (l2DiagonalTail_nonneg s M hs N)
    intro x
    apply l2DiagonalValue_norm_le
    intro j
    by_cases hj : j < N
    · simpa [hj] using l2DiagonalTail_nonneg s M hs N
    · simpa [hj] using l2DiagonalTail_le_sup s M hs N j (Nat.le_of_not_gt hj)
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨k,rfl⟩
    let j := k+N
    have hj : N ≤ j := Nat.le_add_left N k
    have h := (l2DiagonalTail s M hs N).le_opNorm (l2CoordinateVector (𝕜 := 𝕜) j)
    rw [l2CoordinateVector_norm,mul_one] at h
    unfold l2DiagonalTail at h
    rw [l2DiagonalOperator_coordinateVector,if_neg (Nat.not_lt.mpr hj),lp.norm_single (by norm_num)] at h
    exact h

theorem l2Diagonal_tail_sup_tendsto (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (h : Tendsto s atTop (𝓝 0)) :
    Tendsto (l2DiagonalTailSup s) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h (ε/2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (l2DiagonalTail_nonneg s M hs n)]
  have hsup : l2DiagonalTailSup s n ≤ ε/2 := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨j,rfl⟩
    have hh := hN (j+n) (hn.trans (Nat.le_add_left n j))
    simpa only [dist_zero_right] using hh.le
  linarith

/-- Actual compactness iff the diagonal tends to zero.
Math Workspace anchor: h-a09ea473c93b7eb2 数列对角算子的判据 -/
theorem l2Diagonal_isCompact_iff (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M) :
    IsCompactOperator (l2DiagonalOperator s M hs) ↔ Tendsto s atTop (𝓝 0) := by
  constructor
  · intro h
    apply (l2DiagonalOperator_weakNull_iff s M hs).mp
    intro u hu
    have hc := compactOperator_completelyContinuous (l2DiagonalOperator s M hs) h u 0 hu
    simpa only [map_zero] using hc
  · intro h
    apply (compactOperator_normLimit (l2DiagonalOperator s M hs)
      (l2DiagonalHead s M hs) ?_).2 (l2DiagonalHead_finiteRank s M hs)
    have ht := l2Diagonal_tail_sup_tendsto s M hs h
    exact ht.congr (fun n => by rw [norm_sub_rev,l2Diagonal_tail_norm])

end MathLibrary.FunctionalAnalysis
