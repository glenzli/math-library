import MathLibrary.FunctionalAnalysis.WeakSequences
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

noncomputable section
open Filter Set
open scoped Topology ENNReal

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "ℓ₁" => lp (fun _ : ℕ => 𝕜) 1

/-- The actual real or complex absolutely summable sequence space with its original
sum norm is complete, directly reusing Mathlib's `lp` construction.
Math Workspace anchor: h-4f07b1365ac43bdd 换一个范数，有界序列可能抽不出弱收敛子列 -/
theorem l1Sequences_complete_norm :
    CompleteSpace ℓ₁ ∧ ∀ x : ℓ₁, ‖x‖ = ∑' n : ℕ, ‖x n‖ := by
  refine ⟨inferInstance, fun x => ?_⟩
  simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
    (lp.norm_eq_tsum_rpow (p := 1) (by simp) x)

theorem l1Sequences_summable_norm (x : ℓ₁) : Summable (fun n : ℕ => ‖x n‖) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    (lp.memℓp x).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)

def l1CoordinateVector (n : ℕ) : ℓ₁ := lp.single 1 n (1 : 𝕜)

theorem l1CoordinateVector_norm (n : ℕ) : ‖l1CoordinateVector (𝕜 := 𝕜) n‖ = 1 := by
  rw [l1CoordinateVector, lp.norm_single (by norm_num), norm_one]

/-- The j-th coordinate is a continuous linear functional on the whole sequence space. -/
def l1CoordinateReadout (j : ℕ) : ℓ₁ →L[𝕜] 𝕜 :=
  ({
    toFun := fun x : ℓ₁ => x j
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl
  } : ℓ₁ →ₗ[𝕜] 𝕜).mkContinuous 1 (fun x => by
    simpa only [one_mul] using lp.norm_apply_le_norm (p := 1) one_ne_zero x j)

theorem l1CoordinateReadout_apply (x : ℓ₁) (j : ℕ) :
    l1CoordinateReadout j x = x j := rfl

/-- The actual sum of all coordinates, with a uniform bound from absolute convergence.
Math Workspace anchor: h-71bd2f0ddc2ecb3a 固定和泛函排除任何弱收敛子列 -/
def l1SumReadout : ℓ₁ →L[𝕜] 𝕜 :=
  ({
    toFun := fun x : ℓ₁ => ∑' j : ℕ, x j
    map_add' := by
      intro x y
      change (∑' j : ℕ, (x + y) j) = (∑' j : ℕ, x j) + ∑' j : ℕ, y j
      simp only [lp.coeFn_add, Pi.add_apply]
      exact (l1Sequences_summable_norm x).of_norm.tsum_add (l1Sequences_summable_norm y).of_norm
    map_smul' := by
      intro c x
      change (∑' j : ℕ, (c • x) j) = c * ∑' j : ℕ, x j
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, tsum_mul_left]
  } : ℓ₁ →ₗ[𝕜] 𝕜).mkContinuous 1 (fun x => by
    change ‖∑' j : ℕ, x j‖ ≤ 1 * ‖x‖
    rw [one_mul, l1Sequences_complete_norm.2 x]
    exact norm_tsum_le_tsum_norm (l1Sequences_summable_norm x))

theorem l1SumReadout_apply (x : ℓ₁) : l1SumReadout x = ∑' j : ℕ, x j := rfl

theorem l1SumReadout_coordinateVector (n : ℕ) :
    l1SumReadout (l1CoordinateVector (𝕜 := 𝕜) n) = 1 := by
  rw [l1SumReadout_apply, l1CoordinateVector, tsum_eq_single n]
  · exact lp.single_apply_self _ _ _
  · intro j hj
    exact lp.single_apply_ne _ _ _ hj

/-- Every strictly increasing coordinate subsequence reads zero eventually at any fixed coordinate. -/
theorem l1CoordinateReadout_subseq_tendsto_zero (φ : ℕ → ℕ) (hφ : StrictMono φ) (j : ℕ) :
    Tendsto (fun n => l1CoordinateReadout (𝕜 := 𝕜) j (l1CoordinateVector (φ n))) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop j] with n hn
  symm
  rw [l1CoordinateReadout_apply, l1CoordinateVector, lp.single_apply_ne _ _ _ hn.ne]

/-- For every strictly increasing subsequence, all fixed coordinate readings force
any possible weak limit to be zero, but the single bounded sum reading stays one.
Math Workspace anchor: h-4f07b1365ac43bdd 换一个范数，有界序列可能抽不出弱收敛子列
Math Workspace anchor: h-71bd2f0ddc2ecb3a 固定和泛函排除任何弱收敛子列 -/
theorem l1CoordinateVector_no_weak_subsequence :
    (∀ n, ‖l1CoordinateVector (𝕜 := 𝕜) n‖ = 1) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ¬ ∃ x : ℓ₁,
      Tendsto (fun n => toWeakSpace 𝕜 ℓ₁ (l1CoordinateVector (φ n))) atTop
        (𝓝 (toWeakSpace 𝕜 ℓ₁ x)) := by
  refine ⟨l1CoordinateVector_norm, ?_⟩
  intro φ hφ
  rintro ⟨x, hx⟩
  have hd := (weakSeq_iff_dual (𝕜 := 𝕜) _ x).mp hx
  have hzero : x = 0 := by
    apply lp.ext
    funext j
    have hj := tendsto_nhds_unique (hd (l1CoordinateReadout j))
      (l1CoordinateReadout_subseq_tendsto_zero (𝕜 := 𝕜) φ hφ j)
    simpa only [l1CoordinateReadout_apply, lp.coeFn_zero, Pi.zero_apply] using hj
  have hsum := hd l1SumReadout
  rw [hzero, map_zero] at hsum
  have hconst : Tendsto (fun _ : ℕ => (1 : 𝕜)) atTop (𝓝 0) := by
    simpa only [l1SumReadout_coordinateVector] using hsum
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)

end MathLibrary.FunctionalAnalysis
