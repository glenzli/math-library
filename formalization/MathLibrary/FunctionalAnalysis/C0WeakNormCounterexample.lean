import MathLibrary.FunctionalAnalysis.WeakSequences
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false

noncomputable section
open Filter Set
open scoped Topology ZeroAtInfty BigOperators BoundedContinuousFunction

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "C0" => C₀(ℕ, 𝕜)

/-- The original space of null sequences, with its actual sup norm and completeness.
Math Workspace anchor: h-f235778b13be6f0e 范数保留仍然不够 -/
theorem c0Sequences_complete_norm :
    CompleteSpace C0 ∧ (∀ x : C0, ‖x‖ = ⨆ j : ℕ, ‖x j‖) ∧
      ∀ x : C0, Tendsto x atTop (𝓝 0) := by
  refine ⟨inferInstance, fun x => BoundedContinuousFunction.norm_eq_iSup_norm x.toBCF, ?_⟩
  intro x
  simpa only [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty x

/-- Actual unit coordinate sequences, with finite support. -/
def c0CoordinateVector (j : ℕ) : C0 where
  toFun k := if k = j then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with k hk
    simp [hk.ne']

theorem c0CoordinateVector_apply (j k : ℕ) :
    c0CoordinateVector (𝕜 := 𝕜) j k = if k = j then 1 else 0 := rfl

theorem c0CoordinateVector_norm (j : ℕ) : ‖c0CoordinateVector (𝕜 := 𝕜) j‖ = 1 := by
  apply le_antisymm
  · change ‖(c0CoordinateVector (𝕜 := 𝕜) j).toBCF‖ ≤ 1
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro k
    change ‖c0CoordinateVector (𝕜 := 𝕜) j k‖ ≤ 1
    rw [c0CoordinateVector_apply]
    split <;> simp
  · have h := (c0CoordinateVector (𝕜 := 𝕜) j).toBCF.norm_coe_le_norm j
    change ‖c0CoordinateVector (𝕜 := 𝕜) j j‖ ≤ ‖c0CoordinateVector (𝕜 := 𝕜) j‖ at h
    simpa [c0CoordinateVector_apply] using h

/-- Phase correction, including the required value one at zero. -/
def c0NormingPhase (z : 𝕜) : 𝕜 :=
  if z = 0 then 1 else starRingEnd 𝕜 z / (‖z‖ : 𝕜)

theorem c0NormingPhase_norm (z : 𝕜) : ‖c0NormingPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [c0NormingPhase, hz]
  · rw [c0NormingPhase, if_neg hz, norm_div, RCLike.norm_conj, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]

theorem c0NormingPhase_mul (z : 𝕜) : c0NormingPhase z * z = (‖z‖ : 𝕜) := by
  by_cases hz : z = 0
  · simp [c0NormingPhase, hz]
  · rw [c0NormingPhase, if_neg hz, div_mul_eq_mul_div, RCLike.conj_mul]
    field_simp [RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]

/-- Coordinate evaluation is linear; the ordinary sup norm also bounds it. -/
def c0EvalLinear (j : ℕ) : C0 →ₗ[𝕜] 𝕜 where
  toFun x := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite phase vector as in the original answer; no identification of the whole dual is used. -/
def c0FinitePhase (f : C0 →L[𝕜] 𝕜) (s : Finset ℕ) : C0 :=
  ∑ j ∈ s, c0NormingPhase (f (c0CoordinateVector j)) • c0CoordinateVector j

theorem c0FinitePhase_apply (f : C0 →L[𝕜] 𝕜) (s : Finset ℕ) (k : ℕ) :
    c0FinitePhase f s k = if k ∈ s then c0NormingPhase (f (c0CoordinateVector k)) else 0 := by
  change c0EvalLinear k (c0FinitePhase f s) = _
  unfold c0FinitePhase
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  change (∑ j ∈ s, c0NormingPhase (f (c0CoordinateVector j)) * c0CoordinateVector j k) = _
  by_cases hk : k ∈ s
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp [c0CoordinateVector_apply]
    · intro j hj hne
      simp [c0CoordinateVector_apply, Ne.symm hne]
    · intro h
      exact (h hk).elim
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : k ≠ j := fun h => hk (h.symm ▸ hj)
    simp [c0CoordinateVector_apply, hne]

theorem c0FinitePhase_norm_le (f : C0 →L[𝕜] 𝕜) (s : Finset ℕ) :
    ‖c0FinitePhase f s‖ ≤ 1 := by
  change ‖(c0FinitePhase f s).toBCF‖ ≤ 1
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro k
  change ‖c0FinitePhase f s k‖ ≤ 1
  rw [c0FinitePhase_apply]
  split <;> simp [c0NormingPhase_norm]

/-- Every finite sum of absolute coordinate functional readings is bounded by its norm.
Math Workspace anchor: h-e8cef1c64093756b 全部坐标泛函读数可和与反例 -/
theorem c0Dual_sum_norm_le (f : C0 →L[𝕜] 𝕜) (s : Finset ℕ) :
    (∑ j ∈ s, ‖f (c0CoordinateVector j)‖) ≤ ‖f‖ := by
  have he : f (c0FinitePhase f s) = ((∑ j ∈ s, ‖f (c0CoordinateVector j)‖ : ℝ) : 𝕜) := by
    unfold c0FinitePhase
    rw [map_sum, RCLike.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_eq_mul, c0NormingPhase_mul]
  have hb := f.unit_le_opNorm (c0FinitePhase f s) (c0FinitePhase_norm_le f s)
  rwa [he, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hb

/-- The entire absolute sum is finite and bounded by the functional's norm.
Math Workspace anchor: h-f235778b13be6f0e 范数保留仍然不够 -/
theorem c0Dual_tsum_norm_le (f : C0 →L[𝕜] 𝕜) :
    Summable (fun j => ‖f (c0CoordinateVector j)‖) ∧
      (∑' j, ‖f (c0CoordinateVector j)‖) ≤ ‖f‖ := by
  have h := summable_of_sum_le (fun j => norm_nonneg (f (c0CoordinateVector j)))
    (c0Dual_sum_norm_le f)
  exact ⟨h, h.tsum_le_of_sum_le (c0Dual_sum_norm_le f)⟩

/-- Unit coordinate vectors are weakly null. -/
theorem c0CoordinateVector_weak_zero :
    Tendsto (fun n => toWeakSpace 𝕜 C0 (c0CoordinateVector n)) atTop (𝓝 (toWeakSpace 𝕜 C0 0)) := by
  apply (weakSeq_iff_dual (𝕜 := 𝕜) _ _).mpr
  intro f
  rw [map_zero]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  rw [← Nat.cofinite_eq_atTop]
  exact (c0Dual_tsum_norm_le f).1.tendsto_cofinite_zero

/-- The original counterexample uses the first unit vector plus a distinct moving one.
Math Workspace anchor: h-f235778b13be6f0e 范数保留仍然不够
Math Workspace anchor: h-e8cef1c64093756b 全部坐标泛函读数可和与反例 -/
theorem c0WeakNormCounterexample :
    let x : C0 := c0CoordinateVector 0
    let u (n : ℕ) : C0 := x + c0CoordinateVector (n+1)
    Tendsto (fun n => toWeakSpace 𝕜 C0 (u n)) atTop (𝓝 (toWeakSpace 𝕜 C0 x)) ∧
      (∀ n, ‖u n‖ = ‖x‖) ∧
      (∀ n, ‖u n - x‖ = 1) ∧ ¬ Tendsto u atTop (𝓝 x) := by
  dsimp only
  have hnorm (n : ℕ) : ‖c0CoordinateVector (𝕜 := 𝕜) 0 + c0CoordinateVector (n+1)‖ = 1 := by
    apply le_antisymm
    · change ‖(c0CoordinateVector (𝕜 := 𝕜) 0 + c0CoordinateVector (n+1)).toBCF‖ ≤ 1
      apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
      intro k
      change ‖((c0CoordinateVector (𝕜 := 𝕜) 0 + c0CoordinateVector (n+1)) : C0) k‖ ≤ 1
      rw [ZeroAtInftyContinuousMap.add_apply, c0CoordinateVector_apply, c0CoordinateVector_apply]
      by_cases h : k = 0
      · subst k; simp
      · simp only [if_neg h, zero_add]
        split <;> simp
    · have h := (c0CoordinateVector (𝕜 := 𝕜) 0 + c0CoordinateVector (n+1)).toBCF.norm_coe_le_norm 0
      change ‖((c0CoordinateVector (𝕜 := 𝕜) 0 + c0CoordinateVector (n+1)) : C0) 0‖ ≤ _ at h
      simpa [ZeroAtInftyContinuousMap.add_apply, c0CoordinateVector_apply] using h
  have hdist (n : ℕ) : ‖c0CoordinateVector (𝕜 := 𝕜) 0 + c0CoordinateVector (n+1) - c0CoordinateVector 0‖ = 1 := by
    rw [add_sub_cancel_left, c0CoordinateVector_norm]
  refine ⟨?_, fun n => (hnorm n).trans (c0CoordinateVector_norm 0).symm, hdist, ?_⟩
  · apply (weakSeq_iff_dual (𝕜 := 𝕜) _ _).mpr
    intro f
    have h := (weakSeq_iff_dual (𝕜 := 𝕜) _ _).mp c0CoordinateVector_weak_zero f
    rw [map_zero] at h
    have hs := h.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, map_add, add_zero] using
      (tendsto_const_nhds (x := f (c0CoordinateVector 0))).add hs
  · intro h
    have hz := tendsto_iff_norm_sub_tendsto_zero.mp h
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by simpa only [hdist] using hz
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end MathLibrary.FunctionalAnalysis
