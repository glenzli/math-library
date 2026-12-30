import MathLibrary.FunctionalAnalysis.C0WeakNormCounterexample
import MathLibrary.FunctionalAnalysis.BidualCanonical
import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false
set_option synthInstance.maxSize 256
noncomputable section
open Filter Set
open scoped Topology ZeroAtInfty BigOperators BoundedContinuousFunction
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "C0" => C₀(ℕ, 𝕜)

local instance c0DualNormedAddCommGroup : NormedAddCommGroup (C0 →L[𝕜] 𝕜) := inferInstance
local instance c0DualNormedSpace : NormedSpace 𝕜 (C0 →L[𝕜] 𝕜) := inferInstance

def c0PrefixOnes (N : ℕ) : C0 :=
  ∑ j ∈ Finset.range N, c0CoordinateVector j

theorem c0PrefixOnes_reading (f : (C0 →L[𝕜] 𝕜)) (N : ℕ) :
    f (c0PrefixOnes N) = ∑ j ∈ Finset.range N, f (c0CoordinateVector j) := by
  unfold c0PrefixOnes
  exact map_sum f _ _

/-- Actual bidual element given by the sum of all coordinate readings.
Math Workspace anchor: h-4ca1561be5981fc0 所有读数都有极限，向量却不在原空间 -/
def c0BidualOnes : ((C0 →L[𝕜] 𝕜) →L[𝕜] 𝕜) := by
  let A : (C0 →L[𝕜] 𝕜) →ₗ[𝕜] 𝕜 :=
    { toFun := fun f => ∑' j : ℕ, f (c0CoordinateVector j)
      map_add' := by
        intro f g
        change (∑' j : ℕ, (f (c0CoordinateVector j)+g (c0CoordinateVector j))) =
         (∑' j : ℕ, f (c0CoordinateVector j)) + (∑' j : ℕ, g (c0CoordinateVector j))
        exact (c0Dual_tsum_norm_le f).1.of_norm.tsum_add (c0Dual_tsum_norm_le g).1.of_norm
      map_smul' := by
        intro a f
        change (∑' j : ℕ, a * f (c0CoordinateVector j)) =
         a * ∑' j : ℕ, f (c0CoordinateVector j)
        exact tsum_mul_left
    }
  exact A.mkContinuous 1 (fun f => by
      change ‖∑' j : ℕ, f (c0CoordinateVector j)‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact (norm_tsum_le_tsum_norm (c0Dual_tsum_norm_le f).1).trans (c0Dual_tsum_norm_le f).2)

theorem c0BidualOnes_apply (f : (C0 →L[𝕜] 𝕜)) :
    c0BidualOnes (𝕜 := 𝕜) f = ∑' j : ℕ, f (c0CoordinateVector j) := rfl

theorem c0BidualOnes_reading_limit (f : (C0 →L[𝕜] 𝕜)) :
    Tendsto (fun N => f (c0PrefixOnes N)) atTop (𝓝 (c0BidualOnes (𝕜 := 𝕜) f)) := by
  rw [c0BidualOnes_apply]
  simpa only [c0PrefixOnes_reading] using
    (c0Dual_tsum_norm_le f).1.of_norm.hasSum.tendsto_sum_nat

def c0CoordinateFunctional (j : ℕ) : (C0 →L[𝕜] 𝕜) :=
  (c0EvalLinear j).mkContinuous 1 (fun x => by
    change ‖x j‖ ≤ 1*‖x‖
    simpa only [one_mul] using x.toBCF.norm_coe_le_norm j)

theorem c0CoordinateFunctional_apply (j : ℕ) (x : C0) :
    c0CoordinateFunctional j x = x j := rfl

theorem c0CoordinateFunctional_norm (j : ℕ) : ‖c0CoordinateFunctional (𝕜 := 𝕜) j‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [c0CoordinateFunctional_apply, one_mul]
    exact x.toBCF.norm_coe_le_norm j
  · have h := (c0CoordinateFunctional (𝕜 := 𝕜) j).unit_le_opNorm
      (c0CoordinateVector j) (c0CoordinateVector_norm j).le
    simpa [c0CoordinateFunctional_apply, c0CoordinateVector_apply] using h

theorem c0BidualOnes_coordinate (j : ℕ) :
    c0BidualOnes (𝕜 := 𝕜) (c0CoordinateFunctional (𝕜 := 𝕜) j) = 1 := by
  rw [c0BidualOnes_apply, tsum_eq_single j]
  · simp [c0CoordinateFunctional_apply, c0CoordinateVector_apply]
  · intro k hk
    simp [c0CoordinateFunctional_apply, c0CoordinateVector_apply, Ne.symm hk]

set_option backward.isDefEq.respectTransparency false in
/-- The norm of the actual bidual element is exactly one, not only ≤1.
Math Workspace anchor: h-e67fc6739fa7853a 所有读数都有极限的解 -/
theorem c0BidualOnes_norm : ‖c0BidualOnes (𝕜 := 𝕜)‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [c0BidualOnes_apply, one_mul]
    exact (norm_tsum_le_tsum_norm (c0Dual_tsum_norm_le f).1).trans (c0Dual_tsum_norm_le f).2
  · have h := (c0BidualOnes (𝕜 := 𝕜)).unit_le_opNorm
      (c0CoordinateFunctional 0) (c0CoordinateFunctional_norm 0).le
    rwa [c0BidualOnes_coordinate, norm_one] at h

theorem c0BidualOnes_not_representable :
    c0BidualOnes (𝕜 := 𝕜) ∉ Set.range (NormedSpace.inclusionInDoubleDual 𝕜 C0) := by
  rintro ⟨x,hx⟩
  have hall (j : ℕ) : x j = 1 := by
    have h := congrArg (fun Φ : ((C0 →L[𝕜] 𝕜) →L[𝕜] 𝕜) => Φ (c0CoordinateFunctional j)) hx
    change NormedSpace.inclusionInDoubleDual 𝕜 C0 x (c0CoordinateFunctional j) =
      c0BidualOnes (𝕜 := 𝕜) (c0CoordinateFunctional j) at h
    rw [NormedSpace.dual_def, c0CoordinateFunctional_apply, c0BidualOnes_coordinate] at h
    exact h
  have ht := (c0Sequences_complete_norm (𝕜 := 𝕜)).2.2 x
  have h1 : Tendsto (fun _ : ℕ => (1 : 𝕜)) atTop (𝓝 0) := by
    exact ht.congr (fun j => hall j)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- No strictly increasing subsequence of the original finite prefix sequence
can converge weakly in c0.
Math Workspace anchor: h-4ca1561be5981fc0 所有读数都有极限，向量却不在原空间
Math Workspace anchor: h-e67fc6739fa7853a 所有读数都有极限的解 -/
theorem c0PrefixOnes_no_weak_subseq :
    ¬ ∃ (φ : ℕ → ℕ) (x : C0), StrictMono φ ∧
      Tendsto (fun n => toWeakSpace 𝕜 C0 (c0PrefixOnes (φ n))) atTop (𝓝 (toWeakSpace 𝕜 C0 x)) := by
  rintro ⟨φ,x,hφ,hw⟩
  apply c0BidualOnes_not_representable (𝕜 := 𝕜)
  refine ⟨x,?_⟩
  apply ContinuousLinearMap.ext
  intro f
  rw [NormedSpace.dual_def]
  have h := (weakSeq_iff_dual (𝕜 := 𝕜) _ _).mp hw f
  have ht := (c0BidualOnes_reading_limit f).comp hφ.tendsto_atTop
  exact tendsto_nhds_unique h ht

end MathLibrary.FunctionalAnalysis
