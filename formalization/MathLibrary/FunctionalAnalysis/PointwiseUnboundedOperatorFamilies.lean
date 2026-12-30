import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Pointwise unboundedness of families of operators

The positive-integer levels in the text are indexed by `m + 1`.
-/

open Set
open scoped ENNReal NNReal Topology

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X Y ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

variable (T : ι → X →L[𝕜] Y)

/-- The inputs where the norms of all readings are at most the given positive integer. -/
def operatorFamilyLevelSet (m : ℕ) : Set X :=
  {x | ∀ a, ‖T a x‖ ≤ (m : ℝ) + 1}

theorem operatorFamilyLevelSet_closed (m : ℕ) : IsClosed (operatorFamilyLevelSet T m) := by
  have heq : operatorFamilyLevelSet T m = ⋂ a, {x | ‖T a x‖ ≤ (m : ℝ) + 1} := by
    ext x
    simp [operatorFamilyLevelSet]
  rw [heq]
  exact isClosed_iInter fun a => isClosed_le (T a).continuous.norm continuous_const

private theorem norm_apply_le_on_origin_ball (m : ℕ) {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ operatorFamilyLevelSet T m) (a : ι)
    (z : X) (hz : ‖z‖ < r) : ‖T a z‖ ≤ 2 * ((m : ℝ) + 1) := by
  have h₀ : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have h₁ : z + x₀ ∈ Metric.ball x₀ r := by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right] using hz
  calc
    ‖T a z‖ = ‖T a (z + x₀) - T a x₀‖ := by rw [map_add, add_sub_cancel_right]
    _ ≤ ‖T a (z + x₀)‖ + ‖T a x₀‖ := norm_sub_le _ _
    _ ≤ 2 * ((m : ℝ) + 1) := by linarith [hball h₀ a, hball h₁ a]

/-- A ball in a common level set bounds every operator norm by the same constant. -/
theorem opNorm_le_of_ball_subset_operatorFamilyLevelSet (m : ℕ) {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ operatorFamilyLevelSet T m) (a : ι) :
    ‖T a‖ ≤ 4 * ((m : ℝ) + 1) / r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  let s : 𝕜 := (r / 2 : ℝ)
  have hs : ‖s‖ = r / 2 := by
    change ‖((r / 2 : ℝ) : 𝕜)‖ = _
    rw [RCLike.norm_ofReal, abs_of_pos (half_pos hr)]
  have hsmall : ‖s • x‖ < r := by
    rw [norm_smul, hs, hx, mul_one]
    linarith
  have h := norm_apply_le_on_origin_ball T m hr hball a (s • x) hsmall
  rw [map_smul, norm_smul, hs] at h
  apply (le_div_iff₀ hr).mpr
  nlinarith only [h]

theorem operatorFamilyLevelSet_interior_eq_empty
    (hunbounded : ¬ BddAbove (range fun a => ‖T a‖)) (m : ℕ) :
    interior (operatorFamilyLevelSet T m) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine hunbounded ⟨4 * ((m : ℝ) + 1) / r, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact opNorm_le_of_ball_subset_operatorFamilyLevelSet T m hr hball a

theorem operatorFamilyLevelSet_compl_open_dense
    (hunbounded : ¬ BddAbove (range fun a => ‖T a‖)) (m : ℕ) :
    IsOpen (operatorFamilyLevelSet T m)ᶜ ∧ Dense (operatorFamilyLevelSet T m)ᶜ :=
  ⟨(operatorFamilyLevelSet_closed T m).isOpen_compl,
    interior_eq_empty_iff_dense_compl.mp (operatorFamilyLevelSet_interior_eq_empty T hunbounded m)⟩

/-- Infinite pointwise supremum is equivalent to being outside every integer level set.

Math Workspace anchor: h-bda8838d7d87dc9a
-/
theorem pointwise_norm_iSup_eq_top_set :
    {x : X | (⨆ a, (‖T a x‖₊ : ℝ≥0∞)) = ⊤} = ⋂ m : ℕ, (operatorFamilyLevelSet T m)ᶜ := by
  ext x
  simp only [mem_setOf_eq, mem_iInter, mem_compl_iff, ENNReal.iSup_coe_eq_top]
  constructor
  · intro hunbounded m hx
    refine hunbounded ⟨(m : ℝ≥0) + 1, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact NNReal.coe_le_coe.mp (by simpa using hx a)
  · intro hx hb
    obtain ⟨C, hC⟩ := hb
    obtain ⟨m, hm⟩ := exists_nat_gt (C : ℝ)
    apply hx m
    intro a
    have hle : ‖T a x‖ ≤ (C : ℝ) := NNReal.coe_le_coe.mpr (hC (mem_range_self a))
    exact hle.trans (by linarith)

/-- An operator family with unbounded norms is pointwise unbounded on a dense intersection
of open dense sets.

Math Workspace anchor: h-5426ef2c82306b54
-/
theorem pointwise_norm_iSup_eq_top_dense [CompleteSpace X]
    (hunbounded : ¬ BddAbove (range fun a => ‖T a‖)) :
    Dense {x : X | (⨆ a, (‖T a x‖₊ : ℝ≥0∞)) = ⊤} := by
  rw [pointwise_norm_iSup_eq_top_set T]
  exact dense_iInter_of_isOpen_nat
    (fun m => (operatorFamilyLevelSet_compl_open_dense T hunbounded m).1)
    (fun m => (operatorFamilyLevelSet_compl_open_dense T hunbounded m).2)

end MathLibrary.FunctionalAnalysis
