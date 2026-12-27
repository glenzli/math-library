import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Order.Filter.Bases.Finite
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Complete sequences of shrinking ball covers
-/

open Set Filter Metric Topology TopologicalSpace

namespace MathLibrary.Topology.CompleteBallCovers

/-- A sequence of open covers is complete if every closed family having
the finite intersection property and a member contained in some cover
element at every level has a common point. -/
def CompleteOpenCoverSequence {X : Type*} [TopologicalSpace X]
    (U : ℕ → Set (Set X)) : Prop :=
  (∀ n, (∀ V ∈ U n, IsOpen V) ∧ ⋃₀ U n = univ) ∧
    ∀ A : Set (Set X), (∀ F ∈ A, IsClosed F) →
      (∀ T : Set (Set X), T ⊆ A → T.Finite → (⋂₀ T).Nonempty) →
      (∀ n, ∃ F ∈ A, ∃ V ∈ U n, F ⊆ V) →
      (⋂₀ A).Nonempty

private theorem complete_ball_covers_of_tendsto_zero
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (r : ℕ → ℝ) (hpos : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 0)) :
    CompleteOpenCoverSequence (fun n => range (fun x : X => ball x (r n))) := by
  constructor
  · intro n
    refine ⟨?_, eq_univ_of_forall ?_⟩
    · rintro V ⟨c, rfl⟩
      exact isOpen_ball
    · intro x
      exact mem_sUnion.mpr ⟨ball x (r n), ⟨x, rfl⟩, mem_ball_self (hpos n)⟩
  · intro A hclosed hFIP hcover
    let l : Filter X := generate A
    haveI : NeBot l := generate_neBot_iff.mpr hFIP
    have hc : Cauchy l := by
      apply Metric.cauchy_iff.mpr
      refine ⟨inferInstance, ?_⟩
      intro ε hε
      have he : ∀ᶠ n in atTop, r n < ε / 2 :=
        hr.eventually_lt_const (half_pos hε)
      obtain ⟨n, hn⟩ := he.exists
      obtain ⟨F, hF, _, ⟨c, rfl⟩, hsub⟩ := hcover n
      refine ⟨F, mem_generate_of_mem hF, ?_⟩
      intro x hx y hy
      have hx' : dist x c < r n := hsub hx
      have hy' : dist c y < r n := by
        rw [dist_comm]
        exact hsub hy
      linarith [dist_triangle x c y]
    obtain ⟨x, hx⟩ := CompleteSpace.complete hc
    refine ⟨x, mem_sInter.mpr ?_⟩
    intro F hF
    exact (hclosed F hF).mem_of_tendsto (tendsto_id'.mpr hx) (mem_generate_of_mem hF)

/-- Math Workspace anchor: h-9d440a56c63acff5
The dyadic ball covers of a complete metric space form a complete
open cover sequence. Natural numbers start at zero here: level m
corresponds to level n = m + 1 in the textbook's radius 2^(-n-1). -/
theorem dyadic_ball_covers_complete
    (X : Type*) [MetricSpace X] [CompleteSpace X] :
    CompleteOpenCoverSequence
      (fun m : ℕ => range (fun x : X => ball x ((1 / 2 : ℝ) ^ (m + 2)))) := by
  apply complete_ball_covers_of_tendsto_zero
  · intro n
    positivity
  · simp only [pow_add]
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul] using hpow.mul_const ((1 / 2 : ℝ) ^ 2)

end MathLibrary.Topology.CompleteBallCovers
