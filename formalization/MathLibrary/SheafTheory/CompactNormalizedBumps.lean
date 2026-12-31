import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Sets.Opens

/-! # Normalized metric bump functions subordinate to an open cover of a compact space -/

namespace MathLibrary.SheafTheory

open scoped BigOperators
open Metric Set TopologicalSpace

universe u v

noncomputable section

variable {X : Type u} [MetricSpace X] {ι : Type v} (U : ι → Opens X)

/-- A finite cover by balls with a larger closed ball around each center contained in
one specified member of the given open cover.

Math Workspace anchor: h-5b87a0bed6bb282c -/
structure CompactBallRefinement where
  centers : Finset X
  label : X → ι
  radius : X → ℝ
  radius_pos : ∀ c, 0 < radius c
  closedBall_subset : ∀ c, closedBall c (3 * radius c / 2) ⊆ U (label c)
  covers : ∀ x, ∃ c ∈ centers, x ∈ ball c (radius c)

/-- Compactness gives the finite refinement used to construct the normalized bump functions.

Math Workspace anchor: h-5b87a0bed6bb282c -/
theorem exists_compactBallRefinement [CompactSpace X] (hU : ∀ x, ∃ i, x ∈ U i) :
    Nonempty (CompactBallRefinement U) := by
  classical
  have h (x : X) : ∃ (i : ι) (r : ℝ), 0 < r ∧ closedBall x (3 * r / 2) ⊆ U i := by
    obtain ⟨i, hi⟩ := hU x
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (U i).isOpen x hi
    refine ⟨i, ε / 2, by positivity, fun y hy => hsub ?_⟩
    rw [mem_closedBall] at hy
    rw [mem_ball]
    linarith
  choose tag radius hpos hsub using h
  have hc : (univ : Set X) ⊆ ⋃ x, ball x (radius x) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, mem_ball_self (hpos x)⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun c => ball c (radius c))
    (fun _ => isOpen_ball) hc
  refine ⟨⟨S, tag, radius, hpos, hsub, fun x => ?_⟩⟩
  obtain ⟨c, hc, hxc⟩ : ∃ c : X, ∃ _ : c ∈ S, x ∈ ball c (radius c) :=
    by simpa only [Set.mem_iUnion] using hS (Set.mem_univ x)
  exact ⟨c, hc, hxc⟩

namespace CompactBallRefinement

variable {U} (B : CompactBallRefinement U)

/-- The unnormalized function at a chosen center is the specific metric bump from the text.

Math Workspace anchor: h-5b87a0bed6bb282c -/
def rawBump (c : X) : C(X, ℝ) :=
  ⟨fun x => max 0 (1 - 2 * dist x c / (3 * B.radius c)),
    continuous_const.max (continuous_const.sub ((continuous_const.mul (continuous_id.dist continuous_const)).div_const _))⟩

private theorem rawBump_nonneg (c x : X) : 0 ≤ B.rawBump c x := le_max_left _ _

private theorem rawBump_pos_of_mem (c x : X) (hx : x ∈ ball c (B.radius c)) : 0 < B.rawBump c x := by
  have hr := B.radius_pos c
  have hpos : 0 < 3 * B.radius c := by positivity
  rw [mem_ball] at hx
  change 0 < max 0 (1 - 2 * dist x c / (3 * B.radius c))
  refine lt_of_lt_of_le (sub_pos.mpr ?_) (le_max_right _ _)
  rw [div_lt_iff₀ hpos]
  linarith

private theorem rawBump_eq_zero_of_not_mem (c x : X) (hx : x ∉ closedBall c (3 * B.radius c / 2)) :
    B.rawBump c x = 0 := by
  have hpos : 0 < 3 * B.radius c := by have := B.radius_pos c; positivity
  rw [mem_closedBall, not_le] at hx
  change max 0 (1 - 2 * dist x c / (3 * B.radius c)) = 0
  apply max_eq_left
  rw [sub_nonpos, le_div_iff₀ hpos]
  linarith

private def bumpSum : C(X, ℝ) := ∑ c ∈ B.centers, B.rawBump c

private theorem bumpSum_pos (x : X) : 0 < B.bumpSum x := by
  obtain ⟨c, hc, hx⟩ := B.covers x
  change 0 < (∑ c ∈ B.centers, B.rawBump c) x
  rw [ContinuousMap.sum_apply]
  exact Finset.sum_pos' (fun c _ => B.rawBump_nonneg c x) ⟨c, hc, B.rawBump_pos_of_mem c x hx⟩

/-- The normalized bump is the raw bump divided by the sum over the finite cover.

Math Workspace anchor: h-5b87a0bed6bb282c -/
def normalizedBump (c : X) : C(X, ℝ) :=
  ⟨fun x => B.rawBump c x / B.bumpSum x,
    (B.rawBump c).continuous.div B.bumpSum.continuous (fun x => (B.bumpSum_pos x).ne')⟩

/-- Normalized weights are nonnegative.

Math Workspace anchor: h-5b87a0bed6bb282c -/
theorem normalizedBump_nonneg (c x : X) : 0 ≤ B.normalizedBump c x :=
  div_nonneg (B.rawBump_nonneg c x) (B.bumpSum_pos x).le

/-- Their closed supports lie in the larger closed balls.

Math Workspace anchor: h-5b87a0bed6bb282c -/
theorem normalizedBump_tsupport_subset (c : X) :
    tsupport (B.normalizedBump c : X → ℝ) ⊆ closedBall c (3 * B.radius c / 2) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hout
  have h : B.normalizedBump c x = 0 := by
    change B.rawBump c x / B.bumpSum x = 0
    rw [B.rawBump_eq_zero_of_not_mem c x hout, zero_div]
  exact hx h

/-- The normalized bumps add to one at every point of the compact space.

Math Workspace anchor: h-5b87a0bed6bb282c -/
theorem sum_normalizedBump (x : X) : ∑ c ∈ B.centers, B.normalizedBump c x = 1 := by
  change (∑ c ∈ B.centers, B.rawBump c x / B.bumpSum x) = 1
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← ContinuousMap.sum_apply]
  exact mul_inv_cancel₀ (B.bumpSum_pos x).ne'

variable [DecidableEq ι]

/-- When several selected balls are assigned to one cover member, add their normalized bumps.

Math Workspace anchor: h-5b87a0bed6bb282c -/
def groupedWeight (i : ι) : C(X, ℝ) :=
  ∑ c ∈ B.centers.filter (fun c => B.label c = i), B.normalizedBump c

/-- Grouping the bumps preserves nonnegativity.

Math Workspace anchor: h-5b87a0bed6bb282c -/
theorem groupedWeight_nonneg (i : ι) (x : X) : 0 ≤ B.groupedWeight i x := by
  rw [groupedWeight, ContinuousMap.sum_apply]
  exact Finset.sum_nonneg (fun c _ => B.normalizedBump_nonneg c x)

/-- The closed support of each grouped weight is contained in its cover member.

Math Workspace anchor: h-5b87a0bed6bb282c -/
theorem groupedWeight_tsupport_subset (i : ι) : tsupport (B.groupedWeight i : X → ℝ) ⊆ U i := by
  let J := { c // c ∈ B.centers.filter (fun c => B.label c = i) }
  let W := ⋃ c : J, closedBall c.1 (3 * B.radius c.1 / 2)
  have hclosed : IsClosed W := isClosed_iUnion_of_finite (fun _ => isClosed_closedBall)
  refine subset_trans (closure_minimal ?_ hclosed) ?_
  · intro x hx
    by_contra hxW
    apply hx
    rw [groupedWeight, ContinuousMap.sum_apply]
    apply Finset.sum_eq_zero
    intro c hc
    by_contra hcx
    exact hxW (Set.mem_iUnion.mpr ⟨⟨c, hc⟩,
      B.normalizedBump_tsupport_subset c (subset_closure hcx)⟩)
  · intro x hx
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
    have hh := B.closedBall_subset c.1 hc
    rwa [(Finset.mem_filter.mp c.2).2] at hh

/-- After grouping, the sum over the finitely many chosen labels is still one at each point.

Math Workspace anchor: h-5b87a0bed6bb282c -/
theorem sum_groupedWeight (x : X) : ∑ i ∈ B.centers.image B.label, B.groupedWeight i x = 1 := by
  simp only [groupedWeight, ContinuousMap.sum_apply]
  rw [Finset.sum_fiberwise_of_maps_to (fun c hc => Finset.mem_image_of_mem B.label hc)]
  exact B.sum_normalizedBump x

end CompactBallRefinement

end

end MathLibrary.SheafTheory
