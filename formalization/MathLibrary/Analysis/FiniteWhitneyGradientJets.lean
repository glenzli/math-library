import MathLibrary.Analysis.WhitneyGradientCompatibility
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Smooth value and gradient interpolation on a finite set

Distinct nodes have a common positive separation. A bump with a small
support around each node leaves its prescribed affine jet unchanged there.
-/

namespace MathLibrary.Analysis.Whitney

open Filter Metric Set InnerProductSpace
open scoped ENNReal Topology

private theorem exists_finset_positive_separation {E : Type*} [MetricSpace E] (s : Finset E) :
    ∃ d > (0 : ℝ), ∀ p ∈ s, ∀ q ∈ s, p ≠ q → d ≤ dist p q := by
  by_cases h : (s : Set E).Nontrivial
  · refine ⟨(s : Set E).infsep, (s.finite_toSet.infsep_pos_iff_nontrivial).mpr h, ?_⟩
    exact fun p hp q hq hpq => Set.infsep_le_dist_of_mem hp hq hpq
  · have hSubsingleton := Set.not_nontrivial_iff.mp h
    exact ⟨1, zero_lt_one, fun p hp q hq hpq => (hpq (hSubsingleton hp hq)).elim⟩

/-- At sufficiently small scales the Whitney modulus of arbitrary finite data is zero. -/
theorem finite_data_whitney_modulus {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset E) (a : E → ℝ) (g : E → E) :
    (∃ δ > 0, ∀ r ≤ δ, gradientWhitneyModulus (s : Set E) a g r = 0) ∧
      Tendsto (gradientWhitneyModulus (s : Set E) a g) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d, hd, hSep⟩ := exists_finset_positive_separation s
  have hZero (r : ℝ) (hr : r ≤ d / 2) :
      gradientWhitneyModulus (s : Set E) a g r = 0 := by
    apply gradient_whitney_modulus_eq_zero_of_no_pairs
    intro p hp q hq hPos
    have hNe : p ≠ q := by
      rintro rfl
      simp at hPos
    have hDistance : d ≤ ‖p - q‖ := by
      rw [← dist_eq_norm]
      exact hSep p hp q hq hNe
    exact hr.trans_lt ((half_lt_self hd).trans_le hDistance)
  refine ⟨⟨d / 2, half_pos hd, hZero⟩, ?_⟩
  have heq : gradientWhitneyModulus (s : Set E) a g =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [(gt_mem_nhds (half_pos hd)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with r hr
    exact hZero r hr.le
  exact tendsto_const_nhds.congr' heq.symm

/-- Finite value and gradient data admit a smooth extension by disjointly
supported bumps times the prescribed affine functions. -/
theorem exists_smooth_value_gradient_on_finset {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset E) (a : E → ℝ) (g : E → E) :
    ∃ F : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
      ∀ p ∈ s, F p = a p ∧ HasGradientAt F (g p) p := by
  classical
  obtain ⟨d, hd, hSep⟩ := exists_finset_positive_separation s
  let r := d / 8
  have hr : 0 < r := by dsimp [r]; positivity
  have hDisjoint : (s : Set E).PairwiseDisjoint (fun p => ball p (2 * r)) := by
    intro p hp q hq hpq
    apply Set.disjoint_left.mpr
    intro x hxP hxQ
    have hDistP := mem_ball.mp hxP
    have hDistQ := mem_ball.mp hxQ
    have h := (hSep p hp q hq hpq).trans (dist_triangle p x q)
    rw [dist_comm p x] at h
    dsimp [r] at hDistP hDistQ
    linarith
  let bump (p : E) : ContDiffBump p := ⟨r, 2 * r, hr, by linarith⟩
  let A (p x : E) : ℝ := a p + toDual ℝ E (g p) (x - p)
  let J (p x : E) : ℝ := bump p x * A p x
  let F (x : E) : ℝ := ∑ p ∈ s, J p x
  have hA (p : E) : ContDiff ℝ (⊤ : ℕ∞) (A p) := by
    dsimp [A]
    exact contDiff_const.add ((toDual ℝ E (g p)).contDiff.comp (contDiff_id.sub contDiff_const))
  have hJ (p : E) : ContDiff ℝ (⊤ : ℕ∞) (J p) := (bump p).contDiff.mul (hA p)
  have hSupp (p : E) : HasCompactSupport (J p) := (bump p).hasCompactSupport.mul_right
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := ContDiff.sum (s := s) fun p _ => hJ p
  have hSum (T : Finset E) : HasCompactSupport (fun x => ∑ p ∈ T, J p x) := by
    induction T using Finset.induction_on with
    | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (0 : E → ℝ))
    | insert p T hp ih =>
      simpa only [Finset.sum_insert hp] using (hSupp p).add ih
  have hCompact : HasCompactSupport F := hSum s
  refine ⟨F,hF,hCompact,fun q hq => ?_⟩
  have hAgree : F =ᶠ[𝓝 q] A q := by
    filter_upwards [ball_mem_nhds q hr] with x hx
    have hClose : dist x q < r := mem_ball.mp hx
    have hOne : bump q x = 1 := (bump q).one_of_mem_closedBall (mem_closedBall.mpr hClose.le)
    have hVanishing (p : E) (hp : p ∈ s) (hpq : p ≠ q) : J p x = 0 := by
      have hxQ : x ∈ ball q (2 * r) := mem_ball.mpr (by linarith)
      have hFar : 2 * r ≤ dist x p := by
        apply le_of_not_gt
        intro h
        exact Set.disjoint_left.mp (hDisjoint hp hq hpq) (mem_ball.mpr h) hxQ
      simp only [J, (bump p).zero_of_le_dist hFar, zero_mul]
    change (∑ p ∈ s, J p x) = A q x
    rw [Finset.sum_eq_single_of_mem q hq hVanishing]
    simp only [J, hOne, one_mul]
  have hAffine : HasFDerivAt (A q) (toDual ℝ E (g q)) q := by
    have h := (toDual ℝ E (g q)).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const q)
    simpa only [A, Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h.const_add (a q)
  have hVal : F q = a q := by simpa only [A, sub_self, map_zero, add_zero] using hAgree.eq_of_nhds
  exact ⟨hVal, hasGradientAt_iff_hasFDerivAt.mpr (hAffine.congr_of_eventuallyEq hAgree)⟩

end MathLibrary.Analysis.Whitney
