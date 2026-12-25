import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Finite intersections in a Hilbert space

For closed convex sets with one bounded member, the finite intersection
property implies a common point. Nearest points to finite intersections
give a strong Cauchy sequence, including for an uncountable family.
-/

namespace MathLibrary.Analysis.HilbertIntersection

open Filter InnerProductSpace Metric Set
open scoped RealInnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A family of closed convex subsets of a real Hilbert space with one
norm-bounded member and nonempty finite intersections has a common point. -/
theorem nonempty_iInter_of_finite_nonempty {ι : Type*} (C : ι → Set H)
    (hClosed : ∀ i, IsClosed (C i)) (hConvex : ∀ i, Convex ℝ (C i))
    (hFinite : ∀ s : Finset ι, (⋂ i ∈ s, C i).Nonempty)
    (i₀ : ι) (R : ℝ) (hBound : ∀ x ∈ C i₀, ‖x‖ ≤ R) :
    (⋂ i, C i).Nonempty := by
  classical
  let K (s : Finset ι) := ⋂ i ∈ insert i₀ s, C i
  have hKclosed (s : Finset ι) : IsClosed (K s) := by
    exact isClosed_iInter fun i => isClosed_iInter fun _ => hClosed i
  have hKconvex (s : Finset ι) : Convex ℝ (K s) :=
    convex_iInter fun i => convex_iInter fun _ => hConvex i
  choose p hp hMin using (fun s : Finset ι =>
    exists_norm_eq_iInf_of_complete_convex (hFinite (insert i₀ s))
      (hKclosed s).isComplete (hKconvex s) (0 : H))
  have hPanchor (s : Finset ι) : p s ∈ C i₀ :=
    mem_iInter.mp (mem_iInter.mp (hp s) i₀) (Finset.mem_insert_self i₀ s)
  have hR : 0 ≤ R := (norm_nonneg (p ∅)).trans (hBound _ (hPanchor ∅))
  let energy (s : Finset ι) := ‖p s‖ ^ 2
  let M := sSup (range energy)
  have hBdd : BddAbove (range energy) := by
    refine ⟨R ^ 2, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (sq_le_sq₀ (norm_nonneg _) hR).mpr (hBound _ (hPanchor s))
  have hEnergy (s : Finset ι) : energy s ≤ M := le_csSup hBdd (mem_range_self s)
  have hDist (s t : Finset ι) (hst : s ⊆ t) : dist (p s) (p t) ^ 2 ≤ energy t - energy s := by
    have hPt : p t ∈ K s := by
      refine mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_
      exact mem_iInter.mp (mem_iInter.mp (hp t) i) (Finset.insert_subset_insert i₀ hst hi)
    have hOrth := ((norm_eq_iInf_iff_real_inner_le_zero (hKconvex s) (hp s)).mp
      (hMin s)) (p t) hPt
    rw [zero_sub, inner_neg_left] at hOrth
    have hExp := norm_add_sq_real (p s) (p t - p s)
    rw [show p s + (p t - p s) = p t by abel] at hExp
    rw [dist_comm, dist_eq_norm]
    change _ ≤ ‖p t‖ ^ 2 - ‖p s‖ ^ 2
    linarith
  let δ (n : ℕ) := (1 : ℝ) / ((n : ℝ) + 1)
  have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hApprox (n : ℕ) : ∃ s : Finset ι, M - δ n ^ 2 < energy s := by
    have hn : M - δ n ^ 2 < M := sub_lt_self _ (sq_pos_of_pos (hδpos n))
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (lt_csSup_iff hBdd (range_nonempty energy)).mp hn
    exact ⟨s, hs⟩
  choose s hs using hApprox
  have hNear (n : ℕ) (t : Finset ι) (ht : s n ⊆ t) : dist (p (s n)) (p t) < δ n := by
    apply (sq_lt_sq₀ dist_nonneg (hδpos n).le).mp
    exact (hDist (s n) t ht).trans_lt (by linarith [hEnergy t, hs n])
  have hSmall {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, δ n < ε :=
    eventually_atTop.mp (hδ.eventually (Iio_mem_nhds hε))
  have hCauchy : CauchySeq (fun n => p (s n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hSmall (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    let t := s m ∪ s n
    have hm' := hNear m t Finset.subset_union_left
    have hn' := hNear n t Finset.subset_union_right
    calc
      _ ≤ dist (p (s m)) (p t) + dist (p t) (p (s n)) := dist_triangle ..
      _ < ε := by rw [dist_comm (p t)]; linarith [hN m hm, hN n hn]
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨q, mem_iInter.mpr (fun i => ?_)⟩
  have hi : Tendsto (fun n => p (insert i (s n))) atTop (𝓝 q) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hSmall (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hq (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hNear' := hNear n (insert i (s n)) (Finset.subset_insert _ _)
    calc
      _ ≤ dist (p (insert i (s n))) (p (s n)) + dist (p (s n)) q := dist_triangle ..
      _ < ε := by
        rw [dist_comm (p (insert i (s n)))]
        linarith [hN₁ n ((le_max_left ..).trans hn), hN₂ n ((le_max_right ..).trans hn)]
  apply (hClosed i).mem_of_tendsto hi
  exact Eventually.of_forall fun n =>
    mem_iInter.mp (mem_iInter.mp (hp (insert i (s n))) i) (by simp)


/-- The finite-intersection property for closed balls in a real Hilbert
space implies that all balls have a common point. -/
theorem closedBall_iInter_nonempty_of_finite {ι : Type*} (c : ι → H) (r : ι → ℝ)
    (hFinite : ∀ s : Finset ι, (⋂ i ∈ s, closedBall (c i) (r i)).Nonempty) :
    (⋂ i, closedBall (c i) (r i)).Nonempty := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hEmpty =>
      letI := hEmpty
      exact ⟨0, mem_iInter.mpr fun i => isEmptyElim i⟩
  | inr hNonempty =>
      let i₀ := Classical.choice hNonempty
      refine nonempty_iInter_of_finite_nonempty (fun i => closedBall (c i) (r i))
        (fun _ => isClosed_closedBall) (fun i => convex_closedBall (c i) (r i))
        hFinite i₀ (r i₀ + ‖c i₀‖) ?_
      intro x hx
      have h := mem_closedBall.mp hx
      rw [← dist_zero_right]
      calc
        _ ≤ dist x (c i₀) + dist (c i₀) 0 := dist_triangle ..
        _ ≤ _ := by rw [dist_zero_right]; exact add_le_add h le_rfl

end MathLibrary.Analysis.HilbertIntersection
