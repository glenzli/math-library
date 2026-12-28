import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

namespace MathLibrary.Analysis

open Filter Set
open scoped Topology

/-- A pointwise limit of continuous real maps on a nonempty Baire space
has an open patch of arbitrarily small oscillation. -/
theorem exists_open_small_oscillation_of_pointwise_limit
    {X : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    {F : ℕ → X → ℝ} {g : X → ℝ} (hF : ∀ n, Continuous (F n))
    (hConv : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ ∀ x ∈ W, ∀ y ∈ W, dist (g x) (g y) < ε := by
  let C : ℕ → Set X := fun N =>
    ⋂ m : ℕ, ⋂ n : ℕ, {x | dist (F (m + N) x) (F (n + N) x) ≤ ε / 6}
  have hClosed (N : ℕ) : IsClosed (C N) :=
    isClosed_iInter fun m => isClosed_iInter fun n =>
      isClosed_le ((hF (m + N)).dist (hF (n + N))) continuous_const
  have hCover : ⋃ N, C N = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (hConv x) (ε / 12) (by positivity))
    refine mem_iUnion.2 ⟨N, mem_iInter.2 fun m => mem_iInter.2 fun n => ?_⟩
    have hm := hN (m + N) (by omega)
    have hn := hN (n + N) (by omega)
    change dist (F (m + N) x) (F (n + N) x) ≤ ε / 6
    apply (dist_triangle _ (g x) _).trans
    rw [dist_comm (g x)]
    linarith
  obtain ⟨N, p, hp⟩ := nonempty_interior_of_iUnion_of_closed hClosed hCover
  let W := interior (C N) ∩ (F N) ⁻¹' Metric.ball (F N p) (ε / 6)
  have hpW : p ∈ W := ⟨hp, Metric.mem_ball_self (by positivity)⟩
  have hW : IsOpen W := isOpen_interior.inter (Metric.isOpen_ball.preimage (hF N))
  have hApprox (x : X) (hx : x ∈ W) : dist (g x) (F N x) ≤ ε / 6 := by
    have hX : x ∈ C N := interior_subset hx.1
    have hTest (m : ℕ) : dist (F (m + N) x) (F N x) ≤ ε / 6 := by
      have h := mem_iInter.1 (mem_iInter.1 hX m) 0
      simpa only [mem_setOf_eq, zero_add] using h
    have hN : Tendsto (fun m => F (m + N) x) atTop (𝓝 (g x)) :=
      (hConv x).comp (tendsto_add_atTop_nat N)
    exact le_of_tendsto (hN.dist tendsto_const_nhds) (Eventually.of_forall hTest)
  refine ⟨W, hW, ⟨p, hpW⟩, fun x hx y hy => ?_⟩
  have hx' : dist (F N x) (F N p) < ε / 6 := hx.2
  have hy' : dist (F N y) (F N p) < ε / 6 := hy.2
  have hxp := hApprox x hx
  have hyp := hApprox y hy
  have h₁ := dist_triangle (g x) (F N x) (g y)
  have h₂ := dist_triangle (F N x) (F N y) (g y)
  have h₃ := dist_triangle (F N x) (F N p) (F N y)
  rw [dist_comm (F N y) (g y)] at h₂
  rw [dist_comm (F N p) (F N y)] at h₃
  linarith

/-- The open union of neighborhoods on which the map has oscillation less
than the specified positive bound. -/
def openSmallOscillation {X : Type*} [TopologicalSpace X] (g : X → ℝ) (ε : ℝ) : Set X :=
  {x | ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, ∀ z ∈ W, dist (g y) (g z) < ε}

theorem isOpen_openSmallOscillation {X : Type*} [TopologicalSpace X] (g : X → ℝ) (ε : ℝ) :
    IsOpen (openSmallOscillation g ε) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨W, hW, hx, hDiam⟩
  exact mem_of_superset (hW.mem_nhds hx) fun y hy => ⟨W, hW, hy, hDiam⟩

/-- The (G_delta) set built from all positive reciprocal oscillation
thresholds consists exactly of continuity points. -/
theorem setOf_continuousAt_eq_iInter_smallOscillation {X : Type*} [PseudoMetricSpace X] (g : X → ℝ) :
    {x | ContinuousAt g x} = ⋂ n : ℕ, openSmallOscillation g (1 / ((n : ℝ) + 1)) := by
  ext x
  constructor
  · intro hx
    apply mem_iInter.2
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.1 hx (ε / 2) (by positivity)
    refine ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun y hy z hz => ?_⟩
    have hy' := hNear (show dist y x < δ from hy)
    have hz' := hNear (show dist z x < δ from hz)
    apply (dist_triangle _ (g x) _).trans_lt
    rw [dist_comm (g x)]
    linarith
  · intro hx
    apply Metric.continuousAt_iff.2
    intro ε hε
    have hh : ∀ᶠ n : ℕ in atTop, (1 / ((n : ℝ) + 1)) < ε :=
      (tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 ε hε
    obtain ⟨n, hn⟩ := hh.exists
    obtain ⟨W, hW, hxW, hDiam⟩ := mem_iInter.1 hx n
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.1 hW x hxW
    exact ⟨r, hr, fun y hy => (hDiam y (hBall hy) x hxW).trans hn⟩

end MathLibrary.Analysis
