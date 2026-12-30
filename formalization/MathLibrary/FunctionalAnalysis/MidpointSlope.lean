import MathLibrary.FunctionalAnalysis.IncompleteGraphNorm

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

-- These unnamed exact checks verify the standard-library reuse for Definition 9.1.
-- In particular the graph is a submodule of the ambient product, not the domain product.
section AmbientGraph

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

example (T : LinearPMap 𝕜 X Y) : T.IsClosed ↔
    ∀ (u : ℕ → T.domain) (x : X) (y : Y),
      Tendsto (fun n => (u n : X)) atTop (𝓝 x) →
      Tendsto (fun n => T (u n)) atTop (𝓝 y) →
      ∃ z : T.domain, (z : X) = x ∧ T z = y := by
  change IsClosed (T.graph : Set (X × Y)) ↔ _
  constructor
  · intro h u x y hx hy
    exact T.mem_graph_iff.mp (h.mem_of_tendsto (hx.prodMk_nhds hy)
      (Eventually.of_forall fun n => T.mem_graph (u n)))
  · intro h
    apply IsSeqClosed.isClosed
    intro u p hu hp
    have hpairs (n : ℕ) := T.mem_graph_iff.mp (hu n)
    choose v hv₁ hv₂ using hpairs
    have h₁ : Tendsto (fun n => (v n : X)) atTop (𝓝 p.1) := by
      simpa only [hv₁, Function.comp_def] using (continuous_fst.tendsto p).comp hp
    have h₂ : Tendsto (fun n => T (v n)) atTop (𝓝 p.2) := by
      simpa only [hv₂, Function.comp_def] using (continuous_snd.tendsto p).comp hp
    exact T.mem_graph_iff.mpr (h v p.1 p.2 h₁ h₂)

example (T : LinearPMap 𝕜 X Y) : T.IsClosed ↔
    IsClosed ((T.graph.comap (WithLp.prodContinuousLinearEquiv 1 𝕜 X Y).toLinearMap) :
      Set (WithLp 1 (X × Y))) := by
  change IsClosed (T.graph : Set (X × Y)) ↔ _
  constructor
  · intro h
    exact h.preimage (WithLp.prodContinuousLinearEquiv 1 𝕜 X Y).continuous
  · intro h
    exact h.preimage (WithLp.prodContinuousLinearEquiv 1 𝕜 X Y).symm.continuous

end AmbientGraph

/-- The sinusoidal sequence of the textbook tends to zero in the actual C¹ domain equipped with
its inherited supremum norm (not the graph norm and not merely its ambient space).
Math Workspace anchor: h-b24d7f1af8c9ea55 只取一个斜率，图像不再闭合 -/
theorem midpointWave_C1Sup_tendsto_zero :
    Tendsto (fun n => UnitIntervalC1Sup.mk (unitIntervalMidpointWaveGraph n)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  change ‖unitIntervalMidpointWave n‖ ≤ _
  exact (midpointWave_norm_le_and_slope n).1

/-- The true midpoint slope on this domain is not continuous at zero.
Math Workspace anchor: h-b24d7f1af8c9ea55 只取一个斜率，图像不再闭合 -/
theorem unitIntervalMidpointSlope_not_continuousAt_zero :
    ¬ ContinuousAt unitIntervalMidpointSlope 0 := by
  intro h
  have hlim := h.tendsto.comp midpointWave_C1Sup_tendsto_zero
  have hzero : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, fun n => (midpointWave_norm_le_and_slope n).2]
      using hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)

/-- The midpoint derivative graph is not closed even in the product of the inherited-norm C¹
space itself with the real line. The actual wave graph sequence converges to the missing point
`(0,1)` in this very product.
Math Workspace anchor: h-b24d7f1af8c9ea55 只取一个斜率，图像不再闭合 -/
theorem unitIntervalMidpointSlope_not_closed_graph :
    ¬ IsClosed (unitIntervalMidpointSlope.graph : Set (UnitIntervalC1Sup ℝ × ℝ)) := by
  intro hc
  let u (n : ℕ) : UnitIntervalC1Sup ℝ := ⟨unitIntervalMidpointWaveGraph n⟩
  have hu : Tendsto u atTop (𝓝 0) := midpointWave_C1Sup_tendsto_zero
  have hL (n : ℕ) : unitIntervalMidpointSlope (u n) = 1 := (midpointWave_norm_le_and_slope n).2
  have hL' : Tendsto (fun n => unitIntervalMidpointSlope (u n)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [hL] using tendsto_const_nhds (x := (1 : ℝ))
  have hmem : ((0 : UnitIntervalC1Sup ℝ), (1 : ℝ)) ∈ unitIntervalMidpointSlope.graph :=
    hc.mem_of_tendsto (hu.prodMk_nhds hL') (Eventually.of_forall fun _ => by simp [LinearMap.mem_graph_iff])
  have hz : (1 : ℝ) = unitIntervalMidpointSlope 0 := (LinearMap.mem_graph_iff _ _).mp hmem
  simp at hz

end MathLibrary.FunctionalAnalysis
