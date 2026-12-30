import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Analysis.Normed.Lp.ProdLp

set_option autoImplicit false
noncomputable section


open Filter Set
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The graph of an operator continuous on its closed domain is closed in the ambient product.
Math Workspace anchor: h-ec4d29916718ce44 连续性保证图像闭合 -/
theorem closed_graph_of_closed_domain (T : LinearPMap 𝕜 X Y)
    (hM : IsClosed (T.domain : Set X)) (hT : Continuous T.toFun) : T.IsClosed := by
  change IsClosed (T.graph : Set (X × Y))
  apply IsSeqClosed.isClosed
  intro u x hu hx
  have hx₁ : Tendsto (fun n => (u n).1) atTop (𝓝 x.1) :=
    (continuous_fst.tendsto x).comp hx
  have hx₂ : Tendsto (fun n => (u n).2) atTop (𝓝 x.2) :=
    (continuous_snd.tendsto x).comp hx
  have h₁ (n : ℕ) : (u n).1 ∈ T.domain := by
    obtain ⟨z, hz, _⟩ := T.mem_graph_iff.mp (hu n)
    rw [← hz]
    exact z.property
  have hxM : x.1 ∈ T.domain := hM.mem_of_tendsto hx₁ (Eventually.of_forall h₁)
  let v : ℕ → T.domain := fun n => ⟨(u n).1, h₁ n⟩
  let a : T.domain := ⟨x.1, hxM⟩
  have hv : Tendsto v atTop (𝓝 a) := tendsto_subtype_rng.mpr hx₁
  have he (n : ℕ) : T (v n) = (u n).2 := by
    obtain ⟨z, hz, hy⟩ := T.mem_graph_iff.mp (hu n)
    have hz' : z = v n := Subtype.ext hz
    rw [← hz']
    exact hy
  have hTa : Tendsto (fun n => T (v n)) atTop (𝓝 (T a)) :=
    (hT.tendsto a).comp hv
  have hTa' : Tendsto (fun n => (u n).2) atTop (𝓝 (T a)) := by
    simpa only [he] using hTa
  exact T.mem_graph_iff.mpr ⟨a, rfl, tendsto_nhds_unique hTa' hx₂⟩

/-- The ambient graph as an actual submodule of the product with sum norm. -/
def graphL1 (T : LinearPMap 𝕜 X Y) : Submodule 𝕜 (WithLp 1 (X × Y)) :=
  T.graph.comap (WithLp.prodContinuousLinearEquiv 1 𝕜 X Y).toLinearMap

/-- The restricted product norm is precisely the sum of component norms.
Math Workspace anchor: h-125769e60f5fd378 闭图像的完备性 -/
theorem graphL1_norm (T : LinearPMap 𝕜 X Y) (z : graphL1 T) :
    ‖z‖ = ‖(z.val).fst‖ + ‖(z.val).snd‖ := WithLp.prod_norm_eq_of_L1 z.val

/-- A closed graph is a complete normed linear subspace for the sum norm.
Math Workspace anchor: h-125769e60f5fd378 闭图像的完备性 -/
theorem graphL1_complete (T : LinearPMap 𝕜 X Y)
    [CompleteSpace X] [CompleteSpace Y] (hT : T.IsClosed) : CompleteSpace (graphL1 T) := by
  change IsClosed (T.graph : Set (X × Y)) at hT
  have hc : IsClosed (graphL1 T : Set (WithLp 1 (X × Y))) :=
    hT.preimage (WithLp.prodContinuousLinearEquiv 1 𝕜 X Y).continuous
  letI : IsClosed (graphL1 T : Set (WithLp 1 (X × Y))) := hc
  infer_instance

-- Exact verification of the standard-library reuse in the source index;
-- no duplicate exported named theorem for the closed graph theorem.
example [CompleteSpace X] [CompleteSpace Y] (T : X →ₗ[𝕜] Y) :
    (Continuous T ↔ IsClosed (T.graph : Set (X × Y))) ∧
    (IsClosed (T.graph : Set (X × Y)) → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖) := by
  constructor
  · constructor
    · intro hT
      change IsClosed {p : X × Y | p.2 = T p.1}
      exact isClosed_eq continuous_snd (hT.comp continuous_fst)
    · exact T.continuous_of_isClosed_graph
  · intro hT
    obtain ⟨C, hC, hbound⟩ := SemilinearMapClass.bound_of_continuous T (T.continuous_of_isClosed_graph hT)
    exact ⟨C, hC.le, hbound⟩

end MathLibrary.FunctionalAnalysis
