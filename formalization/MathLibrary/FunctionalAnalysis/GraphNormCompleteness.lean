import MathLibrary.FunctionalAnalysis.ClosedGraph
import MathLibrary.FunctionalAnalysis.Differentiation
import MathLibrary.FunctionalAnalysis.Volterra
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Function
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The linear map from the algebraic domain to the actual graph in the sum norm. -/
def graphNormDomainToGraph (T : LinearPMap 𝕜 X Y) : T.domain →ₗ[𝕜] graphL1 T := by
  let L : T.domain →ₗ[𝕜] WithLp 1 (X × Y) :=
    (WithLp.linearEquiv 1 𝕜 (X × Y)).symm.toLinearMap.comp (T.domain.subtype.prod T.toFun)
  exact LinearMap.codRestrict (graphL1 T) L (fun x => T.mem_graph x)

@[simp] theorem graphNormDomainToGraph_fst (T : LinearPMap 𝕜 X Y) (x : T.domain) :
    (graphNormDomainToGraph T x).val.fst = (x : X) := rfl

@[simp] theorem graphNormDomainToGraph_snd (T : LinearPMap 𝕜 X Y) (x : T.domain) :
    (graphNormDomainToGraph T x).val.snd = T x := rfl

/-- The original algebraic domain is linearly isomorphic to its actual graph. -/
def graphNormDomainLinearEquiv (T : LinearPMap 𝕜 X Y) : T.domain ≃ₗ[𝕜] graphL1 T := by
  refine LinearEquiv.ofBijective (graphNormDomainToGraph T) ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (congrArg (fun p : graphL1 T => p.val.fst) h)
  · intro p
    have hp : WithLp.ofLp p.val ∈ T.graph := p.property
    obtain ⟨x, hx, hy⟩ := T.mem_graph_iff.mp hp
    refine ⟨x, Subtype.ext ((WithLp.ofLp_injective 1) ?_)⟩
    exact Prod.ext hx hy

/-- A copy of the algebraic domain carrying the graph norm rather than the original inherited norm. -/
structure GraphNormDomain (T : LinearPMap 𝕜 X Y) where
  toDomain : T.domain

private def graphNormCarrierEquiv (T : LinearPMap 𝕜 X Y) : GraphNormDomain T ≃ T.domain where
  toFun := GraphNormDomain.toDomain
  invFun := GraphNormDomain.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance (T : LinearPMap 𝕜 X Y) : AddCommGroup (GraphNormDomain T) :=
  (graphNormCarrierEquiv T).addCommGroup

instance (T : LinearPMap 𝕜 X Y) : Module 𝕜 (GraphNormDomain T) :=
  (graphNormCarrierEquiv T).module 𝕜

private def graphNormCarrierLinearEquiv (T : LinearPMap 𝕜 X Y) :
    GraphNormDomain T ≃ₗ[𝕜] graphL1 T :=
  ((graphNormCarrierEquiv T).linearEquiv 𝕜).trans (graphNormDomainLinearEquiv T)

instance (T : LinearPMap 𝕜 X Y) : NormedAddCommGroup (GraphNormDomain T) :=
  NormedAddCommGroup.induced _ _ (graphNormCarrierLinearEquiv T).toLinearMap
    (graphNormCarrierLinearEquiv T).injective

instance (T : LinearPMap 𝕜 X Y) : NormedSpace 𝕜 (GraphNormDomain T) :=
  NormedSpace.induced 𝕜 _ _ (graphNormCarrierLinearEquiv T).toLinearMap

/-- The actual induced norm on the domain copy is precisely the textbook graph norm.
Math Workspace anchor: h-598f804066d29fa9 图范数完备性与微分算子 -/
theorem norm_graphNormDomain (T : LinearPMap 𝕜 X Y) (x : GraphNormDomain T) :
    ‖x‖ = ‖x.toDomain‖ + ‖T x.toDomain‖ := by
  change ‖graphNormDomainToGraph T x.toDomain‖ = _
  rw [graphL1_norm, graphNormDomainToGraph_fst, graphNormDomainToGraph_snd]
  rfl


/-- The graph norm domain is linearly isometric to its image in the sum norm.
Math Workspace anchor: h-598f804066d29fa9 图范数完备性与微分算子 -/
def graphNormDomainIsometryEquiv (T : LinearPMap 𝕜 X Y) :
    GraphNormDomain T ≃ₗᵢ[𝕜] graphL1 T :=
  { toLinearEquiv := graphNormCarrierLinearEquiv T
    norm_map' := fun _ => rfl }

/-- Completeness of the actual graph norm is equivalent to ambient closedness of the graph.
Math Workspace anchor: h-598f804066d29fa9 图范数完备性与微分算子 -/
theorem graphNormDomain_complete_iff_closed [CompleteSpace X] [CompleteSpace Y]
    (T : LinearPMap 𝕜 X Y) : CompleteSpace (GraphNormDomain T) ↔ T.IsClosed := by
  rw [ (graphNormDomainIsometryEquiv T).toIsometryEquiv.completeSpace_iff ]
  constructor
  · intro h
    have hclosed : IsClosed (graphL1 T : Set (WithLp 1 (X × Y))) :=
      (completeSpace_coe_iff_isComplete.mp h).isClosed
    change IsClosed (T.graph : Set (X × Y))
    exact hclosed.preimage (WithLp.prodContinuousLinearEquiv 1 𝕜 X Y).symm.continuous
  · exact graphL1_complete T

local notation "IntervalFunction" => C(unitInterval, ℝ)
local notation "IntervalPair" => WithLp 1 (IntervalFunction × IntervalFunction)

private def graphExtend (f : IntervalFunction) (x : ℝ) : ℝ :=
  f (projIcc 0 1 zero_le_one x)

private theorem continuous_graphExtend (f : IntervalFunction) : Continuous (graphExtend f) :=
  f.continuous.comp continuous_projIcc

private theorem graphExtend_apply (f : IntervalFunction) (t : unitInterval) :
    graphExtend f (t : ℝ) = f t := by
  unfold graphExtend
  rw [projIcc_of_mem zero_le_one t.property]

/-- The full derivative graph, including arbitrary initial values, is the zero set of the
primitive residual, not merely its zero-initial-value subspace. -/
def unitIntervalFullDerivativeResidual : IntervalPair →L[ℝ] IntervalFunction :=
  WithLp.fstL 1 ℝ _ _ -
    (((ContinuousLinearMap.const ℝ unitInterval).comp (ContinuousMap.evalCLM ℝ (0 : unitInterval))).comp
      (WithLp.fstL 1 ℝ _ _) + (volterra ℝ).comp (WithLp.sndL 1 ℝ _ _))

/-- The fundamental theorem of calculus characterizes the full derivative graph as a kernel.
Math Workspace anchor: h-598f804066d29fa9 图范数完备性与微分算子 -/
theorem unitIntervalC1Graph_eq_fullDerivativeResidual_ker :
    unitIntervalC1Graph ℝ = unitIntervalFullDerivativeResidual.ker := by
  ext p
  change p ∈ unitIntervalC1Graph ℝ ↔
    p.fst - (ContinuousMap.const unitInterval (p.fst 0) + volterra ℝ p.snd) = 0
  rw [sub_eq_zero]
  constructor
  · intro hp
    ext t
    have hf := continuous_graphExtend p.fst
    have hg := continuous_graphExtend p.snd
    have hderiv (s : ℝ) (hs : s ∈ Ioo 0 (t : ℝ)) :
        HasDerivAt (graphExtend p.fst) (graphExtend p.snd s) s := by
      let u : unitInterval := ⟨s, hs.1.le, hs.2.le.trans t.property.2⟩
      have hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le t.property.2⟩
      change HasDerivAt (graphExtend p.fst) (graphExtend p.snd (u : ℝ)) (u : ℝ)
      rw [graphExtend_apply]
      exact unitIntervalC1Graph_hasDerivAt ⟨p, hp⟩ u hu
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1 hf.continuousOn
      hderiv (hg.intervalIntegrable 0 t)
    rw [graphExtend_apply p.fst t, show graphExtend p.fst 0 = p.fst 0 from graphExtend_apply _ 0] at h
    change p.fst t = p.fst 0 + volterra ℝ p.snd t
    rw [volterra_apply]
    change p.fst t = p.fst 0 + ∫ s in (0 : ℝ)..(t : ℝ), graphExtend p.snd s
    linarith
  · intro h t ht
    change HasDerivAt (graphExtend p.fst) (p.snd t) (t : ℝ)
    have hg := continuous_graphExtend p.snd
    have hd := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (t : ℝ))
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    rw [graphExtend_apply p.snd t] at hd
    apply (hd.const_add (p.fst 0)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    let u : unitInterval := ⟨x, hx'⟩
    have heq := congrArg (fun f : IntervalFunction => f u) h
    change p.fst u = p.fst 0 + volterra ℝ p.snd u at heq
    rw [volterra_apply] at heq
    unfold graphExtend
    rw [projIcc_of_mem zero_le_one hx']
    exact heq

/-- All of `C^1([0,1])`, with the graph norm, is complete, and the derivative has norm one.
Math Workspace anchor: h-598f804066d29fa9 图范数完备性与微分算子 -/
theorem unitIntervalC1_graphNorm_complete_and_derivative_norm :
    CompleteSpace (unitIntervalC1Graph ℝ) ∧ ‖unitIntervalGraphDerivative ℝ‖ = 1 := by
  constructor
  · rw [unitIntervalC1Graph_eq_fullDerivativeResidual_ker]
    exact unitIntervalFullDerivativeResidual.isClosed_ker.completeSpace_coe
  · exact norm_unitIntervalGraphDerivative ℝ

end MathLibrary.FunctionalAnalysis
