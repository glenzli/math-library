import MathLibrary.NetworkFlow.FirstTightArcBound
import MathLibrary.NetworkFlow.NetworkVertexIntegrality
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Order.Compact

open Set

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : Network V E)

/-- Repeated first-bound splits put every feasible flow in the convex hull of the vertices.

Math Workspace anchor: h-53a2f99bd93062da -/
theorem feasible_mem_convexHull_vertices {lower upper : E → ℝ} {supply : V → ℝ}
    {f : E → ℝ} (hf : f ∈ G.flowPolytope lower upper supply) :
    f ∈ convexHull ℝ ((G.flowPolytope lower upper supply).extremePoints ℝ) := by
  suffices ∀ n (g : E → ℝ), (freeArcFinset lower upper g).card = n →
      g ∈ G.flowPolytope lower upper supply →
      g ∈ convexHull ℝ ((G.flowPolytope lower upper supply).extremePoints ℝ) from
    this _ _ rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hn hx
    by_cases hv : x ∈ (G.flowPolytope lower upper supply).extremePoints ℝ
    · exact subset_convexHull ℝ _ hv
    · obtain ⟨d, _, _, α, β, ha, hb, hp, hm, hcp, hcm, hcombo⟩ := G.exists_free_arc_split hx hv
      have hαβ := add_pos ha hb
      have hp' := ih _ (hn ▸ hcp) _ rfl hp
      have hm' := ih _ (hn ▸ hcm) _ rfl hm
      have hw : β / (α + β) + α / (α + β) = 1 := by
        rw [← add_div, add_comm β α, div_self hαβ.ne']
      rw [hcombo]
      exact convex_convexHull ℝ _ hp' hm' (div_nonneg hb.le hαβ.le)
        (div_nonneg ha.le hαβ.le) hw

/-- The convex combination has a finite collection of actual feasible vertices.

Math Workspace anchor: h-53a2f99bd93062da -/
theorem exists_finite_vertex_combination {lower upper : E → ℝ} {supply : V → ℝ}
    {f : E → ℝ} (hf : f ∈ G.flowPolytope lower upper supply) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (z : ι → E → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, z i ∈ (G.flowPolytope lower upper supply).extremePoints ℝ) ∧
      ∑ i, w i • z i = f :=
  mem_convexHull_iff_exists_fintype.mp (G.feasible_mem_convexHull_vertices hf)

omit [Fintype V] in
private theorem continuous_balance (v : V) : Continuous (fun f : E → ℝ => G.divergence f v) := by
  have hsum (endpoint : E → V) :
      Continuous (fun f : E → ℝ => ∑ e, if endpoint e = v then f e else 0) := by
    refine continuous_finset_sum _ fun e _ => ?_
    by_cases he : endpoint e = v
    · simpa [he] using (continuous_apply e : Continuous fun f : E → ℝ => f e)
    · simp only [if_neg he]
      exact continuous_const
  exact (hsum G.tail).sub (hsum G.head)

omit [Fintype V] in
/-- A bounded flow polytope is compact in the real arc-coordinate space.

Math Workspace anchor: h-53a2f99bd93062da -/
theorem isCompact_flowPolytope (lower upper : E → ℝ) (supply : V → ℝ) :
    IsCompact (G.flowPolytope lower upper supply) := by
  let box : Set (E → ℝ) := Set.pi Set.univ fun e : E => Set.Icc (lower e) (upper e)
  let balances : Set (E → ℝ) := ⋂ v : V, {f | G.divergence f v = supply v}
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed balances :=
    isClosed_iInter fun v => isClosed_eq (G.continuous_balance v) continuous_const
  have heq : G.flowPolytope lower upper supply = box ∩ balances := by
    ext f
    simp [flowPolytope, FeasibleDemandFlow, box, balances, Pi.le_def, forall_and]
  rw [heq]
  exact hbox.inter_right hclosed

omit [Fintype V] [DecidableEq V] in
private noncomputable def costLinearMap (cost : E → ℝ) : (E → ℝ) →ₗ[ℝ] ℝ where
  toFun := flow_cost cost
  map_add' f g := by simp [flow_cost, mul_add, Finset.sum_add_distrib]
  map_smul' r f := by simp [flow_cost, Finset.mul_sum, mul_left_comm]

omit [Fintype V] [DecidableEq V] in
private theorem continuous_flow_cost (cost : E → ℝ) : Continuous (flow_cost cost) := by
  unfold flow_cost
  exact continuous_finset_sum _ fun e _ => continuous_const.mul (continuous_apply e)

/-- If the real bounded flow problem is feasible, some vertex minimizes any linear arc cost.

Math Workspace anchor: h-53a2f99bd93062da -/
theorem exists_minimum_cost_vertex {lower upper : E → ℝ} {supply : V → ℝ}
    (nonempty : (G.flowPolytope lower upper supply).Nonempty) (cost : E → ℝ) :
    ∃ f ∈ (G.flowPolytope lower upper supply).extremePoints ℝ,
      IsMinOn (flow_cost cost) (G.flowPolytope lower upper supply) f := by
  let P := G.flowPolytope lower upper supply
  obtain ⟨x, hx, hmin⟩ := (G.isCompact_flowPolytope lower upper supply).exists_isMinOn nonempty
    (continuous_flow_cost cost).continuousOn
  by_contra hnone
  let H := costLinearMap cost ⁻¹' Ioi (flow_cost cost x)
  have hcv : Convex ℝ H := (convex_Ioi (𝕜 := ℝ) _).linear_preimage (costLinearMap cost)
  have hsub : P.extremePoints ℝ ⊆ H := by
    intro y hy
    have hle : flow_cost cost x ≤ flow_cost cost y := hmin (extremePoints_subset hy)
    refine lt_of_le_of_ne hle fun heq => hnone ⟨y, hy, ?_⟩
    intro z hz
    rw [← heq]
    exact hmin hz
  have hxH := convexHull_min hsub hcv (G.feasible_mem_convexHull_vertices hx)
  exact lt_irrefl (flow_cost cost x) hxH

/-- With integer supplies and bounds, a minimum-cost vertex has integer coordinates.

Math Workspace anchor: h-53a2f99bd93062da -/
theorem exists_integer_minimum_cost_vertex [DecidableEq E] (lower upper : E → ℤ) (supply : V → ℤ)
    (nonempty : (G.flowPolytope (fun e => (lower e : ℝ)) (fun e => (upper e : ℝ))
      (fun v => (supply v : ℝ))).Nonempty) (cost : E → ℝ) :
    ∃ f ∈ (G.flowPolytope (fun e => (lower e : ℝ)) (fun e => (upper e : ℝ))
      (fun v => (supply v : ℝ))).extremePoints ℝ,
      IsMinOn (flow_cost cost) (G.flowPolytope (fun e => (lower e : ℝ))
        (fun e => (upper e : ℝ)) (fun v => (supply v : ℝ))) f ∧
      ∃ z : E → ℤ, ∀ e, (z e : ℝ) = f e := by
  obtain ⟨f, hf, hmin⟩ := G.exists_minimum_cost_vertex nonempty cost
  exact ⟨f, hf, hmin, G.bounded_flow_vertex_integral lower upper supply hf⟩

end MathLibrary.NetworkFlow.Network
