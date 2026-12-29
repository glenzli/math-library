import MathLibrary.NetworkFlow.CostCertificates
import MathLibrary.NetworkFlow.LowerBoundCirculation
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Topology.Instances.Real.Lemmas

open Filter Set
open scoped Topology

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : Network V E)

/-- The arcs whose flow is strictly between its lower and upper bounds.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
def freeArcs (lower upper f : E → ℝ) : Set E :=
  {e | lower e < f e ∧ f e < upper e}

/-- The feasible set in the space of real flows on the original arcs.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
def flowPolytope (lower upper : E → ℝ) (supply : V → ℝ) : Set (E → ℝ) :=
  {f | G.FeasibleDemandFlow lower upper supply f}

/-- A circulation direction supported on a chosen set of arcs.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
def BalancedDirection (allowed : Set E) (d : E → ℝ) : Prop :=
  (∀ e ∉ allowed, d e = 0) ∧ ∀ v, G.divergence d v = 0

/-- Net outflow scales with the arc vector.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
theorem divergence_smul (r : ℝ) (d : E → ℝ) (v : V) :
    G.divergence (r • d) v = r * G.divergence d v := by
  simp [divergence, outflow, inflow, mul_sub, Finset.mul_sum, mul_ite]

/-- Net outflow respects the difference of two arc vectors.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
theorem divergence_sub (f g : E → ℝ) (v : V) :
    G.divergence (f - g) v = G.divergence f v - G.divergence g v := by
  rw [sub_eq_add_neg f g, ← neg_one_smul ℝ g]
  change G.divergence (fun e => f e + ((-1 : ℝ) • g) e) v = _
  rw [G.divergence_add f ((-1 : ℝ) • g) v, G.divergence_smul]
  ring

/-- After moving in a balanced direction it suffices to check the arc bounds.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
theorem feasible_add_smul_of_bounds {lower upper : E → ℝ} {supply : V → ℝ} {f d : E → ℝ}
    {allowed : Set E} (hf : f ∈ G.flowPolytope lower upper supply) (hd : G.BalancedDirection allowed d)
    (r : ℝ) (bounds : ∀ e, lower e ≤ (f + r • d) e ∧ (f + r • d) e ≤ upper e) :
    f + r • d ∈ G.flowPolytope lower upper supply := by
  refine ⟨bounds, fun v => ?_⟩
  change G.divergence (fun e => f e + (r • d) e) v = _
  rw [G.divergence_add f (r • d) v, G.divergence_smul, hd.2 v, mul_zero, add_zero, hf.2 v]

/-- The whole ray near zero is feasible when the direction is supported on free arcs.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
theorem eventually_feasible_add_smul {lower upper : E → ℝ} {supply : V → ℝ} {f d : E → ℝ}
    (hf : f ∈ G.flowPolytope lower upper supply) (hd : G.BalancedDirection (freeArcs lower upper f) d) :
    ∀ᶠ r : ℝ in 𝓝 0, f + r • d ∈ G.flowPolytope lower upper supply := by
  have near_arc (e : E) : ∀ᶠ r : ℝ in 𝓝 0,
      lower e ≤ (f + r • d) e ∧ (f + r • d) e ≤ upper e := by
    by_cases he : e ∈ freeArcs lower upper f
    · have hcont : ContinuousAt (fun r : ℝ => f e + r * d e) 0 := by fun_prop
      have hlo : ∀ᶠ r : ℝ in 𝓝 0, lower e < f e + r * d e :=
        continuousAt_const.eventually_lt hcont (by simpa using he.1)
      have hhi : ∀ᶠ r : ℝ in 𝓝 0, f e + r * d e < upper e :=
        hcont.eventually_lt continuousAt_const (by simpa using he.2)
      exact (hlo.and hhi).mono fun _ hr => ⟨hr.1.le, hr.2.le⟩
    · exact Eventually.of_forall fun r => by
        change lower e ≤ f e + r * d e ∧ f e + r * d e ≤ upper e
        simpa [hd.1 e he] using hf.1 e
  exact (Filter.eventually_all.mpr near_arc).mono fun r hr =>
    G.feasible_add_smul_of_bounds hf hd r hr

private theorem equal_of_combo_at_lower {a b x y l : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hx : l ≤ x) (hy : l ≤ y) (hxy : a * x + b * y = l) :
    x = y := by
  have hsum : a * (x - l) + b * (y - l) = 0 := calc
    _ = a * x + b * y - (a + b) * l := by ring
    _ = 0 := by rw [hxy, hab, one_mul, sub_self]
  have hxzero : a * (x - l) = 0 :=
    le_antisymm (by linarith [mul_nonneg hb.le (sub_nonneg.mpr hy)])
      (mul_nonneg ha.le (sub_nonneg.mpr hx))
  have hyzero : b * (y - l) = 0 := by linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hxzero).resolve_left ha.ne')).trans
    (sub_eq_zero.mp ((mul_eq_zero.mp hyzero).resolve_left hb.ne')).symm

omit [Fintype E] in
private theorem equal_endpoints_of_not_free {lower upper f x y : E → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : ∀ e, lower e ≤ x e ∧ x e ≤ upper e)
    (hy : ∀ e, lower e ≤ y e ∧ y e ≤ upper e)
    (hf : ∀ e, lower e ≤ f e ∧ f e ≤ upper e)
    (hcombo : a • x + b • y = f) (e : E) (he : e ∉ freeArcs lower upper f) :
    x e = y e := by
  have h : a * x e + b * y e = f e := congrFun hcombo e
  by_cases hlo : lower e < f e
  · have hhi : f e = upper e := le_antisymm (hf e).2 (le_of_not_gt fun ht => he ⟨hlo, ht⟩)
    have hn : a * (-x e) + b * (-y e) = -(upper e) := by linarith
    exact neg_injective (equal_of_combo_at_lower ha hb hab (neg_le_neg (hx e).2)
      (neg_le_neg (hy e).2) hn)
  · have hle : f e = lower e := le_antisymm (le_of_not_gt hlo) (hf e).1
    exact equal_of_combo_at_lower ha hb hab (hx e).1 (hy e).1 (h.trans hle)

/-- At a feasible flow, the extreme-point test is triviality of the divergence kernel
on the free arcs.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
theorem extreme_iff_free_directions_zero {lower upper : E → ℝ} {supply : V → ℝ}
    {f : E → ℝ} (hf : f ∈ G.flowPolytope lower upper supply) :
    f ∈ (G.flowPolytope lower upper supply).extremePoints ℝ ↔
      ∀ d, G.BalancedDirection (freeArcs lower upper f) d → d = 0 := by
  constructor
  · intro hext d hd
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (G.eventually_feasible_add_smul hf hd)
    let t : ℝ := ε / 2
    have hpos : 0 < t := half_pos hε
    have hlt : t < ε := half_lt_self hε
    have hplus : f + t • d ∈ G.flowPolytope lower upper supply :=
      hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hpos] using hlt)
    have hminus : f - t • d ∈ G.flowPolytope lower upper supply := by
      have h := hball (show -t ∈ Metric.ball (0 : ℝ) ε by
        simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hpos] using hlt)
      simpa [neg_smul, sub_eq_add_neg] using h
    letI := invertibleOfNonzero (show (2 : ℝ) ≠ 0 by norm_num)
    have heq := (mem_extremePoints_iff_left.mp hext).2 _ hplus _ hminus
      (mem_openSegment_add_sub f (t • d))
    funext e
    have h := congrFun heq e
    change f e + t * d e = f e at h
    exact (mul_eq_zero.mp (by linarith : t * d e = 0)).resolve_left hpos.ne'
  · intro hzero
    refine mem_extremePoints_iff_left.mpr ⟨hf, ?_⟩
    intro x hx y hy hseg
    obtain ⟨a, b, ha, hb, hab, hcombo⟩ := hseg
    have hd : G.BalancedDirection (freeArcs lower upper f) (x - y) := by
      refine ⟨?_, fun v => ?_⟩
      · intro e he
        exact sub_eq_zero.mpr (equal_endpoints_of_not_free ha hb hab hx.1 hy.1 hf.1 hcombo e he)
      · rw [G.divergence_sub, hx.2 v, hy.2 v, sub_self]
    have heq : x = y := sub_eq_zero.mp (hzero (x - y) hd)
    subst y
    simpa only [← add_smul, hab, one_smul] using hcombo

end MathLibrary.NetworkFlow.Network
