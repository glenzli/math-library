import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
local notation "Op" => H →L[𝕜] H

/-- Genuine orthogonal projection to the given finite-dimensional subspace. -/
def galerkinProjection (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] : Op :=
  V.starProjection

omit [CompleteSpace H] in
theorem galerkinProjection_norm (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] :
    ‖galerkinProjection V‖ ≤ 1 ∧ ‖1-galerkinProjection V‖ ≤ 1 := by
  refine ⟨V.starProjection_norm_le,?_⟩
  change ‖(1 : Op)-V.starProjection‖ ≤ 1
  rw [← V.starProjection_orthogonal']
  exact Vᗮ.starProjection_norm_le

/-- The lifted Galerkin compression on the full space is the genuine PTP. -/
def galerkinLift (T : Op) (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] : Op :=
  galerkinProjection V * T * galerkinProjection V

theorem galerkin_norm_reverse_complement (T : Op) (hT : IsSelfAdjoint T)
    (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] :
    ‖T*(1-galerkinProjection V)‖ = ‖(1-galerkinProjection V)*T‖ := by
  have hP : star (galerkinProjection V) = galerkinProjection V :=
    isSelfAdjoint_starProjection V
  have hT' : star T = T := hT
  rw [← norm_star (T*(1-galerkinProjection V)),star_mul,star_sub,star_one,hP,hT']

theorem galerkin_norm_bound (T : Op) (hT : IsSelfAdjoint T)
    (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] :
    ‖T-galerkinLift T V‖ ≤ 2*‖(1-galerkinProjection V)*T‖ := by
  let P := galerkinProjection V
  have he : T-galerkinLift T V = (1-P)*T+P*(T*(1-P)) := by
    unfold galerkinLift P
    noncomm_ring
  rw [he]
  calc
    _ ≤ ‖(1-P)*T‖+‖P*(T*(1-P))‖ := norm_add_le _ _
    _ ≤ ‖(1-P)*T‖+‖P‖*‖T*(1-P)‖ := add_le_add le_rfl (norm_mul_le _ _)
    _ ≤ ‖(1-P)*T‖+1*‖T*(1-P)‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (galerkinProjection_norm V).1 (norm_nonneg (T*(1-P))))
    _ = _ := by rw [one_mul,show ‖T*(1-P)‖=‖(1-P)*T‖ from galerkin_norm_reverse_complement T hT V]; ring

omit [CompleteSpace H] in
/-- Strong convergence of the actual projections gives uniform convergence
on the relatively compact image of the unit ball. -/
theorem galerkin_complement_mul_tendsto (T : Op) (hc : IsCompactOperator T)
    (V : ℕ → Submodule 𝕜 H) [∀ n, FiniteDimensional 𝕜 (V n)]
    (hV : ∀ x : H, Tendsto (fun n => galerkinProjection (V n) x) atTop (𝓝 x)) :
    Tendsto (fun n => ‖(1-galerkinProjection (V n))*T‖) atTop (𝓝 0) := by
  let P := fun n => galerkinProjection (V n)
  have hcomp := (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mp hc
  have ht := hcomp.totallyBounded.subset subset_closure
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨centers,hfin,hcover⟩ := Metric.totallyBounded_iff.mp ht (ε/4) (by positivity)
  have hcenters : ∀ᶠ n in atTop, ∀ y ∈ centers, ‖(1-P n) y‖ < ε/4 := by
    refine (eventually_all_finite hfin).mpr fun y hy => ?_
    have hy' := Metric.tendsto_nhds.mp (hV y) (ε/4) (by positivity)
    filter_upwards [hy'] with n hn
    change ‖y-P n y‖ < ε/4
    rw [norm_sub_rev]
    exact (by simpa only [dist_eq_norm] using hn)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hcenters
  refine ⟨N,fun n hn => ?_⟩
  have he : ‖(1-P n)*T‖ ≤ ε/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hxB : x ∈ closedBall (0:H) 1 := by rw [mem_closedBall,dist_zero_right,hx]
    have hxU := hcover (show T x ∈ T '' closedBall 0 1 from ⟨x,hxB,rfl⟩)
    obtain ⟨y,hy⟩ := mem_iUnion.mp hxU
    obtain ⟨hyS,hyB⟩ := mem_iUnion.mp hy
    have hd : ‖T x-y‖ < ε/4 := by simpa only [mem_ball,dist_eq_norm] using hyB
    change ‖(1-P n) (T x)‖ ≤ ε/2
    have hsplit : (1-P n) (T x) = (1-P n) (T x-y)+(1-P n) y := by rw [map_sub]; abel
    rw [hsplit]
    have h₀ : ‖(1-P n) (T x-y)‖ ≤ ε/4 :=
      ((1-P n).le_of_opNorm_le (galerkinProjection_norm (V n)).2 _).trans (by simpa using hd.le)
    exact (norm_add_le _ _).trans (by linarith [hN n hn y hyS])
  change dist ‖(1-P n)*T‖ 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact he.trans_lt (by linarith)

/-- Source Theorem 13.7: the actual PTP compression obeys the factor-two
operator norm estimate and tends to T in operator norm.
Math Workspace anchor: h-6db2d5109c9ac19d Galerkin压缩范数误差 -/
theorem galerkin_compression_norm_error (T : Op) (hc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    (V : ℕ → Submodule 𝕜 H) [∀ n, FiniteDimensional 𝕜 (V n)]
    (hV : ∀ x : H, Tendsto (fun n => galerkinProjection (V n) x) atTop (𝓝 x)) :
    (∀ n, ‖T-galerkinLift T (V n)‖ ≤ 2*‖(1-galerkinProjection (V n))*T‖) ∧
    Tendsto (fun n => ‖(1-galerkinProjection (V n))*T‖) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖T-galerkinLift T (V n)‖) atTop (𝓝 0) := by
  have hb := fun n => galerkin_norm_bound T hT (V n)
  have hlim := galerkin_complement_mul_tendsto T hc V hV
  refine ⟨hb,hlim,?_⟩
  have h2 : Tendsto (fun n => 2*‖(1-galerkinProjection (V n))*T‖) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    simpa only [mul_zero] using hconst.mul hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun _ => norm_nonneg _) hb

end MathLibrary.FunctionalAnalysis
