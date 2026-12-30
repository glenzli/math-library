import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Topology.Order.Compact

/-!
# Pointwise operator limits on compact sets

The limit and the operators in the sequence share a norm bound. The textbook's
finite ball cover then gives a uniform error bound on each compact set.
-/

open Filter Set
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

theorem operatorNorms_bounded_of_pointwise_tendsto [CompleteSpace X]
    (T : ℕ → X →L[𝕜] Y) (g : X → Y) (hg : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (g x))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖T n‖ ≤ M := by
  obtain ⟨M, hM⟩ := banach_steinhaus (g := T) fun x => by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ (hg x))
    exact ⟨C, fun n => hC _ (mem_range_self n)⟩
  exact ⟨M, (norm_nonneg (T 0)).trans (hM 0), hM⟩

/-- A pointwise limit with a uniform operator bound has the same bound.

Math Workspace anchor: h-6328391449964f2c
-/
theorem continuousLinearMap_exists_of_pointwise_limit
    (T : ℕ → X →L[𝕜] Y) (g : X → Y) (hg : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (g x)))
    {M : ℝ} (hM : 0 ≤ M) (hT : ∀ n, ‖T n‖ ≤ M) :
    ∃ S : X →L[𝕜] Y, (∀ x, S x = g x) ∧ ‖S‖ ≤ M := by
  have hbounded : Bornology.IsBounded (range T) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hT n
  let S := ContinuousLinearMap.ofTendstoOfBoundedRange g T (tendsto_pi_nhds.mpr hg) hbounded
  have hS (x : X) : S x = g x := congrFun
    (ContinuousLinearMap.ofTendstoOfBoundedRange_apply g T (tendsto_pi_nhds.mpr hg) hbounded) x
  refine ⟨S, hS, S.opNorm_le_bound hM fun x => ?_⟩
  rw [hS]
  exact le_of_tendsto (hg x).norm (Eventually.of_forall fun n => (T n).le_of_opNorm_le (hT n) x)

/-- The finite cover at radius `ε / (3 * (1 + 2 * M))` gives the textbook error estimate. -/
theorem pointwiseOperatorError_bound_on_compact
    (T : ℕ → X →L[𝕜] Y) (S : X →L[𝕜] Y) (hg : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (S x)))
    {M : ℝ} (hM : 0 ≤ M) (hT : ∀ n, ‖T n‖ ≤ M) (hS : ‖S‖ ≤ M)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K,
      ‖T n x - S x‖ ≤ 2 * M * (ε / (3 * (1 + 2 * M))) + ε / 3 := by
  let δ := ε / (3 * (1 + 2 * M))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨centers, _, hfinite, hcover⟩ := hK.finite_cover_balls hδ
  have hcenters : ∀ᶠ n in atTop, ∀ y ∈ centers, ‖T n y - S y‖ < ε / 3 := by
    refine (eventually_all_finite hfinite).mpr fun y _ => ?_
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (hg y) (ε / 3) (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcenters
  refine ⟨N, fun n hn x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have hfirst : ‖T n (x - y)‖ ≤ M * δ :=
    ((T n).le_of_opNorm_le (hT n) _).trans (mul_le_mul_of_nonneg_left hxy.le hM)
  have hthird : ‖S (y - x)‖ ≤ M * δ := by
    apply (S.le_of_opNorm_le hS _).trans
    rw [norm_sub_rev y x]
    exact mul_le_mul_of_nonneg_left hxy.le hM
  have hsplit : T n x - S x = (T n (x - y) + (T n y - S y)) + S (y - x) := by
    simp only [map_sub]
    abel
  calc
    ‖T n x - S x‖ ≤ ‖T n (x - y)‖ + ‖T n y - S y‖ + ‖S (y - x)‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2 * M * δ + ε / 3 := by linarith [hN n hn y hy]

theorem pointwiseOperatorError_sup_tendsto_on_compact
    (T : ℕ → X →L[𝕜] Y) (S : X →L[𝕜] Y) (hg : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (S x)))
    {M : ℝ} (hM : 0 ≤ M) (hT : ∀ n, ‖T n‖ ≤ M) (hS : ‖S‖ ≤ M)
    {K : Set X} (hK : IsCompact K) (hK' : K.Nonempty) :
    Tendsto (fun n => sSup ((fun x => ‖T n x - S x‖) '' K)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := pointwiseOperatorError_bound_on_compact T S hg hM hT hS hK hε
  let δ := ε / (3 * (1 + 2 * M))
  have hdenom : 0 < 3 * (1 + 2 * M) := by positivity
  have hδ : 0 < δ := div_pos hε hdenom
  have hproduct : δ * (3 * (1 + 2 * M)) = ε := div_mul_cancel₀ _ hdenom.ne'
  have hsmall : 2 * M * δ + ε / 3 < ε := by nlinarith only [hproduct, hδ, hε]
  refine ⟨N, fun n hn => ?_⟩
  let A := (fun x : X => ‖T n x - S x‖) '' K
  have hA : A.Nonempty := hK'.image _
  have hbounded : BddAbove A := hK.bddAbove_image ((T n).continuous.sub S.continuous).norm.continuousOn
  have hnonneg : 0 ≤ sSup A := by
    obtain ⟨x, hx⟩ := hK'
    exact (norm_nonneg (T n x - S x)).trans (le_csSup hbounded (mem_image_of_mem _ hx))
  change dist (sSup A) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  refine (csSup_le hA ?_).trans_lt hsmall
  rintro _ ⟨x, hx, rfl⟩
  exact hN n hn x hx

/-- The pointwise limit is continuous linear, with uniform convergence on every compact set.

Math Workspace anchor: h-834d03df6868181e
-/
theorem pointwiseOperatorLimit_and_compact_convergence [CompleteSpace X]
    (T : ℕ → X →L[𝕜] Y) (g : X → Y) (hg : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (g x))) :
    ∃ (S : X →L[𝕜] Y) (M : ℝ), (∀ x, S x = g x) ∧ 0 ≤ M ∧ (∀ n, ‖T n‖ ≤ M) ∧ ‖S‖ ≤ M ∧
      ∀ K : Set X, IsCompact K → K.Nonempty →
        Tendsto (fun n => sSup ((fun x => ‖T n x - S x‖) '' K)) atTop (𝓝 0) := by
  obtain ⟨M, hM, hT⟩ := operatorNorms_bounded_of_pointwise_tendsto T g hg
  obtain ⟨S, hS, hSnorm⟩ := continuousLinearMap_exists_of_pointwise_limit T g hg hM hT
  have hlim (x : X) : Tendsto (fun n => T n x) atTop (𝓝 (S x)) := by
    rw [hS]
    exact hg x
  exact ⟨S, M, hS, hM, hT, hSnorm, fun _ hK hK' =>
    pointwiseOperatorError_sup_tendsto_on_compact T S hlim hM hT hSnorm hK hK'⟩

end MathLibrary.FunctionalAnalysis
