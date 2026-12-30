import MathLibrary.FunctionalAnalysis.CompactOperatorSequences
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped Topology
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Project the entire image onto the span of a finite net with a
uniformly controlled error in the actual operator norm. -/
theorem compactHilbert_exists_finiteRank_approx (T : X →L[𝕜] H)
    (hT : IsCompactOperator T) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : X →L[𝕜] H, FiniteDimensional 𝕜 (LinearMap.range F.toLinearMap) ∧
      ‖T-F‖ ≤ ε := by
  classical
  have ht := (compactOperator_finiteNetCriterion T).1 hT
  obtain ⟨s,hs,hcover⟩ := Metric.totallyBounded_iff.mp ht ε hε
  let M := Submodule.span 𝕜 s
  letI : FiniteDimensional 𝕜 M := FiniteDimensional.span_of_finite 𝕜 hs
  letI : ProperSpace M := FiniteDimensional.proper_rclike 𝕜 M
  letI : CompleteSpace M := inferInstance
  let F : X →L[𝕜] H := M.starProjection.comp T
  have hr : LinearMap.range F.toLinearMap ≤ M := by
    rintro y ⟨x,rfl⟩
    exact M.starProjection_apply_mem (T x)
  refine ⟨F,Submodule.finiteDimensional_of_le hr,?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hε.le
  intro x hx
  have hxB : x ∈ closedBall (0:X) 1 := by
    rw [mem_closedBall,dist_zero_right,hx]
  have hxU := hcover (show T x ∈ T '' closedBall 0 1 from ⟨x,hxB,rfl⟩)
  obtain ⟨y,hy⟩ := mem_iUnion.mp hxU
  obtain ⟨hyS,hyB⟩ := mem_iUnion.mp hy
  have hyM : y ∈ M := Submodule.subset_span hyS
  change ‖T x - M.starProjection (T x)‖ ≤ ε
  rw [Submodule.starProjection_minimal]
  have hb : BddBelow (range fun z : M => ‖T x - (z:H)‖) :=
    ⟨0,fun z hz => by obtain ⟨w,rfl⟩ := hz; exact norm_nonneg _⟩
  have hd : ‖T x - y‖ < ε := by simpa only [mem_ball,dist_eq_norm] using hyB
  exact (ciInf_le hb ⟨y,hyM⟩).trans hd.le

/-- Actual compactness iff sequential operator-norm approximation by
actual bounded finite-rank operators into the Hilbert target.
Math Workspace anchor: h-de7cf948e888b4a9 Hilbert 值域中的有限秩判据 -/
theorem compactHilbert_iff_finiteRank_approx [CompleteSpace H] (T : X →L[𝕜] H) :
    IsCompactOperator T ↔ ∃ F : ℕ → X →L[𝕜] H,
      (∀ n, FiniteDimensional 𝕜 (LinearMap.range (F n).toLinearMap)) ∧
      Tendsto (fun n => ‖F n-T‖) atTop (𝓝 0) := by
  classical
  constructor
  · intro hT
    have he (n : ℕ) : ∃ F : X →L[𝕜] H,
        FiniteDimensional 𝕜 (LinearMap.range F.toLinearMap) ∧
        ‖T-F‖ ≤ 1/((n:ℝ)+1) :=
      compactHilbert_exists_finiteRank_approx T hT _ (by positivity)
    choose F hF hnorm using he
    refine ⟨F,hF,?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
    · intro n
      exact norm_nonneg _
    · intro n
      change ‖F n-T‖ ≤ 1/((n:ℝ)+1)
      simpa only [norm_sub_rev] using hnorm n
  · rintro ⟨F,hF,hlim⟩
    exact (compactOperator_normLimit T F hlim).2 hF

end MathLibrary.FunctionalAnalysis
