import MathLibrary.FunctionalAnalysis.GraphNormCompleteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

noncomputable section

open Filter Set Function
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

local notation "IntervalFunction" => C(unitInterval, ℝ)

/-- The midpoint of the closed interval. -/
def midpointUnitInterval : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The true midpoint derivative readout on the existing differentiable-function space. -/
def unitIntervalMidpointSlope : UnitIntervalC1Sup ℝ →ₗ[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ midpointUnitInterval).toLinearMap.comp (unitIntervalSupDerivative ℝ)

/-- An extension agrees with the midpoint derivative on every C¹ function. -/
def IsMidpointSlopeExtension (F : IntervalFunction →ₗ[ℝ] ℝ) : Prop :=
  ∀ f : UnitIntervalC1Sup ℝ, F (unitIntervalC1Value ℝ f) = unitIntervalMidpointSlope f

/-- Such an algebraic extension exists by an algebraic left inverse of the actual C¹ inclusion.
Math Workspace anchor: h-503ca0a5034d3702 闭图像而不连续的恒等映射 -/
theorem midpointSlopeExtension_exists : ∃ F : IntervalFunction →ₗ[ℝ] ℝ, IsMidpointSlopeExtension F := by
  obtain ⟨G, hG⟩ := (unitIntervalC1Value ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (unitIntervalC1Value_injective ℝ))
  refine ⟨unitIntervalMidpointSlope.comp G, fun f => ?_⟩
  have hf := congrArg (fun L : UnitIntervalC1Sup ℝ →ₗ[ℝ] UnitIntervalC1Sup ℝ => L f) hG
  change G (unitIntervalC1Value ℝ f) = f at hf
  change unitIntervalMidpointSlope (G (unitIntervalC1Value ℝ f)) = unitIntervalMidpointSlope f
  rw [hf]

private def midpointWaveFrequency (n : ℕ) : ℝ := (n : ℝ) + 1

/-- The exact shifted-sine sequence in the book, indexed by the positive frequency `n+1`. -/
def unitIntervalMidpointWaveGraph (n : ℕ) : unitIntervalC1Graph ℝ := by
  let N := midpointWaveFrequency n
  let f : IntervalFunction := ⟨fun t => Real.sin (N * ((t : ℝ) - 1 / 2)) / N, by fun_prop⟩
  let g : IntervalFunction := ⟨fun t => Real.cos (N * ((t : ℝ) - 1 / 2)), by fun_prop⟩
  refine ⟨WithLp.toLp 1 (f, g), fun t ht => ?_⟩
  have hN : 0 < N := by dsimp [N, midpointWaveFrequency]; positivity
  have hlinear : HasDerivAt (fun x : ℝ => N * (x - 1 / 2)) N (t : ℝ) := by
    simpa only [mul_one] using ((hasDerivAt_id (t : ℝ)).sub_const (1 / 2 : ℝ)).const_mul N
  have hderiv : HasDerivAt (fun x : ℝ => Real.sin (N * (x - 1 / 2)) / N)
      (Real.cos (N * ((t : ℝ) - 1 / 2))) (t : ℝ) := by
    simpa only [mul_div_cancel_right₀ _ hN.ne'] using hlinear.sin.div_const N
  change HasDerivAt (fun x : ℝ => f (projIcc 0 1 zero_le_one x)) (g t) (t : ℝ)
  apply hderiv.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  rw [projIcc_of_mem zero_le_one (show x ∈ Icc 0 1 from ⟨hx.1.le, hx.2.le⟩)]
  rfl

/-- The continuous value of the sine wave. -/
def unitIntervalMidpointWave (n : ℕ) : IntervalFunction :=
  unitIntervalC1Value ℝ ⟨unitIntervalMidpointWaveGraph n⟩

/-- Each wave has norm at most the reciprocal frequency, and its midpoint slope is exactly one.
Math Workspace anchor: h-503ca0a5034d3702 闭图像而不连续的恒等映射 -/
theorem midpointWave_norm_le_and_slope (n : ℕ) :
    ‖unitIntervalMidpointWave n‖ ≤ 1 / ((n : ℝ) + 1) ∧
      unitIntervalMidpointSlope ⟨unitIntervalMidpointWaveGraph n⟩ = 1 := by
  have hN : 0 < midpointWaveFrequency n := by dsimp [midpointWaveFrequency]; positivity
  constructor
  · refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
    change ‖Real.sin (midpointWaveFrequency n * ((t : ℝ) - 1 / 2)) / midpointWaveFrequency n‖ ≤
      1 / midpointWaveFrequency n
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hN.le
  · change Real.cos (midpointWaveFrequency n * ((1 / 2 : ℝ) - 1 / 2)) = 1
    simp

/-- The explicit sine sequence tends to zero in the original Banach norm. -/
theorem midpointWave_tendsto_zero : Tendsto unitIntervalMidpointWave atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => (midpointWave_norm_le_and_slope n).1)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Every extension takes the exact value one on each wave. -/
theorem midpointSlopeExtension_wave (F : IntervalFunction →ₗ[ℝ] ℝ)
    (hF : IsMidpointSlopeExtension F) (n : ℕ) : F (unitIntervalMidpointWave n) = 1 := by
  rw [unitIntervalMidpointWave, hF]
  exact (midpointWave_norm_le_and_slope n).2

/-- Treat the everywhere-defined extension as a partial map with full algebraic domain. -/
def midpointSlopeFullPMap (F : IntervalFunction →ₗ[ℝ] ℝ) : LinearPMap ℝ IntervalFunction ℝ :=
  ⟨⊤, F.comp (⊤ : Submodule ℝ IntervalFunction).subtype⟩

/-- The new normed copy is the already constructed genuine graph norm domain. -/
abbrev MidpointAugmentedSpace (F : IntervalFunction →ₗ[ℝ] ℝ) :=
  GraphNormDomain (midpointSlopeFullPMap F)

/-- The unchanged algebraic identity between the original function space and the new normed copy. -/
def midpointAugmentedIdentity (F : IntervalFunction →ₗ[ℝ] ℝ) :
    IntervalFunction ≃ₗ[ℝ] MidpointAugmentedSpace F where
  toFun x := ⟨⟨x, Submodule.mem_top⟩⟩
  invFun y := y.toDomain.val
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩⟩ => rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The norm in the new space is exactly the prescribed sum of the supremum norm and `|Ff|`.
Math Workspace anchor: h-503ca0a5034d3702 闭图像而不连续的恒等映射 -/
theorem norm_midpointAugmentedIdentity (F : IntervalFunction →ₗ[ℝ] ℝ) (f : IntervalFunction) :
    ‖midpointAugmentedIdentity F f‖ = ‖f‖ + |F f| := by
  rw [norm_graphNormDomain]
  change ‖f‖ + ‖F f‖ = ‖f‖ + |F f|
  rw [Real.norm_eq_abs]

/-- The reverse identity is continuous, though the forward identity need not be continuous. -/
theorem midpointAugmentedIdentity_symm_continuous (F : IntervalFunction →ₗ[ℝ] ℝ) :
    Continuous (midpointAugmentedIdentity F).symm := by
  let J := midpointAugmentedIdentity F
  have hbound (y : MidpointAugmentedSpace F) : ‖J.symm y‖ ≤ 1 * ‖y‖ := by
    have h := norm_midpointAugmentedIdentity F (J.symm y)
    change ‖J (J.symm y)‖ = _ at h
    rw [J.apply_symm_apply] at h
    rw [one_mul, h]
    exact le_add_of_nonneg_right (abs_nonneg _)
  exact (J.symm.toLinearMap.mkContinuous 1 hbound).continuous

/-- Since the reverse identity is continuous, the forward identity has closed graph, even when
its target normed space is not complete.
Math Workspace anchor: h-503ca0a5034d3702 闭图像而不连续的恒等映射 -/
theorem midpointAugmentedIdentity_closed_graph (F : IntervalFunction →ₗ[ℝ] ℝ) :
    IsClosed ((midpointAugmentedIdentity F).toLinearMap.graph :
      Set (IntervalFunction × MidpointAugmentedSpace F)) := by
  let J := midpointAugmentedIdentity F
  change IsClosed {p : IntervalFunction × MidpointAugmentedSpace F | p.2 = J p.1}
  have heq : {p : IntervalFunction × MidpointAugmentedSpace F | p.2 = J p.1} =
      {p : IntervalFunction × MidpointAugmentedSpace F | p.1 = J.symm p.2} := by
    ext p
    change p.2 = J p.1 ↔ p.1 = J.symm p.2
    constructor
    · intro h
      rw [h, J.symm_apply_apply]
    · intro h
      rw [h, J.apply_symm_apply]
  rw [heq]
  exact isClosed_eq continuous_fst ((midpointAugmentedIdentity_symm_continuous F).comp continuous_snd)

/-- The book's explicit counterexample with its same normalized sine sequence: the extension's
graph is not closed, the identity to the graph norm is not continuous, and that sequence is Cauchy
with no limit in the graph norm. In particular the target is not complete.
Math Workspace anchor: h-503ca0a5034d3702 闭图像而不连续的恒等映射 -/
theorem midpointSlopeExtension_counterexample (F : IntervalFunction →ₗ[ℝ] ℝ)
    (hF : IsMidpointSlopeExtension F) :
    ¬ IsClosed (F.graph : Set (IntervalFunction × ℝ)) ∧
    ¬ Continuous (midpointAugmentedIdentity F) ∧
    CauchySeq (fun n => midpointAugmentedIdentity F (unitIntervalMidpointWave n)) ∧
    (¬ ∃ y, Tendsto (fun n => midpointAugmentedIdentity F (unitIntervalMidpointWave n)) atTop (𝓝 y)) ∧
    ¬ CompleteSpace (MidpointAugmentedSpace F) ∧ CompleteSpace IntervalFunction := by
  let J := midpointAugmentedIdentity F
  let u := unitIntervalMidpointWave
  have hu : Tendsto u atTop (𝓝 0) := midpointWave_tendsto_zero
  have hFu (n : ℕ) : F (u n) = 1 := midpointSlopeExtension_wave F hF n
  have hpoint : Tendsto (fun n => F (u n)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [hFu] using tendsto_const_nhds (x := (1 : ℝ))
  have hnotF : ¬ IsClosed (F.graph : Set (IntervalFunction × ℝ)) := by
    intro hc
    have hmem : ((0 : IntervalFunction), (1 : ℝ)) ∈ F.graph :=
      hc.mem_of_tendsto (hu.prodMk_nhds hpoint) (Eventually.of_forall fun _ => by simp [LinearMap.mem_graph_iff])
    have hzero : (1 : ℝ) = F 0 := (F.mem_graph_iff _).mp hmem
    simp at hzero
  have hlarge (n : ℕ) : 1 ≤ ‖J (u n)‖ := by
    change 1 ≤ ‖midpointAugmentedIdentity F (u n)‖
    rw [norm_midpointAugmentedIdentity, hFu, abs_one]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hnot_zero (ht : Tendsto (fun n => J (u n)) atTop (𝓝 0)) : False := by
    have h := (continuous_norm.tendsto (0 : MidpointAugmentedSpace F)).comp ht
    have hn : Tendsto (fun n => ‖J (u n)‖) atTop (𝓝 (0 : ℝ)) := by simpa only [norm_zero] using h
    have := ge_of_tendsto' hn hlarge
    norm_num at this
  have hnotJ : ¬ Continuous J := by
    intro hc
    apply hnot_zero
    simpa only [map_zero] using (hc.tendsto (0 : IntervalFunction)).comp hu
  have hdist (m n : ℕ) : dist (J (u m)) (J (u n)) = dist (u m) (u n) := by
    simp only [dist_eq_norm, ← map_sub]
    change ‖midpointAugmentedIdentity F (u m - u n)‖ = _
    rw [norm_midpointAugmentedIdentity, map_sub, hFu m, hFu n, sub_self, abs_zero, add_zero]
  have hc : CauchySeq (fun n => J (u n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [hdist]
    exact hN m hm n hn
  have hno : ¬ ∃ y, Tendsto (fun n => J (u n)) atTop (𝓝 y) := by
    rintro ⟨y, hy⟩
    have hprev : Tendsto u atTop (𝓝 (J.symm y)) := by
      simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
        ((midpointAugmentedIdentity_symm_continuous F).tendsto y).comp hy
    have hzero := tendsto_nhds_unique hprev hu
    have hy0 : y = 0 := J.symm.injective (by simpa only [map_zero] using hzero)
    exact hnot_zero (hy0 ▸ hy)
  refine ⟨hnotF, hnotJ, hc, hno, ?_, inferInstance⟩
  intro hcspace
  letI : CompleteSpace (MidpointAugmentedSpace F) := hcspace
  exact hno (cauchySeq_tendsto_of_complete hc)

end MathLibrary.FunctionalAnalysis
