import MathLibrary.FunctionalAnalysis.MidpointSlope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Abs

set_option autoImplicit false

noncomputable section

open Filter Set Function
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

local notation "IntervalFunction" => C(unitInterval, ℝ)
local notation "C1Sup" => UnitIntervalC1Sup ℝ
local notation "D" => unitIntervalSupDerivative ℝ
local notation "V" => unitIntervalC1Value ℝ

/-- The graph in the full ambient product of continuous function spaces, without restricting its
first coordinate to C¹ before testing closedness. -/
def unitIntervalDerivativeAmbientGraph : Set (IntervalFunction × IntervalFunction) :=
  {p | ∃ f : C1Sup, V f = p.1 ∧ D f = p.2}

/-- The actual derivative graph is precisely the preimage of the full sum-norm derivative graph.
Math Workspace anchor: h-b339519668bcf721 图像闭合但不连续的微分算子 -/
theorem unitIntervalDerivativeAmbientGraph_eq :
    unitIntervalDerivativeAmbientGraph =
      (WithLp.toLp 1) ⁻¹' (unitIntervalC1Graph ℝ : Set (WithLp 1 (IntervalFunction × IntervalFunction))) := by
  ext p
  change (∃ f : C1Sup, V f = p.1 ∧ D f = p.2) ↔ WithLp.toLp 1 p ∈ unitIntervalC1Graph ℝ
  constructor
  · rintro ⟨f, hf, hg⟩
    have he : WithLp.toLp 1 p = f.toGraph.val := by
      apply WithLp.ofLp_injective 1
      exact Prod.ext hf.symm hg.symm
    rw [he]
    exact f.toGraph.property
  · intro hp
    exact ⟨⟨⟨WithLp.toLp 1 p, hp⟩⟩, rfl, rfl⟩

/-- The derivative graph really is closed in the entire continuous-function ambient product.
Math Workspace anchor: h-b339519668bcf721 图像闭合但不连续的微分算子 -/
theorem unitIntervalDerivativeAmbientGraph_isClosed : IsClosed unitIntervalDerivativeAmbientGraph := by
  rw [unitIntervalDerivativeAmbientGraph_eq]
  have hc : IsClosed (unitIntervalC1Graph ℝ : Set (WithLp 1 (IntervalFunction × IntervalFunction))) := by
    rw [unitIntervalC1Graph_eq_fullDerivativeResidual_ker]
    exact unitIntervalFullDerivativeResidual.isClosed_ker
  exact hc.preimage (WithLp.prodContinuousLinearEquiv 1 ℝ IntervalFunction IntervalFunction).symm.continuous

/-- The original inherited norm inclusion is continuous. -/
theorem unitIntervalC1Value_continuous : Continuous V := by
  have hbound (x : C1Sup) : ‖V x‖ ≤ 1 * ‖x‖ := by
    rw [← norm_unitIntervalC1Sup x, one_mul]
  exact ((unitIntervalC1Value ℝ).mkContinuous 1 hbound).continuous

/-- The smaller graph in the C¹ inherited-norm domain times the continuous functions is also
closed; this does not require completeness of that domain.
Math Workspace anchor: h-b339519668bcf721 图像闭合但不连续的微分算子 -/
theorem unitIntervalSupDerivative_isClosed_graph : IsClosed ((unitIntervalSupDerivative ℝ).graph : Set (C1Sup × IntervalFunction)) := by
  have he : ((unitIntervalSupDerivative ℝ).graph : Set (C1Sup × IntervalFunction)) =
      (fun p : C1Sup × IntervalFunction => (V p.1, p.2)) ⁻¹' unitIntervalDerivativeAmbientGraph := by
    ext p
    change p.2 = D p.1 ↔ ∃ f : C1Sup, V f = V p.1 ∧ D f = p.2
    constructor
    · intro h
      exact ⟨p.1, rfl, h.symm⟩
    · rintro ⟨f, hf, hg⟩
      rw [(unitIntervalC1Value_injective ℝ) hf] at hg
      exact hg.symm
  rw [he]
  exact unitIntervalDerivativeAmbientGraph_isClosed.preimage
    ((unitIntervalC1Value_continuous.comp continuous_fst).prodMk continuous_snd)

/-- The derivative norm of each of the book's original local sine witnesses is exactly one.
Math Workspace anchor: h-b339519668bcf721 图像闭合但不连续的微分算子 -/
theorem midpointWave_supDerivative_norm (n : ℕ) :
    ‖D (UnitIntervalC1Sup.mk (unitIntervalMidpointWaveGraph n))‖ = 1 := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t => ?_
    change |Real.cos (((n : ℝ) + 1) * ((t : ℝ) - 1 / 2))| ≤ 1
    exact Real.abs_cos_le_one _
  · have h := (D (UnitIntervalC1Sup.mk (unitIntervalMidpointWaveGraph n))).norm_coe_le_norm midpointUnitInterval
    have he := (midpointWave_norm_le_and_slope n).2
    change D (UnitIntervalC1Sup.mk (unitIntervalMidpointWaveGraph n)) midpointUnitInterval = 1 at he
    rw [he, norm_one] at h
    exact h

/-- The sine witnesses converge in the actual inherited domain norm but their derivatives do not.
Math Workspace anchor: h-b339519668bcf721 图像闭合但不连续的微分算子 -/
theorem unitIntervalSupDerivative_not_continuousAt_zero_via_midpoint : ¬ ContinuousAt D 0 := by
  intro h
  have hlim := (h.tendsto.comp midpointWave_C1Sup_tendsto_zero).norm
  have hzero : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, norm_zero, midpointWave_supDerivative_norm] using hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)

private def midpointSmoothEps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The exact continuous but nondifferentiable uniform limit in the textbook. -/
def midpointAbsFunction : IntervalFunction := ⟨fun t => |(t : ℝ) - 1 / 2|, by fun_prop⟩

/-- The textbook smooth approximation to the absolute value, with its actual continuous derivative. -/
def midpointSmoothAbsGraph (n : ℕ) : unitIntervalC1Graph ℝ := by
  let e := midpointSmoothEps n
  have he : 0 < e := by dsimp [e, midpointSmoothEps]; positivity
  let f : IntervalFunction := ⟨fun t => Real.sqrt (((t : ℝ) - 1 / 2)^2 + e^2), by fun_prop⟩
  have hden (t : unitInterval) : 0 < Real.sqrt (((t : ℝ) - 1 / 2)^2 + e^2) := by
    apply Real.sqrt_pos.2
    positivity
  let g : IntervalFunction := ⟨fun t => ((t : ℝ) - 1 / 2) / Real.sqrt (((t : ℝ) - 1 / 2)^2 + e^2),
    (continuous_subtype_val.sub continuous_const).div (by fun_prop) (fun t => (hden t).ne')⟩
  refine ⟨WithLp.toLp 1 (f, g), fun t ht => ?_⟩
  have hpoly : HasDerivAt (fun x : ℝ => (x - 1 / 2)^2 + e^2)
      (2 * ((t : ℝ) - 1 / 2)) (t : ℝ) := by
    convert (((hasDerivAt_id (t : ℝ)).sub_const (1 / 2 : ℝ)).pow 2).add_const (e^2) using 1; norm_num
  have hpos : 0 < ((t : ℝ) - 1 / 2)^2 + e^2 := by positivity
  have hd := hpoly.sqrt hpos.ne'
  have hderiv : HasDerivAt (fun x : ℝ => Real.sqrt ((x - 1 / 2)^2 + e^2))
      (((t : ℝ) - 1 / 2) / Real.sqrt (((t : ℝ) - 1 / 2)^2 + e^2)) (t : ℝ) := by
    convert hd using 1
    field_simp [(hden t).ne']
  change HasDerivAt (fun x : ℝ => f (projIcc 0 1 zero_le_one x)) (g t) (t : ℝ)
  apply hderiv.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  rw [projIcc_of_mem zero_le_one (show x ∈ Icc 0 1 from ⟨hx.1.le, hx.2.le⟩)]
  rfl

/-- Uniform norm error of the actual smooth approximant is at most the smoothing parameter.
Math Workspace anchor: h-b339519668bcf721 图像闭合但不连续的微分算子 -/
theorem midpointSmoothAbs_error (n : ℕ) :
    ‖V ⟨midpointSmoothAbsGraph n⟩ - midpointAbsFunction‖ ≤ midpointSmoothEps n := by
  have he : 0 < midpointSmoothEps n := by unfold midpointSmoothEps; positivity
  refine (ContinuousMap.norm_le _ he.le).mpr fun t => ?_
  let a : ℝ := (t : ℝ) - 1 / 2
  let e := midpointSmoothEps n
  change abs (Real.sqrt (a^2 + e^2) - abs a) ≤ e
  have hl : |a| ≤ Real.sqrt (a^2 + e^2) := by
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg e))
  have hu : Real.sqrt (a^2 + e^2) ≤ |a| + e := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (abs_nonneg _) he.le, ?_⟩
    calc
      a^2 + e^2 = |a|^2 + e^2 := by rw [sq_abs]
      _ ≤ (|a| + e)^2 := by nlinarith [mul_nonneg (abs_nonneg a) he.le]
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

/-- The uniform limit cannot belong to the actual C¹ function inclusion.
Math Workspace anchor: h-b339519668bcf721 图像闭合但不连续的微分算子 -/
theorem midpointAbs_not_C1 : ¬ ∃ f : C1Sup, V f = midpointAbsFunction := by
  rintro ⟨f, hf⟩
  have hm : (midpointUnitInterval : ℝ) ∈ Ioo 0 1 := by
    change (1 / 2 : ℝ) ∈ Ioo 0 1
    constructor <;> norm_num
  have hderiv := unitIntervalC1Graph_hasDerivAt f.toGraph midpointUnitInterval hm
  have habs : DifferentiableAt ℝ (fun x : ℝ => |x - 1/2|) (1 / 2 : ℝ) := by
    apply hderiv.differentiableAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)] with x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    rw [projIcc_of_mem zero_le_one hx']
    have he := congrArg (fun g : IntervalFunction => g ⟨x, hx'⟩) hf
    exact he.symm
  have habs0 : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    have habs' : DifferentiableAt ℝ (fun x : ℝ => |x - 1/2|) ((0 : ℝ) + 1/2) := by simpa using habs
    simpa only [Function.comp_def, add_sub_cancel_right] using
      habs'.comp 0 (differentiableAt_id.add_const (1 / 2 : ℝ))
  exact not_differentiableAt_abs_zero habs0

/-- The smooth approximants form a Cauchy sequence in the actual inherited norm C¹ space with
no limit there. This directly proves the failure of completeness rather than only appealing to
boundedness of a closed graph.
Math Workspace anchor: h-b339519668bcf721 图像闭合但不连续的微分算子 -/
theorem unitIntervalC1Sup_incomplete_via_smooth_abs :
    ∃ u : ℕ → C1Sup, CauchySeq u ∧ (¬ ∃ f, Tendsto u atTop (𝓝 f)) ∧ ¬ CompleteSpace C1Sup := by
  let u (n : ℕ) : C1Sup := ⟨midpointSmoothAbsGraph n⟩
  have hv : Tendsto (fun n => V (u n)) atTop (𝓝 midpointAbsFunction) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => midpointSmoothAbs_error n)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hdist (m n : ℕ) : dist (u m) (u n) = dist (V (u m)) (V (u n)) := by
    simp only [dist_eq_norm, norm_unitIntervalC1Sup, map_sub]
  have hu : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [hdist]
    exact hN m hm n hn
  have hno : ¬ ∃ f, Tendsto u atTop (𝓝 f) := by
    rintro ⟨f, hf⟩
    have hlim : Tendsto (fun n => V (u n)) atTop (𝓝 (V f)) :=
      (unitIntervalC1Value_continuous.tendsto f).comp hf
    exact midpointAbs_not_C1 ⟨f, tendsto_nhds_unique hlim hv⟩
  refine ⟨u, hu, hno, ?_⟩
  intro hc
  letI : CompleteSpace C1Sup := hc
  exact hno (cauchySeq_tendsto_of_complete hu)

end MathLibrary.FunctionalAnalysis
