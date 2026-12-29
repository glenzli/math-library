import MathLibrary.GeometricMeasureTheory.BoxCovers.DiameterCoveringNumber
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

namespace MathLibrary.GeometricMeasureTheory

open Set Filter
open scoped Topology

variable {X : Type*} [MetricSpace X]

/-- The small positive real scales, tending to zero through the interval where
the logarithmic denominator is positive. -/
def boxScaleFilter : Filter ℝ := 𝓝[Ioo (0 : ℝ) 1] 0

private theorem boxScaleFilter_eq_nhdsGT : boxScaleFilter = 𝓝[>] (0 : ℝ) :=
  nhdsWithin_Ioo_eq_nhdsGT zero_lt_one

local instance : NeBot boxScaleFilter := by
  rw [boxScaleFilter_eq_nhdsGT]
  infer_instance

private theorem eventually_mem_boxScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 :=
  self_mem_nhdsWithin

/-- The logarithmic growth ratio using the least nonempty diameter cover.

Math Workspace anchor: h-a519f3c7941ac03f
-/
noncomputable def boxCoveringExponent (E : Set X) (r : ℝ) : ℝ :=
  Real.log (diameterCoveringNumber r E : ℝ) / Real.log (1 / r)

/-- The lower limit of the ratio along all sufficiently small positive scales.

Math Workspace anchor: h-a519f3c7941ac03f
-/
noncomputable def lowerBoxDimension (E : Set X) : ℝ :=
  Filter.liminf (boxCoveringExponent E) boxScaleFilter

/-- The upper limit of the ratio along all sufficiently small positive scales.

Math Workspace anchor: h-a519f3c7941ac03f
-/
noncomputable def upperBoxDimension (E : Set X) : ℝ :=
  Filter.limsup (boxCoveringExponent E) boxScaleFilter

/-- A set has box dimension s when both box dimensions equal s.

Math Workspace anchor: h-a519f3c7941ac03f
-/
def HasBoxDimension (E : Set X) (s : ℝ) : Prop :=
  lowerBoxDimension E = s ∧ upperBoxDimension E = s

private theorem log_boxScale_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < Real.log (1 / r) :=
  Real.log_pos ((lt_div_iff₀ hr.1).2 (by simpa only [one_mul] using hr.2))

private theorem tendsto_log_boxScale : Tendsto (fun r : ℝ => Real.log (1 / r)) boxScaleFilter atTop := by
  rw [boxScaleFilter_eq_nhdsGT]
  simpa only [Function.comp_def, one_div] using
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

private theorem tendsto_const_div_log_boxScale (C : ℝ) :
    Tendsto (fun r : ℝ => C / Real.log (1 / r)) boxScaleFilter (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero] using tendsto_log_boxScale.inv_tendsto_atTop.const_mul C

private theorem eventually_boxCoveringExponent_nonneg {E : Set X} (hE : TotallyBounded E)
    (hne : E.Nonempty) : ∀ᶠ r in boxScaleFilter, 0 ≤ boxCoveringExponent E r := by
  filter_upwards [eventually_mem_boxScales] with r hr
  have hN : 1 ≤ (diameterCoveringNumber r E : ℝ) := by
    exact_mod_cast diameterCoveringNumber_pos hr.1 hE hne
  exact div_nonneg (Real.log_nonneg hN) (log_boxScale_pos hr).le

/-- A constant times an inverse power gives an upper bound on both box exponents. -/
theorem boxDimensions_bounds_of_covering_number {E : Set X} (hE : TotallyBounded E)
    (hne : E.Nonempty) (d : ℕ) {C : ℝ} (hC : 0 < C)
    (hN : ∀ r ∈ Ioo (0 : ℝ) 1, (diameterCoveringNumber r E : ℝ) ≤ C * (1 / r)^d) :
    0 ≤ lowerBoxDimension E ∧ lowerBoxDimension E ≤ upperBoxDimension E ∧
      upperBoxDimension E ≤ (d : ℝ) := by
  have hBelow := isBoundedUnder_of_eventually_ge (eventually_boxCoveringExponent_nonneg hE hne)
  have hRatio : ∀ᶠ r in boxScaleFilter,
      boxCoveringExponent E r ≤ (d : ℝ) + Real.log C / Real.log (1 / r) := by
    filter_upwards [eventually_mem_boxScales] with r hr
    have hlog := log_boxScale_pos hr
    have hPow : 0 < (1 / r)^d := by
      have hr0 := hr.1
      positivity
    have hNpos : 0 < (diameterCoveringNumber r E : ℝ) := by
      exact_mod_cast diameterCoveringNumber_pos hr.1 hE hne
    apply (div_le_iff₀ hlog).2
    calc
      Real.log (diameterCoveringNumber r E : ℝ) ≤ Real.log (C * (1 / r)^d) :=
        Real.log_le_log hNpos (hN r hr)
      _ = _ := by
        rw [Real.log_mul hC.ne' hPow.ne', Real.log_pow, add_mul, div_mul_cancel₀ _ hlog.ne', add_comm]
  have hTendsto :
      Tendsto (fun r : ℝ => (d : ℝ) + Real.log C / Real.log (1 / r)) boxScaleFilter (𝓝 (d : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_div_log_boxScale (Real.log C))
  have hUpper (z : ℝ) (hz : (d : ℝ) < z) : ∀ᶠ r in boxScaleFilter, boxCoveringExponent E r ≤ z :=
    (hRatio.and ((tendsto_order.1 hTendsto).2 z hz)).mono fun _ hx => hx.1.trans hx.2.le
  have hAbove := isBoundedUnder_of_eventually_le (hUpper ((d : ℝ) + 1) (by linarith))
  refine ⟨le_liminf_of_le hAbove.isCoboundedUnder_ge (eventually_boxCoveringExponent_nonneg hE hne),
    liminf_le_limsup hAbove hBelow, ?_⟩
  refine le_of_forall_gt fun z hz => ?_
  have hMid : (d : ℝ) < ((d : ℝ) + z) / 2 := by linarith
  exact (limsup_le_of_le hBelow.isCoboundedUnder_le (hUpper _ hMid)).trans_lt (by linarith)

/-- A nonempty finite set has box dimension zero.

Math Workspace anchor: h-a519f3c7941ac03f
-/
theorem hasBoxDimension_zero_of_finite {E : Set X} (hE : E.Finite) (hne : E.Nonempty) :
    HasBoxDimension E 0 := by
  have hAbove : ∀ᶠ r in boxScaleFilter,
      boxCoveringExponent E r ≤ Real.log (E.ncard : ℝ) / Real.log (1 / r) := by
    filter_upwards [eventually_mem_boxScales] with r hr
    have hNpos : 0 < (diameterCoveringNumber r E : ℝ) := by
      exact_mod_cast diameterCoveringNumber_pos hr.1 hE.totallyBounded hne
    have hN : (diameterCoveringNumber r E : ℝ) ≤ (E.ncard : ℝ) := by
      exact_mod_cast diameterCoveringNumber_le_ncard (r := r) hE
    exact div_le_div_of_nonneg_right (Real.log_le_log hNpos hN) (log_boxScale_pos hr).le
  have hTendsto := squeeze_zero' (eventually_boxCoveringExponent_nonneg hE.totallyBounded hne)
    hAbove (tendsto_const_div_log_boxScale _)
  exact ⟨hTendsto.liminf_eq, hTendsto.limsup_eq⟩

/-- Taking the closure preserves both box dimensions via the exact equality
of the diameter covering numbers at every positive scale.

Math Workspace anchor: h-ee7f3b02257a3e42
-/
theorem boxDimensions_closure {E : Set X} (hE : TotallyBounded E) :
    lowerBoxDimension E = lowerBoxDimension (closure E) ∧
      upperBoxDimension E = upperBoxDimension (closure E) := by
  have hEq : boxCoveringExponent E =ᶠ[boxScaleFilter] boxCoveringExponent (closure E) := by
    filter_upwards [eventually_mem_boxScales] with r hr
    simp only [boxCoveringExponent, diameterCoveringNumber_closure hr.1 hE]
  exact ⟨liminf_congr hEq, limsup_congr hEq⟩

end MathLibrary.GeometricMeasureTheory
