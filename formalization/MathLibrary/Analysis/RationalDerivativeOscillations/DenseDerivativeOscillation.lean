import MathLibrary.Analysis.RationalDerivativeOscillations.OscillatorySeries
import MathLibrary.Analysis.RationalDerivativeOscillations.RationalUnitEnumeration
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.UniformApproximation

namespace MathLibrary.Analysis

open Filter Set
open scoped Topology

private theorem continuousAt_kernelDeriv {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (deriv oscillatoryKernel) x := by
  have hInv : ContinuousAt (fun y : ℝ => y⁻¹) x := continuousAt_id.inv₀ hx
  have hSin := Real.continuous_sin.continuousAt.comp hInv
  have hCos := Real.continuous_cos.continuousAt.comp hInv
  have h : ContinuousAt (fun y : ℝ => 2 * y * Real.sin y⁻¹ - Real.cos y⁻¹) x :=
    (((continuousAt_const (y := (2 : ℝ))).mul continuousAt_id).mul hSin).sub hCos
  apply h.congr
  have hne : ∀ᶠ y in 𝓝 x, y ≠ 0 :=
    (isOpen_compl_singleton.mem_nhds (show x ∈ ({0} : Set ℝ)ᶜ from hx))
  filter_upwards [hne] with y hy
  exact (hasDerivAt_oscillatoryKernel_of_ne_zero hy).deriv.symm

private theorem continuousAt_derivativeSum {a c : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (hc : Summable fun j => |c j|)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (h : ∀ j, c j = 0 ∨ x ≠ a j) :
    ContinuousAt (fun y => ∑' j, c j * deriv oscillatoryKernel (y - a j)) x := by
  apply continuousAt_of_locally_uniform_approx_of_continuousAt
  intro u hu
  obtain ⟨n, hn⟩ := ((oscillatorySeries_uniformConvergence ha hc).2 u hu).exists
  have hTerm (j : ℕ) : ContinuousAt (fun y => c j * deriv oscillatoryKernel (y - a j)) x := by
    rcases h j with hZero | hNe
    · simp only [hZero, zero_mul]
      exact continuousAt_const
    · have hSub : ContinuousAt (fun y : ℝ => y - a j) x := continuousAt_id.sub continuousAt_const
      have hKernel : ContinuousAt (deriv oscillatoryKernel) ((fun y : ℝ => y - a j) x) :=
        continuousAt_kernelDeriv (sub_ne_zero.mpr hNe)
      exact (hKernel.comp' (f := fun y : ℝ => y - a j) hSub).const_mul (c j)
  have hSum (s : Finset ℕ) :
      ContinuousAt (fun y => ∑ j ∈ s, c j * deriv oscillatoryKernel (y - a j)) x := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, continuousAt_const]
    | @insert j s hj ih =>
      simpa only [Finset.sum_insert hj] using (hTerm j).add ih
  exact ⟨Icc 0 1, Icc_mem_nhds hx.1 hx.2, _, hSum (Finset.range n), hn⟩

private theorem deriv_eventuallyEq_derivativeSum {a c : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (hc : Summable fun j => |c j|)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (fun y => ∑' j, c j * oscillatoryKernel (y - a j)) =ᶠ[𝓝 x]
      (fun y => ∑' j, c j * deriv oscillatoryKernel (y - a j)) := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact (hasDerivAt_oscillatorySeries ha hc hy).deriv

/-- At a point distinct from all nonzero shifts, the actual ordinary derivative is continuous. -/
theorem continuousAt_deriv_oscillatorySeries_of_not_center {a c : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (hc : Summable fun j => |c j|)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (h : ∀ j, c j = 0 ∨ x ≠ a j) :
    ContinuousAt (deriv (fun y => ∑' j, c j * oscillatoryKernel (y - a j))) x :=
  (continuousAt_derivativeSum ha hc hx h).congr (deriv_eventuallyEq_derivativeSum ha hc hx).symm

/-- The ordinary derivative term series with the indicated shift omitted. -/
noncomputable def oscDerivativeTail (a c : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑' n, (if n = j then 0 else c n) * deriv oscillatoryKernel (x - a n)

theorem continuousAt_oscDerivativeTail {a c : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Ioo (0 : ℝ) 1) (hc : Summable fun j => |c j|)
    (hinj : Function.Injective a) (j : ℕ) :
    ContinuousAt (oscDerivativeTail a c j) (a j) := by
  unfold oscDerivativeTail
  refine continuousAt_derivativeSum (fun n => Ioo_subset_Icc_self (ha n)) ?_ (ha j) ?_
  · apply hc.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
    by_cases h : n = j <;> simp [h]
  · intro n
    by_cases h : n = j
    · simp [h]
    · exact Or.inr fun he => h (hinj he.symm)

theorem deriv_oscillatorySeries_split {a c : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (hc : Summable fun j => |c j|)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    deriv (fun y => ∑' n, c n * oscillatoryKernel (y - a n)) x =
      c j * deriv oscillatoryKernel (x - a j) + oscDerivativeTail a c j x := by
  have hs := (oscillatorySeries_summable_norms ha hc (Ioo_subset_Icc_self hx)).2.of_norm
  rw [(hasDerivAt_oscillatorySeries ha hc hx).deriv, hs.tsum_eq_add_tsum_ite j, oscDerivativeTail]
  congr 1
  apply tsum_congr
  intro n
  by_cases h : n = j <;> simp [h]

/-- The two actual shifted sequences have distinct derivative limits when the
indicated coefficient is nonzero.

Math Workspace anchor: h-53d861edd337591c
-/
theorem oscillatorySeries_deriv_center_limits {a c : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Ioo (0 : ℝ) 1) (hc : Summable fun j => |c j|)
    (hinj : Function.Injective a) (j : ℕ) :
    Tendsto (fun n => deriv (fun y => ∑' k, c k * oscillatoryKernel (y - a k))
      (a j + oddOscillationNode n)) atTop (𝓝 (c j + oscDerivativeTail a c j (a j))) ∧
    Tendsto (fun n => deriv (fun y => ∑' k, c k * oscillatoryKernel (y - a k))
      (a j + evenOscillationNode n)) atTop (𝓝 (-c j + oscDerivativeTail a c j (a j))) := by
  have hTail := continuousAt_oscDerivativeTail ha hc hinj j
  have hOdd : Tendsto (fun n => a j + oddOscillationNode n) atTop (𝓝 (a j)) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_oddOscillationNode_zero
  have hEven : Tendsto (fun n => a j + evenOscillationNode n) atTop (𝓝 (a j)) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_evenOscillationNode_zero
  have hOpen := Ioo_mem_nhds (ha j).1 (ha j).2
  constructor
  · refine (tendsto_const_nhds.add (hTail.tendsto.comp hOdd)).congr' ?_
    filter_upwards [hOdd hOpen] with n hn
    rw [deriv_oscillatorySeries_split (fun k => Ioo_subset_Icc_self (ha k)) hc hn j,
      add_sub_cancel_left, deriv_oscillatoryKernel_oddNode, mul_one]
    rfl
  · refine (tendsto_const_nhds.add (hTail.tendsto.comp hEven)).congr' ?_
    filter_upwards [hEven hOpen] with n hn
    rw [deriv_oscillatorySeries_split (fun k => Ioo_subset_Icc_self (ha k)) hc hn j,
      add_sub_cancel_left, deriv_oscillatoryKernel_evenNode, mul_neg_one]
    rfl

theorem not_continuousAt_deriv_oscillatorySeries_at_center {a c : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Ioo (0 : ℝ) 1) (hc : Summable fun j => |c j|)
    (hinj : Function.Injective a) (j : ℕ) (hj : c j ≠ 0) :
    ¬ ContinuousAt (deriv (fun y => ∑' n, c n * oscillatoryKernel (y - a n))) (a j) := by
  intro h
  obtain ⟨hOdd, hEven⟩ := oscillatorySeries_deriv_center_limits ha hc hinj j
  have hOddPoint : Tendsto (fun n => a j + oddOscillationNode n) atTop (𝓝 (a j)) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_oddOscillationNode_zero
  have hEvenPoint : Tendsto (fun n => a j + evenOscillationNode n) atTop (𝓝 (a j)) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_evenOscillationNode_zero
  have hEqual := (tendsto_nhds_unique hOdd (h.tendsto.comp hOddPoint)).trans
    (tendsto_nhds_unique hEven (h.tendsto.comp hEvenPoint)).symm
  exact hj (by linarith)

end MathLibrary.Analysis
