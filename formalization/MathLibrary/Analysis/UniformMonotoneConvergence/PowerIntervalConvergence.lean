import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.NormNum

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- On a closed interval of radius less than one the exact maximum of the power
error is its value at the right endpoint, and the convergence is uniform.

Math Workspace anchor: h-73b16df20f2f64d4
-/
theorem power_uniform_error_on_short_interval {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (∀ n : ℕ, sSup ((fun x : ℝ => |x ^ n - 0|) '' Icc 0 ρ) = ρ ^ n) ∧
      TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n) (fun _ => 0) atTop (Icc 0 ρ) := by
  have hBound (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 ρ) : |x ^ n - 0| ≤ ρ ^ n := by
    rw [sub_zero, abs_of_nonneg (pow_nonneg hx.1 _)]
    exact pow_le_pow_left₀ hx.1 hx.2 n
  refine ⟨?_, ?_⟩
  · intro n
    have hMem : ρ ^ n ∈ (fun x : ℝ => |x ^ n - 0|) '' Icc 0 ρ := by
      refine ⟨ρ, ⟨hρ, le_rfl⟩, ?_⟩
      simp [abs_of_nonneg (pow_nonneg hρ n)]
    have hUpper : BddAbove ((fun x : ℝ => |x ^ n - 0|) '' Icc 0 ρ) := by
      refine ⟨ρ ^ n, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      exact hBound n x hx
    apply le_antisymm _ (le_csSup hUpper hMem)
    apply csSup_le ⟨ρ ^ n, hMem⟩
    rintro y ⟨x, hx, rfl⟩
    exact hBound n x hx
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hT := Metric.tendsto_nhds.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ₁) ε hε
    filter_upwards [hT] with n hn x hx
    rw [dist_comm, Real.dist_eq]
    exact (hBound n x hx).trans_lt (by simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg hρ n)] using hn)

/-- The pointwise limit of powers on the unit interval has a jump at its right endpoint. -/
noncomputable def powerEndpointLimit (x : ℝ) : ℝ := if x = 1 then 1 else 0

/-- The right-endpoint jump prevents uniform convergence. In fact the supremum error
on the unit interval is one for each index.

Math Workspace anchor: h-73b16df20f2f64d4
-/
theorem power_unitInterval_counterexample :
    (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 (powerEndpointLimit x))) ∧
      (¬ ContinuousOn powerEndpointLimit (Icc 0 1)) ∧
      (∀ n : ℕ, sSup ((fun x : ℝ => |x ^ n - powerEndpointLimit x|) '' Icc 0 1) = 1) ∧
      ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n) powerEndpointLimit atTop (Icc 0 1) := by
  have hStep : ¬ ContinuousOn powerEndpointLimit (Icc 0 1) := by
    intro h
    have hOn := h 1 (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    have hFilter : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 :=
      le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Icc_mem_nhdsLT_of_mem (by norm_num : (1 : ℝ) ∈ Ioc 0 1)))
    have hOne : Tendsto powerEndpointLimit (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      simpa [powerEndpointLimit] using (hOn.mono_left hFilter)
    have hZeroEq : powerEndpointLimit =ᶠ[𝓝[<] (1 : ℝ)] fun _ => 0 := by
      filter_upwards [Ico_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
      simp [powerEndpointLimit, ne_of_lt hx.2]
    exact zero_ne_one (tendsto_nhds_unique ((tendsto_congr' hZeroEq).2 tendsto_const_nhds) hOne)
  refine ⟨?_, hStep, ?_, ?_⟩
  · intro x hx
    by_cases h : x = 1
    · subst x
      simp [powerEndpointLimit]
    · rw [powerEndpointLimit, if_neg h]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 (lt_of_le_of_ne hx.2 h)
  · intro n
    let E := (fun x : ℝ => |x ^ n - powerEndpointLimit x|) '' Icc 0 1
    have hUpper : 1 ∈ upperBounds E := by
      rintro y ⟨x, hx, rfl⟩
      change |x ^ n - powerEndpointLimit x| ≤ 1
      by_cases h : x = 1
      · subst x
        norm_num [powerEndpointLimit]
      · rw [powerEndpointLimit, if_neg h, sub_zero, abs_of_nonneg (pow_nonneg hx.1 _)]
        simpa using pow_le_pow_left₀ hx.1 hx.2 n
    apply le_antisymm (csSup_le (image_nonempty.mpr ⟨0, by norm_num⟩) hUpper)
    have hPow : Tendsto (fun x : ℝ => x ^ n) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hp : Continuous (fun x : ℝ => x ^ n) := continuous_id.pow n
      simpa using (hp.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto hPow
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
    have h := le_csSup (show BddAbove E from ⟨1, hUpper⟩)
      (show |x ^ n - powerEndpointLimit x| ∈ E from ⟨x, Ico_subset_Icc_self hx, rfl⟩)
    simpa [powerEndpointLimit, ne_of_lt hx.2, abs_of_nonneg (pow_nonneg hx.1 n)] using h
  · intro h
    exact hStep (h.continuousOn (Eventually.of_forall fun n => (continuous_id.pow n).continuousOn).frequently)

end MathLibrary.Analysis
