import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- The actual forward difference quotient with step `1/n`. The convergence statements
only use positive, sufficiently large indices. -/
noncomputable def forwardDifferenceQuotient (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * (f (x + 1 / (n : ℝ)) - f x)

/-- The common forward displacement eventually stays inside the original closed domain. -/
theorem eventually_mapsTo_forwardShift_Icc {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ MapsTo (fun x : ℝ => x + 1 / (n : ℝ)) (Icc a b) (Icc 0 1) := by
  have hInv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hSmall : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) < 1 - b :=
    hInv.eventually (eventually_lt_nhds (sub_pos.mpr hb))
  filter_upwards [hSmall, eventually_gt_atTop (0 : ℕ)] with n hn hnPos
  refine ⟨hnPos, ?_⟩
  intro x hx
  have hNonneg : 0 ≤ 1 / (n : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg n)
  exact ⟨by linarith [hx.1, ha], by linarith [hx.2]⟩

/-- At a point with an ordinary derivative, the natural-indexed forward difference
quotients converge to that derivative. -/
theorem tendsto_forwardDifferenceQuotient_of_hasDerivAt {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) : Tendsto (fun n => forwardDifferenceQuotient f n x) atTop (𝓝 d) := by
  have hInv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (show 0 < 1 / (n : ℝ) from one_div_pos.mpr (Nat.cast_pos.mpr hn))
  simpa only [Function.comp_def, one_div, inv_inv, smul_eq_mul, forwardDifferenceQuotient]
    using hf.tendsto_slope_zero_right.comp hInv

/-- A nondegenerate internal closed interval contains a rational point at which a
postulated uniform limit of the forward quotients would force ordinary continuity of the derivative. -/
theorem not_exists_tendstoUniformlyOn_forwardDifferenceQuotient_of_rat_discontinuous
    {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hCont : ContinuousOn f (Icc 0 1)) (hDiff : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f x)
    (hRat : ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → ¬ ContinuousAt (deriv f) (q : ℝ)) :
    ¬ ∃ g : ℝ → ℝ, TendstoUniformlyOn (forwardDifferenceQuotient f) g atTop (Icc a b) := by
  have hDomain : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun _ hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hContEventually : ∀ᶠ n in atTop, ContinuousOn (forwardDifferenceQuotient f n) (Icc a b) := by
    filter_upwards [eventually_mapsTo_forwardShift_Icc ha hb] with n hn
    have hShift := hCont.comp (continuous_id.add continuous_const).continuousOn hn.2
    have hBase := hCont.mono (hDomain.trans Ioo_subset_Icc_self)
    exact (hShift.sub hBase).const_mul (n : ℝ)
  rintro ⟨g, hUniform⟩
  have hLimitCont := hUniform.continuousOn hContEventually.frequently
  have hEq : EqOn (deriv f) g (Icc a b) := by
    intro x hx
    exact tendsto_nhds_unique
      (tendsto_forwardDifferenceQuotient_of_hasDerivAt (hDiff x (hDomain hx)).hasDerivAt)
      (hUniform.tendsto_at hx)
  have hDerivativeCont := hLimitCont.congr hEq
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  have hq : (q : ℝ) ∈ Icc a b := ⟨hqa.le, hqb.le⟩
  exact hRat q (hDomain hq) ((hDerivativeCont (q : ℝ) hq).continuousAt (Icc_mem_nhds hqa hqb))

end MathLibrary.Analysis
