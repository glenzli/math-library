import MathLibrary.Analysis.RationalDerivativeOscillations.OscillatorySeries
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

private theorem hasDerivAt_linear_add {f : ℝ → ℝ} {d x : ℝ} (k : ℝ) (h : HasDerivAt f d x) :
    HasDerivAt (fun y => k * y + f y) (k + d) x := by
  simpa only [id_eq, mul_one] using (((hasDerivAt_id x).const_mul k).add h)

/-- A linear perturbation shifts the ordinary derivative by a constant throughout
an open neighborhood. It preserves precisely its continuity points in that neighborhood. -/
theorem continuousAt_deriv_linear_add_iff_on_Ioo {f : ℝ → ℝ} {a b k x : ℝ}
    (hDiff : ∀ y ∈ Ioo a b, DifferentiableAt ℝ f y) (hx : x ∈ Ioo a b) :
    ContinuousAt (deriv (fun y => k * y + f y)) x ↔ ContinuousAt (deriv f) x := by
  have hNear : (deriv (fun y => k * y + f y)) =ᶠ[𝓝 x] fun y => k + deriv f y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hasDerivAt_linear_add k (hDiff y hy).hasDerivAt).deriv
  have hConst : ContinuousAt (fun _ : ℝ => k) x := continuousAt_const
  constructor
  · intro h
    have hAdded := h.congr_of_eventuallyEq hNear.symm
    simpa only [add_sub_cancel_left] using hAdded.sub hConst
  · intro h
    exact (hConst.add h).congr_of_eventuallyEq hNear

private theorem continuousAt_deriv_of_monotoneOn_Ioo {f : ℝ → ℝ} {a b x : ℝ}
    (hDiff : ∀ y ∈ Ioo a b, DifferentiableAt ℝ f y) (hMono : MonotoneOn (deriv f) (Ioo a b))
    (hx : x ∈ Ioo a b) : ContinuousAt (deriv f) x := by
  have hDarboux (u v : ℝ) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (huv : u ≤ v)
      (m : ℝ) (hm₁ : deriv f u < m) (hm₂ : m < deriv f v) : m ∈ deriv f '' Ioo u v :=
    exists_hasDerivWithinAt_eq_of_gt_of_lt huv (fun y hy =>
      (hDiff y ⟨hu.1.trans_le hy.1, hy.2.trans_lt hv.2⟩).hasDerivAt.hasDerivWithinAt) hm₁ hm₂
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨y, hay, hyx⟩ := exists_between hx.1
    have hy : y ∈ Ioo a b := ⟨hay, hyx.trans hx.2⟩
    have hWitness : ∃ z ∈ Ioo a b, z < x ∧ l < deriv f z := by
      by_cases hly : l < deriv f y
      · exact ⟨y, hy, hyx, hly⟩
      · obtain ⟨m, hlm, hmx⟩ := exists_between hl
        obtain ⟨z, hz, rfl⟩ := hDarboux y x hy hx hyx.le m ((le_of_not_gt hly).trans_lt hlm) hmx
        exact ⟨z, ⟨hay.trans hz.1, hz.2.trans hx.2⟩, hz.2, hlm⟩
    obtain ⟨z, hz, hzx, hlz⟩ := hWitness
    filter_upwards [isOpen_Ioo.mem_nhds hx, Ioi_mem_nhds hzx] with y hy hzy
    exact hlz.trans_le (hMono hz hy (show z < y from hzy).le)
  · intro r hr
    obtain ⟨y, hxy, hyb⟩ := exists_between hx.2
    have hy : y ∈ Ioo a b := ⟨hx.1.trans hxy, hyb⟩
    have hWitness : ∃ z ∈ Ioo a b, x < z ∧ deriv f z < r := by
      by_cases hyr : deriv f y < r
      · exact ⟨y, hy, hxy, hyr⟩
      · obtain ⟨m, hxm, hmr⟩ := exists_between hr
        obtain ⟨z, hz, rfl⟩ := hDarboux x y hx hy hxy.le m hxm (hmr.trans_le (le_of_not_gt hyr))
        exact ⟨z, ⟨hx.1.trans hz.1, hz.2.trans hyb⟩, hz.1, hmr⟩
    obtain ⟨z, hz, hxz, hzr⟩ := hWitness
    filter_upwards [isOpen_Ioo.mem_nhds hx, Iio_mem_nhds hxz] with y hy hyz
    exact (hMono hy hz (show y < z from hyz).le).trans_lt hzr

/-- Darboux's theorem excludes either monotonicity direction for a derivative
that is discontinuous at an interior point. -/
theorem deriv_neither_monotoneOn_nor_antitoneOn_of_discontinuousAt_Ioo {f : ℝ → ℝ} {a b x : ℝ}
    (hDiff : ∀ y ∈ Ioo a b, DifferentiableAt ℝ f y) (hx : x ∈ Ioo a b)
    (hDisc : ¬ ContinuousAt (deriv f) x) :
    (¬ MonotoneOn (deriv f) (Ioo a b)) ∧ ¬ AntitoneOn (deriv f) (Ioo a b) := by
  refine ⟨fun h => hDisc (continuousAt_deriv_of_monotoneOn_Ioo hDiff h hx), ?_⟩
  intro hAnti
  have hNegMono : MonotoneOn (deriv (-f)) (Ioo a b) := by
    intro y hy z hz hyz
    simpa only [deriv.neg] using neg_le_neg (hAnti hy hz hyz)
  have hCont := continuousAt_deriv_of_monotoneOn_Ioo (f := -f) (fun y hy => (hDiff y hy).neg) hNegMono hx
  apply hDisc
  simpa only [deriv.neg', neg_neg] using hCont.neg

/-- The dyadic oscillatory sum gains a slope of at least one after adding `4x`.
The increment comparison and strict monotonicity include the endpoints. -/
theorem dyadicOscillatoryPerturbation_bounds {a : ℕ → ℝ} (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1)
    (hWeights : HasSum (fun j : ℕ => |(1 / 2 : ℝ) ^ (j + 1)|) 1) :
    let f := fun x => ∑' j, (1 / 2 : ℝ) ^ (j + 1) * oscillatoryKernel (x - a j)
    let F := fun x => 4 * x + f x
    (∀ x ∈ Ioo (0 : ℝ) 1, 1 ≤ deriv F x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y → y - x ≤ F y - F x) ∧
      StrictMonoOn F (Icc (0 : ℝ) 1) := by
  let f := fun x => ∑' j, (1 / 2 : ℝ) ^ (j + 1) * oscillatoryKernel (x - a j)
  let F := fun x => 4 * x + f x
  change (∀ x ∈ Ioo (0 : ℝ) 1, 1 ≤ deriv F x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y → y - x ≤ F y - F x) ∧
    StrictMonoOn F (Icc (0 : ℝ) 1)
  have hSum := hWeights.summable
  have hDF (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt F
      (4 + ∑' j, (1 / 2 : ℝ) ^ (j + 1) * deriv oscillatoryKernel (x - a j)) x :=
    hasDerivAt_linear_add 4 (hasDerivAt_oscillatorySeries ha hSum hx)
  have hLower (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 1 ≤ deriv F x := by
    rw [(hDF x hx).deriv]
    have hNorm : |∑' j, (1 / 2 : ℝ) ^ (j + 1) * deriv oscillatoryKernel (x - a j)| ≤ 3 := by
      simpa only [Real.norm_eq_abs, hWeights.tsum_eq, mul_one] using
        norm_oscillatorySeries_deriv_terms_le ha hSum (Ioo_subset_Icc_self hx)
    linarith [(abs_le.mp hNorm).1]
  have hFCont : ContinuousOn F (Icc (0 : ℝ) 1) :=
    (continuous_const.mul continuous_id).continuousOn.add (continuousOn_oscillatorySeries ha hSum)
  have hFDiff : DifferentiableOn ℝ F (interior (Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    exact fun x hx => (hDF x hx).differentiableAt.differentiableWithinAt
  have hGrowth := Convex.mul_sub_le_image_sub_of_le_deriv
    (convex_Icc (0 : ℝ) 1 : Convex ℝ (Icc (0 : ℝ) 1)) hFCont hFDiff (C := 1)
    (by simpa only [interior_Icc] using hLower)
  refine ⟨hLower, ?_, ?_⟩
  · intro x hx y hy hxy
    simpa only [one_mul] using hGrowth x hx y hy hxy
  · intro x hx y hy hxy
    have h := hGrowth x hx y hy hxy.le
    linarith

/-- The positive linear perturbation has exactly the same derivative-continuity
profile as the underlying dyadic sum, and neither direction of derivative monotonicity. -/
theorem dyadicOscillatoryPerturbation_deriv_profile {a : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1)
    (hWeights : Summable fun j : ℕ => |(1 / 2 : ℝ) ^ (j + 1)|)
    (hClass : ∀ x ∈ Ioo (0 : ℝ) 1, ContinuousAt
      (deriv fun y => ∑' j, (1 / 2 : ℝ) ^ (j + 1) * oscillatoryKernel (y - a j)) x ↔
      ¬ ∃ q : ℚ, (q : ℝ) = x) :
    let F := fun x => 4 * x + ∑' j, (1 / 2 : ℝ) ^ (j + 1) * oscillatoryKernel (x - a j)
    (∀ x ∈ Ioo (0 : ℝ) 1, ContinuousAt (deriv F) x ↔ ¬ ∃ q : ℚ, (q : ℝ) = x) ∧
      (¬ MonotoneOn (deriv F) (Ioo (0 : ℝ) 1)) ∧ ¬ AntitoneOn (deriv F) (Ioo (0 : ℝ) 1) := by
  let f := fun x => ∑' j, (1 / 2 : ℝ) ^ (j + 1) * oscillatoryKernel (x - a j)
  let F := fun x => 4 * x + f x
  have hfDiff (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ f x :=
    (hasDerivAt_oscillatorySeries ha hWeights hx).differentiableAt
  have hFDiff (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ F x :=
    (hasDerivAt_linear_add 4 (hfDiff x hx).hasDerivAt).differentiableAt
  have hProfile (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ContinuousAt (deriv F) x ↔ ¬ ∃ q : ℚ, (q : ℝ) = x :=
    (continuousAt_deriv_linear_add_iff_on_Ioo hfDiff hx).trans (hClass x hx)
  have hHalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hDisc : ¬ ContinuousAt (deriv F) (1 / 2) := by
    intro h
    exact (hProfile _ hHalf).mp h ⟨(1 / 2 : ℚ), by norm_num⟩
  exact ⟨hProfile, deriv_neither_monotoneOn_nor_antitoneOn_of_discontinuousAt_Ioo hFDiff hHalf hDisc⟩

end MathLibrary.Analysis
