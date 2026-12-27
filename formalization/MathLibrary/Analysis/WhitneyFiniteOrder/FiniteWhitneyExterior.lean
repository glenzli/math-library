import MathLibrary.Analysis.WhitneyFiniteOrder.FiniteWhitneyGluedJet

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Filter Set MathLibrary.Analysis.Whitney
open scoped ContDiff Topology

/-- Every exterior point has one smooth local model for all derivative candidates. -/
theorem gluedJet_locally_iteratedDeriv_of_notMem {E : Set ℝ} (hE : IsCompact E)
    {a b x : ℝ} (ha : IsLeast E a) (hb : IsGreatest E b) (hx : x ∉ E)
    (m : ℕ) (f : ℕ → ℝ → ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∀ j ≤ m,
      gluedJet m j E f χ a b =ᶠ[𝓝 x] iteratedDeriv j F := by
  rcases compact_complement_gap_cases hE ha hb hx with hLeft | hRight | ⟨g, hg⟩
  · refine ⟨jetTaylor m 0 f a, contDiff_jetTaylor_zero m f a, fun j hj => ?_⟩
    rw [iteratedDeriv_jetTaylor_zero hj]
    filter_upwards [isOpen_Iio.mem_nhds hLeft] with y hy
    exact gluedJet_eqOn_left m j f χ ha hy
  · refine ⟨jetTaylor m 0 f b, contDiff_jetTaylor_zero m f b, fun j hj => ?_⟩
    rw [iteratedDeriv_jetTaylor_zero hj]
    filter_upwards [isOpen_Ioi.mem_nhds hRight] with y hy
    exact gluedJet_eqOn_right m j f χ ha hb hy
  · refine ⟨gapSmoothBlend m f χ g.left g.right, contDiff_gapSmoothBlend m f hχ g.left g.right,
      fun j _ => ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hg] with y hy
    exact gluedJet_eqOn_gap m j f χ a b g hy

/-- The interpolant is locally smooth on the full complement of the compact set. -/
theorem contDiffOn_gluedJet_off {E : Set ℝ} (hE : IsCompact E)
    {a b : ℝ} (ha : IsLeast E a) (hb : IsGreatest E b)
    (m : ℕ) (f : ℕ → ℝ → ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiffOn ℝ ∞ (gluedJet m 0 E f χ a b) Eᶜ := by
  intro x hx
  obtain ⟨F, hF, hLocal⟩ := gluedJet_locally_iteratedDeriv_of_notMem hE ha hb hx m f hχ
  have hNear : gluedJet m 0 E f χ a b =ᶠ[𝓝 x] F := by
    simpa only [iteratedDeriv_zero] using hLocal 0 (Nat.zero_le m)
  exact (hF.contDiffAt.congr_of_eventuallyEq hNear).contDiffWithinAt

/-- Each derivative candidate is continuous at exterior points. -/
theorem continuousAt_gluedJet_off {E : Set ℝ} (hE : IsCompact E) {a b x : ℝ}
    (ha : IsLeast E a) (hb : IsGreatest E b) (hx : x ∉ E)
    (m : ℕ) (f : ℕ → ℝ → ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {j : ℕ} (hj : j ≤ m) : ContinuousAt (gluedJet m j E f χ a b) x := by
  obtain ⟨F, hF, hLocal⟩ := gluedJet_locally_iteratedDeriv_of_notMem hE ha hb hx m f hχ
  have hCont := ((contDiff_infty.mp hF) j).continuous_iteratedDeriv' j
  exact hCont.continuousAt.congr (hLocal j hj).symm

/-- On the complement the actual derivative of each candidate is the next candidate. -/
theorem hasDerivAt_gluedJet_off {E : Set ℝ} (hE : IsCompact E) {a b x : ℝ}
    (ha : IsLeast E a) (hb : IsGreatest E b) (hx : x ∉ E)
    (m : ℕ) (f : ℕ → ℝ → ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {j : ℕ} (hj : j < m) :
    HasDerivAt (gluedJet m j E f χ a b) (gluedJet m (j + 1) E f χ a b x) x := by
  obtain ⟨F, hF, hLocal⟩ := gluedJet_locally_iteratedDeriv_of_notMem hE ha hb hx m f hχ
  have hFinite : ContDiff ℝ (j + 1) F := by
    simpa only [Nat.cast_add, Nat.cast_one] using (contDiff_infty.mp hF) (j + 1)
  have hDiffer := (hFinite.differentiable_iteratedDeriv' j).differentiableAt (x := x)
  rw [(hLocal (j + 1) (Nat.succ_le_of_lt hj)).eq_of_nhds, iteratedDeriv_succ]
  exact hDiffer.hasDerivAt.congr_of_eventuallyEq (hLocal j hj.le)

end MathLibrary.Analysis.WhitneyFiniteOrder
