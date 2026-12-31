import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One and two loss peaks of Maxwell spectra -/

namespace MathLibrary.MathematicalRheology

open Filter Set
open scoped Topology

/-- The loss modulus of one Maxwell branch, as a function of frequency.

Math Workspace anchor: h-9a8904430e9987bd
-/
noncomputable def maxwellBranchLoss (E τ ω : ℝ) : ℝ :=
  E * (ω * τ) / (1 + (ω * τ) ^ 2)

/-- The derivative of the loss modulus with respect to frequency.

Math Workspace anchor: h-9a8904430e9987bd
-/
theorem hasDerivAt_maxwellBranchLoss (E τ ω : ℝ) :
    HasDerivAt (maxwellBranchLoss E τ)
      (E * τ * (1 - (ω * τ) ^ 2) / (1 + (ω * τ) ^ 2) ^ 2) ω := by
  have hX : HasDerivAt (fun t : ℝ => t * τ) τ ω := by
    simpa using (hasDerivAt_id ω).mul_const τ
  have hSq : HasDerivAt (fun t : ℝ => (t * τ) ^ 2) (2 * (ω * τ) * τ) ω := by
    simpa using hX.fun_pow 2
  have hD := hSq.const_add 1
  have hDen : 1 + (ω * τ) ^ 2 ≠ 0 := by positivity
  refine ((hX.const_mul E).fun_div hD hDen).congr_deriv ?_
  ring

/-- A single positive branch rises to its unique positive-frequency peak and
then falls.

Math Workspace anchor: h-9a8904430e9987bd
-/
theorem maxwell_unique_loss_peak {E τ : ℝ} (hE : 0 < E) (hτ : 0 < τ) :
    StrictMonoOn (maxwellBranchLoss E τ) (Ioc 0 (1 / τ)) ∧
    StrictAntiOn (maxwellBranchLoss E τ) (Ici (1 / τ)) ∧
    ∀ ω > 0, IsLocalMax (maxwellBranchLoss E τ) ω ↔ ω = 1 / τ := by
  have hPeak : 0 < 1 / τ := one_div_pos.mpr hτ
  have hPos {ω : ℝ} (hω : 0 < ω) (h : ω < 1 / τ) : 0 < deriv (maxwellBranchLoss E τ) ω := by
    have hx : ω * τ < 1 := (lt_div_iff₀ hτ).mp h
    have hx₀ : 0 < ω * τ := mul_pos hω hτ
    have hs : 0 < 1 - (ω * τ) ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < 1 + ω * τ by linarith)]
    rw [(hasDerivAt_maxwellBranchLoss E τ ω).deriv]
    exact div_pos (mul_pos (mul_pos hE hτ) hs) (by positivity)
  have hNeg {ω : ℝ} (h : 1 / τ < ω) : deriv (maxwellBranchLoss E τ) ω < 0 := by
    have hx : 1 < ω * τ := (div_lt_iff₀ hτ).mp h
    have hs : 1 - (ω * τ) ^ 2 < 0 := by
      nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < ω * τ + 1 by linarith)]
    rw [(hasDerivAt_maxwellBranchLoss E τ ω).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hE hτ) hs) (by positivity)
  have hCont : Continuous (maxwellBranchLoss E τ) :=
    continuous_iff_continuousAt.mpr fun ω => (hasDerivAt_maxwellBranchLoss E τ ω).continuousAt
  have hMono : StrictMonoOn (maxwellBranchLoss E τ) (Ioc 0 (1 / τ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) hCont.continuousOn
    rw [interior_Ioc]
    exact fun ω h => hPos h.1 h.2
  have hAnti : StrictAntiOn (maxwellBranchLoss E τ) (Ici (1 / τ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) hCont.continuousOn
    rw [interior_Ici]
    exact fun ω h => hNeg h
  refine ⟨hMono, hAnti, fun ω hω => ⟨?_, ?_⟩⟩
  · intro hMax
    rcases lt_trichotomy ω (1 / τ) with h | h | h
    · exact ((hPos hω h).ne' hMax.deriv_eq_zero).elim
    · exact h
    · exact ((hNeg h).ne hMax.deriv_eq_zero).elim
  · rintro rfl
    have hMax : IsMaxOn (maxwellBranchLoss E τ) (Ioi 0) (1 / τ) := by
      intro y hy
      rcases le_total y (1 / τ) with h | h
      · exact hMono.monotoneOn ⟨hy, h⟩ ⟨hPeak, le_rfl⟩ h
      · exact hAnti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
    exact hMax.isLocalMax (Ioi_mem_nhds hPeak)

/-- The specific two-branch loss from Exercise 3.5.

Math Workspace anchor: h-9a8904430e9987bd
-/
noncomputable def twoMaxwellLoss (ω : ℝ) : ℝ :=
  maxwellBranchLoss 1 1 ω + maxwellBranchLoss 1 100 ω

private theorem local_max_between {f : ℝ → ℝ} (hf : Continuous f) {a m b : ℝ}
    (ha : a < m) (hb : m < b) (hleft : f a < f m) (hright : f b < f m) :
    ∃ x ∈ Ioo a b, IsLocalMax f x := by
  obtain ⟨x, hx, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨m, ha.le, hb.le⟩ hf.continuousOn
  have hCompare := hMax (show m ∈ Icc a b from ⟨ha.le, hb.le⟩)
  have hxLeft : a < x := by
    by_contra hn
    rw [le_antisymm (le_of_not_gt hn) hx.1] at hCompare
    exact (not_le_of_gt hleft) hCompare
  have hxRight : x < b := by
    by_contra hn
    rw [le_antisymm hx.2 (le_of_not_gt hn)] at hCompare
    exact (not_le_of_gt hright) hCompare
  have hMem : x ∈ Ioo a b := ⟨hxLeft, hxRight⟩
  exact ⟨x, hMem, hMax.isLocalMax
    (mem_of_superset (isOpen_Ioo.mem_nhds hMem) Ioo_subset_Icc_self)⟩

/-- The exact comparison values from the two-branch example.

Math Workspace anchor: h-9a8904430e9987bd
-/
theorem two_maxwell_loss_comparison :
    twoMaxwellLoss (1 / 100) = 1 / 2 + 100 / 10001 ∧
    twoMaxwellLoss 1 = 1 / 2 + 100 / 10001 ∧
    twoMaxwellLoss (1 / 10) = 20 / 101 := by
  norm_num [twoMaxwellLoss, maxwellBranchLoss]

/-- Compact maxima below and above the common comparison frequency give two
distinct positive-frequency local peaks.

Math Workspace anchor: h-9a8904430e9987bd
-/
theorem two_maxwell_loss_peaks :
    ∃ x y : ℝ, 0 < x ∧ x < 1 / 10 ∧ 1 / 10 < y ∧
      IsLocalMax twoMaxwellLoss x ∧ IsLocalMax twoMaxwellLoss y := by
  have hCont E τ : Continuous (maxwellBranchLoss E τ) :=
    continuous_iff_continuousAt.mpr fun ω => (hasDerivAt_maxwellBranchLoss E τ ω).continuousAt
  have hTwo : Continuous twoMaxwellLoss := (hCont 1 1).add (hCont 1 100)
  have hLeft : twoMaxwellLoss (1 / 1000) < twoMaxwellLoss (1 / 100) := by
    norm_num [twoMaxwellLoss, maxwellBranchLoss]
  have hMidL : twoMaxwellLoss (1 / 10) < twoMaxwellLoss (1 / 100) := by
    rw [two_maxwell_loss_comparison.2.2, two_maxwell_loss_comparison.1]
    norm_num
  have hMidR : twoMaxwellLoss (1 / 10) < twoMaxwellLoss 1 := by
    rw [two_maxwell_loss_comparison.2.2, two_maxwell_loss_comparison.2.1]
    norm_num
  have hRight : twoMaxwellLoss 10 < twoMaxwellLoss 1 := by
    norm_num [twoMaxwellLoss, maxwellBranchLoss]
  obtain ⟨x, hx, hxMax⟩ := local_max_between hTwo (by norm_num) (by norm_num) hLeft hMidL
  obtain ⟨y, hy, hyMax⟩ := local_max_between hTwo (by norm_num) (by norm_num) hMidR hRight
  exact ⟨x, y, lt_trans (by norm_num) hx.1, hx.2, hy.1, hxMax, hyMax⟩

end MathLibrary.MathematicalRheology
