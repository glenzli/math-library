import MathLibrary.Analysis.InverseImplicit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic.FinCases

/-! # Quantitative examples for the normalized inverse -/

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace MathLibrary.Analysis

/-- If the differential error of a normalized map grows at most linearly
with distance from the origin, the inverse error has the quadratic bound
on the whole closed parameter ball. -/
theorem normalized_inverse_quadratic_estimate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : E → E} {W : Set E} {r M : ℝ} {q : ℝ≥0}
    (hW : IsOpen W) (hBW : Metric.closedBall (0 : E) r ⊆ W)
    (hr : 0 < r) (hq : q < 1) (hM : 0 ≤ M) (hG0 : G 0 = 0)
    (hG : ContDiffOn ℝ 1 G W)
    (hqBound : ∀ z ∈ Metric.closedBall (0 : E) r,
      ‖fderiv ℝ G z - ContinuousLinearMap.id ℝ E‖ ≤ (q : ℝ))
    (hMBound : ∀ z ∈ Metric.closedBall (0 : E) r,
      ‖fderiv ℝ G z - ContinuousLinearMap.id ℝ E‖ ≤ M * ‖z‖) :
    ∃ H : E → E, ∀ w, ‖w‖ ≤ (1 - (q : ℝ)) * r →
      H w ∈ Metric.closedBall (0 : E) r ∧ G (H w) = w ∧
      (∀ z ∈ Metric.closedBall (0 : E) r, G z = w → z = H w) ∧
      ‖H w - w‖ ≤ M / (2 * (1 - (q : ℝ)) ^ 2) * ‖w‖ ^ 2 := by
  have hd (z : E) (hz : z ∈ Metric.closedBall (0 : E) r) : DifferentiableAt ℝ G z :=
    ((hG z (hBW hz)).contDiffAt (hW.mem_nhds (hBW hz))).differentiableAt (by decide)
  obtain ⟨H, hH, _⟩ := (solve_normalized_map_on_closed_ball hr hq hG0 hd hqBound).2
  refine ⟨H, fun w hw ↦ ?_⟩
  obtain ⟨hh, he, hunique, _, hnorm, _⟩ := hH w hw
  let h := H w
  let g (t : ℝ) := G (t • h) - t • h
  let speed (t : ℝ) := (M * ‖h‖ ^ 2) * t
  have hline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • h ∈ Metric.closedBall (0 : E) r := by
    have hhr : ‖h‖ ≤ r := by simpa [h, Metric.mem_closedBall, dist_eq_norm] using hh
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans hhr
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g ((fderiv ℝ G (t • h) - ContinuousLinearMap.id ℝ E) h) t := by
    have htD : HasDerivAt (fun s : ℝ ↦ s • h) h t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const h
    exact ((hd _ (hline t ht)).hasFDerivAt.sub (hasFDerivAt_id (t • h))).comp_hasDerivAt t htD
  have hspeed (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ‖deriv g t‖ ≤ speed t := by
    have ht' := Ioo_subset_Icc_self ht
    rw [(hg t ht').deriv]
    calc
      _ ≤ ‖fderiv ℝ G (t • h) - ContinuousLinearMap.id ℝ E‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * ‖t • h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (hMBound _ (hline t ht')) (norm_nonneg h)
      _ = speed t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        dsimp [speed]
        ring
  have hspeed_cont : Continuous speed := continuous_const.mul continuous_id
  have hgdiff := norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall hspeed) (hspeed_cont.intervalIntegrable 0 1)
  have hg0 : g 0 = 0 := by simp [g, hG0]
  have hg1 : g 1 = G h - h := by simp [g]
  rw [hg0, hg1, sub_zero] at hgdiff
  have hscale : 0 < 1 - (q : ℝ) := sub_pos.mpr (by exact_mod_cast hq)
  refine ⟨hh, he, hunique, ?_⟩
  calc
    ‖H w - w‖ = ‖G h - h‖ := by rw [norm_sub_rev, show G h = w from he]
    _ ≤ ∫ t in (0 : ℝ)..1, speed t := hgdiff
    _ = M / 2 * ‖h‖ ^ 2 := by
      dsimp [speed]
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    _ ≤ M / 2 * (‖w‖ / (1 - (q : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg h) hnorm _) (by positivity)
    _ = M / (2 * (1 - (q : ℝ)) ^ 2) * ‖w‖ ^ 2 := by
      rw [div_pow]
      field_simp [hscale.ne']

private abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)

private def planePoint (x y : ℝ) : EuclideanPlane := WithLp.toLp 2 ![x, y]

private noncomputable def verticalProjection : EuclideanPlane →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1

private noncomputable def horizontalUnit : EuclideanPlane := PiLp.single 2 0 1

private noncomputable def shearRankOne : EuclideanPlane →L[ℝ] EuclideanPlane :=
  verticalProjection.smulRight horizontalUnit

/-- The polynomial shear `(s,t) ↦ (s+t²,t)` on the Euclidean plane. -/
noncomputable def quadraticShear (x : EuclideanPlane) : EuclideanPlane :=
  x + x 1 ^ 2 • horizontalUnit

private theorem quadraticShear_smooth : ContDiff ℝ 1 quadraticShear :=
  contDiff_id.add ((verticalProjection.contDiff.pow 2).smul contDiff_const)

private theorem quadraticShear_zero : quadraticShear 0 = 0 := by
  simp [quadraticShear]

private theorem quadraticShear_derivative (x : EuclideanPlane) :
    HasFDerivAt quadraticShear
      (ContinuousLinearMap.id ℝ EuclideanPlane + (2 * x 1) • shearRankOne) x := by
  have hp : HasFDerivAt (fun z : EuclideanPlane ↦ z 1 ^ 2) ((2 * x 1) • verticalProjection) x := by
    simpa [verticalProjection] using verticalProjection.hasFDerivAt.pow 2
  have he : ((2 * x 1) • verticalProjection).smulRight horizontalUnit = (2 * x 1) • shearRankOne := by
    apply ContinuousLinearMap.ext
    intro v
    change ((2 * x 1) * v 1) • horizontalUnit = (2 * x 1) • (v 1 • horizontalUnit)
    rw [smul_smul]
  have hd := (hasFDerivAt_id x).add (hp.smul_const horizontalUnit)
  rw [he] at hd
  exact hd

private theorem shearRankOne_norm : ‖shearRankOne‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖v 1 • horizontalUnit‖ ≤ 1 * ‖v‖
    simpa [horizontalUnit, norm_smul, PiLp.norm_single] using PiLp.norm_apply_le v 1
  · let e₂ : EuclideanPlane := PiLp.single 2 1 1
    have he₂ : ‖e₂‖ = 1 := by simp [e₂, PiLp.norm_single]
    calc
      (1 : ℝ) = ‖shearRankOne e₂‖ := by
        change 1 = ‖e₂ 1 • horizontalUnit‖
        simp [e₂, horizontalUnit, PiLp.norm_single]
      _ ≤ ‖shearRankOne‖ * ‖e₂‖ := shearRankOne.le_opNorm e₂
      _ = ‖shearRankOne‖ := by rw [he₂, mul_one]

/-- The differential error of the shear sends `(p₁,p₂)` to `(2tp₂,0)`
and has Euclidean operator norm exactly `2|t|`. -/
theorem quadratic_shear_differential (x v : EuclideanPlane) :
    (fderiv ℝ quadraticShear x - ContinuousLinearMap.id ℝ EuclideanPlane) v =
      WithLp.toLp 2 ![2 * x 1 * v 1, 0] ∧
    ‖fderiv ℝ quadraticShear x - ContinuousLinearMap.id ℝ EuclideanPlane‖ = 2 * |x 1| := by
  rw [(quadraticShear_derivative x).fderiv, add_sub_cancel_left]
  constructor
  · change (2 * x 1) • (v 1 • horizontalUnit) = _
    rw [smul_smul]
    ext i
    fin_cases i <;> simp [horizontalUnit]
  · simp [norm_smul, shearRankOne_norm, Real.norm_eq_abs]

/-- At parameter `(1/16,1/16)` the normalized shear iteration is stationary
from its second iterate. The whole radius `1/8` uses Lipschitz constant 2. -/
theorem quadratic_shear_contraction_example :
    let w : EuclideanPlane := WithLp.toLp 2 ![1 / 16, 1 / 16]
    let h₁ : EuclideanPlane := w
    let h₂ : EuclideanPlane := WithLp.toLp 2 ![15 / 256, 1 / 16]
    let T := fun x : EuclideanPlane ↦ w + x - quadraticShear x
    ContDiff ℝ 1 quadraticShear ∧ quadraticShear 0 = 0 ∧
    (∀ x ∈ Metric.closedBall (0 : EuclideanPlane) (1 / 4),
      ‖fderiv ℝ quadraticShear x - ContinuousLinearMap.id ℝ EuclideanPlane‖ ≤ 1 / 2) ∧
    ‖w‖ < 1 / 8 ∧ T^[1] 0 = h₁ ∧ (∀ n : ℕ, T^[n + 2] 0 = h₂) ∧
    ∃ H : EuclideanPlane → EuclideanPlane,
      H w = h₂ ∧
      (∀ a, ‖a‖ ≤ 1 / 8 → H a ∈ Metric.closedBall 0 (1 / 4) ∧ quadraticShear (H a) = a ∧
        ∀ b ∈ Metric.closedBall 0 (1 / 4), quadraticShear b = a → b = H a) ∧
      ∀ a b, ‖a‖ ≤ 1 / 8 → ‖b‖ ≤ 1 / 8 → ‖H a - H b‖ ≤ 2 * ‖a - b‖ := by
  intro w h₁ h₂ T
  have hbound (x : EuclideanPlane) (hx : x ∈ Metric.closedBall (0 : EuclideanPlane) (1 / 4)) :
      ‖fderiv ℝ quadraticShear x - ContinuousLinearMap.id ℝ EuclideanPlane‖ ≤ 1 / 2 := by
    have hxr : ‖x‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hv : |x 1| ≤ ‖x‖ := PiLp.norm_apply_le x 1
    rw [(quadratic_shear_differential x 0).2]
    linarith
  have hwsq : ‖w‖ ^ 2 = 2 / 256 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [w, PiLp.toLp_apply, Real.norm_eq_abs]
  have hw : ‖w‖ < 1 / 8 := by
    by_contra! hn
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) hn 2
    rw [hwsq] at hp
    norm_num at hp
  have hT (v : EuclideanPlane) : T v = planePoint (1 / 16 - v 1 ^ 2) (1 / 16) := by
    ext i
    fin_cases i <;> simp [T, w, quadraticShear, horizontalUnit, planePoint, PiLp.toLp_apply]
    ring
  have ht₀ : T 0 = h₁ := by rw [hT]; ext i; fin_cases i <;> simp [h₁, w, planePoint, PiLp.toLp_apply]
  have ht₁ : T h₁ = h₂ := by rw [hT]; ext i; fin_cases i <;> norm_num [h₁, h₂, w, planePoint, PiLp.toLp_apply]
  have ht₂ : T h₂ = h₂ := by rw [hT]; ext i; fin_cases i <;> norm_num [h₂, planePoint, PiLp.toLp_apply]
  have hs₁ : T^[1] 0 = h₁ := by simpa only [Function.iterate_one] using ht₀
  have hs₂ (n : ℕ) : T^[n + 2] 0 = h₂ := by
    induction n with
    | zero =>
        change T^[1 + 1] 0 = h₂
        rw [Function.iterate_succ_apply', hs₁, ht₁]
    | succ n ih =>
        rw [show n.succ + 2 = (n + 2) + 1 by omega, Function.iterate_succ_apply', ih, ht₂]
  refine ⟨quadraticShear_smooth, quadraticShear_zero, hbound, hw, hs₁, hs₂, ?_⟩
  let q : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hq : q < 1 := by exact_mod_cast (show (1 / 2 : ℝ) < 1 by norm_num)
  have hρ : (1 - (q : ℝ)) * (1 / 4) = 1 / 8 := by norm_num [q]
  obtain ⟨H, hH, hLip⟩ := (solve_normalized_map_on_closed_ball (r := 1 / 4) (q := q)
    (by norm_num) hq quadraticShear_zero
    (fun x _ ↦ (quadraticShear_smooth.differentiable (by decide)) x) hbound).2
  have hTw := (hH w (by rw [hρ]; exact hw.le)).2.2.2.1
  have hconst : Tendsto (fun n : ℕ ↦ T^[n] 0) atTop (𝓝 h₂) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    change h₂ = T^[n] 0
    exact ((Nat.sub_add_cancel hn) ▸ hs₂ (n - 2)).symm
  refine ⟨H, tendsto_nhds_unique hTw hconst, fun a ha ↦ ?_, fun a b ha hb ↦ ?_⟩
  · obtain ⟨hIn, hEq, hUniq, _⟩ := hH a (by rwa [hρ])
    exact ⟨hIn, hEq, hUniq⟩
  · have hl := hLip a b (by rwa [hρ]) (by rwa [hρ])
    change ‖H a - H b‖ ≤ ‖a - b‖ / (1 - (1 / 2 : ℝ)) at hl
    convert hl using 1
    ring

end MathLibrary.Analysis
