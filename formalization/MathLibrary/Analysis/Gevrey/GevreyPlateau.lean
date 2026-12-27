import MathLibrary.Analysis.Gevrey.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- The unit-mass scaling of a bump to half its original width. -/
def half_scale_gevrey_bump (ψ : ℝ → ℝ) (x : ℝ) : ℝ := 2 * ψ (2 * x)

private def integrate_window (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-(3 / 2 : ℝ))..(3 / 2 : ℝ), f (x - y)

/-- The plateau construction using the finite window of length three. -/
def gevrey_plateau (ψ : ℝ → ℝ) : ℝ → ℝ := integrate_window (half_scale_gevrey_bump ψ)

private theorem integrate_window_eq_interval (f : ℝ → ℝ) (x : ℝ) :
    integrate_window f x = ∫ z in x - 3 / 2..x + 3 / 2, f z := by
  rw [integrate_window, intervalIntegral.integral_comp_sub_left, sub_neg_eq_add]

theorem tsupport_half_scale_gevrey_bump {ψ : ℝ → ℝ}
    (hψ : tsupport ψ ⊆ Icc (-1 : ℝ) 1) :
    tsupport (half_scale_gevrey_bump ψ) ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hNonzero : ψ (2 * x) ≠ 0 := by
    intro hZero
    exact hx (by simp [half_scale_gevrey_bump, hZero])
  have hm := hψ (subset_tsupport ψ (show 2 * x ∈ support ψ from hNonzero))
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

private theorem integral_interval_eq_total_of_tsupport {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hs : tsupport f ⊆ Icc a b) :
    (∫ x in a..b, f x) = ∫ x, f x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ x in tsupport f, f x :=
      setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Icc hs
        (fun _ hx => image_eq_zero_of_notMem_tsupport hx.2)
    _ = _ := setIntegral_tsupport

theorem integral_half_scale_gevrey_bump {ψ : ℝ → ℝ}
    (hs : tsupport ψ ⊆ Icc (-1 : ℝ) 1) (hUnit : (∫ y, ψ y) = 1) :
    (∫ y, half_scale_gevrey_bump ψ y) = 1 := by
  rw [← integral_interval_eq_total_of_tsupport (by norm_num) (tsupport_half_scale_gevrey_bump hs)]
  calc
    _ = ∫ y in (-1 : ℝ)..1, ψ y := by
      calc
        _ = (2 : ℝ) • (∫ y in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ψ (2 * y)) := by
          simp only [half_scale_gevrey_bump, intervalIntegral.integral_const_mul, smul_eq_mul]
        _ = _ := by
          rw [intervalIntegral.smul_integral_comp_mul_left]
          norm_num
    _ = 1 := (integral_interval_eq_total_of_tsupport (by norm_num) hs).trans hUnit

private theorem hasDerivAt_integrate_window {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (integrate_window f) (f (x + 3 / 2) - f (x - 3 / 2)) x := by
  let F (t : ℝ) := ∫ z in (0 : ℝ)..t, f z
  have hF (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hEq : integrate_window f = fun t => F (t + 3 / 2) - F (t - 3 / 2) := by
    funext t
    rw [integrate_window_eq_interval f t]
    exact (intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable 0 (t + 3 / 2)) (hf.intervalIntegrable 0 (t - 3 / 2))).symm
  rw [hEq]
  have hRight := (hF (x + 3 / 2)).comp x ((hasDerivAt_id x).add_const (3 / 2))
  have hLeft := (hF (x - 3 / 2)).comp x ((hasDerivAt_id x).sub_const (3 / 2))
  simpa only [mul_one, Function.comp_apply] using hRight.sub hLeft

private theorem deriv_integrate_window {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    deriv (integrate_window f) = integrate_window (deriv f) := by
  funext x
  rw [(hasDerivAt_integrate_window hf.continuous x).deriv, integrate_window_eq_interval]
  exact (intervalIntegral.integral_deriv_eq_sub
    (fun t _ => hf.differentiable one_ne_zero t)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)).symm

private theorem iteratedDeriv_integrate_window {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (n : ℕ) : iteratedDeriv n (integrate_window f) = integrate_window (iteratedDeriv n f) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]
  | succ n hn =>
      have hIter : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv n f) := by
        rw [iteratedDeriv_eq_iterate]
        exact hf.iterate_deriv n
      rw [iteratedDeriv_succ, hn, deriv_integrate_window (hIter.of_le (by simp)), iteratedDeriv_succ]

private theorem contDiff_integrate_window {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (integrate_window f) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_integrate_window hf.continuous x).differentiableAt, ?_⟩
  rw [show deriv (integrate_window f) = fun x => f (x + 3 / 2) - f (x - 3 / 2) from
    funext fun x => (hasDerivAt_integrate_window hf.continuous x).deriv]
  exact (hf.comp (contDiff_id.add contDiff_const)).sub (hf.comp (contDiff_id.sub contDiff_const))

theorem contDiff_half_scale_gevrey_bump {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (half_scale_gevrey_bump ψ) :=
  contDiff_const.mul (hψ.comp (contDiff_const.mul contDiff_id))

theorem contDiff_gevrey_plateau {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (gevrey_plateau ψ) :=
  contDiff_integrate_window (contDiff_half_scale_gevrey_bump hψ)

theorem gevrey_plateau_mem_Icc {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hNonneg : ∀ y, 0 ≤ ψ y)
    (hs : tsupport ψ ⊆ Icc (-1 : ℝ) 1) (hUnit : (∫ y, ψ y) = 1) (x : ℝ) :
    gevrey_plateau ψ x ∈ Icc (0 : ℝ) 1 := by
  have hScaled : Continuous (half_scale_gevrey_bump ψ) :=
    continuous_const.mul (hψ.comp (continuous_const.mul continuous_id))
  have hComp : HasCompactSupport (half_scale_gevrey_bump ψ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_half_scale_gevrey_bump hs)
  have hPos (y : ℝ) : 0 ≤ half_scale_gevrey_bump ψ y :=
    mul_nonneg (by norm_num) (hNonneg (2 * y))
  have hab : x - 3 / 2 ≤ x + 3 / 2 := by linarith
  rw [gevrey_plateau, integrate_window_eq_interval]
  refine ⟨intervalIntegral.integral_nonneg_of_forall hab hPos, ?_⟩
  rw [intervalIntegral.integral_of_le hab, ← integral_half_scale_gevrey_bump hs hUnit]
  exact setIntegral_le_integral (hScaled.integrable_of_hasCompactSupport hComp)
    (Eventually.of_forall hPos)

theorem gevrey_plateau_eq_one {ψ : ℝ → ℝ}
    (hs : tsupport ψ ⊆ Icc (-1 : ℝ) 1) (hUnit : (∫ y, ψ y) = 1)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : gevrey_plateau ψ x = 1 := by
  have hCover : Icc (-(1 / 2 : ℝ)) (1 / 2) ⊆ Icc (x - 3 / 2) (x + 3 / 2) := by
    intro y hy
    exact ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  rw [gevrey_plateau, integrate_window_eq_interval,
    integral_interval_eq_total_of_tsupport (by linarith) ((tsupport_half_scale_gevrey_bump hs).trans hCover),
    integral_half_scale_gevrey_bump hs hUnit]

theorem gevrey_plateau_eq_zero {ψ : ℝ → ℝ}
    (hs : tsupport ψ ⊆ Icc (-1 : ℝ) 1)
    {x : ℝ} (hx : x ∉ Icc (-2 : ℝ) 2) : gevrey_plateau ψ x = 0 := by
  have hab : x - 3 / 2 ≤ x + 3 / 2 := by linarith
  rw [gevrey_plateau, integrate_window_eq_interval]
  calc
    _ = ∫ y in x - 3 / 2..x + 3 / 2, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hab] at hy
      apply image_eq_zero_of_notMem_tsupport
      intro hY
      have hm := tsupport_half_scale_gevrey_bump hs hY
      exact hx ⟨by linarith [hy.2, hm.1], by linarith [hy.1, hm.2]⟩
    _ = 0 := intervalIntegral.integral_zero

theorem tsupport_gevrey_plateau {ψ : ℝ → ℝ} (hs : tsupport ψ ⊆ Icc (-1 : ℝ) 1) :
    tsupport (gevrey_plateau ψ) ⊆ Icc (-2 : ℝ) 2 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hOut
  exact hx (gevrey_plateau_eq_zero hs hOut)

theorem iteratedDeriv_half_scale_gevrey_bump {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (half_scale_gevrey_bump ψ) x = 2 * (2 ^ n * iteratedDeriv n ψ (2 * x)) := by
  have hψn : ContDiff ℝ n ψ := (contDiff_infty.mp hψ) n
  unfold half_scale_gevrey_bump
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hψn 2]

/-- Every derivative, including order zero, is the finite-window integral
of the correspondingly scaled derivative of the bump. -/
theorem iteratedDeriv_gevrey_plateau {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (gevrey_plateau ψ) x =
      ∫ y in (-(3 / 2 : ℝ))..(3 / 2 : ℝ),
        2 * (2 ^ n * iteratedDeriv n ψ (2 * (x - y))) := by
  unfold gevrey_plateau
  rw [iteratedDeriv_integrate_window (contDiff_half_scale_gevrey_bump hψ), integrate_window]
  simp only [iteratedDeriv_half_scale_gevrey_bump hψ]

/-- The explicit Gevrey constants of the plateau are `6 * C` and `2 * A`. -/
theorem iteratedDeriv_gevrey_plateau_bound {ψ : ℝ → ℝ} {C A s : ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hBound : ∀ n : ℕ, ∀ x : ℝ, |iteratedDeriv n ψ x| ≤ C * A ^ n * (n.factorial : ℝ) ^ s)
    (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (gevrey_plateau ψ) x| ≤ 6 * C * (2 * A) ^ n * (n.factorial : ℝ) ^ s := by
  rw [iteratedDeriv_gevrey_plateau hψ, ← Real.norm_eq_abs]
  have hPoint (y : ℝ) :
      ‖2 * (2 ^ n * iteratedDeriv n ψ (2 * (x - y)))‖ ≤
        2 * (2 ^ n * (C * A ^ n * (n.factorial : ℝ) ^ s)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ n)]
    gcongr
    exact hBound n (2 * (x - y))
  calc
    _ ≤ (2 * (2 ^ n * (C * A ^ n * (n.factorial : ℝ) ^ s))) * |3 / 2 - -(3 / 2 : ℝ)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun y _ => hPoint y)
    _ = _ := by rw [mul_pow]; norm_num; ring

/-- A bound on the compact support interval suffices for the same explicit
global plateau estimate. -/
theorem iteratedDeriv_gevrey_plateau_bound_of_local {ψ : ℝ → ℝ} {C A s : ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hs : tsupport ψ ⊆ Icc (-1 : ℝ) 1)
    (hC : 0 < C) (hA : 0 < A)
    (hBound : ∀ n : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv n ψ x| ≤ C * A ^ n * (n.factorial : ℝ) ^ s)
    (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (gevrey_plateau ψ) x| ≤ 6 * C * (2 * A) ^ n * (n.factorial : ℝ) ^ s := by
  apply iteratedDeriv_gevrey_plateau_bound hψ _ n x
  intro k y
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · exact hBound k y hy
  · have hNear : ψ =ᶠ[𝓝 y] (0 : ℝ → ℝ) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with z hz
      exact image_eq_zero_of_notMem_tsupport (fun hzSupp => hz (hs hzSupp))
    rw [hNear.iteratedDeriv_eq k, iteratedDeriv_const_zero, abs_zero]
    positivity

/-- A nonnegative unit-mass Gevrey bump gives a smooth plateau with the
prescribed interval, support, range, and explicit all-order derivative bound.

Math Workspace anchor: h-c1f54aea8abb8121
-/
theorem gevrey_plateau_spec {ψ : ℝ → ℝ} {C A s : ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hNonneg : ∀ x, 0 ≤ ψ x)
    (hs : tsupport ψ ⊆ Icc (-1 : ℝ) 1) (hUnit : (∫ x, ψ x) = 1)
    (hC : 0 < C) (hA : 0 < A)
    (hBound : ∀ n : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv n ψ x| ≤ C * A ^ n * (n.factorial : ℝ) ^ s) :
    ContDiff ℝ (⊤ : ℕ∞) (gevrey_plateau ψ) ∧
      EqOn (gevrey_plateau ψ) (fun _ => 1) (Icc (-1 : ℝ) 1) ∧
      tsupport (gevrey_plateau ψ) ⊆ Icc (-2 : ℝ) 2 ∧
      (∀ x, gevrey_plateau ψ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ n : ℕ, ∀ x, |iteratedDeriv n (gevrey_plateau ψ) x| ≤
        6 * C * (2 * A) ^ n * (n.factorial : ℝ) ^ s := by
  exact ⟨contDiff_gevrey_plateau hψ, fun _ hx => gevrey_plateau_eq_one hs hUnit hx,
    tsupport_gevrey_plateau hs, gevrey_plateau_mem_Icc hψ.continuous hNonneg hs hUnit,
    iteratedDeriv_gevrey_plateau_bound_of_local hψ hs hC hA hBound⟩

end

/-- A compactly supported unit-mass member of a local Gevrey class yields a
plateau in that same class on the whole real line.

Math Workspace anchor: h-c1f54aea8abb8121
-/
theorem gevrey_plateau_of_gevreyOn {ψ : ℝ → ℝ} {s : ℝ}
    (hψ : GevreyOn s ψ univ) (hNonneg : ∀ x, 0 ≤ ψ x)
    (hSupp : tsupport ψ ⊆ Icc (-1 : ℝ) 1) (hUnit : (∫ x, ψ x) = 1) :
    GevreyOn s (gevrey_plateau ψ) univ ∧
      EqOn (gevrey_plateau ψ) (fun _ => 1) (Icc (-1 : ℝ) 1) ∧
      tsupport (gevrey_plateau ψ) ⊆ Icc (-2 : ℝ) 2 ∧
      ∀ x, gevrey_plateau ψ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨C, A, hC, hA, hBound⟩ := hψ.2 (subset_univ (Icc (-1 : ℝ) 1))
  obtain ⟨hSmooth, hPlateau, hSupport, hRange, hGlobal⟩ :=
    gevrey_plateau_spec (contDiffOn_univ.mp hψ.1) hNonneg hSupp hUnit hC hA hBound
  refine ⟨⟨hSmooth.contDiffOn, ?_⟩, hPlateau, hSupport, hRange⟩
  intro a b _
  exact ⟨6 * C, 2 * A, by positivity, by positivity, fun n x _ => hGlobal n x⟩

end MathLibrary.Analysis
