import MathLibrary.Geometry.GeodesicParameters.ScalarReparametrization
import MathLibrary.Geometry.ProjectiveConnections.SymmetricDifference
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Prod
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# The clock of a constant projective covector along a line

When the constant covector evaluates to `c` on the original velocity, the scalar speed
equation is `r' = 2 * c * r`. Integrating with the normalized initial conditions gives
the new clock. Its exact image and inverse determine the finite endpoint when `c ≠ 0`.
-/

namespace MathLibrary.Geometry.GeodesicParameters.ConstantCovector

open Filter Set
open scoped Topology

/-- The normalized speed for the constant scalar coefficient. -/
noncomputable def speed (c t : ℝ) : ℝ := Real.exp (2 * c * t)

/-- The normalized clock, with the identity formula for the zero coefficient. -/
noncomputable def clock (c t : ℝ) : ℝ :=
  if c = 0 then t else (Real.exp (2 * c * t) - 1) / (2 * c)

/-- The original parameter as a function of the new reading on the image of the clock. -/
noncomputable def inverseClock (c s : ℝ) : ℝ :=
  if c = 0 then s else Real.log (1 + 2 * c * s) / (2 * c)

/-- The finite endpoint of the image when the coefficient is nonzero. -/
noncomputable def endpoint (c : ℝ) : ℝ := -1 / (2 * c)

private theorem twice_ne_zero {c : ℝ} (hc : c ≠ 0) : 2 * c ≠ 0 :=
  mul_ne_zero (by norm_num) hc

@[simp] theorem speed_zero (c : ℝ) : speed c 0 = 1 := by simp [speed]

@[simp] theorem clock_zero (c : ℝ) : clock c 0 = 0 := by simp [clock]

theorem speed_pos (c t : ℝ) : 0 < speed c t := Real.exp_pos _

theorem hasDerivAt_speed (c t : ℝ) : HasDerivAt (speed c) (2 * c * speed c t) t := by
  have h : HasDerivAt (fun x => 2 * c * x) (2 * c) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (2 * c)
  rw [mul_comm (2 * c) (speed c t)]
  exact h.exp

theorem hasDerivAt_clock (c t : ℝ) : HasDerivAt (clock c) (speed c t) t := by
  unfold clock
  by_cases hc : c = 0
  · subst c
    simpa [speed] using hasDerivAt_id t
  · simpa only [if_neg hc, mul_div_cancel_left₀ _ (twice_ne_zero hc)] using
      ((hasDerivAt_speed c t).sub_const 1).div_const (2 * c)

/-- Math Workspace anchor: #h-0fc245a39dfdc35d The explicit clock is the scalar integral solution with
initial position zero and initial speed one. -/
theorem clock_eq_scalar_parameter (c : ℝ) :
    clock c = GeodesicParameters.parameter (fun _ => 2 * c) 0 0 1 := by
  funext t
  have h := GeodesicParameters.eqOn_parameter_of_hasDerivAt isOpen_univ convex_univ
    continuous_const.continuousOn (mem_univ (0 : ℝ)) (fun u _ => hasDerivAt_clock c u)
    (fun u _ => hasDerivAt_speed c u) (mem_univ t)
  simpa only [clock_zero, speed_zero] using h

theorem strictly_increasing_clock (c : ℝ) : StrictMono (clock c) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_clock c) (speed_pos c)

private theorem log_argument_at_clock (c t : ℝ) :
    1 + 2 * c * clock c t = Real.exp (2 * c * t) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [clock, if_neg hc, ← mul_div_assoc, mul_div_cancel_left₀ _ (twice_ne_zero hc)]
    ring

theorem inverseClock_clock (c t : ℝ) : inverseClock c (clock c t) = t := by
  by_cases hc : c = 0
  · simp [clock, inverseClock, hc]
  · rw [inverseClock, if_neg hc, log_argument_at_clock, Real.log_exp,
      mul_div_cancel_left₀ _ (twice_ne_zero hc)]

theorem clock_inverseClock {c s : ℝ} (hs : 0 < 1 + 2 * c * s) :
    clock c (inverseClock c s) = s := by
  by_cases hc : c = 0
  · simp [clock, inverseClock, hc]
  · have hinv : 2 * c * inverseClock c s = Real.log (1 + 2 * c * s) := by
      rw [inverseClock, if_neg hc, ← mul_div_assoc, mul_div_cancel_left₀ _ (twice_ne_zero hc)]
    have h := log_argument_at_clock c (inverseClock c s)
    rw [hinv, Real.exp_log hs] at h
    exact mul_left_cancel₀ (twice_ne_zero hc) (add_left_cancel h)

theorem clock_range (c : ℝ) : range (clock c) = {s | 0 < 1 + 2 * c * s} := by
  ext s
  constructor
  · rintro ⟨t, rfl⟩
    change 0 < 1 + 2 * c * clock c t
    rw [log_argument_at_clock]
    exact Real.exp_pos _
  · intro hs
    exact ⟨inverseClock c s, clock_inverseClock hs⟩

private theorem hasDerivAt_log_argument (c s : ℝ) :
    HasDerivAt (fun y => 1 + 2 * c * y) (2 * c) s := by
  simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul (2 * c)).const_add 1

/-- The derivative of the logarithmic inverse on the exact image of the clock. -/
theorem hasDerivAt_inverseClock {c s : ℝ} (hs : s ∈ range (clock c)) :
    HasDerivAt (inverseClock c) (1 + 2 * c * s)⁻¹ s := by
  have hpos : 0 < 1 + 2 * c * s := by
    rwa [clock_range] at hs
  unfold inverseClock
  by_cases hc : c = 0
  · subst c
    simpa using hasDerivAt_id s
  · have hcancel : (2 * c / (1 + 2 * c * s)) / (2 * c) = (1 + 2 * c * s)⁻¹ := by
      rw [div_eq_mul_inv (2 * c) (1 + 2 * c * s), mul_div_cancel_left₀ _ (twice_ne_zero hc)]
    simpa only [if_neg hc, hcancel] using
      ((hasDerivAt_log_argument c s).log hpos.ne').div_const (2 * c)

theorem clock_range_zero : range (clock 0) = univ := by
  rw [clock_range]
  ext s
  simp

theorem clock_range_of_pos {c : ℝ} (hc : 0 < c) :
    range (clock c) = Ioi (endpoint c) := by
  rw [clock_range]
  ext s
  change 0 < 1 + 2 * c * s ↔ endpoint c < s
  rw [endpoint, div_lt_iff₀ (by positivity : 0 < 2 * c)]
  constructor <;> intro h <;> linarith

theorem clock_range_of_neg {c : ℝ} (hc : c < 0) :
    range (clock c) = Iio (endpoint c) := by
  rw [clock_range]
  ext s
  change 0 < 1 + 2 * c * s ↔ s < endpoint c
  rw [endpoint, lt_div_iff_of_neg (mul_neg_of_pos_of_neg (by norm_num) hc)]
  constructor <;> intro h <;> linarith

private theorem tendsto_log_argument_at_endpoint {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun s => 1 + 2 * c * s) (𝓝[range (clock c)] (endpoint c)) (𝓝[>] 0) := by
  have hz : 1 + 2 * c * endpoint c = 0 := by
    rw [endpoint, ← mul_div_assoc, mul_div_cancel_left₀ _ (twice_ne_zero hc)]
    norm_num
  have hcont : Continuous (fun s : ℝ => 1 + 2 * c * s) := by fun_prop
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [hz] using
      (hcont.continuousAt (x := endpoint c)).tendsto.mono_left nhdsWithin_le_nhds
  · exact eventually_mem_nhdsWithin.mono fun s hs => by
      rwa [clock_range] at hs

theorem tendsto_inverseClock_at_lower_endpoint {c : ℝ} (hc : 0 < c) :
    Tendsto (inverseClock c) (𝓝[>] (endpoint c)) atBot := by
  have harg := tendsto_log_argument_at_endpoint hc.ne'
  rw [clock_range_of_pos hc] at harg
  have hlog := Real.tendsto_log_nhdsGT_zero.comp harg
  unfold inverseClock
  simpa only [if_neg hc.ne', Function.comp_def] using
    hlog.atBot_div_const (by positivity : 0 < 2 * c)

theorem tendsto_inverseClock_at_upper_endpoint {c : ℝ} (hc : c < 0) :
    Tendsto (inverseClock c) (𝓝[<] (endpoint c)) atTop := by
  have harg := tendsto_log_argument_at_endpoint hc.ne
  rw [clock_range_of_neg hc] at harg
  have hlog := Real.tendsto_log_nhdsGT_zero.comp harg
  have htwice : 2 * c < 0 := mul_neg_of_pos_of_neg (by norm_num) hc
  unfold inverseClock
  simpa only [if_neg hc.ne, Function.comp_def, div_eq_mul_inv] using
    hlog.atBot_mul_const_of_neg (inv_lt_zero.mpr htwice)

section EndpointPosition

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem no_position_limit_of_abs_tendsto {l : Filter ℝ} [NeBot l] {f : ℝ → ℝ}
    (hf : Tendsto (fun s => |f s|) l atTop) (p v q : V) (hv : v ≠ 0) :
    ¬ Tendsto (fun s => p + f s • v) l (𝓝 q) := by
  intro h
  apply not_tendsto_atTop_of_tendsto_nhds h.norm
  have hbound : Tendsto (fun s => |f s| * ‖v‖ - ‖p‖) l atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right l (-‖p‖) (hf.atTop_mul_const (norm_pos_iff.mpr hv))
  refine tendsto_atTop_mono (fun s => ?_) hbound
  have hs := norm_sub_le (p + f s • v) p
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hs
  linarith

/-- In the affine coordinate model, the new position has the indicated derivative.
Differentiating its velocity and adding the constant projective connection term gives zero. -/
theorem reparametrized_line_affine_acceleration (α : V →ₗ[ℝ] ℝ) (p v : V)
    {s : ℝ} (hs : s ∈ range (clock (α v))) :
    let c := α v
    let velocity : ℝ → V := fun y => (1 + 2 * c * y)⁻¹ • v
    let acceleration : V := (-(2 * c) / (1 + 2 * c * s) ^ 2) • v
    HasDerivAt (fun y => p + inverseClock c y • v) (velocity s) s ∧
      HasDerivAt velocity acceleration s ∧
      acceleration + ProjectiveConnections.projectiveForm α (velocity s) (velocity s) = 0 := by
  let c := α v
  let d := 1 + 2 * c * s
  have hd : 0 < d := by
    rwa [clock_range] at hs
  refine ⟨((hasDerivAt_inverseClock hs).smul_const v).const_add p,
    ((hasDerivAt_log_argument c s).inv hd.ne').smul_const v, ?_⟩
  change (-(2 * c) / d ^ 2) • v + ProjectiveConnections.projectiveForm α
    (d⁻¹ • v) (d⁻¹ • v) = 0
  rw [ProjectiveConnections.projectiveForm_apply]
  simp only [map_smul, smul_eq_mul, smul_smul, ← add_smul]
  have hcoef : -(2 * c) / d ^ 2 + (d⁻¹ * α v * d⁻¹ + d⁻¹ * α v * d⁻¹) = 0 := by
    change -(2 * α v) / d ^ 2 + (d⁻¹ * α v * d⁻¹ + d⁻¹ * α v * d⁻¹) = 0
    field_simp [hd.ne']
    ring
  rw [hcoef, zero_smul]

/-- At the finite endpoint of the clock image, the position on a nonconstant real affine line
has no limit in the ambient normed space. -/
theorem no_finite_position_limit_at_endpoint {c : ℝ} (hc : c ≠ 0) (p v q : V) (hv : v ≠ 0) :
    ¬ Tendsto (fun s => p + inverseClock c s • v) (𝓝[range (clock c)] (endpoint c)) (𝓝 q) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · rw [clock_range_of_neg hneg]
    exact no_position_limit_of_abs_tendsto
      (tendsto_abs_atTop_atTop.comp (tendsto_inverseClock_at_upper_endpoint hneg)) p v q hv
  · rw [clock_range_of_pos hpos]
    exact no_position_limit_of_abs_tendsto
      (tendsto_abs_atBot_atTop.comp (tendsto_inverseClock_at_lower_endpoint hpos)) p v q hv

/-- A continuous parametrized curve cannot extend this affine-line parametrization
through its finite endpoint. -/
theorem no_continuous_extension_at_endpoint {c : ℝ} (hc : c ≠ 0) (p v : V) (hv : v ≠ 0) :
    ¬ ∃ f : ℝ → V, ContinuousAt f (endpoint c) ∧
      EqOn f (fun s => p + inverseClock c s • v) (range (clock c)) := by
  rintro ⟨f, hf, heq⟩
  exact no_finite_position_limit_at_endpoint hc p v (f (endpoint c)) hv <|
    (hf.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_mem_nhdsWithin.mono fun _ hx => heq hx)

end EndpointPosition

/-- The covector `2 dx` of the exercise, viewed as an actual linear map. -/
noncomputable def exerciseCovector : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  (2 : ℝ) • LinearMap.fst ℝ ℝ ℝ

/-- Math Workspace anchor: #h-cd4f858d0f9a0f42 The directions `(1,1)` and `(0,1)` give respectively
the exponential and identity clock. The inverse of the first clock has the stated domain. -/
theorem exercise_two_directions :
    let c₁ := exerciseCovector (1, 1)
    let c₂ := exerciseCovector (0, 1)
    c₁ = 2 ∧ c₂ = 0 ∧
      (∀ t : ℝ, clock c₁ t = (Real.exp (4 * t) - 1) / 4) ∧
      range (clock c₁) = Ioi (-1 / 4) ∧
      (∀ s ∈ Ioi (-1 / 4), inverseClock c₁ s = Real.log (1 + 4 * s) / 4 ∧
        clock c₁ (inverseClock c₁ s) = s) ∧
      (∀ t : ℝ, clock c₂ t = t) := by
  have h₁ : exerciseCovector (1, 1) = 2 := by norm_num [exerciseCovector, smul_eq_mul]
  have h₂ : exerciseCovector (0, 1) = 0 := by norm_num [exerciseCovector, smul_eq_mul]
  refine ⟨h₁, h₂, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [h₁, clock]
    norm_num
  · rw [h₁, clock_range_of_pos (by norm_num : 0 < (2 : ℝ))]
    norm_num [endpoint]
  · intro s hs
    rw [h₁]
    have hdomain : 0 < 1 + 2 * (2 : ℝ) * s := by
      change (-1 : ℝ) / 4 < s at hs
      linarith
    exact ⟨by norm_num [inverseClock], clock_inverseClock hdomain⟩
  · intro t
    simp [h₂, clock]

end MathLibrary.Geometry.GeodesicParameters.ConstantCovector
