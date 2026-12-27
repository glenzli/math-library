import MathLibrary.Geometry.GeodesicParameters.ScalarReparametrization
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The one-dimensional geodesic reparametrization

The line is identified with its coordinate and its tangent with the real coefficient in the
coordinate basis. The difference of the two connections is then the bilinear map `x * v * w`.
-/

namespace MathLibrary.Geometry.GeodesicParameters.OneDimensional

open Set
open scoped ContDiff

/-- The difference tensor at coordinate `x`, in the single coordinate basis. -/
noncomputable def difference (x : ℝ) : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ :=
  x • LinearMap.mul ℝ ℝ

/-- The projective one-form at coordinate `x`. -/
noncomputable def alpha (x : ℝ) : ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mul ℝ ℝ (x / 2)

theorem difference_eq_alpha (x v w : ℝ) :
    difference x v w = alpha x v * w + alpha x w * v := by
  change x * (v * w) = (x / 2 * v) * w + (x / 2 * w) * v
  ring

theorem alpha_unique (x : ℝ) {β : ℝ →ₗ[ℝ] ℝ}
    (hβ : ∀ v w, difference x v w = β v * w + β w * v) : β = alpha x := by
  apply LinearMap.ext_ring
  have h := hβ 1 1
  change x * (1 * 1) = β 1 * 1 + β 1 * 1 at h
  change β 1 = x / 2 * 1
  linarith

theorem coefficient_along_unit_line (t : ℝ) :
    difference t 1 1 = t ∧ 2 * alpha t 1 = t := by
  change t * (1 * 1) = t ∧ 2 * (t / 2 * 1) = t
  constructor <;> ring

/-- The coordinate form of the reparametrized acceleration vanishes exactly when the
speed derivative divided by the positive speed equals the coordinate `t`. -/
theorem scalar_acceleration_eq_zero_iff {t r r' : ℝ} (hr : 0 < r) :
    difference t 1 1 / r ^ 2 - r' / r ^ 3 = 0 ↔ r' / r = t := by
  rw [(coefficient_along_unit_line t).1, sub_eq_zero,
    div_eq_div_iff (pow_ne_zero 2 hr.ne') (pow_ne_zero 3 hr.ne'), div_eq_iff hr.ne']
  constructor
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero 2 hr.ne')
    calc
      r' * r ^ 2 = t * r ^ 3 := h.symm
      _ = t * r * r ^ 2 := by ring
  · intro h
    rw [h]
    ring

/-- The normalized speed along `x = t`. -/
noncomputable def speed (t : ℝ) : ℝ := Real.exp (t ^ 2 / 2)

/-- The normalized new parameter along `x = t`. -/
noncomputable def parameter (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, speed u

private theorem speed_eq_ivp (t : ℝ) :
    speed t = GeodesicParameters.rate id 0 1 t := by
  simp [speed, GeodesicParameters.rate]

private theorem parameter_eq_ivp :
    parameter = GeodesicParameters.parameter id 0 0 1 := by
  funext t
  simp only [parameter, GeodesicParameters.parameter, zero_add, speed_eq_ivp]

@[simp]
theorem speed_zero : speed 0 = 1 := by simp [speed]

@[simp]
theorem parameter_zero : parameter 0 = 0 := by simp [parameter]

theorem speed_pos (t : ℝ) : 0 < speed t := Real.exp_pos _

theorem hasDerivAt_speed (t : ℝ) : HasDerivAt speed (t * speed t) t := by
  simpa only [funext speed_eq_ivp] using
    GeodesicParameters.hasDerivAt_rate isOpen_univ convex_univ continuous_id.continuousOn
      (mem_univ (0 : ℝ)) (mem_univ t) 1

theorem hasDerivAt_parameter (t : ℝ) : HasDerivAt parameter (speed t) t := by
  rw [parameter_eq_ivp, speed_eq_ivp]
  exact GeodesicParameters.hasDerivAt_parameter isOpen_univ convex_univ
    continuous_id.continuousOn (mem_univ (0 : ℝ)) (mem_univ t) 0 1

theorem speed_log_deriv (t : ℝ) : deriv speed t / speed t = t := by
  rw [(hasDerivAt_speed t).deriv, mul_div_cancel_right₀ _ (speed_pos t).ne']

theorem scalar_acceleration_zero (t : ℝ) :
    difference t 1 1 / speed t ^ 2 - deriv speed t / speed t ^ 3 = 0 :=
  (scalar_acceleration_eq_zero_iff (speed_pos t)).2 (speed_log_deriv t)

/-- The coordinate geodesic equation and the initial readings determine the positive speed
and its parameter on any open interval about zero. -/
theorem unique_reparametrization_on {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) {s r : ℝ → ℝ}
    (hs : ∀ t ∈ I, HasDerivAt s (r t) t)
    (hr : ∀ t ∈ I, DifferentiableAt ℝ r t)
    (hpos : ∀ t ∈ I, 0 < r t)
    (haccel : ∀ t ∈ I, difference t 1 1 / r t ^ 2 - deriv r t / r t ^ 3 = 0)
    (hs0 : s 0 = 0) (hr0 : r 0 = 1) :
    EqOn r speed I ∧ EqOn s parameter I := by
  have hode (t : ℝ) (ht : t ∈ I) : HasDerivAt r (t * r t) t := by
    have hquot := (scalar_acceleration_eq_zero_iff (hpos t ht)).1 (haccel t ht)
    have hderiv := (div_eq_iff (hpos t ht).ne').1 hquot
    rw [← hderiv]
    exact (hr t ht).hasDerivAt
  refine ⟨?_, ?_⟩
  · simpa only [funext speed_eq_ivp, hr0] using
      GeodesicParameters.eqOn_rate_of_hasDerivAt hI hconv
        continuous_id.continuousOn h0 hode
  · simpa only [parameter_eq_ivp, hs0, hr0] using
      GeodesicParameters.eqOn_parameter_of_hasDerivAt hI hconv
        continuous_id.continuousOn h0 hs hode

/-- The new parameter is nonaffine on every neighborhood of its initial point. -/
theorem not_affine_on {I : Set ℝ} (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I) :
    ¬ ∃ a b : ℝ, EqOn parameter (fun t => a * t + b) I := by
  rintro ⟨a, b, hab⟩
  have hspeed (t : ℝ) (ht : t ∈ I) : speed t = a := by
    have haff : HasDerivAt (fun u : ℝ => a * u + b) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).add_const b
    exact (hasDerivAt_parameter t).unique
      (haff.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds ht) hab))
  have ha : 1 = a := by simpa using hspeed 0 h0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI 0 h0
  have hhalf : 0 < ε / 2 := half_pos hε
  have ht : ε / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hhalf]
    exact half_lt_self hε)
  have hgt : 1 < speed (ε / 2) := by
    rw [speed, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (div_pos (sq_pos_of_ne_zero hhalf.ne') (by norm_num))
  exact (ne_of_gt hgt) ((hspeed (ε / 2) ht).trans ha.symm)

theorem contDiff_parameter : ContDiff ℝ ∞ parameter := by
  have hderiv : deriv parameter = speed := funext fun t => (hasDerivAt_parameter t).deriv
  rw [contDiff_infty_iff_deriv, hderiv]
  exact ⟨fun t => (hasDerivAt_parameter t).differentiableAt,
    Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 2)⟩

/-- Every point of the new parameter has an open neighborhood with a smooth inverse. -/
theorem exists_smooth_local_inverse (t : ℝ) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ, (e : ℝ → ℝ) = parameter ∧
      t ∈ e.source ∧ parameter t ∈ e.target ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have h := contDiff_parameter.contDiffAt (x := t)
  have hF := (hasDerivAt_parameter t).hasFDerivAt_equiv (speed_pos t).ne'
  let e := h.toOpenPartialHomeomorph parameter hF (by simp)
  have he : (e : ℝ → ℝ) = parameter := rfl
  refine ⟨e, he, h.mem_toOpenPartialHomeomorph_source hF (by simp),
    h.image_mem_toOpenPartialHomeomorph_target hF (by simp), ?_⟩
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  apply e.contDiffAt_symm_deriv (speed_pos (e.symm y)).ne' hy
  · simpa only [he] using hasDerivAt_parameter (e.symm y)
  · simpa only [he] using contDiff_parameter.contDiffAt (x := e.symm y)

/-- Math Workspace anchor: #h-0236d18045b87738 The normalized, orientation-preserving parameter is nonaffine. -/
theorem normalized_reparametrization :
    parameter 0 = 0 ∧ HasDerivAt parameter 1 0 ∧
    (∀ t : ℝ, HasDerivAt parameter (Real.exp (t ^ 2 / 2)) t ∧ 0 < speed t ∧
      difference t 1 1 / speed t ^ 2 - deriv speed t / speed t ^ 3 = 0) ∧
    StrictMono parameter ∧ ¬ ∃ a b : ℝ, EqOn parameter (fun t => a * t + b) univ := by
  exact ⟨parameter_zero, by simpa using hasDerivAt_parameter 0,
    fun t => ⟨hasDerivAt_parameter t, speed_pos t, scalar_acceleration_zero t⟩,
    strictMono_of_hasDerivAt_pos hasDerivAt_parameter speed_pos,
    not_affine_on isOpen_univ (mem_univ 0)⟩

end MathLibrary.Geometry.GeodesicParameters.OneDimensional
