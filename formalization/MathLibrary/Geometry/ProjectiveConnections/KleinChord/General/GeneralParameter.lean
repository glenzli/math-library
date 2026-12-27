import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine parametrization of a general Klein chord

The Klein metric and beta connection enter as the specified coordinate
formulas. The logarithmic parameter and its hyperbolic tangent inverse give
a parameter on the complete open chord, with unit speed and zero covariant
acceleration.
-/

open Set Filter
open scoped Topology RealInnerProductSpace

namespace MathLibrary.Geometry.ProjectiveConnections.KleinChord

noncomputable section

/-- The affine parameter on the open chord with half-width a. -/
def chord_parameter (a t : ℝ) : ℝ := Real.artanh (t / a)

/-- The original chord coordinate as a function of the affine parameter. -/
def chord_inverse (a s : ℝ) : ℝ := a * Real.tanh s

private theorem scaled_mem_unit_interval {a t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (-a) a) :
    t / a ∈ Ioo (-1 : ℝ) 1 := by
  refine ⟨(lt_div_iff₀ ha).mpr ?_, (div_lt_iff₀ ha).mpr ?_⟩
  · simpa only [neg_mul, one_mul] using ht.1
  · simpa only [one_mul] using ht.2

theorem chord_denominator_pos {a t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (-a) a) :
    0 < a ^ 2 - t ^ 2 := by
  apply sub_pos.mpr
  rw [sq_lt_sq, abs_of_pos ha, abs_lt]
  exact ht

/--
Math Workspace anchor: #h-a0850aa949e088ce

The artanh expression equals the logarithmic formula on the entire open chord.
-/
theorem chord_parameter_eq_log {a t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (-a) a) :
    chord_parameter a t = 1 / 2 * Real.log ((a + t) / (a - t)) := by
  have unit := scaled_mem_unit_interval ha ht
  have plus : 1 + t / a = (a + t) / a := by rw [add_div, div_self ha.ne']
  have minus : 1 - t / a = (a - t) / a := by rw [sub_div, div_self ha.ne']
  rw [chord_parameter, Real.artanh_eq_half_log ⟨unit.1.le, unit.2.le⟩, plus, minus,
    div_div_div_cancel_right₀ ha.ne']

/-- Math Workspace anchor: #h-a0850aa949e088ce -/
theorem chord_parameter_zero (a : ℝ) : chord_parameter a 0 = 0 := by
  simp [chord_parameter]

theorem chord_inverse_mem {a : ℝ} (ha : 0 < a) (s : ℝ) :
    chord_inverse a s ∈ Ioo (-a) a := by
  constructor
  · simpa only [chord_inverse, mul_neg, mul_one] using
      mul_lt_mul_of_pos_left (Real.neg_one_lt_tanh s) ha
  · simpa only [chord_inverse, mul_one] using mul_lt_mul_of_pos_left (Real.tanh_lt_one s) ha

/-- Math Workspace anchor: #h-a0850aa949e088ce -/
theorem chord_inverse_parameter {a t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (-a) a) :
    chord_inverse a (chord_parameter a t) = t := by
  rw [chord_inverse, chord_parameter, Real.tanh_artanh (scaled_mem_unit_interval ha ht),
    mul_comm a, div_mul_cancel₀ _ ha.ne']

theorem chord_parameter_inverse {a : ℝ} (ha : 0 < a) (s : ℝ) :
    chord_parameter a (chord_inverse a s) = s := by
  rw [chord_parameter, chord_inverse, mul_div_cancel_left₀ _ ha.ne', Real.artanh_tanh]

theorem chord_parameter_strictMonoOn {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (chord_parameter a) (Ioo (-a) a) := by
  intro u hu v hv h
  exact Real.strictMonoOn_artanh (scaled_mem_unit_interval ha hu)
    (scaled_mem_unit_interval ha hv) (div_lt_div_of_pos_right h ha)

/--
Math Workspace anchor: #h-a0850aa949e088ce

The derivative of the affine parameter equals the positive normalized rate.
-/
theorem chord_parameter_hasDerivAt {a t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (-a) a) :
    HasDerivAt (chord_parameter a) (a / (a ^ 2 - t ^ 2)) t := by
  let logs := fun u : ℝ => 1 / 2 * (Real.log (a + u) - Real.log (a - u))
  have local_formula : chord_parameter a =ᶠ[𝓝 t] logs := by
    filter_upwards [isOpen_Ioo.eventually_mem ht] with u hu
    have plus : 0 < a + u := by linarith [hu.1]
    have minus : 0 < a - u := sub_pos.mpr hu.2
    rw [chord_parameter_eq_log ha hu, Real.log_div plus.ne' minus.ne']
  have plus : 0 < a + t := by linarith [ht.1]
  have minus : 0 < a - t := sub_pos.mpr ht.2
  have left := (HasDerivAt.const_add a (hasDerivAt_id t)).log plus.ne'
  have right := (HasDerivAt.const_sub a (hasDerivAt_id t)).log minus.ne'
  have derivative : HasDerivAt logs (1 / 2 * (1 / (a + t) - (-1) / (a - t))) t :=
    HasDerivAt.const_mul (1 / 2) (left.sub right)
  have value : 1 / 2 * (1 / (a + t) - (-1) / (a - t)) = a / (a ^ 2 - t ^ 2) := by
    field_simp [plus.ne', minus.ne', (chord_denominator_pos ha ht).ne']
    ring
  rw [value] at derivative
  exact derivative.congr_of_eventuallyEq local_formula

theorem chord_parameter_deriv_pos {a t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (-a) a) :
    0 < deriv (chord_parameter a) t := by
  rw [(chord_parameter_hasDerivAt ha ht).deriv]
  exact div_pos ha (chord_denominator_pos ha ht)

/--
Math Workspace anchor: #h-a0850aa949e088ce

The upper chord endpoint maps to positive infinity from the interior.
-/
theorem chord_parameter_tendsto_upper {a : ℝ} (ha : 0 < a) :
    Tendsto (chord_parameter a) (𝓝[<] a) atTop := by
  refine tendsto_atTop.mpr (fun c => ?_)
  have bound := chord_inverse_mem ha c
  have eventually_above : ∀ᶠ t in 𝓝[<] a, chord_inverse a c < t :=
    (lt_mem_nhds bound.2).filter_mono nhdsWithin_le_nhds
  have eventually_below : ∀ᶠ t in 𝓝[<] a, t < a := self_mem_nhdsWithin
  filter_upwards [eventually_above, eventually_below] with t ht hUpper
  have comparison := chord_parameter_strictMonoOn ha bound ⟨bound.1.trans ht, hUpper⟩ ht
  rw [chord_parameter_inverse ha] at comparison
  exact comparison.le

/--
Math Workspace anchor: #h-a0850aa949e088ce

The lower chord endpoint maps to negative infinity from the interior.
-/
theorem chord_parameter_tendsto_lower {a : ℝ} (ha : 0 < a) :
    Tendsto (chord_parameter a) (𝓝[>] (-a)) atBot := by
  refine tendsto_atBot.mpr (fun c => ?_)
  have bound := chord_inverse_mem ha c
  have eventually_below : ∀ᶠ t in 𝓝[>] (-a), t < chord_inverse a c :=
    (gt_mem_nhds bound.1).filter_mono nhdsWithin_le_nhds
  have eventually_above : ∀ᶠ t in 𝓝[>] (-a), -a < t := self_mem_nhdsWithin
  filter_upwards [eventually_below, eventually_above] with t ht hLower
  have comparison := chord_parameter_strictMonoOn ha ⟨hLower, ht.trans bound.2⟩ bound ht
  rw [chord_parameter_inverse ha] at comparison
  exact comparison.le

private theorem hasDerivAt_tanh_value (s : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh s ^ 2) s := by
  have positive : 0 < Real.cosh s := Real.cosh_pos s
  have quotient := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) positive.ne'
  change HasDerivAt (fun u => Real.sinh u / Real.cosh u)
    ((Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s) / Real.cosh s ^ 2) s at quotient
  have function_eq : (fun u => Real.sinh u / Real.cosh u) = Real.tanh :=
    funext (fun u => (Real.tanh_eq_sinh_div_cosh u).symm)
  have value :
      (Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s) / Real.cosh s ^ 2 =
        1 - Real.tanh s ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [positive.ne']
  rw [function_eq, value] at quotient
  exact quotient

def inverse_rate (a s : ℝ) : ℝ := (a ^ 2 - chord_inverse a s ^ 2) / a

theorem chord_inverse_hasDerivAt {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (chord_inverse a) (inverse_rate a s) s := by
  have value : inverse_rate a s = a * (1 - Real.tanh s ^ 2) := by
    rw [inverse_rate, chord_inverse]
    field_simp [ha.ne']
  rw [value]
  exact HasDerivAt.const_mul a (hasDerivAt_tanh_value s)

theorem inverse_rate_pos {a : ℝ} (ha : 0 < a) (s : ℝ) : 0 < inverse_rate a s :=
  div_pos (chord_denominator_pos ha (chord_inverse_mem ha s)) ha

private theorem inverse_rate_hasDerivAt {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (inverse_rate a) (-(2 * chord_inverse a s * inverse_rate a s) / a) s := by
  convert (HasDerivAt.const_sub (a ^ 2) ((chord_inverse_hasDerivAt ha s).pow 2)).div_const a using 1
  norm_num

section Geometry

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def klein_rho (x : E) : ℝ := 1 - ‖x‖ ^ 2

def chord_half_width (p : E) : ℝ := Real.sqrt (klein_rho p)

def point_on_chord (p e : E) (t : ℝ) : E := p + t • e

def klein_beta (x v : E) : ℝ := ⟪x, v⟫ / klein_rho x

def klein_metric (x v w : E) : ℝ :=
  ⟪v, w⟫ / klein_rho x + (⟪x, v⟫ * ⟪x, w⟫) / klein_rho x ^ 2

/-- The acceleration obtained from the given connection with difference beta(u)v + beta(v)u. -/
def klein_covariant_acceleration (γ : ℝ → E) (s : ℝ) : E :=
  deriv (deriv γ) s + (2 * klein_beta (γ s) (deriv γ s)) • deriv γ s

omit [InnerProductSpace ℝ E] in
private theorem klein_rho_pos_iff (x : E) : 0 < klein_rho x ↔ ‖x‖ < 1 := by
  rw [klein_rho, sub_pos, sq_lt_one_iff_abs_lt_one, abs_of_nonneg (norm_nonneg x)]

omit [InnerProductSpace ℝ E] in
theorem chord_half_width_pos {p : E} (hp : ‖p‖ < 1) : 0 < chord_half_width p :=
  Real.sqrt_pos_of_pos ((klein_rho_pos_iff p).mpr hp)

omit [InnerProductSpace ℝ E] in
theorem chord_half_width_sq {p : E} (hp : ‖p‖ < 1) :
    chord_half_width p ^ 2 = 1 - ‖p‖ ^ 2 :=
  Real.sq_sqrt ((klein_rho_pos_iff p).mpr hp).le

theorem chord_inner_direction {p e : E} (he : ‖e‖ = 1) (orth : ⟪p, e⟫ = 0) (t : ℝ) :
    ⟪point_on_chord p e t, e⟫ = t := by
  rw [point_on_chord, inner_add_left, real_inner_smul_left, orth, real_inner_self_eq_norm_sq, he]
  simp

/-- Math Workspace anchor: #h-a0850aa949e088ce -/
theorem klein_rho_on_chord {p e : E} (hp : ‖p‖ < 1) (he : ‖e‖ = 1)
    (orth : ⟪p, e⟫ = 0) (t : ℝ) :
    klein_rho (point_on_chord p e t) = chord_half_width p ^ 2 - t ^ 2 := by
  rw [klein_rho, point_on_chord, norm_add_sq_real, real_inner_smul_right, orth,
    norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, chord_half_width_sq hp]
  ring

/-- Math Workspace anchor: #h-a0850aa949e088ce -/
theorem point_on_chord_mem_ball_iff {p e : E} (hp : ‖p‖ < 1) (he : ‖e‖ = 1)
    (orth : ⟪p, e⟫ = 0) (t : ℝ) :
    ‖point_on_chord p e t‖ < 1 ↔ t ∈ Ioo (-chord_half_width p) (chord_half_width p) := by
  rw [← klein_rho_pos_iff, klein_rho_on_chord hp he orth, sub_pos, sq_lt_sq,
    abs_of_pos (chord_half_width_pos hp), abs_lt]
  rfl

theorem klein_beta_chord_direction {p e : E} (hp : ‖p‖ < 1) (he : ‖e‖ = 1)
    (orth : ⟪p, e⟫ = 0) (t : ℝ) :
    klein_beta (point_on_chord p e t) e = t / (chord_half_width p ^ 2 - t ^ 2) := by
  rw [klein_beta, chord_inner_direction he orth, klein_rho_on_chord hp he orth]

/-- The chord written in its affine parameter, defined for every real parameter. -/
def unit_chord (p e : E) (s : ℝ) : E :=
  point_on_chord p e (chord_inverse (chord_half_width p) s)

theorem unit_chord_contDiff (p e : E) : ContDiff ℝ 2 (unit_chord p e) := by
  have quotient : ContDiff ℝ 2 (fun s => Real.sinh s / Real.cosh s) :=
    Real.contDiff_sinh.div Real.contDiff_cosh (fun s => (Real.cosh_pos s).ne')
  have tanh_smooth : ContDiff ℝ 2 Real.tanh := by
    simpa only [← Real.tanh_eq_sinh_div_cosh] using quotient
  exact contDiff_const.add ((contDiff_const.mul tanh_smooth).smul contDiff_const)

/-- Math Workspace anchor: #h-a0850aa949e088ce -/
theorem unit_chord_at_parameter {p : E} (e : E) (hp : ‖p‖ < 1) {t : ℝ}
    (ht : t ∈ Ioo (-chord_half_width p) (chord_half_width p)) :
    unit_chord p e (chord_parameter (chord_half_width p) t) = point_on_chord p e t := by
  rw [unit_chord, chord_inverse_parameter (chord_half_width_pos hp) ht]

theorem unit_chord_mem_ball {p e : E} (hp : ‖p‖ < 1) (he : ‖e‖ = 1)
    (orth : ⟪p, e⟫ = 0) (s : ℝ) : ‖unit_chord p e s‖ < 1 :=
  (point_on_chord_mem_ball_iff hp he orth _).mpr
    (chord_inverse_mem (chord_half_width_pos hp) s)

theorem unit_chord_hasDerivAt {p : E} (e : E) (hp : ‖p‖ < 1) (s : ℝ) :
    HasDerivAt (unit_chord p e) (inverse_rate (chord_half_width p) s • e) s :=
  HasDerivAt.const_add p ((chord_inverse_hasDerivAt (chord_half_width_pos hp) s).smul_const e)

private theorem klein_metric_chord_direction {p e : E} (hp : ‖p‖ < 1) (he : ‖e‖ = 1)
    (orth : ⟪p, e⟫ = 0) {t : ℝ}
    (ht : t ∈ Ioo (-chord_half_width p) (chord_half_width p)) (c : ℝ) :
    klein_metric (point_on_chord p e t) (c • e) (c • e) =
      c ^ 2 * chord_half_width p ^ 2 / (chord_half_width p ^ 2 - t ^ 2) ^ 2 := by
  rw [klein_metric, real_inner_self_eq_norm_sq, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  simp only [klein_rho_on_chord hp he orth, real_inner_smul_right, chord_inner_direction he orth]
  field_simp [(chord_denominator_pos (chord_half_width_pos hp) ht).ne']
  ring

/-- Math Workspace anchor: #h-a0850aa949e088ce -/
theorem unit_chord_speed_squared {p e : E} (hp : ‖p‖ < 1) (he : ‖e‖ = 1)
    (orth : ⟪p, e⟫ = 0) (s : ℝ) :
    klein_metric (unit_chord p e s) (deriv (unit_chord p e) s) (deriv (unit_chord p e) s) = 1 := by
  let a := chord_half_width p
  let t := chord_inverse a s
  have a_pos : 0 < a := chord_half_width_pos hp
  have in_chord : t ∈ Ioo (-a) a := chord_inverse_mem a_pos s
  rw [(unit_chord_hasDerivAt e hp s).deriv, unit_chord]
  rw [klein_metric_chord_direction hp he orth in_chord]
  change ((a ^ 2 - t ^ 2) / a) ^ 2 * a ^ 2 / (a ^ 2 - t ^ 2) ^ 2 = 1
  field_simp [a_pos.ne', (chord_denominator_pos a_pos in_chord).ne']

/-- Math Workspace anchor: #h-a0850aa949e088ce -/
theorem unit_chord_speed {p e : E} (hp : ‖p‖ < 1) (he : ‖e‖ = 1)
    (orth : ⟪p, e⟫ = 0) (s : ℝ) :
    Real.sqrt (klein_metric (unit_chord p e s) (deriv (unit_chord p e) s)
      (deriv (unit_chord p e) s)) = 1 := by
  rw [unit_chord_speed_squared hp he orth s, Real.sqrt_one]

/--
Math Workspace anchor: #h-a0850aa949e088ce

The affine parameter curve has zero covariant acceleration for the given
beta-type connection.
-/
theorem unit_chord_covariant_acceleration_zero {p e : E} (hp : ‖p‖ < 1)
    (he : ‖e‖ = 1) (orth : ⟪p, e⟫ = 0) (s : ℝ) :
    klein_covariant_acceleration (unit_chord p e) s = 0 := by
  let a := chord_half_width p
  let t := chord_inverse a s
  let r := inverse_rate a s
  have a_pos : 0 < a := chord_half_width_pos hp
  have t_mem : t ∈ Ioo (-a) a := chord_inverse_mem a_pos s
  have beta_velocity : klein_beta (unit_chord p e s) (r • e) = t / a := by
    rw [klein_beta, unit_chord, real_inner_smul_right, chord_inner_direction he orth,
      klein_rho_on_chord hp he orth]
    change ((a ^ 2 - t ^ 2) / a * t) / (a ^ 2 - t ^ 2) = t / a
    field_simp [a_pos.ne', (chord_denominator_pos a_pos t_mem).ne']
  have velocity : deriv (unit_chord p e) = fun u => inverse_rate a u • e :=
    funext (fun u => (unit_chord_hasDerivAt e hp u).deriv)
  have second := ((inverse_rate_hasDerivAt a_pos s).smul_const e).deriv
  rw [klein_covariant_acceleration, velocity, second]
  change (-(2 * t * r) / a) • e + (2 * klein_beta (unit_chord p e s) (r • e)) • (r • e) = 0
  rw [beta_velocity, smul_smul, ← add_smul]
  have cancel : -(2 * t * r) / a + 2 * (t / a) * r = 0 := by ring
  rw [cancel, zero_smul]

/--
Math Workspace anchor: #h-a0850aa949e088ce

The global inverse-parameter chord is twice continuously differentiable,
remains in the ball, has unit Klein speed, and is an affine geodesic
for the specified connection.
-/
theorem unit_chord_is_unit_speed_affine_geodesic {p e : E} (hp : ‖p‖ < 1)
    (he : ‖e‖ = 1) (orth : ⟪p, e⟫ = 0) :
    ContDiff ℝ 2 (unit_chord p e) ∧
      ∀ s, ‖unit_chord p e s‖ < 1 ∧
        Real.sqrt (klein_metric (unit_chord p e s) (deriv (unit_chord p e) s)
          (deriv (unit_chord p e) s)) = 1 ∧
        klein_covariant_acceleration (unit_chord p e) s = 0 :=
  ⟨unit_chord_contDiff p e, fun s =>
    ⟨unit_chord_mem_ball hp he orth s, unit_chord_speed hp he orth s,
      unit_chord_covariant_acceleration_zero hp he orth s⟩⟩

end Geometry

end

end MathLibrary.Geometry.ProjectiveConnections.KleinChord
