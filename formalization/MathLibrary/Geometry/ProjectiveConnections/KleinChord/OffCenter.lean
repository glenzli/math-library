import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The off-center horizontal chord in the Klein disc

The chord at height one half has a scalar parameter with range the whole
real line. Its inverse covers the open chord, has unit speed for the
displayed Klein metric along this chord, and approaches the boundary only
at the two infinite ends.
-/

open Filter Set
open scoped Topology

namespace MathLibrary.Geometry.ProjectiveConnections.KleinChord

noncomputable section

/-- The Euclidean dot product in the flat coordinates of the plane. -/
def chordDot (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2

/-- The half-width of the chord at height one half. -/
def offCenterRadius : ℝ := Real.sqrt 3 / 2

/-- The canonical coordinate of the point on the chord. -/
def offCenterPoint (t : ℝ) : ℝ × ℝ := (t, 1 / 2)

/-- The open set of chord coordinates in the disc. -/
def offCenterDomain : Set ℝ := Ioo (-offCenterRadius) offCenterRadius

/-- The signed length parameter on the open chord. -/
def offCenterArc (t : ℝ) : ℝ := Real.artanh (t / offCenterRadius)

/-- The Euclidean coordinate as a function of signed length. -/
def offCenterParameter (s : ℝ) : ℝ := offCenterRadius * Real.tanh s

theorem off_center_radius_pos : 0 < offCenterRadius := by
  unfold offCenterRadius
  positivity

theorem off_center_radius_sq : offCenterRadius ^ 2 = (3 : ℝ) / 4 := by
  rw [offCenterRadius, div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
  norm_num

/--
Math Workspace anchor: #h-5dc8d0bcf683a98c

The displacement (0, 1/2) is perpendicular to the unit direction (1, 0),
and the half-width is the square root of one minus its squared norm.
-/
theorem off_center_geometry :
    chordDot (offCenterPoint 0) (1, 0) = 0 ∧ chordDot (1, 0) (1, 0) = 1 ∧
      Real.sqrt (1 - chordDot (offCenterPoint 0) (offCenterPoint 0)) = offCenterRadius := by
  refine ⟨by norm_num [chordDot, offCenterPoint], by norm_num [chordDot], ?_⟩
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) off_center_radius_pos.le).mp
  rw [Real.sq_sqrt (by norm_num [chordDot, offCenterPoint]), off_center_radius_sq]
  norm_num [chordDot, offCenterPoint]

theorem off_center_inside_iff (t : ℝ) :
    chordDot (offCenterPoint t) (offCenterPoint t) < 1 ↔ t ∈ offCenterDomain := by
  change t * t + (1 / 2 : ℝ) * (1 / 2) < 1 ↔ -offCenterRadius < t ∧ t < offCenterRadius
  have ha := off_center_radius_sq
  have ha_pos := off_center_radius_pos
  constructor
  · intro ht
    constructor
    · by_contra! h
      have ha_le : offCenterRadius ≤ -t := by linarith
      have hsq := pow_le_pow_left₀ ha_pos.le ha_le 2
      nlinarith
    · by_contra! h
      have hsq := pow_le_pow_left₀ ha_pos.le h 2
      nlinarith
  · rintro ⟨hl, hu⟩
    have hpos := mul_pos (sub_pos.mpr hu) (show 0 < offCenterRadius + t by linarith)
    nlinarith

theorem off_center_endpoints_on_boundary :
    chordDot (offCenterPoint (-offCenterRadius)) (offCenterPoint (-offCenterRadius)) = 1 ∧
      chordDot (offCenterPoint offCenterRadius) (offCenterPoint offCenterRadius) = 1 := by
  have ha := off_center_radius_sq
  constructor <;> unfold chordDot offCenterPoint <;> nlinarith

/--
Math Workspace anchor: #h-5dc8d0bcf683a98c

The two explicit formulas use the positive square root of three.
-/
theorem off_center_parameter_formulas (t s : ℝ) :
    offCenterArc t = Real.artanh (2 * t / Real.sqrt 3) ∧
      offCenterParameter s = (Real.sqrt 3 / 2) * Real.tanh s := by
  refine ⟨?_, rfl⟩
  rw [offCenterArc, offCenterRadius, div_div_eq_mul_div, mul_comm t 2]

@[simp]
theorem off_center_arc_at_zero : offCenterArc 0 = 0 := by
  simp [offCenterArc]

private theorem normalized_off_center_mem {t : ℝ} (ht : t ∈ offCenterDomain) :
    t / offCenterRadius ∈ Ioo (-1) 1 := by
  refine ⟨(lt_div_iff₀ off_center_radius_pos).mpr ?_, (div_lt_iff₀ off_center_radius_pos).mpr ?_⟩
  · simpa only [neg_one_mul] using ht.1
  · simpa only [one_mul] using ht.2

theorem off_center_parameter_mem (s : ℝ) : offCenterParameter s ∈ offCenterDomain := by
  refine ⟨?_, ?_⟩
  · simpa only [offCenterParameter, mul_neg_one] using
      mul_lt_mul_of_pos_left (Real.neg_one_lt_tanh s) off_center_radius_pos
  · simpa only [offCenterParameter, mul_one] using
      mul_lt_mul_of_pos_left (Real.tanh_lt_one s) off_center_radius_pos

theorem off_center_arc_inverse (s : ℝ) : offCenterArc (offCenterParameter s) = s := by
  have cancel : offCenterRadius * Real.tanh s / offCenterRadius = Real.tanh s := by
    field_simp [off_center_radius_pos.ne']
  rw [offCenterArc, offCenterParameter, cancel, Real.artanh_tanh]

theorem off_center_parameter_inverse {t : ℝ} (ht : t ∈ offCenterDomain) :
    offCenterParameter (offCenterArc t) = t := by
  rw [offCenterParameter, offCenterArc, Real.tanh_artanh (normalized_off_center_mem ht)]
  field_simp [off_center_radius_pos.ne']

/--
Math Workspace anchor: #h-5dc8d0bcf683a98c

All finite signed lengths cover exactly the open chord and never reach
its boundary.
-/
theorem off_center_parameter_range : range offCenterParameter = offCenterDomain := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    exact off_center_parameter_mem s
  · intro ht
    exact ⟨offCenterArc t, off_center_parameter_inverse ht⟩

theorem off_center_arc_surjOn : SurjOn offCenterArc offCenterDomain univ := by
  intro s _
  exact ⟨offCenterParameter s, off_center_parameter_mem s, off_center_arc_inverse s⟩

theorem off_center_arc_strictMono : StrictMonoOn offCenterArc offCenterDomain := by
  intro t ht u hu htu
  exact Real.strictMonoOn_artanh (normalized_off_center_mem ht) (normalized_off_center_mem hu)
    ((div_lt_div_iff_of_pos_right off_center_radius_pos).mpr htu)

theorem off_center_finite_point_inside (s : ℝ) :
    chordDot (offCenterPoint (offCenterParameter s)) (offCenterPoint (offCenterParameter s)) < 1 :=
  (off_center_inside_iff _).mpr (off_center_parameter_mem s)

private theorem tanh_exp_ratio (s : ℝ) :
    Real.tanh s = (1 - Real.exp (-(2 * s))) / (1 + Real.exp (-(2 * s))) := by
  have he : Real.exp (-(2 * s)) = Real.exp (-s) / Real.exp s := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hone : (1 : ℝ) = Real.exp s / Real.exp s := (div_self (Real.exp_ne_zero s)).symm
  rw [Real.tanh_eq, he, hone, div_sub_div_same, ← add_div,
    div_div_div_cancel_right₀ (Real.exp_ne_zero s)]

private theorem tanh_limit_top : Tendsto Real.tanh atTop (𝓝 1) := by
  have hneg : Tendsto (fun s : ℝ => -(2 * s)) atTop atBot := by
    apply tendsto_atBot.mpr
    intro N
    exact eventually_atTop.mpr ⟨-N / 2, fun s hs => by linarith⟩
  have he : Tendsto (fun s : ℝ => Real.exp (-(2 * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub he
  have hn := (tendsto_const_nhds (x := (1 : ℝ))).add he
  convert (hd.div hn (by norm_num)) using 1
  · exact funext tanh_exp_ratio
  · norm_num

private theorem tanh_limit_bot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h := (tanh_limit_top.comp (tendsto_neg_atBot_atTop :
    Tendsto (fun s : ℝ => -s) atBot atTop)).neg
  simpa only [Function.comp_def, Real.tanh_neg, neg_neg] using h

/--
Math Workspace anchor: #h-5dc8d0bcf683a98c

The two endpoint coordinates are attained only as limits at the respective
infinite ends of the signed-length parameter.
-/
theorem off_center_parameter_endpoint_limits :
    Tendsto offCenterParameter atBot (𝓝 (-offCenterRadius)) ∧
      Tendsto offCenterParameter atTop (𝓝 offCenterRadius) := by
  refine ⟨?_, ?_⟩
  · simpa only [offCenterParameter, mul_neg_one] using tanh_limit_bot.const_mul offCenterRadius
  · simpa only [offCenterParameter, mul_one] using tanh_limit_top.const_mul offCenterRadius

theorem off_center_arc_right_limit :
    Tendsto offCenterArc (𝓝[<] offCenterRadius) atTop := by
  apply tendsto_atTop.mpr
  intro M
  have hm := off_center_parameter_mem M
  have hleft : ∀ᶠ t in 𝓝[<] offCenterRadius, offCenterParameter M < t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hm.2)
  filter_upwards [hleft, self_mem_nhdsWithin] with t hlt hrt
  have ht : t ∈ offCenterDomain := ⟨hm.1.trans hlt, hrt⟩
  have horder := off_center_arc_strictMono hm ht hlt
  rw [off_center_arc_inverse] at horder
  exact horder.le

theorem off_center_arc_left_limit :
    Tendsto offCenterArc (𝓝[>] (-offCenterRadius)) atBot := by
  apply tendsto_atBot.mpr
  intro M
  have hm := off_center_parameter_mem M
  have hright : ∀ᶠ t in 𝓝[>] (-offCenterRadius), t < offCenterParameter M :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hm.1)
  filter_upwards [hright, self_mem_nhdsWithin] with t hlt hlt'
  have ht : t ∈ offCenterDomain := ⟨hlt', hlt.trans hm.2⟩
  have horder := off_center_arc_strictMono ht hm hlt
  rw [off_center_arc_inverse] at horder
  exact horder.le

/-- The defining denominator in the Euclidean coordinates of the Klein disc. -/
def offCenterRho (x : ℝ × ℝ) : ℝ := 1 - chordDot x x

/-- The displayed Klein metric in the plane coordinates, used at interior points. -/
def offCenterKleinMetric (x u v : ℝ × ℝ) : ℝ :=
  chordDot u v / offCenterRho x +
    (chordDot x u * chordDot x v) / offCenterRho x ^ 2

theorem rho_off_center_point (t : ℝ) :
    offCenterRho (offCenterPoint t) = offCenterRadius ^ 2 - t ^ 2 := by
  rw [off_center_radius_sq]
  unfold offCenterRho chordDot offCenterPoint
  ring

private theorem rho_off_center_pos {t : ℝ} (ht : t ∈ offCenterDomain) :
    0 < offCenterRho (offCenterPoint t) :=
  sub_pos.mpr ((off_center_inside_iff t).mpr ht)

private theorem klein_horizontal_inner (t v : ℝ) (ht : t ∈ offCenterDomain) :
    offCenterKleinMetric (offCenterPoint t) (v, 0) (v, 0) =
      v ^ 2 * offCenterRadius ^ 2 / offCenterRho (offCenterPoint t) ^ 2 := by
  change (v * v + 0 * 0) / offCenterRho (offCenterPoint t) +
    ((t * v + (1 / 2 : ℝ) * 0) * (t * v + (1 / 2 : ℝ) * 0)) /
      offCenterRho (offCenterPoint t) ^ 2 = _
  field_simp [(rho_off_center_pos ht).ne']
  rw [rho_off_center_point]
  ring

private theorem tanh_derivative (s : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh s ^ 2) s := by
  have hdiv := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
  convert hdiv using 1
  · exact funext (fun t => Real.tanh_eq_sinh_div_cosh t)
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos s).ne']

theorem off_center_parameter_derivative (s : ℝ) :
    HasDerivAt offCenterParameter (offCenterRho (offCenterPoint (offCenterParameter s)) /
      offCenterRadius) s := by
  convert (tanh_derivative s).const_mul offCenterRadius using 1
  rw [rho_off_center_point]
  unfold offCenterParameter
  field_simp [off_center_radius_pos.ne']

/--
Math Workspace anchor: #h-5dc8d0bcf683a98c

On this chord, the derivative of the inverse parametrization has
Klein squared speed one for the actual coordinate metric.
-/
theorem off_center_klein_unit_speed (s : ℝ) :
    let γ : ℝ → ℝ × ℝ := fun u => offCenterPoint (offCenterParameter u)
    offCenterKleinMetric (γ s) (deriv γ s) (deriv γ s) = 1 := by
  let t := offCenterParameter s
  let d := offCenterRho (offCenterPoint t) / offCenterRadius
  have hv : HasDerivAt (fun u => offCenterPoint (offCenterParameter u)) (d, 0) s :=
    (off_center_parameter_derivative s).prodMk (hasDerivAt_const s (1 / 2 : ℝ))
  change offCenterKleinMetric (offCenterPoint t) _ _ = 1
  rw [hv.deriv, klein_horizontal_inner t d (off_center_parameter_mem s)]
  dsimp only [d]
  field_simp [off_center_radius_pos.ne', (rho_off_center_pos (off_center_parameter_mem s)).ne']
  exact div_self (rho_off_center_pos (off_center_parameter_mem s)).ne'

end

end MathLibrary.Geometry.ProjectiveConnections.KleinChord
