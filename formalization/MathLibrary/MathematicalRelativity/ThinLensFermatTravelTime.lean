import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Optical time for the first-order static metric and the Euclidean thin-lens model. -/

open Asymptotics Filter MeasureTheory Set
open scoped Interval Topology

namespace MathLibrary.MathematicalRelativity

/-- The exact optical index of the first-order isotropic metric, with input `x = Φ/c²`.
Math Workspace anchor: h-8b95b2b4d50cd709 -/
noncomputable def weakFieldOpticalIndex (x : ℝ) : ℝ :=
  Real.sqrt ((1 - 2*x)/(1 + 2*x))

private theorem weak_field_index_sq {x : ℝ} (ha : 0 < 1 + 2*x) (hb : 0 ≤ 1 - 2*x) :
    weakFieldOpticalIndex x ^ 2 = (1 - 2*x)/(1 + 2*x) :=
  Real.sq_sqrt (div_nonneg hb ha.le)

/-- The future-oriented null condition gives the positive optical time relation.
Math Workspace anchor: h-8b95b2b4d50cd709 -/
theorem weak_field_null_time_iff {x c dt dl : ℝ} (ha : 0 < 1 + 2*x)
    (hb : 0 < 1 - 2*x) (hc : 0 < c) (ht : 0 ≤ dt) (hl : 0 ≤ dl) :
    -(1 + 2*x)*(c*dt)^2 + (1 - 2*x)*dl^2 = 0 ↔ c*dt = weakFieldOpticalIndex x * dl := by
  have hn : 0 ≤ weakFieldOpticalIndex x := Real.sqrt_nonneg _
  have hsq : (weakFieldOpticalIndex x * dl)^2 = ((1 - 2*x)/(1 + 2*x))*dl^2 := by
    rw [mul_pow, weak_field_index_sq ha hb.le]
  constructor
  · intro h
    apply (sq_eq_sq₀ (mul_nonneg hc.le ht) (mul_nonneg hn hl)).mp
    rw [hsq, div_mul_eq_mul_div]
    apply (eq_div_iff ha.ne').mpr
    linear_combination -h
  · intro h
    rw [h, hsq]
    field_simp [ha.ne']
    ring

/-- The remainder after the actual linear optical index is of quadratic order.
Math Workspace anchor: h-8b95b2b4d50cd709 -/
theorem weak_field_optical_index_quadratic_remainder :
    (fun x : ℝ => weakFieldOpticalIndex x - (1 - 2*x)) =O[𝓝 0] (fun x => x^2) := by
  apply isBigO_iff.mpr
  refine ⟨8, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < (1/4 : ℝ) by norm_num)] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have hleft := (abs_lt.mp hx).1
  have hright := (abs_lt.mp hx).2
  have ha : 0 < 1 + 2*x := by linarith
  have hb : 0 < 1 - 2*x := by linarith
  let n := weakFieldOpticalIndex x
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hcross : (1 + 2*x) * n^2 = 1 - 2*x := by
    dsimp only [n]
    rw [weak_field_index_sq ha hb.le]
    field_simp [ha.ne']
  have heq :
      (n - (1 - 2*x))*((1 + 2*x)*(n + (1 - 2*x))) = 4*x^2*(1 - 2*x) := by
    nlinarith only [hcross]
  have hden : 0 < (1 + 2*x)*(n + (1 - 2*x)) := mul_pos ha (by linarith)
  have hden_bound : (1 - 2*x)/2 ≤ (1 + 2*x)*(n + (1 - 2*x)) := by
    calc
      (1 - 2*x)/2 = (1/2)*(1 - 2*x) := by ring
      _ ≤ (1 + 2*x)*(1 - 2*x) := mul_le_mul_of_nonneg_right (by linarith) hb.le
      _ ≤ (1 + 2*x)*(n + (1 - 2*x)) := mul_le_mul_of_nonneg_left (by linarith) ha.le
  change ‖n - (1 - 2*x)‖ ≤ 8 * ‖x^2‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x),
    (eq_div_iff hden.ne').mpr heq, abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hden).mpr
  calc
    4*x^2*(1 - 2*x) = (8*x^2)*((1 - 2*x)/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden_bound (by positivity)

/-- Euclidean angular coordinates on the lens and source planes. -/
abbrev ThinLensScreen := EuclideanSpace ℝ (Fin 2)

/-- The actual Euclidean length of a straight segment with axial length `d`. -/
noncomputable def thinLensEuclideanLength (d : ℝ) (offset : ThinLensScreen) : ℝ :=
  Real.sqrt (d^2 + ‖offset‖^2)

/-- The quadratic length of the broken ray relative to the direct ray, before completing
the square. The transverse intercepts are the physical positions `Dd • θ` and `Ds • β`.
Math Workspace anchor: h-28b3d3558cdd61f6 -/
noncomputable def thinLensQuadraticExcess (Dd Ds : ℝ) (θ β : ThinLensScreen) : ℝ :=
  ‖Dd • θ‖^2/(2*Dd) + ‖Ds • β - Dd • θ‖^2/(2*(Ds-Dd)) - ‖Ds • β‖^2/(2*Ds)

/-- Completing the square in the actual quadratic broken-path excess.
Math Workspace anchor: h-28b3d3558cdd61f6 -/
theorem thin_lens_quadratic_excess {Dd Ds : ℝ} (hd : 0 < Dd) (hds : Dd < Ds)
    (θ β : ThinLensScreen) :
    thinLensQuadraticExcess Dd Ds θ β = (Dd*Ds)/(2*(Ds-Dd))*‖θ-β‖^2 := by
  have hs : 0 < Ds := hd.trans hds
  have hgap : 0 < Ds-Dd := sub_pos.mpr hds
  unfold thinLensQuadraticExcess
  rw [norm_sub_sq_real (Ds • β) (Dd • θ), norm_sub_sq_real θ β,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm β θ]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hd, abs_of_pos hs]
  field_simp [hd.ne', hs.ne', hgap.ne']
  ring

private theorem sqrt_quadratic_error (t : ℝ) :
    0 ≤ 1 + t^2/2 - Real.sqrt (1+t^2) ∧
      1 + t^2/2 - Real.sqrt (1+t^2) ≤ t^4/8 := by
  let q := Real.sqrt (1+t^2)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq : q^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have hqLower : 1 ≤ q := (sq_le_sq₀ (by norm_num) hq0).mp (by rw [hq]; nlinarith)
  have hqUpper : q ≤ 1 + t^2/2 := (sq_le_sq₀ hq0 (by positivity)).mp (by
    rw [hq]
    nlinarith only [sq_nonneg (t^2)])
  have hdiff : 0 ≤ 1 + t^2/2 - q := sub_nonneg.mpr hqUpper
  have hprod : (1 + t^2/2 + q)*(1 + t^2/2 - q) = t^4/4 := by nlinarith only [hq]
  have hbound := mul_le_mul_of_nonneg_right
    (show (2 : ℝ) ≤ 1 + t^2/2 + q by nlinarith [sq_nonneg t]) hdiff
  exact ⟨hdiff, by linarith only [hbound, hprod]⟩

private theorem thin_lens_segment_error {d : ℝ} (hd : 0 < d) (v : ThinLensScreen) :
    let error := d + ‖v‖^2/(2*d) - thinLensEuclideanLength d v
    0 ≤ error ∧ error ≤ d*(‖v‖/d)^4/8 := by
  let t := ‖v‖/d
  let q := Real.sqrt (1+t^2)
  have hq : q^2 = 1 + t^2 := Real.sq_sqrt (by positivity)
  have hlen : thinLensEuclideanLength d v = d*q := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hd.le (Real.sqrt_nonneg _))).mp
    change (Real.sqrt (d^2 + ‖v‖^2))^2 = (d*q)^2
    rw [Real.sq_sqrt (by positivity), mul_pow, hq]
    dsimp [t]
    field_simp [hd.ne']
  have he : d + ‖v‖^2/(2*d) - thinLensEuclideanLength d v = d*(1+t^2/2-q) := by
    rw [hlen]
    dsimp [t]
    field_simp [hd.ne']
  dsimp only
  rw [he]
  have ht := sqrt_quadratic_error t
  refine ⟨mul_nonneg hd.le ht.1, ?_⟩
  calc
    _ ≤ d*(t^4/8) := mul_le_mul_of_nonneg_left ht.2 hd.le
    _ = _ := by ring

/-- For the three actual Euclidean straight segments, the total error has a fourth-order
bound in a common upper bound for the three slopes.
Math Workspace anchor: h-28b3d3558cdd61f6 -/
theorem thin_lens_broken_length_error {Dd Ds ε : ℝ} (hd : 0 < Dd) (hds : Dd < Ds)
    (θ β : ThinLensScreen) (hfirst : ‖Dd • θ‖/Dd ≤ ε)
    (hsecond : ‖Ds • β - Dd • θ‖/(Ds-Dd) ≤ ε) (hdirect : ‖Ds • β‖/Ds ≤ ε) :
    |thinLensEuclideanLength Dd (Dd • θ) +
        thinLensEuclideanLength (Ds-Dd) (Ds • β - Dd • θ) -
        thinLensEuclideanLength Ds (Ds • β) - thinLensQuadraticExcess Dd Ds θ β|
      ≤ Ds*ε^4/4 := by
  have hs := hd.trans hds
  have hgap := sub_pos.mpr hds
  have error_bound (d : ℝ) (v : ThinLensScreen) (h : 0 < d) (hslope : ‖v‖/d ≤ ε) :
      0 ≤ d + ‖v‖^2/(2*d) - thinLensEuclideanLength d v ∧
        d + ‖v‖^2/(2*d) - thinLensEuclideanLength d v ≤ d*ε^4/8 := by
    have he := thin_lens_segment_error h v
    have hpow : (‖v‖/d)^4 ≤ ε^4 := pow_le_pow_left₀ (by positivity) hslope 4
    exact ⟨he.1, he.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow h.le) (by norm_num))⟩
  obtain ⟨h1lo, h1hi⟩ := error_bound Dd (Dd • θ) hd hfirst
  obtain ⟨h2lo, h2hi⟩ := error_bound (Ds-Dd) (Ds • β - Dd • θ) hgap hsecond
  obtain ⟨h3lo, h3hi⟩ := error_bound Ds (Ds • β) hs hdirect
  have hbudget : 0 ≤ Ds*ε^4/8 := by positivity
  rw [abs_le]
  unfold thinLensQuadraticExcess
  constructor <;> linarith only [h1lo, h1hi, h2lo, h2hi, h3lo, h3hi, hbudget]

/-- The convergent relative axial potential, integrated at fixed transverse positions.
Math Workspace anchor: h-d799862e107689fd -/
noncomputable def thinLensRelativePotential (Φ : ThinLensScreen → ℝ → ℝ)
    (reference candidate : ThinLensScreen) : ℝ :=
  ∫ z, Φ candidate z - Φ reference z

/-- The physical time scale of the static Euclidean thin lens.
Math Workspace anchor: h-d799862e107689fd -/
noncomputable def thinLensTimeUnit (c Dd Ds : ℝ) : ℝ :=
  Dd*Ds/(c*(Ds-Dd))

/-- The normalized Fermat functional for a fixed source, including the physical projected
potential with its relative normalization.
Math Workspace anchor: h-d799862e107689fd -/
noncomputable def thinLensFermatPotential (c Dd Ds : ℝ) (Φ : ThinLensScreen → ℝ → ℝ)
    (reference θ β : ThinLensScreen) : ℝ :=
  ‖θ-β‖^2/2 - 2*(Ds-Dd)/(c^2*Dd*Ds)*thinLensRelativePotential Φ reference (Dd • θ)

/-- Geometric time and the first-order potential correction are the two terms of the scaled
physical Fermat time.
Math Workspace anchor: h-d799862e107689fd -/
theorem thin_lens_fermat_time_terms {c Dd Ds : ℝ} (hc : 0 < c) (hd : 0 < Dd) (hds : Dd < Ds)
    (Φ : ThinLensScreen → ℝ → ℝ) (reference θ β : ThinLensScreen) :
    thinLensTimeUnit c Dd Ds * thinLensFermatPotential c Dd Ds Φ reference θ β =
      thinLensQuadraticExcess Dd Ds θ β / c -
        (2/c^3)*thinLensRelativePotential Φ reference (Dd • θ) := by
  have hgap := sub_pos.mpr hds
  rw [thin_lens_quadratic_excess hd hds]
  unfold thinLensTimeUnit thinLensFermatPotential
  field_simp [hc.ne', hd.ne', (hd.trans hds).ne', hgap.ne']

private theorem thin_lens_axial_difference {Φ : ThinLensScreen → ℝ → ℝ}
    {reference p q : ThinLensScreen} (hp : Integrable (fun z => Φ p z - Φ reference z))
    (hq : Integrable (fun z => Φ q z - Φ reference z)) :
    thinLensRelativePotential Φ reference p - thinLensRelativePotential Φ reference q =
      ∫ z, Φ p z - Φ q z := by
  unfold thinLensRelativePotential
  rw [← integral_sub hp hq]
  apply integral_congr_ae
  filter_upwards with z
  ring

/-- The same-source time difference is determined by the two geometric lengths and the
convergent axial difference between the two rays. The comparison point does not enter the result.
Math Workspace anchor: h-d799862e107689fd -/
theorem thin_lens_relative_fermat_time {c Dd Ds : ℝ} (hc : 0 < c) (hd : 0 < Dd) (hds : Dd < Ds)
    {Φ : ThinLensScreen → ℝ → ℝ} {reference θi θj : ThinLensScreen} (β : ThinLensScreen)
    (hi : Integrable (fun z => Φ (Dd • θi) z - Φ reference z))
    (hj : Integrable (fun z => Φ (Dd • θj) z - Φ reference z)) :
    thinLensTimeUnit c Dd Ds *
        (thinLensFermatPotential c Dd Ds Φ reference θi β -
          thinLensFermatPotential c Dd Ds Φ reference θj β) =
      (thinLensQuadraticExcess Dd Ds θi β - thinLensQuadraticExcess Dd Ds θj β)/c -
        (2/c^3)*(∫ z, Φ (Dd • θi) z - Φ (Dd • θj) z) := by
  rw [mul_sub, thin_lens_fermat_time_terms hc hd hds, thin_lens_fermat_time_terms hc hd hds,
    ← thin_lens_axial_difference hi hj]
  ring

/-- Travel time to first order along an arclength-parametrized path of length `L`.
Math Workspace anchor: h-1db917649d012f7a -/
noncomputable def thinLensFirstOrderPathTime (c L : ℝ) (potential : ℝ → ℝ) : ℝ :=
  L/c - (2/c^3)*(∫ s in 0..L, potential s)

/-- Integrating the actual first-order optical index over arclength gives the flat time
and the physical first-order potential term.
Math Workspace anchor: h-1db917649d012f7a -/
theorem thin_lens_first_order_path_time_integral {c L : ℝ} (hc : 0 < c)
    {potential : ℝ → ℝ} (hΦ : IntervalIntegrable potential volume 0 L) :
    thinLensFirstOrderPathTime c L potential =
      (∫ s in 0..L, (1 - 2*potential s/c^2))/c := by
  have hRewrite : (fun s => 1 - 2*potential s/c^2) =
      fun s => 1 - (2/c^2)*potential s := by
    funext s
    ring
  rw [hRewrite, intervalIntegral.integral_sub intervalIntegrable_const (hΦ.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  simp only [sub_zero, smul_eq_mul, mul_one, thinLensFirstOrderPathTime]
  field_simp [hc.ne']

/-- At equal length the path with lower potential spends strictly more coordinate time,
using only integrability and a strict inequality along a positive-length subinterval.
Math Workspace anchor: h-1db917649d012f7a -/
theorem thin_lens_first_order_path_time_lt {c L a b : ℝ} (hc : 0 < c)
    {lower higher : ℝ → ℝ} (hLower : IntervalIntegrable lower volume 0 L)
    (hHigher : IntervalIntegrable higher volume 0 L)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L)
    (hle : ∀ s ∈ Ioc 0 L, lower s ≤ higher s)
    (hlt : ∀ s ∈ Ioc a b, lower s < higher s) :
    thinLensFirstOrderPathTime c L higher < thinLensFirstOrderPathTime c L lower := by
  have hL : 0 ≤ L := ha.trans (hab.le.trans hb)
  have hset : Ioc a b ⊆ {s | lower s < higher s} ∩ Ioc 0 L :=
    fun s hs => ⟨hlt s hs, Ioc_subset_Ioc ha hb hs⟩
  have hpos : volume.restrict (Ioc 0 L) {s | lower s < higher s} ≠ 0 := by
    rw [Measure.restrict_apply' measurableSet_Ioc]
    intro hz
    have hseg := measure_mono_null hset hz
    rw [Real.volume_Ioc] at hseg
    exact (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)) hseg
  have hi := intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOf_lt_ne_zero
    hL hLower hHigher ((ae_restrict_mem measurableSet_Ioc).mono hle) hpos
  have hfactor : 0 < 2/c^3 := by positivity
  have hm := mul_lt_mul_of_pos_left hi hfactor
  unfold thinLensFirstOrderPathTime
  linarith only [hm]

/-- A common constant cancels pointwise before the relative potential is integrated.
Math Workspace anchor: h-1db917649d012f7a -/
theorem thin_lens_relative_potential_add_constant (Φ : ThinLensScreen → ℝ → ℝ)
    (reference candidate : ThinLensScreen) (C : ℝ) :
    thinLensRelativePotential (fun p z => Φ p z + C) reference candidate =
      thinLensRelativePotential Φ reference candidate := by
  unfold thinLensRelativePotential
  congr 1
  funext z
  ring

end MathLibrary.MathematicalRelativity
