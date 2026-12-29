import MathLibrary.GeometricMeasureTheory.RingTorusTube.RingTorusSets
import Mathlib.Topology.MetricSpace.Thickening

/-! # The Euclidean distance to a ring torus -/

open Metric Set

namespace MathLibrary.GeometricMeasureTheory

private theorem torus_meridian_dist_sq (p : TorusAmbient) (w : ℂ) :
    dist (torusMeridian p) w ^ 2 = (‖p.fst‖ - w.re) ^ 2 + (p.snd - w.im) ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, torusMeridian, pow_two]

/-- Radial projection to the meridian half-plane contracts Euclidean distances. -/
theorem torus_meridian_dist_le (p q : TorusAmbient) :
    dist (torusMeridian p) (torusMeridian q) ≤ dist p q := by
  have hh : (‖p.fst‖ - ‖q.fst‖) ^ 2 ≤ dist p.fst q.fst ^ 2 := by
    have h := abs_norm_sub_norm_le p.fst q.fst
    rw [← dist_eq_norm] at h
    have hs := (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr h
    simpa only [sq_abs] using hs
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [torus_meridian_dist_sq, WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
  change (‖p.fst‖ - ‖q.fst‖) ^ 2 + (p.snd - q.snd) ^ 2 ≤
    dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2
  rw [Real.dist_eq, sq_abs]
  exact add_le_add_left hh _

/-- Every point of the meridian half-plane lifts at exactly its planar distance.
For a point off the axis the lift has the same horizontal direction. -/
theorem torus_meridian_lift_at_dist (p : TorusAmbient) (w : ℂ) (hw : 0 ≤ w.re) :
    ∃ z : TorusAmbient, torusMeridian z = w ∧
      (p.fst ≠ 0 → z.fst = (w.re / ‖p.fst‖) • p.fst) ∧
      dist p z = dist (torusMeridian p) w := by
  let u : ℂ := if p.fst = 0 then 1 else ‖p.fst‖⁻¹ • p.fst
  have hu : ‖u‖ = 1 := by
    by_cases hp : p.fst = 0
    · simp [u, hp]
    · have hn : ‖p.fst‖ ≠ 0 := norm_ne_zero_iff.mpr hp
      simp only [u, if_neg hp, Complex.real_smul, Complex.norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  have hRecover : ‖p.fst‖ • u = p.fst := by
    by_cases hp : p.fst = 0
    · simp [hp]
    · have hn : ‖p.fst‖ ≠ 0 := norm_ne_zero_iff.mpr hp
      simp only [u, if_neg hp, Complex.real_smul]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one, one_mul]
  let z : TorusAmbient := WithLp.toLp 2 (w.re • u, w.im)
  have hz : torusMeridian z = w := by
    apply Complex.ext
    · change ‖w.re • u‖ = w.re
      rw [Complex.real_smul, Complex.norm_mul, Complex.norm_real, hu, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hw]
    · rfl
  have hAzimuth (hp : p.fst ≠ 0) : z.fst = (w.re / ‖p.fst‖) • p.fst := by
    change w.re • u = _
    simp only [u, if_neg hp, div_eq_mul_inv, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  have hh : dist p.fst z.fst = |‖p.fst‖ - w.re| := by
    rw [dist_eq_norm]
    change ‖p.fst - w.re • u‖ = _
    have he : p.fst - w.re • u = (‖p.fst‖ - w.re) • u := by
      calc
        p.fst - w.re • u = ‖p.fst‖ • u - w.re • u := by rw [hRecover]
        _ = _ := by simp only [Complex.real_smul, Complex.ofReal_sub, sub_mul]
    rw [he, Complex.real_smul, Complex.norm_mul, Complex.norm_real, hu, mul_one, Real.norm_eq_abs]
  refine ⟨z, hz, hAzimuth, (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_⟩
  rw [torus_meridian_dist_sq, WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity), hh, sq_abs]
  change (‖p.fst‖ - w.re) ^ 2 + dist p.snd w.im ^ 2 = _
  rw [Real.dist_eq, sq_abs]

private theorem exists_meridian_circle_nearest {r : ℝ} (hr : 0 < r) (c w : ℂ) :
    ∃ q : ℂ, dist q c = r ∧ dist w q = |dist w c - r| := by
  suffices hex : ∃ z : ℂ, ‖z‖ = r ∧ dist (w - c) z = |‖w - c‖ - r| by
    obtain ⟨z, hz, hDist⟩ := hex
    refine ⟨z + c, by simpa only [dist_eq_norm, add_sub_cancel_right] using hz, ?_⟩
    calc
      dist w (z + c) = dist (w - c + c) (z + c) := by rw [sub_add_cancel]
      _ = dist (w - c) z := dist_add_right _ _ _
      _ = _ := by simpa only [dist_eq_norm] using hDist
  generalize w - c = y
  by_cases hy : y = 0
  · have hz : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
    refine ⟨(r : ℂ), hz, ?_⟩
    rw [hy, dist_zero_left, hz, norm_zero, zero_sub, abs_neg, abs_of_pos hr]
  · have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let z : ℂ := (r / ‖y‖) • y
    have hz : ‖z‖ = r := by
      change ‖(r / ‖y‖) • y‖ = r
      rw [Complex.real_smul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hr hn),
        div_mul_cancel₀ _ hn.ne']
    refine ⟨z, hz, ?_⟩
    calc
      dist y z = ‖((1 : ℝ) - r / ‖y‖) • y‖ := by
        rw [dist_eq_norm]
        change ‖y - (r / ‖y‖) • y‖ = _
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
      _ = |(1 - r / ‖y‖) * ‖y‖| := by
        rw [Complex.real_smul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (norm_nonneg _)]
      _ = |‖y‖ - r| := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']

/-- A meridian-circle nearest point lifts to the torus at the same distance,
preserving the horizontal direction away from the rotation axis. -/
theorem exists_ring_torus_meridian_nearest {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : TorusAmbient) :
    ∃ z ∈ ringTorus R r, (p.fst ≠ 0 → z.fst = (‖z.fst‖ / ‖p.fst‖) • p.fst) ∧
      dist p z = |dist (torusMeridian p) (R : ℂ) - r| := by
  obtain ⟨q, hq, hDist⟩ := exists_meridian_circle_nearest hr (R : ℂ) (torusMeridian p)
  have hRe : 0 ≤ q.re := by
    have h := Complex.abs_re_le_norm (q - (R : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re, ← dist_eq_norm, hq] at h
    linarith [(abs_le.mp h).1]
  obtain ⟨z, hz, hAzimuth, hLift⟩ := torus_meridian_lift_at_dist p q hRe
  have hqRe : ‖z.fst‖ = q.re := congrArg Complex.re hz
  have hzMem : z ∈ ringTorus R r := by
    change dist (torusMeridian z) (R : ℂ) = r
    rwa [hz]
  exact ⟨z, hzMem, fun hp => by rw [hqRe, hAzimuth hp], hLift.trans hDist⟩

/-- The ambient distance to the true ring torus is its distance in the meridian plane. -/
theorem ring_torus_infDist_eq_meridian {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : TorusAmbient) :
    infDist p (ringTorus R r) = |dist (torusMeridian p) (R : ℂ) - r| := by
  obtain ⟨z, hz, _, hDist⟩ := exists_ring_torus_meridian_nearest hr hrR p
  refine le_antisymm ((infDist_le_dist_of_mem hz).trans_eq hDist)
    ((le_infDist ⟨z, hz⟩).mpr fun q hq => ?_)
  have hqr : dist (torusMeridian q) (R : ℂ) = r := hq
  rw [← hqr]
  exact (abs_dist_sub_le _ _ _).trans (torus_meridian_dist_le p q)

/-- The distance tube cuts out the actual planar annulus at every azimuth. -/
theorem ring_torus_tube_eq_meridianAnnulus_preimage {R r : ℝ}
    (hr : 0 < r) (hrR : r < R) (ε : ℝ) :
    {p : TorusAmbient | infDist p (ringTorus R r) < ε} =
      torusMeridian ⁻¹' torusMeridianAnnulus R r ε := by
  ext p
  simp only [mem_setOf_eq, ring_torus_infDist_eq_meridian hr hrR, abs_lt, mem_preimage,
    torusMeridianAnnulus, mem_diff, mem_ball, mem_closedBall, not_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The metric thickening is that same meridian-annulus preimage. -/
theorem ring_torus_thickening_eq_meridianAnnulus_preimage {R r : ℝ}
    (hr : 0 < r) (hrR : r < R) (ε : ℝ) :
    thickening ε (ringTorus R r) = torusMeridian ⁻¹' torusMeridianAnnulus R r ε := by
  obtain ⟨z, hz, _, _⟩ := exists_ring_torus_meridian_nearest hr hrR (0 : TorusAmbient)
  rw [← ring_torus_tube_eq_meridianAnnulus_preimage hr hrR]
  ext p
  exact mem_thickening_iff_infDist_lt ⟨z, hz⟩

end MathLibrary.GeometricMeasureTheory
