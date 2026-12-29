import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialGraphStrictVolume
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Nat.Choose.Sum

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m]) 1

/-- The exact parameterized radius on the actual Euclidean unit sphere. -/
def radialPerturbationRadius {m : ℕ} (f : 𝕊[m] → ℝ) (p : ℝ × ℝ) (θ : 𝕊[m]) : ℝ :=
  1 + p.1 * f θ + p.2

/-- A normalized power moment against the physical surface-area measure. -/
def radialSphereMoment {m : ℕ} (f : 𝕊[m] → ℝ) (k : ℕ) : ℝ :=
  (∫ θ, f θ ^ k ∂radialSphereArea m) / (radialSphereArea m).real univ

/-- The normalized volume equation for the true radius `1 + t f + c`. -/
def radialVolumeConstraint {m : ℕ} (f : 𝕊[m] → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ θ, radialPerturbationRadius f p θ ^ (m + 1) ∂radialSphereArea m) /
    (radialSphereArea m).real univ - 1

private theorem radial_sphere_measure_toSphere (m : ℕ) :
    (volume : Measure 𝔼[m]).toSphere = radialSphereArea m :=
  volume_unitSphere_measure_eq_normalized_hausdorff m

/-- Surface area of the actual sphere is strictly positive. Finiteness is
provided by the `radialSphereArea_isFiniteMeasure` instance. -/
theorem radial_sphere_area_pos (m : ℕ) : 0 < (radialSphereArea m).real univ := by
  rw [← radial_sphere_measure_toSphere m, Measure.toSphere_real_apply_univ,
    finrank_euclideanSpace_fin]
  have hBallPos := Metric.measure_ball_pos (volume : Measure 𝔼[m]) 0 (zero_lt_one' ℝ)
  have hBallFinite : (volume : Measure 𝔼[m]) (ball 0 1) < ⊤ := measure_ball_lt_top
  exact mul_pos (by positivity) (ENNReal.toReal_pos hBallPos.ne' hBallFinite.ne)

theorem continuous_radialPerturbationRadius {m : ℕ} {f : 𝕊[m] → ℝ}
    (hf : Continuous f) (p : ℝ × ℝ) : Continuous (radialPerturbationRadius f p) :=
  (continuous_const.add (continuous_const.mul hf)).add continuous_const

theorem integrable_radial_sphere_power {m : ℕ} {f : 𝕊[m] → ℝ}
    (hf : Continuous f) (k : ℕ) : Integrable (fun θ => f θ ^ k) (radialSphereArea m) :=
  (hf.pow k).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

@[simp] theorem radial_sphere_moment_zero {m : ℕ} (f : 𝕊[m] → ℝ) :
    radialSphereMoment f 0 = 1 := by
  simp [radialSphereMoment, (radial_sphere_area_pos m).ne']

theorem radial_sphere_moment_one_eq_zero_of_integral {m : ℕ} {f : 𝕊[m] → ℝ}
    (hMean : (∫ θ, f θ ∂radialSphereArea m) = 0) : radialSphereMoment f 1 = 0 := by
  simp [radialSphereMoment, hMean]

theorem radial_integral_sq_pos {m : ℕ} {f : 𝕊[m] → ℝ}
    (hf : Continuous f) (hnonzero : ∃ θ, f θ ≠ 0) :
    0 < ∫ θ, f θ ^ 2 ∂radialSphereArea m := by
  rcases hnonzero with ⟨θ, hθ⟩
  letI : (radialSphereArea m).IsOpenPosMeasure := by
    rw [← radial_sphere_measure_toSphere m]
    infer_instance
  exact integral_pos_of_integrable_nonneg_nonzero (hf.pow 2)
    (integrable_radial_sphere_power hf 2) (fun x => sq_nonneg (f x)) (pow_ne_zero 2 hθ)

theorem radial_sphere_moment_two_pos {m : ℕ} {f : 𝕊[m] → ℝ}
    (hf : Continuous f) (hnonzero : ∃ θ, f θ ≠ 0) : 0 < radialSphereMoment f 2 :=
  div_pos (radial_integral_sq_pos hf hnonzero) (radial_sphere_area_pos m)

/-- Integration of the binomial formula gives the exact finite moment polynomial. -/
theorem radial_volume_constraint_eq_moment_sum {m : ℕ} {f : 𝕊[m] → ℝ}
    (hf : Continuous f) (p : ℝ × ℝ) :
    radialVolumeConstraint f p =
      (∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) *
        (1 + p.2) ^ (m + 1 - k) * p.1 ^ k * radialSphereMoment f k) - 1 := by
  let A (k : ℕ) := ((m + 1).choose k : ℝ) * (1 + p.2) ^ (m + 1 - k) * p.1 ^ k
  have hExpand (θ : 𝕊[m]) : radialPerturbationRadius f p θ ^ (m + 1) =
      ∑ k ∈ Finset.range (m + 2), A k * f θ ^ k := by
    have hBase : radialPerturbationRadius f p θ = (p.1 * f θ) + (1 + p.2) := by
      unfold radialPerturbationRadius
      ring
    rw [hBase, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    simp only [A, mul_pow]
    ring
  have hIntegral : (∫ θ, radialPerturbationRadius f p θ ^ (m + 1) ∂radialSphereArea m) =
      ∑ k ∈ Finset.range (m + 2), A k * (∫ θ, f θ ^ k ∂radialSphereArea m) := by
    calc
      _ = ∫ θ, (∑ k ∈ Finset.range (m + 2), A k * f θ ^ k) ∂radialSphereArea m :=
        integral_congr_ae (Eventually.of_forall hExpand)
      _ = _ := by
        rw [integral_finset_sum _ (fun k _ => (integrable_radial_sphere_power hf k).const_mul (A k))]
        simp only [integral_const_mul]
  rw [radialVolumeConstraint, hIntegral, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [radialSphereMoment, mul_div_assoc]

/-- The exact integral-defined constraint is smooth in the two real parameters. -/
theorem contDiff_radialVolumeConstraint {m : ℕ} {f : 𝕊[m] → ℝ} (hf : Continuous f) :
    ContDiff ℝ ∞ (radialVolumeConstraint f) := by
  rw [show radialVolumeConstraint f = fun p =>
    (∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) *
      (1 + p.2) ^ (m + 1 - k) * p.1 ^ k * radialSphereMoment f k) - 1 from
    funext (radial_volume_constraint_eq_moment_sum hf)]
  refine (ContDiff.sum (fun k _ => ?_)).sub contDiff_const
  fun_prop

/-- On the purely constant perturbation axis, the constraint is the exact scalar power. -/
theorem radial_volume_constraint_vertical {m : ℕ} (f : 𝕊[m] → ℝ) (c : ℝ) :
    radialVolumeConstraint f (0, c) = (1 + c) ^ (m + 1) - 1 := by
  simp only [radialVolumeConstraint, radialPerturbationRadius,
    zero_mul, add_zero, integral_const, smul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ (radial_sphere_area_pos m).ne']

@[simp] theorem radial_volume_constraint_zero {m : ℕ} (f : 𝕊[m] → ℝ) :
    radialVolumeConstraint f (0, 0) = 0 := by
  rw [radial_volume_constraint_vertical]
  simp

/-- Compactness bounds the shape profile uniformly, so one open parameter box
keeps every physical radius positive at once. -/
theorem radial_perturbation_radius_pos_small {m : ℕ} {f : 𝕊[m] → ℝ}
    (hf : Continuous f) :
    ∃ δ > 0, ∀ p : ℝ × ℝ, |p.1| < δ → |p.2| < δ →
      ∀ θ, 0 < radialPerturbationRadius f p θ := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let δ : ℝ := 1 / (2 * (|B| + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hHalf : δ * (|B| + 1) = 1 / 2 := by
    have hB' : 0 < |B| + 1 := by positivity
    dsimp [δ]
    field_simp [hB'.ne']
  refine ⟨δ, hδ, fun p ht hc θ => ?_⟩
  have hBound : |f θ| ≤ |B| := by
    simpa only [Real.norm_eq_abs] using (hB θ (mem_univ θ)).trans (le_abs_self B)
  have hTerm : |p.1 * f θ| ≤ δ * |B| := by
    rw [abs_mul]
    exact mul_le_mul ht.le hBound (abs_nonneg _) hδ.le
  unfold radialPerturbationRadius
  nlinarith only [hHalf, neg_abs_le (p.1 * f θ), neg_abs_le p.2, hTerm, hc.le]

theorem eventually_radial_perturbation_radius_pos {m : ℕ} {f : 𝕊[m] → ℝ}
    (hf : Continuous f) : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      ∀ θ, 0 < radialPerturbationRadius f p θ := by
  obtain ⟨δ, hδ, hpos⟩ := radial_perturbation_radius_pos_small hf
  apply Metric.eventually_nhds_iff_ball.mpr
  refine ⟨δ, hδ, fun p hp => ?_⟩
  have hNorm : ‖p‖ < δ := by
    change dist p 0 < δ at hp
    rwa [dist_zero_right] at hp
  apply hpos p
  · exact ((Real.norm_eq_abs p.1).symm.le.trans (norm_fst_le p)).trans_lt hNorm
  · exact ((Real.norm_eq_abs p.2).symm.le.trans (norm_snd_le p)).trans_lt hNorm

/-- Whenever all radii are positive, zero constraint is equivalent to equal
Lebesgue volume of the actual star domain and the unit ball. -/
theorem radial_volume_constraint_eq_zero_iff_same_volume {m : ℕ} {f : 𝕊[m] → ℝ}
    (hf : Continuous f) (p : ℝ × ℝ) (hpos : ∀ θ, 0 < radialPerturbationRadius f p θ) :
    radialVolumeConstraint f p = 0 ↔
      (volume : Measure 𝔼[m]).real (radial_graph_domain (radialPerturbationRadius f p)) =
        (volume : Measure 𝔼[m]).real (ball 0 1) := by
  rw [radial_graph_same_volume_iff_power_integral (continuous_radialPerturbationRadius hf p) hpos,
    radialVolumeConstraint, sub_eq_zero, div_eq_one_iff_eq (radial_sphere_area_pos m).ne']

/-- The same neighborhood simultaneously guarantees positive radii and the exact
zero-constraint characterization of true volumes. -/
theorem eventually_radial_volume_constraint_same_volume {m : ℕ} {f : 𝕊[m] → ℝ}
    (hf : Continuous f) : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      (∀ θ, 0 < radialPerturbationRadius f p θ) ∧
        (radialVolumeConstraint f p = 0 ↔
          (volume : Measure 𝔼[m]).real (radial_graph_domain (radialPerturbationRadius f p)) =
            (volume : Measure 𝔼[m]).real (ball 0 1)) :=
  (eventually_radial_perturbation_radius_pos hf).mono fun p hp =>
    ⟨hp, radial_volume_constraint_eq_zero_iff_same_volume hf p hp⟩

end MathLibrary.GeometricMeasureTheory
