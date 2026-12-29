import MathLibrary.MathematicalRelativity.PointLensExternalShear
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Compact inverse images for a subcritical shear, with the sharp endpoint failure. -/

open Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

private noncomputable def point_lens_stretch (γ : ℝ) : ThinLensScreen →L[ℝ] ThinLensScreen :=
  (1 - γ) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (EuclideanSpace.single 0 1) +
    (1 + γ) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight (EuclideanSpace.single 1 1)

private theorem stretch_coord_zero (γ : ℝ) (x : ThinLensScreen) :
    point_lens_stretch γ x 0 = (1 - γ) * x 0 := by simp [point_lens_stretch, mul_comm]

private theorem stretch_coord_one (γ : ℝ) (x : ThinLensScreen) :
    point_lens_stretch γ x 1 = (1 + γ) * x 1 := by simp [point_lens_stretch, mul_comm]

private theorem lens_eq_stretch (γ : ℝ) {x : ThinLensScreen} (hx : x ≠ 0) :
    pointLensShearMap γ x = point_lens_stretch γ x - (‖x‖ ^ 2)⁻¹ • x := by
  rw [point_lens_shear_map_coordinates γ hx]
  ext i
  fin_cases i
  · change (1 - γ - (‖x‖ ^ 2)⁻¹) * x 0 = point_lens_stretch γ x 0 - (‖x‖ ^ 2)⁻¹ * x 0
    rw [stretch_coord_zero]
    ring
  · change (1 + γ - (‖x‖ ^ 2)⁻¹) * x 1 = point_lens_stretch γ x 1 - (‖x‖ ^ 2)⁻¹ * x 1
    rw [stretch_coord_one]
    ring

private theorem shear_stretch_bounds {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (x : ThinLensScreen) :
    (1 - γ) * ‖x‖ ≤ ‖point_lens_stretch γ x‖ ∧ ‖point_lens_stretch γ x‖ ≤ (1 + γ) * ‖x‖ := by
  have ha : 0 ≤ 1 - γ := (sub_pos.mpr hγ₁).le
  have hb : 0 ≤ 1 + γ := by positivity
  have hab : (1 - γ) ^ 2 ≤ (1 + γ) ^ 2 := (sq_le_sq₀ ha hb).mpr (by linarith)
  constructor
  · apply (sq_le_sq₀ (mul_nonneg ha (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, point_lens_plane_norm_sq x, point_lens_plane_norm_sq (point_lens_stretch γ x),
      stretch_coord_zero, stretch_coord_one, mul_pow, mul_pow]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (x 1))]
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
    rw [mul_pow, point_lens_plane_norm_sq x, point_lens_plane_norm_sq (point_lens_stretch γ x),
      stretch_coord_zero, stretch_coord_one, mul_pow, mul_pow]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (x 0))]

/-- The point-lens map is continuous on the punctured image plane.
Math Workspace anchor: h-bc2398e2b71854a3 -/
theorem point_lens_shear_continuous_on (γ : ℝ) :
    ContinuousOn (pointLensShearMap γ) {x : ThinLensScreen | x ≠ 0} := by
  have hInv : ContinuousOn (fun x : ThinLensScreen => (‖x‖ ^ 2)⁻¹) {x : ThinLensScreen | x ≠ 0} :=
    ((continuous_norm.pow 2).continuousOn).inv₀ fun _ hx => pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  exact ((point_lens_stretch γ).continuous.continuousOn.sub (hInv.smul continuousOn_id)).congr
    fun _ hx => lens_eq_stretch γ hx

/-- These are the two radial lower bounds for the norm of the actual lens map.
Math Workspace anchor: h-bc2398e2b71854a3 -/
theorem point_lens_shear_radial_bounds {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    {x : ThinLensScreen} (hx : x ≠ 0) :
    ‖x‖⁻¹ - (1 + γ) * ‖x‖ ≤ ‖pointLensShearMap γ x‖ ∧
      (1 - γ) * ‖x‖ - ‖x‖⁻¹ ≤ ‖pointLensShearMap γ x‖ := by
  obtain ⟨hLow, hHigh⟩ := shear_stretch_bounds hγ hγ₁ x
  let inverse := (‖x‖ ^ 2)⁻¹ • x
  have hInverse : ‖inverse‖ = ‖x‖⁻¹ := by
    dsimp [inverse]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [norm_ne_zero_iff.mpr hx]
  rw [lens_eq_stretch γ hx]
  change _ ≤ ‖point_lens_stretch γ x - inverse‖ ∧ _ ≤ ‖point_lens_stretch γ x - inverse‖
  constructor
  · have h := norm_sub_norm_le inverse (point_lens_stretch γ x)
    rw [norm_sub_rev, hInverse] at h
    linarith
  · have h := norm_sub_norm_le (point_lens_stretch γ x) inverse
    rw [hInverse] at h
    linarith

/-- The inverse image on the physical domain, excluding the point-mass singularity.
Math Workspace anchor: h-bc2398e2b71854a3 -/
def pointLensShearPreimage (γ : ℝ) (K : Set ThinLensScreen) : Set ThinLensScreen :=
  {x | x ≠ 0 ∧ pointLensShearMap γ x ∈ K}

/-- A bounded source set has all images in one closed annulus with a positive inner radius.
Math Workspace anchor: h-bc2398e2b71854a3 -/
theorem point_lens_shear_annulus {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    {K : Set ThinLensScreen} (hK : Bornology.IsBounded K) :
    ∃ δ R : ℝ, 0 < δ ∧ ∀ x ∈ pointLensShearPreimage γ K, δ ≤ ‖x‖ ∧ ‖x‖ ≤ R := by
  obtain ⟨C, hC⟩ := hK.exists_norm_le
  let M := max 0 C
  have hM : 0 ≤ M := le_max_left _ _
  have hMb : 0 < M + (1 + γ) := by positivity
  let δ := min 1 (M + (1 + γ))⁻¹
  let R := max 1 ((M + 1) / (1 - γ))
  refine ⟨δ, R, lt_min (by norm_num) (inv_pos.mpr hMb), ?_⟩
  intro x hx
  obtain ⟨hx₀, hxK⟩ := hx
  have hNorm : ‖pointLensShearMap γ x‖ ≤ M := (hC _ hxK).trans (le_max_right _ _)
  have hr := norm_pos_iff.mpr hx₀
  obtain ⟨hSmall, hLarge⟩ := point_lens_shear_radial_bounds hγ hγ₁ hx₀
  constructor
  · by_cases hr₁ : ‖x‖ ≤ 1
    · have hMul : (1 + γ) * ‖x‖ ≤ 1 + γ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hr₁ (by positivity : 0 ≤ 1 + γ)
      have h := (inv_le_comm₀ hr hMb).mp (by linarith only [hMul, hSmall, hNorm])
      exact (min_le_right _ _).trans h
    · exact (min_le_left _ _).trans (le_of_not_ge hr₁)
  · by_cases hr₁ : 1 ≤ ‖x‖
    · have h := (le_div_iff₀ (sub_pos.mpr hγ₁)).mpr
        (by linarith only [hLarge, hNorm, inv_le_one_of_one_le₀ hr₁] : ‖x‖ * (1 - γ) ≤ M + 1)
      exact h.trans (le_max_right _ _)
    · exact (le_of_not_ge hr₁).trans (le_max_left _ _)

/-- A compact set of source positions has a compact inverse image on the punctured plane.
Math Workspace anchor: h-bc2398e2b71854a3 -/
theorem point_lens_shear_compact_preimage {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    {K : Set ThinLensScreen} (hK : IsCompact K) : IsCompact (pointLensShearPreimage γ K) := by
  obtain ⟨δ, R, hδ, hAnn⟩ := point_lens_shear_annulus hγ hγ₁ hK.isBounded
  let A : Set ThinLensScreen := Metric.closedBall 0 R ∩ {x | δ ≤ ‖x‖}
  have hInner : IsClosed {x : ThinLensScreen | δ ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  have hA : IsClosed A := Metric.isClosed_closedBall.inter hInner
  have hCompact : IsCompact A := (isCompact_closedBall 0 R).inter_right hInner
  have hA₀ : A ⊆ {x : ThinLensScreen | x ≠ 0} := by
    intro x hxA hx₀
    have hR : δ ≤ ‖x‖ := hxA.2
    rw [hx₀, norm_zero] at hR
    exact hδ.not_ge hR
  have hClosed := ((point_lens_shear_continuous_on γ).mono hA₀).preimage_isClosed_of_isClosed hA hK.isClosed
  have hEq : (A ∩ pointLensShearMap γ ⁻¹' K) = pointLensShearPreimage γ K := by
    apply Set.Subset.antisymm
    · intro x hx
      exact ⟨hA₀ hx.1, hx.2⟩
    · intro x hx
      obtain ⟨hLower, hUpper⟩ := hAnn x hx
      exact ⟨⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hUpper, hLower⟩, hx.2⟩
  rw [← hEq]
  exact hCompact.of_isClosed_subset hClosed inter_subset_left

private theorem horizontal_norm (u : ℝ) : ‖pointLensPlane u 0‖ = |u| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [point_lens_plane_norm_sq, (point_lens_plane_coordinates u 0).1, (point_lens_plane_coordinates u 0).2,
    sq_abs]
  ring

/-- Unit shear sends a nonzero horizontal coordinate to its negative reciprocal.
Math Workspace anchor: h-bc2398e2b71854a3 -/
theorem point_lens_unit_shear_horizontal {R : ℝ} (hR : R ≠ 0) :
    pointLensShearMap 1 (pointLensPlane R 0) = pointLensPlane (-R⁻¹) 0 := by
  have hx : pointLensPlane R 0 ≠ 0 := by
    intro h
    exact hR (congrArg (fun v : ThinLensScreen => v 0) h)
  rw [point_lens_shear_map_coordinates 1 hx, horizontal_norm, sq_abs,
    (point_lens_plane_coordinates R 0).1, (point_lens_plane_coordinates R 0).2, mul_zero]
  congr 1
  field_simp
  ring

/-- The source positions tend to zero along the very image ray whose radius tends to infinity.
Math Workspace anchor: h-bc2398e2b71854a3 -/
theorem point_lens_unit_shear_ray_source_limit :
    Tendsto (fun R : ℝ => pointLensShearMap 1 (pointLensPlane R 0)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_inv_atTop_zero.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [point_lens_unit_shear_horizontal hR.ne', horizontal_norm, abs_neg, abs_of_pos (inv_pos.mpr hR)]

/-- The unit closed source ball is compact, but the unit-shear image positions above it are unbounded.
Math Workspace anchor: h-bc2398e2b71854a3 -/
theorem point_lens_unit_shear_not_bounded :
    IsCompact (Metric.closedBall (0 : ThinLensScreen) 1) ∧
      ¬ Bornology.IsBounded (pointLensShearPreimage 1 (Metric.closedBall 0 1)) := by
  refine ⟨isCompact_closedBall _ _, ?_⟩
  intro h
  obtain ⟨M, hM⟩ := h.exists_norm_le
  let R := max 1 (M + 1)
  have hR₁ : 1 ≤ R := le_max_left _ _
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hx : pointLensPlane R 0 ≠ 0 := by
    intro he
    exact hR.ne' (congrArg (fun v : ThinLensScreen => v 0) he)
  have hxK : pointLensShearMap 1 (pointLensPlane R 0) ∈ Metric.closedBall (0 : ThinLensScreen) 1 := by
    rw [point_lens_unit_shear_horizontal hR.ne', Metric.mem_closedBall, dist_zero_right,
      horizontal_norm, abs_neg, abs_of_pos (inv_pos.mpr hR)]
    exact inv_le_one_of_one_le₀ hR₁
  have hBound := hM (pointLensPlane R 0) ⟨hx, hxK⟩
  rw [horizontal_norm, abs_of_pos hR] at hBound
  linarith only [le_max_right 1 (M + 1), hBound]

/-- Failure of compactness at unit shear still allows actual images of specific sources.
Math Workspace anchor: h-bc2398e2b71854a3 -/
theorem point_lens_unit_shear_example_image :
    pointLensShearMap 1 (pointLensPlane 1 0) = pointLensPlane (-1) 0 := by
  rw [point_lens_unit_shear_horizontal one_ne_zero, inv_one]

end MathLibrary.MathematicalRelativity
