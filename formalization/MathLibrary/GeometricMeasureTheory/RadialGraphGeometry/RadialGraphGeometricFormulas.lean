import MathLibrary.GeometricMeasureTheory.RadialGraphGeometry.RadialGraphHausdorffArea
import MathLibrary.GeometricMeasureTheory.RadialGraphGeometry.RadialGraphFrontier
import MathLibrary.GeometricMeasureTheory.RadialGraphPositionIntegral.RadialGraphPositionIntegral
import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialGraphStrictVolume

/-! # Geometric formulas for positive radial graphs -/

open Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Manifold

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

local instance (m : ℕ) : Fact (Module.finrank ℝ 𝔼[m + 1] = m + 1) :=
  ⟨by simp [finrank_euclideanSpace]⟩

/-- The Gram operator of the actual manifold derivative, acting on the
physical tangent plane. The identity `radial_graph_tangent_gram_inner`
verifies its defining property for the actual differential. -/
def radial_graph_tangent_gram {m : ℕ} (r : 𝕊[m] → ℝ) (θ : 𝕊[m]) :
    radialSphereTangent θ →L[ℝ] radialSphereTangent θ :=
  let g := radial_graph_spherical_gradient r θ
  Add.add ((r θ) ^ 2 • ContinuousLinearMap.id ℝ (radialSphereTangent θ))
    (InnerProductSpace.rankOne ℝ g g)

/-- The actual Gram operator is a tangent scalar multiple of the identity
plus the rank-one operator of the spherical gradient. -/
theorem radial_graph_tangent_gram_apply {m : ℕ} {r : 𝕊[m] → ℝ} {θ : 𝕊[m]}
    (v : radialSphereTangent θ) :
    radial_graph_tangent_gram r θ v = (r θ) ^ 2 • v +
      ⟪radial_graph_spherical_gradient r θ, v⟫_ℝ • radial_graph_spherical_gradient r θ := rfl

/-- The bilinear pairing of the Gram operator is the Euclidean inner
product of the two actual differentiated tangent vectors. -/
theorem radial_graph_tangent_gram_inner {m : ℕ} {r : 𝕊[m] → ℝ} {θ : 𝕊[m]}
    (hr : MDifferentiableAt (𝓡 m) 𝓘(ℝ, ℝ) r θ) (v w : radialSphereTangent θ) :
    let L : radialSphereTangent θ →L[ℝ] 𝔼[m + 1] :=
      (mfderiv (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) (radial_graph_surface_map r) θ).comp
        (radial_sphere_tangent_equiv θ).symm.toContinuousLinearMap
    ⟪radial_graph_tangent_gram r θ v, w⟫_ℝ = ⟪L v, L w⟫_ℝ := by
  let g := radial_graph_spherical_gradient r θ
  dsimp only
  rw [mfderiv_radial_graph_eq_radial_surface_linearization hr, radial_surface_inner,
    radial_graph_tangent_gram_apply]
  exact (inner_add_left (𝕜 := ℝ) ((r θ) ^ 2 • v) (⟪g, v⟫_ℝ • g) w).trans
    (congrArg₂ (· + ·) (real_inner_smul_left v w _) (real_inner_smul_left g w _))

/-- The Gram action along the gradient, on its orthogonal complement, and
on the whole tangent plane when the gradient vanishes.

Math Workspace anchor: h-e5904ac1e578f5bf
-/
theorem radial_graph_tangent_gram_directions {m : ℕ} (r : 𝕊[m] → ℝ) (θ : 𝕊[m]) :
    let g := radial_graph_spherical_gradient r θ
    (radial_graph_tangent_gram r θ g = ((r θ) ^ 2 + ‖g‖ ^ 2) • g) ∧
      (∀ v, ⟪g, v⟫_ℝ = 0 → radial_graph_tangent_gram r θ v = (r θ) ^ 2 • v) ∧
      (g = 0 → ∀ v, radial_graph_tangent_gram r θ v = (r θ) ^ 2 • v) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hInner : ⟪radial_graph_spherical_gradient r θ, radial_graph_spherical_gradient r θ⟫_ℝ =
        ‖radial_graph_spherical_gradient r θ‖ ^ 2 :=
      real_inner_self_eq_norm_sq (radial_graph_spherical_gradient r θ)
    rw [radial_graph_tangent_gram_apply, hInner, add_smul]
  · intro v hv
    rw [radial_graph_tangent_gram_apply, hv, zero_smul, add_zero]
  · intro hg v
    rw [radial_graph_tangent_gram_apply, hg, smul_zero, add_zero]

/-- The genuine topological boundary of the radial region has the stated
real normalized Hausdorff area.

Math Workspace anchor: h-659bb3da88084f9a
-/
theorem normalized_hausdorff_measure_real_radial_graph_frontier {m : ℕ} (hm : 0 < m)
    {r : 𝕊[m] → ℝ} (hr : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 1 r) (hPositive : ∀ θ, 0 < r θ) :
    (normalizedHausdorffMeasure m : Measure 𝔼[m + 1]).real (frontier (radial_graph_domain r)) =
      ∫ θ, radial_graph_area_factor r θ ∂radialSphereArea m := by
  rw [frontier_radial_graph_domain hr.continuous hPositive]
  exact normalized_hausdorff_measure_real_radial_graph_image hm hr hPositive

/-- The volume of a positive continuous radial graph is strictly positive. -/
theorem volume_real_radial_graph_pos {m : ℕ} {r : 𝕊[m] → ℝ}
    (hr : Continuous r) (hPositive : ∀ θ, 0 < r θ) :
    0 < (volume : Measure 𝔼[m + 1]).real (radial_graph_domain r) := by
  rw [volume_real_radial_graph_hausdorff hr hPositive]
  apply mul_pos (by positivity)
  have hInt : Integrable (fun θ => r θ ^ (m + 1)) (radialSphereArea m) :=
    (hr.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_pos_iff_support_of_nonneg (fun θ => pow_nonneg (hPositive θ).le _) hInt]
  have hSupp : support (fun θ => r θ ^ (m + 1)) = univ :=
    eq_univ_of_forall fun θ => (pow_pos (hPositive θ) _).ne'
  have hAngular : (volume : Measure 𝔼[m + 1]).toSphere = radialSphereArea m :=
    volume_unitSphere_measure_eq_normalized_hausdorff m
  rw [hSupp, pos_iff_ne_zero, ← hAngular]
  exact fun hZero => Measure.toSphere_ne_zero (volume : Measure 𝔼[m + 1])
    (Measure.measure_univ_eq_zero.mp hZero)

/-- The actual centroid is the position integral divided by the positive
actual volume. Both polar moments depend only on the radii of the fibers. -/
theorem radial_graph_centroid_eq_moment_quotient {m : ℕ} {r : 𝕊[m] → ℝ}
    (hr : Continuous r) (hPositive : ∀ θ, 0 < r θ) :
    ((volume : Measure 𝔼[m + 1]).real (radial_graph_domain r))⁻¹ •
      (∫ x in radial_graph_domain r, x ∂(volume : Measure 𝔼[m + 1])) =
    (((1 / ((m + 2 : ℕ) : ℝ)) / ((1 / ((m + 1 : ℕ) : ℝ)) *
        ∫ θ, r θ ^ (m + 1) ∂radialSphereArea m))) •
      ∫ θ, r θ ^ (m + 2) • (θ : 𝔼[m + 1]) ∂radialSphereArea m := by
  rw [volume_real_radial_graph_hausdorff hr hPositive,
    integral_radial_graph_position hr hPositive, smul_smul]
  congr 1
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

end MathLibrary.GeometricMeasureTheory
