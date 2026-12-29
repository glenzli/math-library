import MathLibrary.GeometricMeasureTheory.RadialGraphGeometry.RadialSurfaceGram
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # The actual tangent derivative and local area factor of a radial graph -/

open MathLibrary.Analysis Metric Module NormedSpace
open scoped BigOperators Manifold InnerProductSpace RealInnerProductSpace

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

local instance (m : ℕ) : Fact (finrank ℝ 𝔼[m + 1] = m + 1) :=
  ⟨by simp [finrank_euclideanSpace]⟩

/-- The original radial graph map on the Euclidean unit sphere. -/
def radial_graph_surface_map {m : ℕ} (r : 𝕊[m] → ℝ) (θ : 𝕊[m]) : 𝔼[m + 1] :=
  r θ • (θ : 𝔼[m + 1])

/-- The actual derivative of inclusion of the unit sphere into its ambient
space. The target is identified with the ambient space itself. -/
def radial_sphere_inclusion_derivative {m : ℕ} (θ : 𝕊[m]) :
    TangentSpace (𝓡 m) θ →L[ℝ] 𝔼[m + 1] :=
  mfderiv (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) ((↑) : 𝕊[m] → 𝔼[m + 1]) θ

/-- The inclusion derivative identifies the manifold tangent space with
the physical orthogonal plane. -/
def radial_sphere_tangent_equiv {m : ℕ} (θ : 𝕊[m]) :
    TangentSpace (𝓡 m) θ ≃L[ℝ] radialSphereTangent θ := by
  let J := radial_sphere_inclusion_derivative θ
  have hRange : J.range = radialSphereTangent θ := range_mfderiv_coe_sphere θ
  let L := J.codRestrict (radialSphereTangent θ) (fun v =>
    hRange ▸ LinearMap.mem_range_self J.toLinearMap v)
  have hInj : Function.Injective L := by
    intro a b h
    exact mfderiv_coe_sphere_injective θ (congrArg Subtype.val h)
  have hSurj : Function.Surjective L := by
    intro v
    have hMem : (v : 𝔼[m + 1]) ∈ J.range := hRange.symm ▸ v.property
    obtain ⟨w, hw⟩ := hMem
    exact ⟨w, Subtype.ext hw⟩
  letI : T2Space (TangentSpace (𝓡 m) θ) := by
    change T2Space 𝔼[m]
    infer_instance
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 m) θ) := by
    change FiniteDimensional ℝ 𝔼[m]
    infer_instance
  exact (LinearEquiv.ofBijective L.toLinearMap ⟨hInj, hSurj⟩).toContinuousLinearEquiv

@[simp] theorem radial_sphere_tangent_equiv_apply {m : ℕ} (θ : 𝕊[m])
    (v : TangentSpace (𝓡 m) θ) :
    (radial_sphere_tangent_equiv θ v : 𝔼[m + 1]) = radial_sphere_inclusion_derivative θ v :=
  rfl

@[simp] theorem radial_sphere_inclusion_derivative_tangent_equiv_symm {m : ℕ} (θ : 𝕊[m])
    (v : radialSphereTangent θ) :
    radial_sphere_inclusion_derivative θ ((radial_sphere_tangent_equiv θ).symm v) =
      (v : 𝔼[m + 1]) := by
  rw [← radial_sphere_tangent_equiv_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The differential of the radius, transported to the actual tangent plane. -/
def radial_graph_radius_differential {m : ℕ} (r : 𝕊[m] → ℝ) (θ : 𝕊[m]) :
    radialSphereTangent θ →L[ℝ] ℝ :=
  (mfderiv (𝓡 m) 𝓘(ℝ, ℝ) r θ).comp (radial_sphere_tangent_equiv θ).symm.toContinuousLinearMap

/-- The spherical gradient of the radius, obtained by representing its
differential in the physical tangent plane. -/
def radial_graph_spherical_gradient {m : ℕ} (r : 𝕊[m] → ℝ) (θ : 𝕊[m]) :
    radialSphereTangent θ :=
  let B := radial_sphere_tangent_basis θ
  ∑ i, radial_graph_radius_differential r θ (B i) • B i

@[simp] theorem radial_graph_spherical_gradient_inner {m : ℕ} (r : 𝕊[m] → ℝ)
    (θ : 𝕊[m]) (v : radialSphereTangent θ) :
    ⟪radial_graph_spherical_gradient r θ, v⟫_ℝ = radial_graph_radius_differential r θ v := by
  let B := radial_sphere_tangent_basis θ
  let ℓ := radial_graph_radius_differential r θ
  change ⟪∑ i, ℓ (B i) • B i, v⟫_ℝ = ℓ v
  calc
    _ = ∑ i, ⟪ℓ (B i) • B i, v⟫_ℝ :=
      sum_inner (𝕜 := ℝ) Finset.univ (fun i : Fin m => ℓ (B i) • B i) v
    _ = ∑ i, ⟪B i, v⟫_ℝ * ℓ (B i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (real_inner_smul_left (B i) v (ℓ (B i))).trans (mul_comm _ _)
    _ = ℓ (∑ i, ⟪B i, v⟫_ℝ • B i) := by simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by rw [B.sum_repr']

/-- On the actual orthogonal tangent plane, the manifold differential of the
radial graph is the sum of the tangential term and the radial term. -/
theorem mfderiv_radial_graph_surface_map_apply {m : ℕ} {r : 𝕊[m] → ℝ} {θ : 𝕊[m]}
    (hr : MDifferentiableAt (𝓡 m) 𝓘(ℝ, ℝ) r θ) (v : radialSphereTangent θ) :
    mfderiv (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) (radial_graph_surface_map r) θ
        ((radial_sphere_tangent_equiv θ).symm v) =
      r θ • (v : 𝔼[m + 1]) +
        radial_graph_radius_differential r θ v • (θ : 𝔼[m + 1]) := by
  let inclusion : 𝕊[m] → 𝔼[m + 1] := (↑)
  have hInc : MDifferentiableAt (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) inclusion θ :=
    (contMDiff_coe_sphere (n := m) θ).mdifferentiableAt one_ne_zero
  have hProduct := fromTangentSpace_mfderiv_smul_apply' hr hInc
    ((radial_sphere_tangent_equiv θ).symm v)
  change _ = r θ • radial_sphere_inclusion_derivative θ ((radial_sphere_tangent_equiv θ).symm v) +
    radial_graph_radius_differential r θ v • (θ : 𝔼[m + 1]) at hProduct
  rw [radial_sphere_inclusion_derivative_tangent_equiv_symm] at hProduct
  exact hProduct

/-- In the physical tangent plane, the actual derivative is exactly the
linear map to which the previously proved Gram identity applies. -/
theorem mfderiv_radial_graph_eq_radial_surface_linearization {m : ℕ} {r : 𝕊[m] → ℝ}
    {θ : 𝕊[m]} (hr : MDifferentiableAt (𝓡 m) 𝓘(ℝ, ℝ) r θ) :
    (mfderiv (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) (radial_graph_surface_map r) θ).comp
        (radial_sphere_tangent_equiv θ).symm.toContinuousLinearMap =
      radial_surface_linearization θ (r θ) (radial_graph_spherical_gradient r θ) := by
  ext v
  calc
    _ = r θ • (v : 𝔼[m + 1]) + radial_graph_radius_differential r θ v • (θ : 𝔼[m + 1]) :=
      mfderiv_radial_graph_surface_map_apply hr v
    _ = r θ • (v : 𝔼[m + 1]) + ⟪radial_graph_spherical_gradient r θ, v⟫_ℝ • (θ : 𝔼[m + 1]) := by
      rw [radial_graph_spherical_gradient_inner]
    _ = _ := (radial_surface_linearization_apply θ (r θ) (radial_graph_spherical_gradient r θ) v).symm

/-- The Gram Jacobian of the actual radial graph differential, in any
orthonormal physical tangent frame, is the textbook local area factor. -/
theorem rectangular_gram_jacobian_mfderiv_radial_graph {m : ℕ} {r : 𝕊[m] → ℝ}
    {θ : 𝕊[m]} (hr : MDifferentiableAt (𝓡 m) 𝓘(ℝ, ℝ) r θ) (hPositive : 0 < r θ)
    (B : OrthonormalBasis (Fin m) ℝ (radialSphereTangent θ)) :
    rectangular_gram_jacobian
      (((mfderiv (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) (radial_graph_surface_map r) θ).comp
          (radial_sphere_tangent_equiv θ).symm.toContinuousLinearMap).comp
        B.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      (r θ) ^ m * Real.sqrt (1 + ‖radial_graph_spherical_gradient r θ‖ ^ 2 / (r θ) ^ 2) := by
  rw [mfderiv_radial_graph_eq_radial_surface_linearization hr]
  exact rectangular_gram_jacobian_radial_surface θ B hPositive _

end MathLibrary.GeometricMeasureTheory
