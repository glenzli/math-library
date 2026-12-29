import MathLibrary.GeometricMeasureTheory.RadialGraphGeometry.RadialGraphTangentDerivative
import MathLibrary.GeometricMeasureTheory.HemisphereArea.ReparametrizedJacobian
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # The actual Euclidean chart Jacobians for a radial graph and its sphere -/

open Function MathLibrary.Analysis Metric Module Set
open scoped Manifold InnerProductSpace

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

local instance (m : ℕ) : Fact (finrank ℝ 𝔼[m + 1] = m + 1) :=
  ⟨by simp [finrank_euclideanSpace]⟩

theorem radial_graph_surface_map_injective {m : ℕ} {r : 𝕊[m] → ℝ} (hr : ∀ θ, 0 < r θ) :
    Injective (radial_graph_surface_map r) := by
  intro x y h
  have hNorm (θ : 𝕊[m]) : ‖radial_graph_surface_map r θ‖ = r θ := by
    rw [radial_graph_surface_map, norm_smul, Real.norm_of_nonneg (hr θ).le,
      mem_sphere_zero_iff_norm.mp θ.property, mul_one]
  have hRadius : r x = r y := (hNorm x).symm.trans ((congrArg norm h).trans (hNorm y))
  apply Subtype.ext
  have hScaled := congrArg (fun z : 𝔼[m + 1] => (r x)⁻¹ • z) h
  simpa only [radial_graph_surface_map, ← hRadius, smul_smul, inv_mul_cancel₀ (hr x).ne', one_smul]
    using hScaled

theorem radial_graph_surface_map_contMDiff {m : ℕ} {r : 𝕊[m] → ℝ}
    (hr : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 1 r) :
    ContMDiff (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) 1 (radial_graph_surface_map r) :=
  hr.smul contMDiff_coe_sphere

/-- The inverse of the standard sphere chart, parametrizing the sphere
with the point antipodal to the chosen chart center omitted. -/
def radial_sphere_chart_parameter {m : ℕ} (a : 𝕊[m]) : 𝔼[m] → 𝕊[m] :=
  (extChartAt (𝓡 m) a).symm

theorem radial_sphere_extChartAt_target {m : ℕ} (a : 𝕊[m]) :
    (extChartAt (𝓡 m) a).target = univ := by
  rw [extChartAt_target]
  change (𝓡 m).symm ⁻¹' (stereographic' m (-a)).target ∩ range (𝓡 m) = univ
  rw [stereographic'_target, preimage_univ, (𝓡 m).range_eq_univ, inter_univ]

theorem radial_sphere_chart_parameter_range {m : ℕ} (a : 𝕊[m]) :
    range (radial_sphere_chart_parameter a) = ({-a} : Set 𝕊[m])ᶜ := by
  have hSource : (extChartAt (𝓡 m) a).source = ({-a} : Set 𝕊[m])ᶜ := by
    rw [extChartAt_source]
    exact stereographic'_source (-a)
  rw [← hSource]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (extChartAt (𝓡 m) a).map_target (by rw [radial_sphere_extChartAt_target]; trivial)
  · intro hx
    exact ⟨extChartAt (𝓡 m) a x, (extChartAt (𝓡 m) a).left_inv hx⟩

theorem radial_sphere_chart_parameter_injective {m : ℕ} (a : 𝕊[m]) :
    Injective (radial_sphere_chart_parameter a) := by
  intro x y h
  apply (extChartAt (𝓡 m) a).symm.injOn _ _ h
  all_goals
    change _ ∈ (extChartAt (𝓡 m) a).target
    rw [radial_sphere_extChartAt_target]
    trivial

theorem radial_sphere_chart_parameter_contMDiff {m : ℕ} (a : 𝕊[m]) :
    ContMDiff 𝓘(ℝ, 𝔼[m]) (𝓡 m) 1 (radial_sphere_chart_parameter a) := by
  rw [← contMDiffOn_univ, ← radial_sphere_extChartAt_target a]
  exact contMDiffOn_extChartAt_symm a

theorem radial_sphere_chart_parameter_mfderiv_injective {m : ℕ} (a : 𝕊[m]) (x : 𝔼[m]) :
    Injective (mfderiv 𝓘(ℝ, 𝔼[m]) (𝓡 m) (radial_sphere_chart_parameter a) x) := by
  have hx : x ∈ (extChartAt (𝓡 m) a).target := by
    rw [radial_sphere_extChartAt_target]
    trivial
  have hInv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 m) hx
  rw [(𝓡 m).range_eq_univ, mfderivWithin_univ] at hInv
  obtain ⟨e, he⟩ := hInv
  exact he ▸ e.injective

/-- The base chart into ambient Euclidean space. -/
def radial_sphere_chart_surface {m : ℕ} (a : 𝕊[m]) : 𝔼[m] → 𝔼[m + 1] :=
  Subtype.val ∘ radial_sphere_chart_parameter a

/-- The radial graph written in the same actual sphere chart. -/
def radial_graph_chart_surface {m : ℕ} (a : 𝕊[m]) (r : 𝕊[m] → ℝ) : 𝔼[m] → 𝔼[m + 1] :=
  radial_graph_surface_map r ∘ radial_sphere_chart_parameter a

theorem radial_sphere_chart_surface_contDiff {m : ℕ} (a : 𝕊[m]) :
    ContDiff ℝ 1 (radial_sphere_chart_surface a) :=
  (contMDiff_coe_sphere.comp (radial_sphere_chart_parameter_contMDiff a)).contDiff

theorem radial_graph_chart_surface_contDiff {m : ℕ} (a : 𝕊[m]) {r : 𝕊[m] → ℝ}
    (hr : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 1 r) :
    ContDiff ℝ 1 (radial_graph_chart_surface a r) :=
  ((radial_graph_surface_map_contMDiff hr).comp (radial_sphere_chart_parameter_contMDiff a)).contDiff

theorem radial_sphere_chart_surface_fderiv_injective {m : ℕ} (a : 𝕊[m]) (x : 𝔼[m]) :
    Injective (fderiv ℝ (radial_sphere_chart_surface a) x) := by
  let ψ := radial_sphere_chart_parameter a
  have hψ := (radial_sphere_chart_parameter_contMDiff a x).mdifferentiableAt one_ne_zero
  have hInc : MDifferentiableAt (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) ((↑) : 𝕊[m] → 𝔼[m + 1]) (ψ x) :=
    (contMDiff_coe_sphere (n := m) (ψ x)).mdifferentiableAt one_ne_zero
  rw [radial_sphere_chart_surface, ← mfderiv_eq_fderiv, mfderiv_comp x hInc hψ]
  exact (mfderiv_coe_sphere_injective (ψ x)).comp (radial_sphere_chart_parameter_mfderiv_injective a x)

/-- The intrinsic local area factor of a radial graph. -/
def radial_graph_area_factor {m : ℕ} (r : 𝕊[m] → ℝ) (θ : 𝕊[m]) : ℝ :=
  (r θ) ^ m * Real.sqrt (1 + ‖radial_graph_spherical_gradient r θ‖ ^ 2 / (r θ) ^ 2)

/-- The Euclidean chart derivative of the true radial parametrization
has Jacobian equal to the intrinsic factor times the sphere chart Jacobian. -/
theorem radial_graph_chart_jacobian {m : ℕ} (a : 𝕊[m]) {r : 𝕊[m] → ℝ}
    (hr : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 1 r) (hPositive : ∀ θ, 0 < r θ) (x : 𝔼[m]) :
    rectangular_gram_jacobian (fderiv ℝ (radial_graph_chart_surface a r) x) =
      radial_graph_area_factor r (radial_sphere_chart_parameter a x) *
        rectangular_gram_jacobian (fderiv ℝ (radial_sphere_chart_surface a) x) := by
  let ψ := radial_sphere_chart_parameter a
  let θ := ψ x
  let J : 𝔼[m] →L[ℝ] TangentSpace (𝓡 m) θ := mfderiv 𝓘(ℝ, 𝔼[m]) (𝓡 m) ψ x
  let e := radial_sphere_tangent_equiv θ
  let B := radial_sphere_tangent_basis θ
  let D : 𝔼[m] →L[ℝ] 𝔼[m] :=
    B.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp (e.toContinuousLinearMap.comp J)
  let A : 𝔼[m] →L[ℝ] 𝔼[m + 1] :=
    ((mfderiv (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) (radial_graph_surface_map r) θ).comp
      e.symm.toContinuousLinearMap).comp B.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C := radial_surface_linearization_euclidean θ B 1 0
  have hψ := (radial_sphere_chart_parameter_contMDiff a x).mdifferentiableAt one_ne_zero
  have hF := (radial_graph_surface_map_contMDiff hr θ).mdifferentiableAt one_ne_zero
  have hInc : MDifferentiableAt (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) ((↑) : 𝕊[m] → 𝔼[m + 1]) θ :=
    (contMDiff_coe_sphere (n := m) θ).mdifferentiableAt one_ne_zero
  have hGraph : fderiv ℝ (radial_graph_chart_surface a r) x = A.comp D := by
    rw [radial_graph_chart_surface, ← mfderiv_eq_fderiv, mfderiv_comp x hF hψ]
    ext y
    change (mfderiv (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) (radial_graph_surface_map r) θ) (J y) =
      (mfderiv (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) (radial_graph_surface_map r) θ)
        (e.symm (B.repr.symm (B.repr (e (J y)))))
    rw [LinearIsometryEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hSphere : fderiv ℝ (radial_sphere_chart_surface a) x = C.comp D := by
    rw [radial_sphere_chart_surface, ← mfderiv_eq_fderiv, mfderiv_comp x hInc hψ]
    ext y
    change radial_sphere_inclusion_derivative θ (J y) =
      radial_surface_linearization θ 1 0 (B.repr.symm (B.repr (e (J y))))
    have hZero : ⟪(0 : radialSphereTangent θ), e (J y)⟫_ℝ = 0 :=
      inner_zero_left (𝕜 := ℝ) (e (J y))
    rw [LinearIsometryEquiv.symm_apply_apply, radial_surface_linearization_apply,
      one_smul, hZero, zero_smul, add_zero, radial_sphere_tangent_equiv_apply]
  have hA : rectangular_gram_jacobian A = radial_graph_area_factor r θ :=
    rectangular_gram_jacobian_mfderiv_radial_graph ((hr θ).mdifferentiableAt one_ne_zero)
      (hPositive θ) B
  have hC : rectangular_gram_jacobian C = 1 := by
    rw [rectangular_gram_jacobian_radial_surface θ B one_pos 0]
    simp
  rw [hGraph, hSphere, rectangular_gram_jacobian_comp_square, rectangular_gram_jacobian_comp_square,
    hA, hC, one_mul]

theorem radial_graph_chart_surface_fderiv_injective {m : ℕ} (a : 𝕊[m]) {r : 𝕊[m] → ℝ}
    (hr : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 1 r) (hPositive : ∀ θ, 0 < r θ) (x : 𝔼[m]) :
    Injective (fderiv ℝ (radial_graph_chart_surface a r) x) := by
  apply (rectangular_gram_jacobian_pos_iff _).mp
  rw [radial_graph_chart_jacobian a hr hPositive x]
  have hFactor : 0 < radial_graph_area_factor r (radial_sphere_chart_parameter a x) := by
    unfold radial_graph_area_factor
    exact mul_pos (pow_pos (hPositive _) _) (Real.sqrt_pos.mpr (by positivity))
  exact mul_pos hFactor
    ((rectangular_gram_jacobian_pos_iff _).mpr (radial_sphere_chart_surface_fderiv_injective a x))

end MathLibrary.GeometricMeasureTheory
