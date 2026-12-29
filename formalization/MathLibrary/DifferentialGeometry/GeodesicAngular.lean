import MathLibrary.DifferentialGeometry.GeodesicExponential

namespace MathLibrary.DifferentialGeometry.GeodesicAngular
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.WarpedCoordinate
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicSpeed
open MathLibrary.DifferentialGeometry.GeodesicPlaneExamples
open MathLibrary.DifferentialGeometry.GeodesicPolar

noncomputable section
variable {I : Opens ℝ} {α : ℝ}

/-- Actual angular momentum of the actual C² polar path, on the chosen branch. -/
def angularMomentum (γ : C2Curve (branchDomain α) I) (t : ℝ) : ℝ :=
  (radialPath γ t)^2 * deriv (anglePath γ) t

private theorem r_hasDeriv (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    HasDerivAt (radialPath γ) (deriv (radialPath γ) t) t :=
  (((radial_smooth γ).contDiffAt (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt
private theorem θ_hasDeriv (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    HasDerivAt (anglePath γ) (deriv (anglePath γ) t) t :=
  (((angle_smooth γ).contDiffAt (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt
private theorem r_second_hasDeriv (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    HasDerivAt (deriv (radialPath γ)) (deriv (deriv (radialPath γ)) t) t :=
  ((((radial_smooth γ).deriv_of_isOpen I.isOpen (show (1:WithTop ℕ∞)+1≤2 by norm_num)).contDiffAt
    (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt
private theorem θ_second_hasDeriv (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    HasDerivAt (deriv (anglePath γ)) (deriv (deriv (anglePath γ)) t) t :=
  ((((angle_smooth γ).deriv_of_isOpen I.isOpen (show (1:WithTop ℕ∞)+1≤2 by norm_num)).contDiffAt
    (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt

theorem momentum_derivative (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    HasDerivAt (angularMomentum γ)
      ((radialPath γ t)^2*deriv (deriv (anglePath γ)) t+
        2*radialPath γ t*deriv (radialPath γ) t*deriv (anglePath γ) t) t := by
  have H := ((r_hasDeriv γ t).pow 2).mul (θ_second_hasDeriv γ t)
  change HasDerivAt (angularMomentum γ) _ t at H
  convert H using 1
  simp only [Pi.pow_apply]
  ring

theorem geodesic_momentum_deriv_zero (γ : C2Curve (branchDomain α) I)
    (hg : IsGeodesic (branchMetric α) γ) (t : ↥I) :
    deriv (angularMomentum γ) t = 0 := by
  have H := ((polar_equations γ).mp hg t).2
  field_simp [(path_radius_pos γ t).ne'] at H
  rw [(momentum_derivative γ t).deriv]
  linear_combination radialPath γ t * H

/-- Math Workspace anchor: h-ac3623cefa697c9d
Actual angular momentum is constant on the source's connected time interval. -/
theorem geodesic_momentum_constant (γ : C2Curve (branchDomain α) I)
    (hg : IsGeodesic (branchMetric α) γ) (hI : (I : Set ℝ).OrdConnected) :
    ∃ h : ℝ, ∀ t ∈ I, angularMomentum γ t = h := by
  exact I.isOpen.exists_is_const_of_deriv_eq_zero hI.isPreconnected
    (fun t ht => (momentum_derivative γ ⟨t,ht⟩).differentiableAt.differentiableWithinAt)
    (fun t ht => geodesic_momentum_deriv_zero γ hg ⟨t,ht⟩)

/-- The intrinsic speed square from the actual pulled-back metric and actual
curve-quotient tangent velocity gives precisely the two scalar components. -/
theorem polar_speed_squared (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    speed (branchMetric α) γ.toC1Curve t ^ 2 =
      (deriv (radialPath γ) t)^2+(radialPath γ t)^2*(deriv (anglePath γ) t)^2 := by
  rw [speed,Real.sq_sqrt (speedSquared_nonneg _ _ t),speedSquared_actual]
  let q := point γ.toC1Curve t
  let v := curveVelocity γ.toC1Curve t
  change warpTensor (J := angularDomain α) radiusScalar q v v = _
  rw [warp_reading,branch_radius]
  have hk (k : Fin 2) : stripDx k q v = deriv (fun s => γ.x s k) t := by
    rw [stripDx_coord,dx_component]
    have H := velocity_reading γ.toC1Curve t k
    rw [tangent_reading] at H
    exact H.trans (ordinary_velocity γ.toC1Curve t k).symm
  rw [hk 0,hk 1]
  change deriv (radialPath γ) t*deriv (radialPath γ) t+
    (radialPath γ t)^2*(deriv (anglePath γ) t*deriv (anglePath γ) t) = _
  ring

theorem momentum_energy (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    speed (branchMetric α) γ.toC1Curve t ^2 =
      (deriv (radialPath γ) t)^2 + (angularMomentum γ t)^2/(radialPath γ t)^2 := by
  rw [polar_speed_squared,angularMomentum]
  field_simp [(path_radius_pos γ t).ne']

/-- For a nonzero conserved h, the true radius has the sharp inequality
r ≥ |h|/c, with equality exactly at radial stationary times. -/
theorem momentum_radius_bound (γ : C2Curve (branchDomain α) I)
    (c h : ℝ) (hc : ∀ t ∈ I, speed (branchMetric α) γ.toC1Curve t = c)
    (hh : ∀ t ∈ I, angularMomentum γ t = h) (hn : h≠0) (t : ↥I) :
    0<c ∧ |h|/c ≤ radialPath γ t ∧
      (radialPath γ t = |h|/c ↔ deriv (radialPath γ) t = 0) := by
  have hc0 : 0≤c := (hc t t.property) ▸ speed_nonneg (branchMetric α) γ.toC1Curve t
  have hr := path_radius_pos γ t
  have H := momentum_energy γ t
  rw [hc t t.property,hh t t.property] at H
  have HE : (c*radialPath γ t)^2 =
      (deriv (radialPath γ) t*radialPath γ t)^2+h^2 := by
    field_simp [hr.ne'] at H
    linear_combination H
  have hc' : 0<c := by
    by_contra! h'
    have h0 : c=0 := le_antisymm h' hc0
    rw [h0,zero_mul,zero_pow (by decide : (2:ℕ)≠0)] at HE
    nlinarith [sq_pos_of_ne_zero hn, sq_nonneg (deriv (radialPath γ) t*radialPath γ t)]
  have hsq : |h|^2 ≤ (c*radialPath γ t)^2 := by
    rw [sq_abs,HE]
    linarith [sq_nonneg (deriv (radialPath γ) t*radialPath γ t)]
  have hle := (sq_le_sq₀ (abs_nonneg h) (mul_nonneg hc0 hr.le)).mp hsq
  refine ⟨hc', (div_le_iff₀ hc').mpr (by rwa [mul_comm]),?_⟩
  constructor
  · intro hr'
    have Hmul : c*radialPath γ t = |h| := by rw [hr']; field_simp
    rw [Hmul,sq_abs] at HE
    have hz : deriv (radialPath γ) t*radialPath γ t = 0 := by nlinarith
    exact (mul_eq_zero.mp hz).resolve_right hr.ne'
  · intro hd
    rw [hd,zero_mul,zero_pow (by decide : (2:ℕ)≠0),zero_add,← sq_abs h] at HE
    have hu : c*radialPath γ t ≤ |h| :=
      (sq_le_sq₀ (mul_nonneg hc0 hr.le) (abs_nonneg h)).mp HE.le
    have Hmul := le_antisymm hu hle
    apply (eq_div_iff hc'.ne').mpr
    rwa [mul_comm]

theorem geodesic_momentum_and_radius (γ : C2Curve (branchDomain α) I)
    (hg : IsGeodesic (branchMetric α) γ) (hI : (I : Set ℝ).OrdConnected) :
    ∃ c h : ℝ, 0≤c ∧ (∀ t∈I, speed (branchMetric α) γ.toC1Curve t=c) ∧
      (∀ t∈I, angularMomentum γ t=h) ∧
      (∀ t : ↥I, c^2=(deriv (radialPath γ) t)^2+h^2/(radialPath γ t)^2) ∧
      (h≠0 → ∀ t : ↥I, 0<c ∧ |h|/c≤radialPath γ t ∧
        (radialPath γ t=|h|/c ↔ deriv (radialPath γ) t=0)) := by
  obtain ⟨h,hh⟩ := geodesic_momentum_constant γ hg hI
  obtain ⟨c,hc,Hc⟩ := geodesic_constant_speed (branchMetric α) γ hg hI
  refine ⟨c,h,hc,Hc,hh,?_,fun hn t => momentum_radius_bound γ c h Hc hh hn t⟩
  intro t
  have H := momentum_energy γ t
  rwa [Hc t t.property,hh t t.property] at H

/-- All zero-angular-momentum geodesics are constant-angle, affine-radius,
with no additional orientation or nonzero-speed assumptions. -/
theorem zero_momentum_formula (γ : C2Curve (branchDomain α) I)
    (hg : IsGeodesic (branchMetric α) γ) (hI : (I : Set ℝ).OrdConnected)
    (hh : ∀ t∈I, angularMomentum γ t=0) (t₀ : ↥I) :
    ∀ t : ↥I, anglePath γ t = anglePath γ t₀ ∧
      radialPath γ t = radialPath γ t₀ + deriv (radialPath γ) t₀*((t:ℝ)-t₀) := by
  have hθ (t : ↥I) : deriv (anglePath γ) t = 0 := by
    exact (mul_eq_zero.mp (hh t t.property)).resolve_left (pow_ne_zero _ (path_radius_pos γ t).ne')
  have hr (t : ↥I) : deriv (deriv (radialPath γ)) t=0 := by
    have H := ((polar_equations γ).mp hg t).1
    rw [hθ t,zero_pow (by decide : (2:ℕ)≠0),mul_zero,sub_zero] at H
    exact H
  obtain ⟨θ,hθc⟩ := I.isOpen.exists_is_const_of_deriv_eq_zero hI.isPreconnected
    (fun t ht => (θ_hasDeriv γ ⟨t,ht⟩).differentiableAt.differentiableWithinAt)
    (fun t ht => hθ ⟨t,ht⟩)
  obtain ⟨v,hv⟩ := I.isOpen.exists_is_const_of_deriv_eq_zero hI.isPreconnected
    (fun t ht => (r_second_hasDeriv γ ⟨t,ht⟩).differentiableAt.differentiableWithinAt)
    (fun t ht => hr ⟨t,ht⟩)
  let F : ℝ→ℝ := fun t => radialPath γ t - v*t
  have HF (t : ↥I) : HasDerivAt F 0 t := by
    have H := (r_hasDeriv γ t).sub ((hasDerivAt_const (t:ℝ) v).mul (hasDerivAt_id' (t:ℝ)))
    rw [hv t t.property] at H
    convert H using 1
    ring
  obtain ⟨d,hd⟩ := I.isOpen.exists_is_const_of_deriv_eq_zero hI.isPreconnected
    (fun t ht => (HF ⟨t,ht⟩).differentiableAt.differentiableWithinAt)
    (fun t ht => (HF ⟨t,ht⟩).deriv)
  intro t
  refine ⟨(hθc t t.property).trans (hθc t₀ t₀.property).symm,?_⟩
  have H := (hd t t.property).trans (hd t₀ t₀.property).symm
  change radialPath γ t-v*t = radialPath γ t₀-v*t₀ at H
  rw [hv t₀ t₀.property]
  linarith

/-- Conversely, a true affine radial path with fixed valid angle exists
on precisely any open time domain where its radius is positive. -/
def radialSolution (α : ℝ) (I : Opens ℝ) (r₀ v θ t₀ : ℝ)
    (hθ : α<θ ∧ θ<α+2*π) (hr : ∀ t∈I, 0<r₀+v*(t-t₀)) :
    C2Curve (branchDomain α) I where
  x t := planePoint (r₀+v*(t-t₀)) θ
  maps := by
    intro t ht
    change planePoint (r₀+v*(t-t₀)) θ ∈ (branchDomain α : Set Plane)
    rw [branch_mem,point_x,point_y]
    exact ⟨hr t ht,hθ⟩
  c1 := (planeCurve I _ _ (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
    contDiffOn_const).c1
  c2 := (planeCurve I _ _ (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
    contDiffOn_const).c2

theorem radialSolution_radius (r₀ v θ t₀ : ℝ) (hθ : α<θ ∧ θ<α+2*π)
    (hr : ∀ t∈I, 0<r₀+v*(t-t₀)) :
    radialPath (radialSolution α I r₀ v θ t₀ hθ hr) = fun t => r₀+v*(t-t₀) := by
  funext t; simp [radialPath,radialSolution]

theorem radialSolution_angle (r₀ v θ t₀ : ℝ) (hθ : α<θ ∧ θ<α+2*π)
    (hr : ∀ t∈I, 0<r₀+v*(t-t₀)) :
    anglePath (radialSolution α I r₀ v θ t₀ hθ hr) = fun _ => θ := by
  funext t; simp [anglePath,radialSolution]

theorem radialSolution_velocity (r₀ v θ t₀ : ℝ) (hθ : α<θ ∧ θ<α+2*π)
    (hr : ∀ t∈I, 0<r₀+v*(t-t₀)) :
    deriv (radialPath (radialSolution α I r₀ v θ t₀ hθ hr)) = fun _ => v := by
  rw [radialSolution_radius]
  funext t
  simp

theorem radialSolution_geodesic (r₀ v θ t₀ : ℝ) (hθ : α<θ ∧ θ<α+2*π)
    (hr : ∀ t∈I, 0<r₀+v*(t-t₀)) :
    IsGeodesic (branchMetric α) (radialSolution α I r₀ v θ t₀ hθ hr) ∧
      ∀ t ∈ I, angularMomentum (radialSolution α I r₀ v θ t₀ hθ hr) t=0 := by
  constructor
  · rw [polar_equations,radialSolution_velocity,radialSolution_angle]
    intro t
    simp
  · intro t _
    simp [angularMomentum,radialSolution_angle]

theorem radialSolution_zero_slope_constant (r₀ θ t₀ : ℝ) (hθ : α<θ ∧ θ<α+2*π)
    (hr : ∀ t∈I, 0<r₀+0*(t-t₀)) :
    ∀ t : ℝ, (radialSolution α I r₀ 0 θ t₀ hθ hr).x t = planePoint r₀ θ := by
  intro t
  simp [radialSolution]

theorem radialSolution_no_crossing (r₀ v t₀ : ℝ)
    (hr : ∀ t∈I, 0<r₀+v*(t-t₀)) (hv : v≠0) :
    (t₀-r₀/v) ∉ I ∧
      (0<v → (I:Set ℝ) ⊆ Ioi (t₀-r₀/v)) ∧
      (v<0 → (I:Set ℝ) ⊆ Iio (t₀-r₀/v)) := by
  have H : r₀+v*(t₀-r₀/v-t₀)=0 := by field_simp; ring
  refine ⟨fun ht => (lt_irrefl 0) (H ▸ hr _ ht),?_ ,?_⟩
  · intro hv' t ht
    have Ht := hr t ht
    rw [mem_Ioi]
    have h : (-r₀)/v < t-t₀ := (div_lt_iff₀ hv').mpr (by linarith)
    rw [neg_div] at h
    linarith
  · intro hv' t ht
    have Ht := hr t ht
    rw [mem_Iio]
    have h : t-t₀ < (-r₀)/v := (lt_div_iff_of_neg hv').mpr (by linarith)
    rw [neg_div] at h
    linarith

end
end MathLibrary.DifferentialGeometry.GeodesicAngular
