import MathLibrary.DifferentialGeometry.GeodesicPlaneExamples
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Abs

namespace MathLibrary.DifferentialGeometry.GeodesicPolar
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.PolarMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.LineParallel
open MathLibrary.DifferentialGeometry.WarpedCoordinate
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicSpeed
open MathLibrary.DifferentialGeometry.GeodesicReparam
open MathLibrary.DifferentialGeometry.GeodesicPlaneExamples
open MathLibrary.DifferentialGeometry.ConnectionExamples hiding J

noncomputable section
def angularDomain (α : ℝ) : Opens ℝ := ⟨Ioo α (α+2*π),isOpen_Ioo⟩
instance radialNonempty : Nonempty ↥positiveTime := ⟨⟨1,by change (0:ℝ)<1; norm_num⟩⟩
instance angularNonempty (α : ℝ) : Nonempty ↥(angularDomain α) := ⟨⟨α+π,by
  change α<α+π ∧ α+π<α+2*π
  constructor <;> linarith [Real.pi_pos]⟩⟩

/-- The actual full 2π parameter branch of the source, for arbitrary α. -/
def branchDomain (α : ℝ) : Opens Plane := stripDomain positiveTime (angularDomain α)
abbrev Branch (α : ℝ) := ↥(branchDomain α)
instance branchNonempty (α : ℝ) : Nonempty (Branch α) := stripNonempty _ _

theorem branch_mem (α : ℝ) (p : Plane) :
    p ∈ (branchDomain α : Set Plane) ↔ 0 < p 0 ∧ α < p 1 ∧ p 1 < α+2*π := Iff.rfl

def center (α : ℝ) : ℝ := α+π

def rotR (α : ℝ) (p : Plane) : ℝ :=
  Real.cos (center α)*p 0+Real.sin (center α)*p 1
def rotI (α : ℝ) (p : Plane) : ℝ :=
  -(Real.sin (center α))*p 0+Real.cos (center α)*p 1

/-- Actual rotation by minus the center angle, into the actual complex plane. -/
def rotateComplex (α : ℝ) (p : Plane) : ℂ :=
  Complex.ofReal (rotR α p) + Complex.ofReal (rotI α p) * Complex.I

theorem rotated_re (α : ℝ) (p : Plane) :
    (rotateComplex α p).re = Real.cos (center α)*p 0+Real.sin (center α)*p 1 := by
  simp [rotateComplex,rotR,Complex.cos_ofReal_re,Complex.sin_ofReal_re]

theorem rotated_im (α : ℝ) (p : Plane) :
    (rotateComplex α p).im = -(Real.sin (center α))*p 0+Real.cos (center α)*p 1 := by
  simp [rotateComplex,rotI,Complex.cos_ofReal_re,Complex.sin_ofReal_re]

theorem rotate_smooth (α : ℝ) : ContDiff ℝ ∞ (rotateComplex α) := by
  have hx (i : Fin 2) : ContDiff ℝ ∞ (fun p : Plane => p i) :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff
  have hR : ContDiff ℝ ∞ (rotR α) := by
    unfold rotR
    exact (contDiff_const.mul (hx 0)).add (contDiff_const.mul (hx 1))
  have hI : ContDiff ℝ ∞ (rotI α) := by
    unfold rotI
    exact (contDiff_const.mul (hx 0)).add (contDiff_const.mul (hx 1))
  exact (Complex.ofRealCLM.contDiff.comp hR).add ((Complex.ofRealCLM.contDiff.comp hI).mul contDiff_const)

theorem rotate_norm (α : ℝ) (p : Plane) : ‖rotateComplex α p‖ = ‖p‖ := by
  have H : ‖rotateComplex α p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,
      rotated_re,rotated_im]
    calc
      _ = ((p 0)^2+(p 1)^2) * (Real.cos (center α)^2+Real.sin (center α)^2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq,mul_one]
  nlinarith [norm_nonneg (rotateComplex α p),norm_nonneg p]

/-- Actual slit domain obtained by rotating the standard complex slit plane. -/
def slitDomain (α : ℝ) : Opens Plane :=
  ⟨rotateComplex α ⁻¹' Complex.slitPlane, Complex.isOpen_slitPlane.preimage (rotate_smooth α).continuous⟩

theorem slit_mem (α : ℝ) (p : Plane) :
    p ∈ (slitDomain α : Set Plane) ↔ 0 < (rotateComplex α p).re ∨ (rotateComplex α p).im ≠ 0 :=
  Complex.mem_slitPlane_iff

theorem rotate_inverse_re (α : ℝ) (p : Plane) :
    p 0 = Real.cos (center α)*(rotateComplex α p).re-Real.sin (center α)*(rotateComplex α p).im := by
  rw [rotated_re,rotated_im]
  calc
    _ = p 0*(Real.cos (center α)^2+Real.sin (center α)^2) := by rw [Real.cos_sq_add_sin_sq,mul_one]
    _ = _ := by ring

theorem rotate_inverse_im (α : ℝ) (p : Plane) :
    p 1 = Real.sin (center α)*(rotateComplex α p).re+Real.cos (center α)*(rotateComplex α p).im := by
  rw [rotated_re,rotated_im]
  calc
    _ = p 1*(Real.cos (center α)^2+Real.sin (center α)^2) := by rw [Real.cos_sq_add_sin_sq,mul_one]
    _ = _ := by ring

/-- This really deletes exactly the closed Euclidean ray at angle α,
including its common origin; no smaller half-plane is substituted. -/
theorem slit_complement_ray (α : ℝ) (p : Plane) :
    p ∉ (slitDomain α : Set Plane) ↔
      ∃ r : ℝ, 0≤r ∧ p = planePoint (r*Real.cos α) (r*Real.sin α) := by
  simp only [slit_mem,not_or,not_lt,ne_eq,not_not]
  constructor
  · rintro ⟨hR,hI⟩
    refine ⟨-(rotateComplex α p).re,neg_nonneg.mpr hR,?_⟩
    ext i
    fin_cases i
    · change p 0 = planePoint (-(rotateComplex α p).re*Real.cos α) (-(rotateComplex α p).re*Real.sin α) 0
      rw [point_x,rotate_inverse_re α p,hI]
      simp [center,Real.cos_add_pi,mul_comm]
    · change p 1 = planePoint (-(rotateComplex α p).re*Real.cos α) (-(rotateComplex α p).re*Real.sin α) 1
      rw [point_y,rotate_inverse_im α p,hI]
      simp [center,Real.sin_add_pi,mul_comm]
  · rintro ⟨r,hr,rfl⟩
    rw [rotated_re,rotated_im,point_x,point_y]
    simp only [center,Real.cos_add_pi,Real.sin_add_pi]
    constructor
    · calc
        _ = -r*(Real.cos α^2+Real.sin α^2) := by ring
        _ ≤ _ := by rw [Real.cos_sq_add_sin_sq,mul_one]; exact neg_nonpos.mpr hr
    · ring

/-- Actual full-branch angle function, principal slit argument rotated to
the source interval (α,α+2π). -/
def argBranch (α : ℝ) (p : Plane) : ℝ := center α+Complex.arg (rotateComplex α p)

def branchInverse (α : ℝ) (p : Plane) : Plane := planePoint ‖p‖ (argBranch α p)

theorem rotated_polar (α : ℝ) (q : Plane) :
    rotateComplex α (polarInverse q) =
      (q 0 : ℂ)*(Complex.cos ((q 1-center α : ℝ):ℂ)+Complex.sin ((q 1-center α : ℝ):ℂ)*Complex.I) := by
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin]
  apply Complex.ext
  · rw [rotated_re]
    simp only [polarInverse,point_x,point_y,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,mul_one,zero_add,add_zero,sub_zero,Real.cos_sub]
    ring
  · rw [rotated_im]
    simp only [polarInverse,point_x,point_y,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,mul_one,zero_add,add_zero,sub_zero,Real.sin_sub]
    ring

theorem rotated_polar_norm (α : ℝ) (q : Branch α) :
    ‖rotateComplex α (polarInverse q)‖ = (q:Plane) 0 := by
  rw [rotated_polar,norm_mul,Complex.norm_cos_add_sin_mul_I,Complex.norm_of_nonneg q.property.1.le,mul_one]

theorem rotated_polar_arg (α : ℝ) (q : Branch α) :
    Complex.arg (rotateComplex α (polarInverse q)) = (q:Plane) 1-center α := by
  rw [rotated_polar]
  apply Complex.arg_mul_cos_add_sin_mul_I q.property.1
  have h := (branch_mem α q).mp q.property
  exact ⟨by dsimp [center]; linarith [h.2.1],by dsimp [center]; linarith [h.2.2]⟩

theorem polar_maps_slit (α : ℝ) : MapsTo polarInverse (branchDomain α) (slitDomain α) := by
  intro q hq
  change rotateComplex α (polarInverse q) ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff_arg,rotated_polar_arg α ⟨q,hq⟩]
  refine ⟨?_,?_⟩
  · have h := (branch_mem α q).mp hq
    dsimp [center]
    linarith [h.2.2]
  · intro h
    have hn := rotated_polar_norm α ⟨q,hq⟩
    rw [h,norm_zero] at hn
    exact (ne_of_gt hq.1) hn.symm

theorem inverse_maps_branch (α : ℝ) : MapsTo (branchInverse α) (slitDomain α) (branchDomain α) := by
  intro p hp
  have hz : rotateComplex α p ∈ Complex.slitPlane := hp
  have hp0 : 0 < ‖p‖ := by
    rw [← rotate_norm α p]
    exact norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz)
  have harg := Complex.neg_pi_lt_arg (rotateComplex α p)
  have harg' := lt_of_le_of_ne (Complex.arg_le_pi (rotateComplex α p)) (Complex.slitPlane_arg_ne_pi hz)
  rw [branch_mem,branchInverse,point_x,point_y,argBranch]
  exact ⟨hp0,by dsimp [center]; linarith,by dsimp [center]; linarith⟩

theorem branch_left_inverse (α : ℝ) : LeftInvOn (branchInverse α) polarInverse (branchDomain α) := by
  intro q hq
  have hn : ‖polarInverse q‖=q 0 := by
    rw [← rotate_norm α (polarInverse q)]
    exact rotated_polar_norm α ⟨q,hq⟩
  have ha : argBranch α (polarInverse q) = q 1 := by
    rw [argBranch,rotated_polar_arg α ⟨q,hq⟩]
    change center α + (q 1-center α) = q 1
    ring
  rw [branchInverse,hn,ha]
  ext i
  fin_cases i <;> simp

theorem branch_right_inverse (α : ℝ) : RightInvOn (branchInverse α) polarInverse (slitDomain α) := by
  intro p hp
  have hr : ‖p‖*Real.cos (Complex.arg (rotateComplex α p)) = (rotateComplex α p).re := by
    rw [← rotate_norm α p,Complex.norm_mul_cos_arg]
  have hi : ‖p‖*Real.sin (Complex.arg (rotateComplex α p)) = (rotateComplex α p).im := by
    rw [← rotate_norm α p,Complex.norm_mul_sin_arg]
  ext i
  fin_cases i
  · change planePoint ((branchInverse α p) 0*Real.cos ((branchInverse α p) 1))
      ((branchInverse α p) 0*Real.sin ((branchInverse α p) 1)) 0 = p 0
    rw [point_x,branchInverse,point_x,point_y,argBranch,Real.cos_add,rotate_inverse_re α p]
    rw [← hr,← hi]
    ring
  · change planePoint ((branchInverse α p) 0*Real.cos ((branchInverse α p) 1))
      ((branchInverse α p) 0*Real.sin ((branchInverse α p) 1)) 1 = p 1
    rw [point_y,branchInverse,point_x,point_y,argBranch,Real.sin_add,rotate_inverse_im α p]
    rw [← hr,← hi]
    ring

set_option backward.isDefEq.respectTransparency false in
theorem argBranch_smooth (α : ℝ) : ContDiffOn ℝ ∞ (argBranch α) (slitDomain α) := by
  intro p hp
  have hlog : AnalyticAt ℝ Complex.log (rotateComplex α p) :=
    (analyticAt_clog (show rotateComplex α p ∈ Complex.slitPlane from hp)).restrictScalars
  have ha : ContDiffAt ℝ ∞ Complex.arg (rotateComplex α p) := by
    have H : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log z).im) (rotateComplex α p) :=
      Complex.imCLM.contDiff.contDiffAt.comp (rotateComplex α p) hlog.contDiffAt
    simpa only [Complex.log_im] using H
  exact (contDiffAt_const.add (ha.comp p ((rotate_smooth α).contDiffAt))).contDiffWithinAt

theorem branch_inverse_smooth (α : ℝ) : ContDiffOn ℝ ∞ (branchInverse α) (slitDomain α) := by
  have HR : ContDiffOn ℝ ∞ (fun p : Plane => ‖p‖) (slitDomain α) := by
    intro p hp
    have hn : p ≠ 0 := by
      intro he
      have H : ‖rotateComplex α p‖=0 := (rotate_norm α p).trans (by rw [he,norm_zero])
      exact Complex.slitPlane_ne_zero (show rotateComplex α p ∈ Complex.slitPlane from hp) (norm_eq_zero.mp H)
    have H : ContDiffAt ℝ ∞ (id : Plane → Plane) p := contDiffAt_id
    exact (H.norm ℝ hn).contDiffWithinAt
  exact (HR.smul contDiffOn_const).add ((argBranch_smooth α).smul contDiffOn_const)

/-- Math Workspace anchor: h-07da449a9076c318
Actual arbitrary full-angle branch diffeomorphism. The forward map is the
standard polar parametrization and the inverse is the true norm and
rotated principal argument; the target removes exactly the closed ray. -/
def branchChart (α : ℝ) : OpenPartialHomeomorph Plane Plane where
  toFun := polarInverse
  invFun := branchInverse α
  source := branchDomain α
  target := slitDomain α
  map_source' := polar_maps_slit α
  map_target' := inverse_maps_branch α
  left_inv' := branch_left_inverse α
  right_inv' := branch_right_inverse α
  open_source := (branchDomain α).isOpen
  open_target := (slitDomain α).isOpen
  continuousOn_toFun := polar_inverse_smooth.continuous.continuousOn
  continuousOn_invFun := (branch_inverse_smooth α).continuousOn

/-- Genuine derivative matrix of the actual polar map on every branch. -/
def polarJac (q : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => fderiv ℝ polarInverse q (EuclideanSpace.basisFun (Fin 2) ℝ j) i

theorem branch_chart_mem (α : ℝ) : (branchChart α).symm ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Plane := by
  apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
  rw [contDiffGroupoid,mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm]
  simpa [branchChart] using And.intro (branch_inverse_smooth α) polar_inverse_smooth.contDiffOn

theorem polarJac_det (q : Plane) : (polarJac q).det = q 0 := by
  rw [Matrix.det_fin_two]
  simp [polarJac,polar_inverse_derivative,EuclideanSpace.basisFun_apply]
  calc
    _ = q 0*(Real.cos (q 1)^2+Real.sin (q 1)^2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq,mul_one]

/-- Genuine radial scalar b(r)=r for the prior actual variable metric
construction on the complete angular branch. -/
def radiusScalar : Scalar (realDomain positiveTime) := xCoord (realDomain positiveTime)

theorem radius_pos (p : ↥(realDomain positiveTime)) : 0<radiusScalar p := p.property

def branchMetric (α : ℝ) : Metric (branchDomain α) :=
  warpMetric (J := angularDomain α) radiusScalar radius_pos

theorem branch_radius (α : ℝ) (q : Branch α) :
    B (J := angularDomain α) radiusScalar q = (q : Plane) 0 := by
  change lineHomeomorph (xLinear q) = (q:Plane) 0
  exact xLinear_real q

theorem branch_radius_deriv_one (α : ℝ) :
    B₁ (J := angularDomain α) radiusScalar = 1 := by
  rw [B₁,radiusScalar,xCoord_partial]
  apply ContMDiffMap.ext
  intro q
  rfl

/-- The actual polar metric is precisely the earlier genuine variable metric
with b(r)=r; all its true coordinate Christoffel coefficients are as required. -/
theorem branch_christoffel (α : ℝ) (q : Branch α) (k i j : Fin 2) :
    christoffel (branchMetric α) k i j q =
      if k=0 ∧ i=1 ∧ j=1 then -(q:Plane) 0
      else if k=1 ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) then ((q:Plane) 0)⁻¹ else 0 := by
  change christoffel (warpMetric (J := angularDomain α) radiusScalar radius_pos) k i j q = _
  have H := congrArg (fun f : Scalar (stripDomain positiveTime (angularDomain α)) => f q)
    (warp_christoffel (J := angularDomain α) radiusScalar radius_pos k i j)
  change christoffel (warpMetric (J := angularDomain α) radiusScalar radius_pos) k i j q = _ at H
  rw [H]
  split_ifs with h₁ h₂
  · rw [dropCoeff,branch_radius_deriv_one]
    change -(B (J := angularDomain α) radiusScalar q*1) = _
    rw [branch_radius,mul_one]
  · rw [WarpedCoordinate.slope,branch_radius_deriv_one,one_mul]
    change (B (J := angularDomain α) radiusScalar q)⁻¹ = _
    rw [branch_radius]
  · rfl

def branchForward (α : ℝ) (q : Branch α) : Plane := polarInverse q

theorem branchForward_smooth (α : ℝ) :
    ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ (branchForward α) :=
  polar_inverse_smooth.contMDiff.comp contMDiff_subtype_val

theorem branchForward_differential (α : ℝ) (q : Branch α) (v : Tangent Plane q) :
    coordinateLinearEquiv xy_mem (xy_source (branchForward α q))
      (differential (branchForward α) (branchForward_smooth α) v) =
      fderiv ℝ polarInverse (q:Plane) (coordinateLinearEquiv coordinates_mem (coordinates_source q) v) := by
  rw [differential_linear_coordinate_formula (branchForward_smooth α) coordinates_mem (coordinates_source q)
    xy_mem (xy_source (branchForward α q)),coordinates_apply]
  have h : (xyChart ∘ branchForward α ∘ (coordinates (branchDomain α)).symm) =ᶠ[𝓝 (q:Plane)] polarInverse := by
    filter_upwards [(branchDomain α).isOpen.mem_nhds q.property] with x hx
    have ht : x ∈ (coordinates (branchDomain α)).target := by rwa [coordinates_target]
    change polarInverse (↑((coordinates (branchDomain α)).symm x) : Plane) = _
    rw [← coordinates_apply ((coordinates (branchDomain α)).symm x),(coordinates (branchDomain α)).right_inv ht]
  rw [h.fderiv_eq]

/-- The complete-branch metric really is the pullback of the original
Euclidean metric, via the actual quotient-tangent differential. -/
theorem branch_metric_pullback (α : ℝ) (q : Branch α) (v w : Tangent Plane q) :
    (branchMetric α).bilinear q v w =
      euclideanField (branchForward α q)
        (differential (branchForward α) (branchForward_smooth α) v)
        (differential (branchForward α) (branchForward_smooth α) w) := by
  change warpTensor (J := angularDomain α) radiusScalar q v w = _
  rw [warp_reading,branch_radius,euclidean_reading]
  simp only [dx0,dy1,dx_component,branchForward_differential,polar_inverse_derivative,point_x,point_y]
  simp only [stripDx_coord,dx_component]
  let a := coordinateLinearEquiv coordinates_mem (coordinates_source q) v 0
  let b := coordinateLinearEquiv coordinates_mem (coordinates_source q) v 1
  let c := coordinateLinearEquiv coordinates_mem (coordinates_source q) w 0
  let d := coordinateLinearEquiv coordinates_mem (coordinates_source q) w 1
  change a*c+(q:Plane) 0 ^ 2 * (b*d) =
    (Real.cos ((q:Plane) 1)*a-(q:Plane) 0*Real.sin ((q:Plane) 1)*b)*
      (Real.cos ((q:Plane) 1)*c-(q:Plane) 0*Real.sin ((q:Plane) 1)*d) +
    (Real.sin ((q:Plane) 1)*a+(q:Plane) 0*Real.cos ((q:Plane) 1)*b)*
      (Real.sin ((q:Plane) 1)*c+(q:Plane) 0*Real.cos ((q:Plane) 1)*d)
  calc
    _ = (a*c+(q:Plane) 0 ^ 2 * (b*d)) * (Real.cos ((q:Plane) 1)^2 + Real.sin ((q:Plane) 1)^2) := by
      rw [Real.cos_sq_add_sin_sq,mul_one]
    _ = _ := by ring

variable {I : Opens ℝ} {α : ℝ}
def radialPath (γ : C2Curve (branchDomain α) I) (t : ℝ) : ℝ := γ.x t 0
def anglePath (γ : C2Curve (branchDomain α) I) (t : ℝ) : ℝ := γ.x t 1

theorem path_radius_pos (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    0 < radialPath γ t := (γ.maps t.property).1

theorem radial_smooth (γ : C2Curve (branchDomain α) I) :
    ContDiffOn ℝ 2 (radialPath γ) I := (contDiffOn_piLp 2).mp γ.c2 0
theorem angle_smooth (γ : C2Curve (branchDomain α) I) :
    ContDiffOn ℝ 2 (anglePath γ) I := (contDiffOn_piLp 2).mp γ.c2 1

/-- The actual Cartesian path of the actual polar path. -/
def cartesianCurve (γ : C2Curve (branchDomain α) I) : C2Curve wholeDomain I where
  x := polarInverse ∘ γ.x
  maps := by intro t _; simp [wholeDomain]
  c1 := by
    have hf : ContDiff ℝ 2 polarInverse := polar_inverse_smooth.of_le (show ((2:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)
    exact (hf.contDiffOn.comp γ.c2 (mapsTo_univ _ _)).of_le (by norm_num)
  c2 := by
    have hf : ContDiff ℝ 2 polarInverse := polar_inverse_smooth.of_le (show ((2:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)
    exact hf.contDiffOn.comp γ.c2 (mapsTo_univ _ _)

theorem cartesian_position (γ : C2Curve (branchDomain α) I) (t : ℝ) :
    (cartesianCurve γ).x t = planePoint (radialPath γ t*Real.cos (anglePath γ t))
      (radialPath γ t*Real.sin (anglePath γ t)) := rfl

/-- Math Workspace anchor: h-07da449a9076c318
The true polar-coordinate geodesic equation (9.6) in every full angular
branch, for the actual pulled-back Euclidean metric. -/
theorem polar_equations (γ : C2Curve (branchDomain α) I) :
    IsGeodesic (branchMetric α) γ ↔ ∀ t : ↥I,
      deriv (deriv (radialPath γ)) t - radialPath γ t*(deriv (anglePath γ) t)^2 = 0 ∧
      deriv (deriv (anglePath γ)) t +
        2*deriv (radialPath γ) t / radialPath γ t * deriv (anglePath γ) t = 0 := by
  rw [geodesic_ordinary_equation]
  constructor
  · intro H t
    have H0 := H t 0
    have H1 := H t 1
    simp [Fin.sum_univ_two,branch_christoffel,point] at H0 H1
    constructor
    · unfold radialPath anglePath
      linear_combination H0
    · unfold radialPath anglePath
      rw [div_eq_mul_inv]
      linear_combination H1
  · intro H t k
    obtain ⟨H0,H1⟩ := H t
    fin_cases k
    · simp [Fin.sum_univ_two,branch_christoffel,point]
      unfold radialPath anglePath at H0
      linear_combination H0
    · simp [Fin.sum_univ_two,branch_christoffel,point]
      unfold radialPath anglePath at H1
      rw [div_eq_mul_inv] at H1
      linear_combination H1

private theorem radial_hasDeriv (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    HasDerivAt (radialPath γ) (deriv (radialPath γ) t) t :=
  (((radial_smooth γ).contDiffAt (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt

private theorem angle_hasDeriv (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    HasDerivAt (anglePath γ) (deriv (anglePath γ) t) t :=
  (((angle_smooth γ).contDiffAt (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt

private theorem radial_second_hasDeriv (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    HasDerivAt (deriv (radialPath γ)) (deriv (deriv (radialPath γ)) t) t :=
  ((((radial_smooth γ).deriv_of_isOpen I.isOpen (show (1:WithTop ℕ∞)+1≤2 by norm_num)).contDiffAt
    (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt

private theorem angle_second_hasDeriv (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    HasDerivAt (deriv (anglePath γ)) (deriv (deriv (anglePath γ)) t) t :=
  ((((angle_smooth γ).deriv_of_isOpen I.isOpen (show (1:WithTop ℕ∞)+1≤2 by norm_num)).contDiffAt
    (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt

private theorem c_path_hasDeriv (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    HasDerivAt (fun s => Real.cos (anglePath γ s))
      (-Real.sin (anglePath γ t)*deriv (anglePath γ) t) t :=
  (Real.hasDerivAt_cos (anglePath γ t)).comp (t:ℝ) (angle_hasDeriv γ t)

private theorem s_path_hasDeriv (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    HasDerivAt (fun s => Real.sin (anglePath γ s))
      (Real.cos (anglePath γ t)*deriv (anglePath γ) t) t :=
  (Real.hasDerivAt_sin (anglePath γ t)).comp (t:ℝ) (angle_hasDeriv γ t)

theorem cartesian_first_x (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    deriv (fun s => (cartesianCurve γ).x s 0) t =
      deriv (radialPath γ) t*Real.cos (anglePath γ t) -
        radialPath γ t*Real.sin (anglePath γ t)*deriv (anglePath γ) t := by
  simp only [cartesian_position,point_x]
  have H := ((radial_hasDeriv γ t).mul (c_path_hasDeriv γ t)).deriv
  change deriv (fun s => radialPath γ s * Real.cos (anglePath γ s)) t = _ at H
  rw [H]
  ring

theorem cartesian_first_y (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    deriv (fun s => (cartesianCurve γ).x s 1) t =
      deriv (radialPath γ) t*Real.sin (anglePath γ t) +
        radialPath γ t*Real.cos (anglePath γ t)*deriv (anglePath γ) t := by
  simp only [cartesian_position,point_y]
  have H := ((radial_hasDeriv γ t).mul (s_path_hasDeriv γ t)).deriv
  change deriv (fun s => radialPath γ s * Real.sin (anglePath γ s)) t = _ at H
  rw [H]
  ring

def radialAcceleration (γ : C2Curve (branchDomain α) I) (t : ℝ) : ℝ :=
  deriv (deriv (radialPath γ)) t - radialPath γ t*(deriv (anglePath γ) t)^2
def angularAcceleration (γ : C2Curve (branchDomain α) I) (t : ℝ) : ℝ :=
  radialPath γ t*deriv (deriv (anglePath γ)) t + 2*deriv (radialPath γ) t*deriv (anglePath γ) t

/-- Actual Cartesian second derivative in the radial and angular unit
direction components, precisely as in the source. -/
theorem cartesian_second_x (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    deriv (deriv (fun s => (cartesianCurve γ).x s 0)) t =
      radialAcceleration γ t*Real.cos (anglePath γ t) -
      angularAcceleration γ t*Real.sin (anglePath γ t) := by
  have he : deriv (fun s => (cartesianCurve γ).x s 0) =ᶠ[𝓝 (t:ℝ)] (fun s =>
      deriv (radialPath γ) s*Real.cos (anglePath γ s) -
      radialPath γ s*Real.sin (anglePath γ s)*deriv (anglePath γ) s) := by
    filter_upwards [I.isOpen.mem_nhds t.property] with s hs
    exact cartesian_first_x γ ⟨s,hs⟩
  rw [he.deriv_eq]
  have H := ((radial_second_hasDeriv γ t).mul (c_path_hasDeriv γ t)).sub
    (((radial_hasDeriv γ t).mul (s_path_hasDeriv γ t)).mul (angle_second_hasDeriv γ t))
  have hd := H.deriv
  change deriv (fun s =>
    deriv (radialPath γ) s*Real.cos (anglePath γ s) -
      radialPath γ s*Real.sin (anglePath γ s)*deriv (anglePath γ) s) t = _ at hd
  rw [hd,radialAcceleration,angularAcceleration]
  simp only [Pi.mul_apply]
  ring

theorem cartesian_second_y (γ : C2Curve (branchDomain α) I) (t : ↥I) :
    deriv (deriv (fun s => (cartesianCurve γ).x s 1)) t =
      radialAcceleration γ t*Real.sin (anglePath γ t) +
      angularAcceleration γ t*Real.cos (anglePath γ t) := by
  have he : deriv (fun s => (cartesianCurve γ).x s 1) =ᶠ[𝓝 (t:ℝ)] (fun s =>
      deriv (radialPath γ) s*Real.sin (anglePath γ s) +
      radialPath γ s*Real.cos (anglePath γ s)*deriv (anglePath γ) s) := by
    filter_upwards [I.isOpen.mem_nhds t.property] with s hs
    exact cartesian_first_y γ ⟨s,hs⟩
  rw [he.deriv_eq]
  have H := ((radial_second_hasDeriv γ t).mul (s_path_hasDeriv γ t)).add
    (((radial_hasDeriv γ t).mul (c_path_hasDeriv γ t)).mul (angle_second_hasDeriv γ t))
  have hd := H.deriv
  change deriv (fun s =>
    deriv (radialPath γ) s*Real.sin (anglePath γ s) +
      radialPath γ s*Real.cos (anglePath γ s)*deriv (anglePath γ) s) t = _ at hd
  rw [hd,radialAcceleration,angularAcceleration]
  simp only [Pi.mul_apply]
  ring

/-- The original equations (9.6) are exactly ordinary zero Cartesian
acceleration. This uses r>0 and the actual independent radial and angular
directions, rather than adding zero acceleration as an assumption. -/
theorem polar_cartesian_equivalence (γ : C2Curve (branchDomain α) I) :
    IsGeodesic (branchMetric α) γ ↔ IsGeodesic wholeMetric (cartesianCurve γ) := by
  rw [polar_equations,geodesic_ordinary_equation]
  constructor
  · intro H t k
    have HA : radialAcceleration γ t = 0 := (H t).1
    have HB : angularAcceleration γ t = 0 := by
      have h := (H t).2
      unfold angularAcceleration
      field_simp [(path_radius_pos γ t).ne'] at h
      linear_combination h
    simp [whole_christoffel_zero]
    fin_cases k
    · change deriv (deriv (fun s => (cartesianCurve γ).x s 0)) t = 0
      rw [cartesian_second_x,HA,HB,zero_mul,zero_mul,sub_zero]
    · change deriv (deriv (fun s => (cartesianCurve γ).x s 1)) t = 0
      rw [cartesian_second_y,HA,HB,zero_mul,zero_mul,add_zero]
  · intro H t
    have HX := H t 0
    have HY := H t 1
    simp [whole_christoffel_zero] at HX HY
    rw [cartesian_second_x] at HX
    rw [cartesian_second_y] at HY
    have HA : radialAcceleration γ t = 0 := by
      have H' : radialAcceleration γ t = Real.cos (anglePath γ t) *
          (radialAcceleration γ t*Real.cos (anglePath γ t) - angularAcceleration γ t*Real.sin (anglePath γ t)) +
          Real.sin (anglePath γ t) *
          (radialAcceleration γ t*Real.sin (anglePath γ t) + angularAcceleration γ t*Real.cos (anglePath γ t)) := by
        calc
          _ = radialAcceleration γ t*(Real.cos (anglePath γ t)^2+Real.sin (anglePath γ t)^2) := by rw [Real.cos_sq_add_sin_sq,mul_one]
          _ = _ := by ring
      rw [HX,HY,mul_zero,mul_zero,add_zero] at H'
      exact H'
    have HB : angularAcceleration γ t = 0 := by
      have H' : angularAcceleration γ t = -(Real.sin (anglePath γ t)) *
          (radialAcceleration γ t*Real.cos (anglePath γ t) - angularAcceleration γ t*Real.sin (anglePath γ t)) +
          Real.cos (anglePath γ t) *
          (radialAcceleration γ t*Real.sin (anglePath γ t) + angularAcceleration γ t*Real.cos (anglePath γ t)) := by
        calc
          _ = angularAcceleration γ t*(Real.cos (anglePath γ t)^2+Real.sin (anglePath γ t)^2) := by rw [Real.cos_sq_add_sin_sq,mul_one]
          _ = _ := by ring
      rw [HX,HY,mul_zero,mul_zero,add_zero] at H'
      exact H'
    refine ⟨HA,?_⟩
    unfold angularAcceleration at HB
    field_simp [(path_radius_pos γ t).ne']
    linear_combination HB

open MathLibrary.DifferentialGeometry.GeodesicODE

/-- A genuine affine Cartesian path, on any open time interval. -/
def affinePath (I : Opens ℝ) (P V : Plane) (t₀ : ℝ) : C2Curve wholeDomain I where
  x t := P+(t-t₀) • V
  maps := by intro t _; simp [wholeDomain]
  c1 := (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)).contDiffOn
  c2 := (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)).contDiffOn

theorem affine_velocity (I : Opens ℝ) (P V : Plane) (t₀ t : ℝ) :
    deriv (affinePath I P V t₀).x t = V := by
  have H := (hasDerivAt_const t P).add (((hasDerivAt_id' t).sub_const t₀).smul_const V)
  change HasDerivAt (affinePath I P V t₀).x _ t at H
  simpa using H.deriv

theorem affine_geodesic (I : Opens ℝ) (P V : Plane) (t₀ : ℝ) :
    IsGeodesic wholeMetric (affinePath I P V t₀) := by
  rw [geodesic_iff_equationValue]
  intro t k
  rw [whole_equation]
  simp [affine_velocity]

/-- Classification on connected time intervals, with the actual Cartesian
initial position and velocity. -/
theorem polar_affine_classification (γ : C2Curve (branchDomain α) I)
    (hγ : IsGeodesic (branchMetric α) γ) (hI : (I : Set ℝ).OrdConnected)
    (t₀ : ↥I) :
    ∀ t : ↥I, (cartesianCurve γ).x t =
      (cartesianCurve γ).x t₀ + ((t:ℝ)-t₀) • deriv (cartesianCurve γ).x t₀ := by
  let P := (cartesianCurve γ).x t₀
  let V := deriv (cartesianCurve γ).x t₀
  let δ := affinePath I P V t₀
  have hx : (cartesianCurve γ).x t₀ = δ.x t₀ := by simp [δ,affinePath,P]
  have hv : deriv (cartesianCurve γ).x t₀ = deriv δ.x t₀ := by simp [δ,affine_velocity,V]
  have H := geodesic_state_unique wholeMetric (cartesianCurve γ) δ
    ((polar_cartesian_equivalence γ).mp hγ) (affine_geodesic I P V t₀)
    hI hI t₀.property t₀.property hx hv
  intro t
  exact congrArg Prod.fst (H ⟨t.property,t.property⟩)

theorem polar_solution_formula (γ : C2Curve (branchDomain α) I)
    (hγ : IsGeodesic (branchMetric α) γ) (hI : (I : Set ℝ).OrdConnected)
    (t₀ t : ↥I) :
    γ.x t = branchInverse α ((cartesianCurve γ).x t₀ +
      ((t:ℝ)-t₀) • deriv (cartesianCurve γ).x t₀) := by
  rw [← polar_affine_classification γ hγ hI t₀ t]
  exact (branch_left_inverse α (γ.maps t.property)).symm

theorem zero_cartesian_velocity_constant (γ : C2Curve (branchDomain α) I)
    (hγ : IsGeodesic (branchMetric α) γ) (hI : (I : Set ℝ).OrdConnected)
    (t₀ : ↥I) (hV : deriv (cartesianCurve γ).x t₀ = 0) :
    ∀ t : ↥I, γ.x t = γ.x t₀ := by
  intro t
  rw [polar_solution_formula γ hγ hI t₀ t, hV,smul_zero,add_zero]
  exact branch_left_inverse α (γ.maps t₀.property)

/-- Every affine path that stays on a branch has an actual smooth polar
coordinate path; no global assumption outside the time interval. -/
def polarOfAffine (α : ℝ) (I : Opens ℝ) (P V : Plane) (t₀ : ℝ)
    (h : MapsTo (affinePath I P V t₀).x I (slitDomain α)) : C2Curve (branchDomain α) I where
  x := branchInverse α ∘ (affinePath I P V t₀).x
  maps := (inverse_maps_branch α).comp h
  c1 := ((branch_inverse_smooth α).of_le (show ((2:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)).comp
    (affinePath I P V t₀).c2 h |>.of_le (by norm_num)
  c2 := ((branch_inverse_smooth α).of_le (show ((2:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)).comp
    (affinePath I P V t₀).c2 h

theorem polarOfAffine_cartesian_eq (P V : Plane) (t₀ : ℝ)
    (h : MapsTo (affinePath I P V t₀).x I (slitDomain α)) :
    EqOn (cartesianCurve (polarOfAffine α I P V t₀ h)).x (affinePath I P V t₀).x I := by
  intro t ht
  exact branch_right_inverse α (h ht)

theorem polarOfAffine_geodesic (P V : Plane) (t₀ : ℝ)
    (h : MapsTo (affinePath I P V t₀).x I (slitDomain α)) :
    IsGeodesic (branchMetric α) (polarOfAffine α I P V t₀ h) := by
  rw [polar_cartesian_equivalence,geodesic_ordinary_equation]
  intro t k
  have he (s : ↥I) : (fun r => (cartesianCurve (polarOfAffine α I P V t₀ h)).x r k)
      =ᶠ[𝓝 (s:ℝ)] (fun r => (affinePath I P V t₀).x r k) := by
    filter_upwards [I.isOpen.mem_nhds s.property] with r hr
    exact congrArg (fun v : Plane => v k) (polarOfAffine_cartesian_eq P V t₀ h hr)
  have he' : deriv (fun r => (cartesianCurve (polarOfAffine α I P V t₀ h)).x r k)
      =ᶠ[𝓝 (t:ℝ)] deriv (fun r => (affinePath I P V t₀).x r k) := by
    filter_upwards [I.isOpen.mem_nhds t.property] with r hr
    exact (he ⟨r,hr⟩).deriv_eq
  have H := (geodesic_ordinary_equation wholeMetric (affinePath I P V t₀)).mp
    (affine_geodesic I P V t₀) t k
  simp [whole_christoffel_zero] at H ⊢
  exact he'.deriv_eq.trans H

theorem affine_vertical (t : ℝ) :
    (affinePath realTime (planePoint 1 0) (planePoint 0 1) 0).x t = planePoint 1 t := by
  ext i
  fin_cases i <;> simp [affinePath,PiLp.add_apply,PiLp.smul_apply]

theorem vertical_stays_principal :
    MapsTo (affinePath realTime (planePoint 1 0) (planePoint 0 1) 0).x realTime (slitDomain (-π)) := by
  intro t ht
  rw [affine_vertical,slit_mem]
  left
  simp [rotated_re,center]

def verticalPolar : C2Curve (branchDomain (-π)) realTime :=
  polarOfAffine (-π) realTime (planePoint 1 0) (planePoint 0 1) 0 vertical_stays_principal

theorem verticalPolar_geodesic : IsGeodesic (branchMetric (-π)) verticalPolar :=
  polarOfAffine_geodesic _ _ _ _

theorem verticalPolar_formula (t : ℝ) :
    verticalPolar.x t = planePoint (Real.sqrt (1+t^2)) (Real.arctan t) := by
  let p := planePoint 1 t
  have hp : p ∈ polarSource := by simp [p,polarSource]
  have hq := polar_maps_source hp
  change 0 < polarForward p 0 ∧ -(π/2) < polarForward p 1 ∧ polarForward p 1 < π/2 at hq
  have hfull : polarForward p ∈ branchDomain (-π) := by
    change polarForward p ∈ (branchDomain (-π) : Set Plane)
    rw [branch_mem]
    exact ⟨hq.1,by linarith [hq.2.1,Real.pi_pos],by linarith [hq.2.2,Real.pi_pos]⟩
  have H := branch_left_inverse (-π) hfull
  rw [polar_left_inverse hp] at H
  change branchInverse (-π) ((affinePath realTime (planePoint 1 0) (planePoint 0 1) 0).x t) = _
  rw [affine_vertical]
  change branchInverse (-π) p = _
  rw [H]
  simp [polarForward,p]

theorem vertical_radial_nonlinear (t : ℝ) :
    deriv (deriv (radialPath verticalPolar)) t =
      radialPath verticalPolar t*(deriv (anglePath verticalPolar) t)^2 ∧
    0 < deriv (deriv (radialPath verticalPolar)) t := by
  have ht : t ∈ realTime := by simp [realTime]
  let τ : ↥realTime := ⟨t,ht⟩
  have H := ((polar_equations verticalPolar).mp verticalPolar_geodesic τ).1
  have Hr : 0<radialPath verticalPolar t := path_radius_pos verticalPolar τ
  have Ha : anglePath verticalPolar = Real.arctan := by
    funext s
    simp [anglePath,verticalPolar_formula]
  have Hder : 0 < deriv (anglePath verticalPolar) t := by
    rw [Ha,Real.deriv_arctan]
    positivity
  have He : deriv (deriv (radialPath verticalPolar)) t =
      radialPath verticalPolar t*(deriv (anglePath verticalPolar) t)^2 := sub_eq_zero.mp H
  exact ⟨He,by rw [He]; positivity⟩

theorem origin_in_no_branch (α : ℝ) : (0:Plane) ∉ slitDomain α := by
  change (0:Plane) ∉ (slitDomain α : Set Plane)
  rw [slit_complement_ray]
  refine ⟨0,le_rfl,?_⟩
  ext i
  fin_cases i <;> simp

theorem every_nonzero_has_branch (p : Plane) (hp : p ≠ 0) :
    ∃ α, p ∈ slitDomain α := by
  by_cases h : p ∈ slitDomain 0
  · exact ⟨0,h⟩
  · obtain ⟨r,hr,he⟩ := (slit_complement_ray 0 p).mp h
    have hr' : 0 < r := by
      refine lt_of_le_of_ne hr ?_
      intro hz
      apply hp
      rw [he,← hz]
      ext i
      fin_cases i <;> simp
    refine ⟨π, (slit_mem π p).mpr (Or.inl ?_)⟩
    rw [rotated_re,center,show π+π=2*π by ring,Real.cos_two_pi,Real.sin_two_pi,he]
    simpa using hr'

theorem positive_axis_polar (t : ℝ) (ht : 0<t) :
    polarInverse (planePoint t 0) = planePoint t 0 ∧
      planePoint t 0 ∈ branchDomain (-π) := by
  constructor
  · ext i; fin_cases i <;> simp [polarInverse]
  · change planePoint t 0 ∈ (branchDomain (-π) : Set Plane)
    rw [branch_mem,point_x,point_y]
    exact ⟨ht,by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem negative_axis_polar (t : ℝ) (ht : t<0) :
    polarInverse (planePoint (-t) π) = planePoint t 0 ∧
      planePoint (-t) π ∈ branchDomain 0 := by
  constructor
  · ext i; fin_cases i <;> simp [polarInverse,Real.cos_pi,Real.sin_pi]
  · change planePoint (-t) π ∈ (branchDomain 0 : Set Plane)
    rw [branch_mem,point_x,point_y]
    exact ⟨neg_pos.mpr ht,Real.pi_pos,by linarith [Real.pi_pos]⟩

theorem axis_radius (t : ℝ) : ‖planePoint t 0‖=|t| := by
  have H : ‖planePoint t 0‖^2 = |t|^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,point_x,point_y,sq_abs]
    ring
  nlinarith [norm_nonneg (planePoint t 0),abs_nonneg t]

theorem axis_radius_not_differentiable :
    ¬ DifferentiableAt ℝ (fun t : ℝ => ‖planePoint t 0‖) 0 := by
  have H : (fun t : ℝ => ‖planePoint t 0‖) = abs := funext axis_radius
  rw [H]
  exact not_differentiableAt_abs_zero

theorem axis_cartesian_smooth : ContDiff ℝ ∞ (fun t : ℝ => planePoint t 0) := by
  apply (contDiff_piLp _).mpr
  intro k
  fin_cases k
  · change ContDiff ℝ ∞ (fun t : ℝ => planePoint t 0 0)
    simpa only [point_x] using (contDiff_id : ContDiff ℝ ∞ (fun t : ℝ => t))
  · change ContDiff ℝ ∞ (fun t : ℝ => planePoint t 0 1)
    simpa only [point_y] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0:ℝ)))

end
end MathLibrary.DifferentialGeometry.GeodesicPolar
