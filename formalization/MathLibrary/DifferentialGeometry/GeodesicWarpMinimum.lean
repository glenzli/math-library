import MathLibrary.DifferentialGeometry.GeodesicAngular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace MathLibrary.DifferentialGeometry.GeodesicWarpMinimum
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module MeasureTheory
open scoped Topology ContDiff BigOperators Interval
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.LineParallel
open MathLibrary.DifferentialGeometry.WarpedCoordinate
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicSpeed
open MathLibrary.DifferentialGeometry.GeodesicPlaneExamples

noncomputable section

instance wholeTimeNonempty : Nonempty ↥realTime := ⟨⟨0,by simp [realTime]⟩⟩
def fullStrip : Opens Plane := stripDomain realTime realTime
theorem fullStrip_mem (p : Plane) : p ∈ fullStrip := by simp [fullStrip,stripDomain,realTime]
instance fullStripNonempty : Nonempty ↥fullStrip := ⟨⟨0,fullStrip_mem 0⟩⟩
def bFun (u : ℝ) : ℝ := Real.sqrt (1+u^2)
theorem bFun_pos (u : ℝ) : 0<bFun u := Real.sqrt_pos.mpr (by positivity)
theorem bFun_sq (u : ℝ) : bFun u^2=1+u^2 := Real.sq_sqrt (by positivity)
theorem bFun_smooth : ContDiff ℝ ∞ bFun := by
  unfold bFun
  exact (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun u => by positivity)
theorem bFun_derivative (u : ℝ) : HasDerivAt bFun (u/bFun u) u := by
  have H₀ : HasDerivAt (fun x : ℝ => 1+x^2) (2*u) u := by
    have H := (hasDerivAt_const u (1:ℝ)).add ((hasDerivAt_id' u).pow 2)
    change HasDerivAt (fun x : ℝ => 1+x^2) _ u at H
    convert H using 1
    norm_num
  have H := H₀.sqrt (by positivity)
  change HasDerivAt bFun ((2*u)/(2*bFun u)) u at H
  convert H using 1
  field_simp [(bFun_pos u).ne']

def warpScalar : Scalar (realDomain realTime) :=
  ⟨fun p => bFun ((p:Line) 0), bFun_smooth.contMDiff.comp (xCoord _).contMDiff⟩
theorem warpScalar_pos (p : ↥(realDomain realTime)) : 0 < warpScalar p := bFun_pos _
def weightedMetric : Metric fullStrip := warpMetric (J := realTime) warpScalar warpScalar_pos

theorem warpScalar_derivative (p : ↥(realDomain realTime)) :
    partialD 0 warpScalar p = (p:Line) 0/bFun ((p:Line) 0) := by
  have H : chartFunction warpScalar =ᶠ[𝓝 (p:Line)] fun x : Line => bFun (x 0) := by
    filter_upwards [(realDomain realTime).isOpen.mem_nhds p.property] with x hx
    have ht : x ∈ (coordinates (realDomain realTime)).target := by rwa [coordinates_target]
    change bFun (((coordinates (realDomain realTime)).symm x : Line) 0) = _
    rw [← coordinates_apply ((coordinates (realDomain realTime)).symm x),(coordinates (realDomain realTime)).right_inv ht]
  change fderiv ℝ (chartFunction warpScalar) (p:Line) _ = _
  rw [H.fderiv_eq]
  have Hd := (bFun_derivative ((p:Line) 0)).hasFDerivAt.comp (p:Line)
    (EuclideanSpace.proj (0:Fin 1) : Line →L[ℝ] ℝ).hasFDerivAt
  change (fderiv ℝ (bFun ∘ (EuclideanSpace.proj (0:Fin 1) : Line →L[ℝ] ℝ)) (p:Line)) _ = _
  rw [Hd.fderiv,ContinuousLinearMap.comp_apply]
  simp

theorem lifted_b (q : ↥fullStrip) : B (J := realTime) warpScalar q = bFun ((q:Plane) 0) := by
  change bFun (lineHomeomorph (xLinear q)) = _
  rw [xLinear_real]

theorem lifted_b_deriv (q : ↥fullStrip) :
    B₁ (J := realTime) warpScalar q = (q:Plane) 0/bFun ((q:Plane) 0) := by
  change partialD 0 warpScalar (firstPoint (I:=realTime) (J:=realTime) q) = _
  rw [warpScalar_derivative]
  change lineHomeomorph (xLinear q)/bFun (lineHomeomorph (xLinear q)) = _
  rw [xLinear_real]

/-- The genuine weighted metric applied to actual tangent vectors. -/
theorem weighted_reading (q : ↥fullStrip) (v w : Tangent Plane q) :
    weightedMetric.bilinear q v w =
      stripDx 0 q v*stripDx 0 q w+(1+((q:Plane) 0)^2)*(stripDx 1 q v*stripDx 1 q w) := by
  change warpTensor (J := realTime) warpScalar q v w = _
  rw [warp_reading,lifted_b,bFun_sq]

/-- All actual Christoffel coefficients, with no omitted nonzero component. -/
theorem weighted_christoffel (q : ↥fullStrip) (k i j : Fin 2) :
    christoffel weightedMetric k i j q =
      if k=0 ∧ i=1 ∧ j=1 then -(q:Plane) 0
      else if k=1 ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) then
        (q:Plane) 0/(1+((q:Plane) 0)^2) else 0 := by
  change christoffel (warpMetric (J:=realTime) warpScalar warpScalar_pos) k i j q = _
  have H := congrArg (fun f : Scalar (stripDomain realTime realTime) => f q)
    (warp_christoffel (J:=realTime) warpScalar warpScalar_pos k i j)
  change christoffel (warpMetric (J:=realTime) warpScalar warpScalar_pos) k i j q = _ at H
  rw [H]
  split_ifs with h₁ h₂
  · change -(B (J:=realTime) warpScalar q*B₁ (J:=realTime) warpScalar q) = _
    rw [lifted_b,lifted_b_deriv]
    field_simp [(bFun_pos ((q:Plane) 0)).ne']
  · change B₁ (J:=realTime) warpScalar q * (B (J:=realTime) warpScalar q)⁻¹ = _
    rw [lifted_b,lifted_b_deriv,← bFun_sq]
    field_simp [(bFun_pos ((q:Plane) 0)).ne']
  · rfl

variable {I : Opens ℝ}
def uPath (γ : C1Curve fullStrip I) (t : ℝ) : ℝ := γ.x t 0
def vPath (γ : C1Curve fullStrip I) (t : ℝ) : ℝ := γ.x t 1

theorem uPath_smooth (γ : C1Curve fullStrip I) : ContDiffOn ℝ 1 (uPath γ) I :=
  (contDiffOn_piLp 2).mp γ.c1 0
theorem vPath_smooth (γ : C1Curve fullStrip I) : ContDiffOn ℝ 1 (vPath γ) I :=
  (contDiffOn_piLp 2).mp γ.c1 1
theorem vPath_smooth2 (γ : C2Curve fullStrip I) : ContDiffOn ℝ 2 (vPath γ.toC1Curve) I :=
  (contDiffOn_piLp 2).mp γ.c2 1

/-- Math Workspace anchor: h-b060729ef2ea8c85
The source's true two geodesic equations for the actual metric. -/
theorem weighted_equations (γ : C2Curve fullStrip I) :
    IsGeodesic weightedMetric γ ↔ ∀ t : ↥I,
      deriv (deriv (uPath γ.toC1Curve)) t-uPath γ.toC1Curve t*(deriv (vPath γ.toC1Curve) t)^2=0 ∧
      deriv (deriv (vPath γ.toC1Curve)) t+
        2*uPath γ.toC1Curve t/(1+(uPath γ.toC1Curve t)^2)*
          deriv (uPath γ.toC1Curve) t*deriv (vPath γ.toC1Curve) t=0 := by
  rw [geodesic_ordinary_equation]
  constructor
  · intro H t
    have H0 := H t 0
    have H1 := H t 1
    simp [Fin.sum_univ_two,weighted_christoffel,point] at H0 H1
    constructor
    · unfold uPath vPath
      linear_combination H0
    · unfold uPath vPath
      simp only [div_eq_mul_inv] at *
      linear_combination H1
  · intro H t k
    obtain ⟨H0,H1⟩ := H t
    fin_cases k
    · simp [Fin.sum_univ_two,weighted_christoffel,point]
      unfold uPath vPath at H0
      linear_combination H0
    · simp [Fin.sum_univ_two,weighted_christoffel,point]
      unfold uPath vPath at H1
      simp only [div_eq_mul_inv] at *
      linear_combination H1

theorem constant_u_derivative (γ : C2Curve fullStrip I) (u₀ : ℝ)
    (hu : ∀ t∈I, uPath γ.toC1Curve t=u₀) (t : ↥I) :
    deriv (uPath γ.toC1Curve) t=0 := by
  have h : uPath γ.toC1Curve =ᶠ[𝓝 (t:ℝ)] fun _=>u₀ := by
    filter_upwards [I.isOpen.mem_nhds t.property] with s hs
    exact hu s hs
  rw [h.deriv_eq,deriv_const]

theorem constant_u_second (γ : C2Curve fullStrip I) (u₀ : ℝ)
    (hu : ∀ t∈I, uPath γ.toC1Curve t=u₀) (t : ↥I) :
    deriv (deriv (uPath γ.toC1Curve)) t=0 := by
  have h : deriv (uPath γ.toC1Curve) =ᶠ[𝓝 (t:ℝ)] fun _=>(0:ℝ) := by
    filter_upwards [I.isOpen.mem_nhds t.property] with s hs
    exact constant_u_derivative γ u₀ hu ⟨s,hs⟩
  rw [h.deriv_eq,deriv_const]

theorem vertical_equations (γ : C2Curve fullStrip I) (u₀ : ℝ)
    (hu : ∀ t∈I, uPath γ.toC1Curve t=u₀) :
    IsGeodesic weightedMetric γ ↔ ∀ t : ↥I,
      u₀*(deriv (vPath γ.toC1Curve) t)^2=0 ∧
        deriv (deriv (vPath γ.toC1Curve)) t=0 := by
  rw [weighted_equations]
  constructor
  · intro H t
    have ⟨H0,H1⟩ := H t
    rw [hu t t.property,constant_u_second γ u₀ hu t,zero_sub,neg_eq_zero] at H0
    rw [constant_u_derivative γ u₀ hu t,mul_zero,zero_mul,add_zero] at H1
    exact ⟨H0,H1⟩
  · intro H t
    have ⟨H0,H1⟩ := H t
    rw [hu t t.property,constant_u_second γ u₀ hu t,constant_u_derivative γ u₀ hu t,
      H0,H1,sub_zero,mul_zero,zero_mul,add_zero]
    exact ⟨rfl,rfl⟩

private theorem v_hasDeriv (γ : C1Curve fullStrip I) (t : ↥I) :
    HasDerivAt (vPath γ) (deriv (vPath γ) t) t :=
  (((vPath_smooth γ).contDiffAt (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt
private theorem v_second_hasDeriv (γ : C2Curve fullStrip I) (t : ↥I) :
    HasDerivAt (deriv (vPath γ.toC1Curve)) (deriv (deriv (vPath γ.toC1Curve)) t) t :=
  ((((vPath_smooth2 γ).deriv_of_isOpen I.isOpen (show (1:WithTop ℕ∞)+1≤2 by norm_num)).contDiffAt
    (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt

theorem vertical_affine (γ : C2Curve fullStrip I) (u₀ : ℝ)
    (hu : ∀ t∈I, uPath γ.toC1Curve t=u₀) (hg : IsGeodesic weightedMetric γ)
    (hI : (I:Set ℝ).OrdConnected) (t₀ : ↥I) :
    ∀ t : ↥I, vPath γ.toC1Curve t =
      vPath γ.toC1Curve t₀ + deriv (vPath γ.toC1Curve) t₀*((t:ℝ)-t₀) := by
  obtain ⟨w,hw⟩ := I.isOpen.exists_is_const_of_deriv_eq_zero hI.isPreconnected
    (fun t ht => (v_second_hasDeriv γ ⟨t,ht⟩).differentiableAt.differentiableWithinAt)
    (fun t ht => ((vertical_equations γ u₀ hu).mp hg ⟨t,ht⟩).2)
  let F : ℝ→ℝ := fun t => vPath γ.toC1Curve t-w*t
  have HF (t : ↥I) : HasDerivAt F 0 t := by
    have H := (v_hasDeriv γ.toC1Curve t).sub ((hasDerivAt_const (t:ℝ) w).mul (hasDerivAt_id' (t:ℝ)))
    rw [hw t t.property] at H
    convert H using 1
    ring
  obtain ⟨d,hd⟩ := I.isOpen.exists_is_const_of_deriv_eq_zero hI.isPreconnected
    (fun t ht => (HF ⟨t,ht⟩).differentiableAt.differentiableWithinAt)
    (fun t ht => (HF ⟨t,ht⟩).deriv)
  intro t
  have H := (hd t t.property).trans (hd t₀ t₀.property).symm
  change vPath γ.toC1Curve t-w*t=vPath γ.toC1Curve t₀-w*t₀ at H
  rw [hw t₀ t₀.property]
  linarith

theorem nonconstant_vertical_only_zero (γ : C2Curve fullStrip I) (u₀ : ℝ)
    (hu : ∀ t∈I, uPath γ.toC1Curve t=u₀) (hg : IsGeodesic weightedMetric γ)
    (hI : (I:Set ℝ).OrdConnected)
    (hn : ∃ t s : ↥I, γ.x t ≠ γ.x s) : u₀=0 := by
  obtain ⟨t,s,hne⟩ := hn
  by_contra h
  have hz : deriv (vPath γ.toC1Curve) s=0 := by
    have H := ((vertical_equations γ u₀ hu).mp hg s).1
    have H' := (mul_eq_zero.mp H).resolve_left h
    exact eq_zero_of_pow_eq_zero H'
  have HV := vertical_affine γ u₀ hu hg hI s t
  rw [hz,zero_mul,add_zero] at HV
  apply hne
  ext i
  fin_cases i
  · exact (hu t t.property).trans (hu s s.property).symm
  · exact HV

def verticalLine (I : Opens ℝ) (u₀ v₀ w : ℝ) : C2Curve fullStrip I where
  x t := planePoint u₀ (v₀+w*t)
  maps := fun _ _ => fullStrip_mem _
  c1 := (planeCurve I _ _ contDiffOn_const (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn).c1
  c2 := (planeCurve I _ _ contDiffOn_const (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn).c2

theorem verticalLine_u (I : Opens ℝ) (u₀ v₀ w : ℝ) :
    uPath (verticalLine I u₀ v₀ w).toC1Curve = fun _=>u₀ := by
  funext t; simp [uPath,verticalLine]
theorem verticalLine_v (I : Opens ℝ) (u₀ v₀ w : ℝ) :
    vPath (verticalLine I u₀ v₀ w).toC1Curve = fun t=>v₀+w*t := by
  funext t; simp [vPath,verticalLine]
theorem verticalLine_v_deriv (I : Opens ℝ) (u₀ v₀ w : ℝ) :
    deriv (vPath (verticalLine I u₀ v₀ w).toC1Curve) = fun _=>w := by
  rw [verticalLine_v]
  funext t
  have H := ((hasDerivAt_const t v₀).add ((hasDerivAt_const t w).mul (hasDerivAt_id' t))).deriv
  change deriv (fun t : ℝ => v₀+w*t) t = _ at H
  rw [H]
  ring

theorem zero_vertical_geodesic (I : Opens ℝ) (v₀ w : ℝ) :
    IsGeodesic weightedMetric (verticalLine I 0 v₀ w) := by
  rw [vertical_equations _ 0 (fun t _=>congrFun (verticalLine_u I 0 v₀ w) t)]
  rw [verticalLine_v_deriv]
  intro t; simp

theorem nonconstant_vertical_iff (u₀ : ℝ) :
    (∃ γ : C2Curve fullStrip realTime, IsGeodesic weightedMetric γ ∧
      (∀ t∈realTime, uPath γ.toC1Curve t=u₀) ∧
      (∃ t s : ↥realTime, γ.x t≠γ.x s)) ↔ u₀=0 := by
  constructor
  · rintro ⟨γ,hg,hu,hn⟩
    exact nonconstant_vertical_only_zero γ u₀ hu hg (by change (univ:Set ℝ).OrdConnected; infer_instance) hn
  · intro h
    subst u₀
    refine ⟨verticalLine realTime 0 0 1,zero_vertical_geodesic _ _ _,fun t _=>congrFun (verticalLine_u _ _ _ _) t,?_⟩
    refine ⟨⟨0,by simp [realTime]⟩,⟨1,by simp [realTime]⟩,?_⟩
    intro he
    have H := congrArg (fun p : Plane => p 1) he
    simp [verticalLine] at H

/-- The true metric norm of an arbitrary actual C¹ competitor. -/
theorem weighted_speed_sq (γ : C1Curve fullStrip I) (t : ↥I) :
    speed weightedMetric γ t^2 =
      (deriv (uPath γ) t)^2+(1+uPath γ t^2)*(deriv (vPath γ) t)^2 := by
  rw [speed,Real.sq_sqrt (speedSquared_nonneg _ _ t),speedSquared_actual]
  let q := point γ t
  let v := curveVelocity γ t
  change warpTensor (J := realTime) warpScalar q v v = _
  rw [warp_reading,lifted_b,bFun_sq]
  have hk (k : Fin 2) : stripDx k q v = deriv (fun s => γ.x s k) t := by
    rw [stripDx_coord,dx_component]
    have H := velocity_reading γ t k
    rw [tangent_reading] at H
    exact H.trans (ordinary_velocity γ t k).symm
  rw [hk 0,hk 1]
  change deriv (uPath γ) t*deriv (uPath γ) t+
      (1+uPath γ t^2)*(deriv (vPath γ) t*deriv (vPath γ) t)=_
  ring

theorem speed_ge_abs_v (γ : C1Curve fullStrip I) (t : ↥I) :
    |deriv (vPath γ) t| ≤ speed weightedMetric γ t := by
  apply (sq_le_sq₀ (abs_nonneg _) (speed_nonneg _ _ _)).mp
  rw [sq_abs,weighted_speed_sq]
  nlinarith [sq_nonneg (deriv (uPath γ) t),sq_nonneg (uPath γ t*deriv (vPath γ) t)]

/-- For every actual C¹ path on a neighborhood of the source's closed
parameter interval, the length has the universal endpoint lower bound. -/
theorem weighted_length_lower (γ : C1Curve fullStrip I) {a b : ℝ}
    (hab : a≤b) (hI : Icc a b ⊆ (I : Set ℝ)) :
    |vPath γ b-vPath γ a| ≤ pathLength weightedMetric γ a b := by
  have hd := (vPath_smooth γ).deriv_of_isOpen I.isOpen (show (0:WithTop ℕ∞)+1≤1 by norm_num)
  have hdc : ContinuousOn (deriv (vPath γ)) (Icc a b) := hd.continuousOn.mono hI
  have hdi : IntervalIntegrable (deriv (vPath γ)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hdc
  have hai : IntervalIntegrable (fun t => |deriv (vPath γ) t|) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hdc.abs
  have hs := pathLength_integrable weightedMetric γ hab hI
  have H := intervalIntegral.integral_deriv_eq_sub
    (f:=vPath γ) (a:=a) (b:=b)
    (fun t ht => by rw [uIcc_of_le hab] at ht; exact (v_hasDeriv γ ⟨t,hI ht⟩).differentiableAt) hdi
  calc
    |vPath γ b-vPath γ a| = ‖∫ t in a..b, deriv (vPath γ) t‖ := by rw [H,Real.norm_eq_abs]
    _ ≤ ∫ t in a..b, |deriv (vPath γ) t| := by
      simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm (f:=deriv (vPath γ)) hab)
    _ ≤ pathLength weightedMetric γ a b := by
      unfold pathLength
      exact intervalIntegral.integral_mono_on hab hai hs (fun t ht => speed_ge_abs_v γ ⟨t,hI ht⟩)

theorem verticalLine_speed (v₀ w t : ℝ) :
    speed weightedMetric (verticalLine realTime 0 v₀ w).toC1Curve t=|w| := by
  have ht : t∈realTime := by simp [realTime]
  have H := weighted_speed_sq (verticalLine realTime 0 v₀ w).toC1Curve ⟨t,ht⟩
  change speed weightedMetric _ t^2 = _ at H
  rw [verticalLine_u,verticalLine_v_deriv] at H
  simp at H
  have h := speed_nonneg weightedMetric (verticalLine realTime 0 v₀ w).toC1Curve t
  have h' : speed weightedMetric (verticalLine realTime 0 v₀ w).toC1Curve t ^ 2 = |w|^2 := by rwa [sq_abs]
  exact le_antisymm ((sq_le_sq₀ h (abs_nonneg _)).mp h'.le) ((sq_le_sq₀ (abs_nonneg _) h).mp h'.ge)

/-- Actual uniform path joins the given endpoints and attains the lower
bound for every competitor, including identical endpoints. -/
theorem vertical_minimizes (v₀ v₁ : ℝ) :
    let δ := verticalLine realTime 0 v₀ (v₁-v₀)
    δ.x 0=planePoint 0 v₀ ∧ δ.x 1=planePoint 0 v₁ ∧
    IsGeodesic weightedMetric δ ∧
    pathLength weightedMetric δ.toC1Curve 0 1=|v₁-v₀| ∧
    ∀ (I : Opens ℝ) (γ : C1Curve fullStrip I) (a b : ℝ),
      a≤b → Icc a b⊆(I:Set ℝ) →
      γ.x a=planePoint 0 v₀ → γ.x b=planePoint 0 v₁ →
      pathLength weightedMetric δ.toC1Curve 0 1 ≤ pathLength weightedMetric γ a b := by
  let δ := verticalLine realTime 0 v₀ (v₁-v₀)
  have h0 : δ.x 0=planePoint 0 v₀ := by simp [δ,verticalLine]
  have h1 : δ.x 1=planePoint 0 v₁ := by simp [δ,verticalLine]
  have hlen : pathLength weightedMetric δ.toC1Curve 0 1=|v₁-v₀| := by
    rw [constant_speed_length weightedMetric δ.toC1Curve |v₁-v₀|
      (fun t _ =>verticalLine_speed v₀ (v₁-v₀) t) (by norm_num) (by simp [realTime])]
    ring
  refine ⟨h0,h1,zero_vertical_geodesic _ _ _,hlen,?_⟩
  intro J γ a b hab hj ha hb
  have H := weighted_length_lower γ hab hj
  have ha' : vPath γ a=v₀ := by rw [vPath,ha,point_y]
  have hb' : vPath γ b=v₁ := by rw [vPath,hb,point_y]
  rwa [ha',hb',← hlen] at H

end
end MathLibrary.DifferentialGeometry.GeodesicWarpMinimum
