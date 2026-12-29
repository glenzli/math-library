import MathLibrary.DifferentialGeometry.PuncturedDistance
import MathLibrary.DifferentialGeometry.CurvatureExamples
import MathLibrary.DifferentialGeometry.GeodesicODE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace MathLibrary.DifferentialGeometry.UpperHalfCompleteness
open Set Filter MeasureTheory Manifold Bundle Topology ChartedSpace IsManifold
open scoped Manifold Bundle ContDiff ENNReal Topology BigOperators Matrix
open MathLibrary.DifferentialGeometry.RiemannianDistance
open MathLibrary.DifferentialGeometry.MetricComparison
open MathLibrary.DifferentialGeometry.CotangentOneForms (Plane planeSingle)
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.GeodesicPlaneExamples (point_x point_y plane_hasDeriv)
open MathLibrary.DifferentialGeometry.CurvatureExamples (upperDomain upperWeight upperWeight_pos hyperMetric hyper_reading hyper_christoffel hyperVI positiveAxis)
open MathLibrary.DifferentialGeometry.WarpedCoordinate (stripDomain stripCoord stripDx stripDx_coord)
open MathLibrary.DifferentialGeometry.PuncturedDistance (plane_norm_sq norm_ge_x)
open MathLibrary.DifferentialGeometry.WarpedCylinderDistance (integral_derivWithin_closed)
open MathLibrary.DifferentialGeometry.CoordinateConnection (coordinates coordinates_mem coordinates_source coordinates_target coordinates_apply local_coordinates_source)
open MathLibrary.DifferentialGeometry.WarpedSectional (realAxis)
noncomputable section

abbrev HPlane := ↥upperDomain

def incl (p : HPlane) : Plane := p.val

def xPos (p : HPlane) : ℝ := (incl p) 0

def yPos (p : HPlane) : ℝ := (incl p) 1

theorem y_pos (p : HPlane) : 0<yPos p := p.property.2

theorem upper_mem (p : Plane) : p∈(upperDomain : Set Plane) ↔ 0<p 1 := by
  simp [upperDomain,stripDomain,realAxis,positiveAxis]

instance upperPreconnected : PreconnectedSpace HPlane := by
  apply isPreconnected_iff_preconnectedSpace.mp
  have HE : (upperDomain : Set Plane) = (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ) ⁻¹' Ioi (0:ℝ) := by
    ext p
    rw [upper_mem]
    rfl
  rw [HE]
  exact ((convex_Ioi (𝕜:=ℝ) (0:ℝ)).linear_preimage (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).toLinearMap).isPreconnected

theorem incl_smooth : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ incl := contMDiff_subtype_val

theorem x_smooth : ContMDiff (𝓘(ℝ,Plane)) 𝓘(ℝ) ∞ xPos :=
  (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).contDiff.contMDiff.comp incl_smooth

theorem y_smooth : ContMDiff (𝓘(ℝ,Plane)) 𝓘(ℝ) ∞ yPos :=
  (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).contDiff.contMDiff.comp incl_smooth

def logY (p : HPlane) : ℝ := Real.log (yPos p)

theorem logY_smooth : ContMDiff (𝓘(ℝ,Plane)) 𝓘(ℝ) ∞ logY := by
  intro p
  exact (Real.contDiffAt_log.mpr (y_pos p).ne').contMDiffAt.comp p (y_smooth.contMDiffAt)

theorem local_target (p : HPlane) : (chartAt Plane p).target = (upperDomain : Set Plane) := by
  change ((OpenPartialHomeomorph.refl Plane).subtypeRestr _).target = _
  rw [OpenPartialHomeomorph.subtypeRestr_def,OpenPartialHomeomorph.trans_target]
  change univ ∩ _ = _
  simp [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]

theorem local_inverse (p : HPlane) {z : Plane} (hz : z∈upperDomain) :
    incl ((chartAt Plane p).symm z) = z :=
  (chartAt Plane p).right_inv (by rwa [local_target])

def tangentPlane {p : HPlane} (v : TangentSpace (𝓘(ℝ,Plane)) p) : Plane := v

theorem incl_derivative (p : HPlane) (v : TangentSpace (𝓘(ℝ,Plane)) p) :
    mfderiv (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) incl p v = tangentPlane v := by
  unfold mfderiv
  rw [if_pos (incl_smooth.contMDiffAt.mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    Function.id_comp,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  have HE : (incl ∘ (extChartAt (𝓘(ℝ,Plane)) p).symm) =ᶠ[𝓝 (incl p)] id := by
    filter_upwards [upperDomain.isOpen.mem_nhds p.property] with z hz
    exact local_inverse p hz
  change fderiv ℝ (incl ∘ (extChartAt (𝓘(ℝ,Plane)) p).symm) (incl p) v = _
  rw [HE.fderiv_eq,fderiv_id]
  rfl

def baseDot : Plane →L[ℝ] Plane →L[ℝ] ℝ := innerSL ℝ

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 500000 in
/-- The actual smooth metric y⁻²(dx²+dy²) on the true upper half plane,
on the native tangent bundle and preserving its true fiber topology. -/
def nativeHyperSmooth : ContMDiffRiemannianMetric (𝓘(ℝ,Plane)) ∞ Plane
    (fun p : HPlane => TangentSpace (𝓘(ℝ,Plane)) p) where
  inner p := (upperWeight p) • baseDot
  symm p v w := by
    change upperWeight p * inner ℝ (tangentPlane v) (tangentPlane w) =
      upperWeight p * inner ℝ (tangentPlane w) (tangentPlane v)
    rw [real_inner_comm (tangentPlane v) (tangentPlane w)]
  pos p v hv := by
    change 0 < upperWeight p * inner ℝ (tangentPlane v) (tangentPlane v)
    exact mul_pos (upperWeight_pos p) (real_inner_self_pos.2 (show tangentPlane v≠0 from hv))
  isVonNBounded p := by
    change Bornology.IsVonNBounded ℝ {v : Plane | (yPos p)⁻¹^2 * inner ℝ v v<1}
    apply Bornology.IsVonNBounded.subset _ (NormedSpace.isVonNBounded_ball ℝ Plane (yPos p))
    intro v hv
    rw [Metric.mem_ball,dist_zero_right]
    change (yPos p)⁻¹^2 * inner ℝ v v<1 at hv
    rw [real_inner_self_eq_norm_sq,inv_pow,inv_mul_eq_div] at hv
    have H := (div_lt_iff₀ (sq_pos_of_pos (y_pos p))).mp hv
    nlinarith [norm_nonneg v,y_pos p]
  contMDiff := by
    intro p
    rw [contMDiffAt_section]
    letI : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
    letI : IsBoundedSMul ℝ (Plane →L[ℝ] Plane →L[ℝ] ℝ) := NormedSpace.toIsBoundedSMul
    have H : ContMDiffAt (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane →L[ℝ] Plane →L[ℝ] ℝ)) ∞
        (fun q : HPlane => upperWeight q • baseDot) p :=
      (upperWeight.contMDiff.smul (contMDiff_const (c := baseDot))).contMDiffAt
    convert H using 1
    funext q
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,Trivialization.linearMapAt_apply,
      local_coordinates_source]
    have HE : ((chartAt Plane q) ∘ (chartAt Plane p).symm) =ᶠ[𝓝 (incl q)] id := by
      filter_upwards [upperDomain.isOpen.mem_nhds q.property] with z hz
      exact local_inverse p hz
    have HF : fderiv ℝ ((chartAt Plane q) ∘ (chartAt Plane p).symm) (incl q) =
        fderiv ℝ id (incl q) := HE.fderiv_eq
    left
    change baseDot
      (fderiv ℝ ((chartAt Plane q) ∘ (chartAt Plane p).symm) (incl q) v)
      (fderiv ℝ ((chartAt Plane q) ∘ (chartAt Plane p).symm) (incl q) w) = _
    rw [HF,fderiv_id]
    rfl

def hyperData : MetricData Plane HPlane := nativeHyperSmooth.toContinuousRiemannianMetric

theorem hyper_inner (p : HPlane) (v w : TangentSpace (𝓘(ℝ,Plane)) p) :
    hyperData.inner p v w = inner ℝ (tangentPlane v) (tangentPlane w) / (yPos p)^2 := by
  change (yPos p)⁻¹^2*inner ℝ (tangentPlane v) (tangentPlane w)=_
  rw [inv_pow,inv_mul_eq_div]

def pathY (γ : ℝ → HPlane) := yPos ∘ γ
def pathX (γ : ℝ → HPlane) := xPos ∘ γ
def pathLog (γ : ℝ → HPlane) := logY ∘ γ
def pathVel (γ : ℝ → HPlane) (a b t : ℝ) : Plane := derivWithin (incl ∘ γ) (Icc a b) t

theorem ambient_smooth {γ : ℝ → HPlane} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) :
    ContDiffOn ℝ 1 (incl ∘ γ) (Icc a b) :=
  ((incl_smooth.of_le (by simp)).comp_contMDiffOn hγ).contDiffOn

theorem pathY_smooth {γ : ℝ → HPlane} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) : ContDiffOn ℝ 1 (pathY γ) (Icc a b) :=
  ((y_smooth.of_le (by simp)).comp_contMDiffOn hγ).contDiffOn

theorem pathX_smooth {γ : ℝ → HPlane} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) : ContDiffOn ℝ 1 (pathX γ) (Icc a b) :=
  ((x_smooth.of_le (by simp)).comp_contMDiffOn hγ).contDiffOn

theorem pathLog_smooth {γ : ℝ → HPlane} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) : ContDiffOn ℝ 1 (pathLog γ) (Icc a b) :=
  ((logY_smooth.of_le (by simp)).comp_contMDiffOn hγ).contDiffOn

theorem velocity_reading {γ : ℝ → HPlane} {a b t : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) (ht : t∈Icc a b) :
    tangentPlane (mfderivWithin 𝓘(ℝ) (𝓘(ℝ,Plane)) γ (Icc a b) t 1)=pathVel γ a b t := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc a b) t := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc hab t ht
  have H := mfderiv_comp_mfderivWithin t (incl_smooth.contMDiffAt.mdifferentiableAt (by simp))
    ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
  rw [mfderivWithin_eq_fderivWithin] at H
  have H' := congrArg (fun A : ℝ →L[ℝ] Plane => A 1) H
  dsimp only at H'
  rw [fderivWithin_derivWithin] at H'
  change pathVel γ a b t = mfderiv (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) incl (γ t)
    (mfderivWithin 𝓘(ℝ) (𝓘(ℝ,Plane)) γ (Icc a b) t 1) at H'
  rw [incl_derivative] at H'
  exact H'.symm

theorem true_speed {γ : ℝ → HPlane} {a b t : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) (ht : t∈Icc a b) :
    speedOf hyperData γ a b t = ‖pathVel γ a b t‖/yPos (γ t) := by
  rw [speed_read,hyper_inner,velocity_reading hab hγ ht,real_inner_self_eq_norm_sq,
    Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (y_pos _).le]

theorem pathX_deriv {γ : ℝ → HPlane} {a b t : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) (ht : t∈Icc a b) :
    derivWithin (pathX γ) (Icc a b) t=pathVel γ a b t 0 := by
  exact ((EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (((ambient_smooth hγ).differentiableOn one_ne_zero t ht).hasDerivWithinAt)).derivWithin
    (uniqueDiffOn_Icc hab t ht)

theorem pathY_deriv {γ : ℝ → HPlane} {a b t : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) (ht : t∈Icc a b) :
    derivWithin (pathY γ) (Icc a b) t=pathVel γ a b t 1 := by
  exact ((EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (((ambient_smooth hγ).differentiableOn one_ne_zero t ht).hasDerivWithinAt)).derivWithin
    (uniqueDiffOn_Icc hab t ht)

theorem pathLog_deriv {γ : ℝ → HPlane} {a b t : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) (ht : t∈Icc a b) :
    derivWithin (pathLog γ) (Icc a b) t=(pathVel γ a b t 1)/yPos (γ t) := by
  have H := (Real.hasDerivAt_log (y_pos (γ t)).ne').comp_hasDerivWithinAt t
    (((pathY_smooth hγ).differentiableOn one_ne_zero t ht).hasDerivWithinAt)
  change HasDerivWithinAt (pathLog γ) ((yPos (γ t))⁻¹ * derivWithin (pathY γ) (Icc a b) t) (Icc a b) t at H
  rw [H.derivWithin (uniqueDiffOn_Icc hab t ht),pathY_deriv hab hγ ht,div_eq_mul_inv,mul_comm]

theorem abs_component_le_norm (v : Plane) (i : Fin 2) : |v i|≤‖v‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs,plane_norm_sq]
  fin_cases i
  · change (v 0)^2 ≤ (v 0)^2+(v 1)^2
    nlinarith [sq_nonneg (v 1)]
  · change (v 1)^2 ≤ (v 0)^2+(v 1)^2
    nlinarith [sq_nonneg (v 0)]

theorem speed_ge_log {γ : ℝ → HPlane} {a b t : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) (ht : t∈Icc a b) :
    |derivWithin (pathLog γ) (Icc a b) t|≤speedOf hyperData γ a b t := by
  rw [pathLog_deriv hab hγ ht,true_speed hab hγ ht,abs_div,abs_of_pos (y_pos _)]
  exact div_le_div_of_nonneg_right (abs_component_le_norm _ _) (y_pos _).le

theorem log_length_lower {γ : ℝ → HPlane} {a b : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) :
    |logY (γ b)-logY (γ a)|≤lengthOf hyperData γ a b := by
  change |pathLog γ b-pathLog γ a|≤∫ t in Icc a b, speedOf hyperData γ a b t
  rw [← integral_derivWithin_closed hab (pathLog_smooth hγ),← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply setIntegral_mono_on
    (((pathLog_smooth hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm.integrableOn_compact isCompact_Icc)
    ((speedOf_continuous hyperData hab hγ).integrableOn_compact isCompact_Icc) measurableSet_Icc
  intro t ht
  rw [Real.norm_eq_abs]
  exact speed_ge_log hab hγ ht

theorem log_finite_lower {γ : ℝ → HPlane} {a b : ℝ} (P : FinitePieces (E:=Plane) γ a b) :
    |logY (γ b)-logY (γ a)|≤finiteOf hyperData P := by
  induction P with
  | nil => simp [finiteOf,finiteLength]
  | @cons a b d hab hγ tail ih =>
      change _ ≤ lengthOf hyperData γ a b+finiteOf hyperData tail
      calc
        _ = |(logY (γ b)-logY (γ a))+(logY (γ d)-logY (γ b))| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (log_length_lower hab hγ) ih)

/-- Math Workspace anchor: h-1570bb766024a8db -/
theorem distance_ge_log (p q : HPlane) :
    |logY q-logY p|≤distanceOf hyperData p q := by
  rw [distanceOf_lengthInf]
  apply le_csInf (@lengthSet_nonempty Plane HPlane _ _ _ _ _ (bundleOf hyperData) (continuousBundleOf hyperData) _ _ _ p q)
  rintro L ⟨γ,a,b,P,hp,hq,rfl⟩
  simpa [hp,hq] using log_finite_lower P

/-- Actual chart inverse lifting paths staying in the upper half plane. -/
def liftUpper (f : ℝ → Plane) (t : ℝ) : HPlane := (coordinates upperDomain).symm (f t)

theorem lift_read {f : ℝ → Plane} {t : ℝ} (h : 0<f t 1) :
    incl (liftUpper f t)=f t :=
  (coordinates upperDomain).right_inv (by rw [coordinates_target,upper_mem]; exact h)

theorem lift_smooth {f : ℝ → Plane} {a b : ℝ} (h : ∀ t∈Icc a b,0<f t 1)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 (liftUpper f) (Icc a b) :=
  ((contMDiffOn_symm_of_mem_maximalAtlas (show coordinates upperDomain∈maximalAtlas (𝓘(ℝ,Plane)) ∞ HPlane from coordinates_mem)).of_le (by simp)).comp
    hf.contMDiffOn (fun t ht => by change f t∈(coordinates upperDomain).target; rw [coordinates_target,upper_mem]; exact h t ht)

def verticalRaw (p q : HPlane) (t : ℝ) : Plane :=
  planePoint (xPos p) (Real.exp (logY p+t*(logY q-logY p)))

theorem verticalRaw_smooth (p q : HPlane) : ContDiff ℝ ∞ (verticalRaw p q) := by
  unfold verticalRaw planePoint
  fun_prop

theorem verticalRaw_positive (p q : HPlane) (t : ℝ) : 0<verticalRaw p q t 1 := by
  rw [verticalRaw,point_y]
  positivity

def verticalCurve (p q : HPlane) : ℝ → HPlane := liftUpper (verticalRaw p q)

theorem vertical_read (p q : HPlane) (t : ℝ) : incl (verticalCurve p q t)=verticalRaw p q t :=
  lift_read (verticalRaw_positive p q t)

theorem vertical_smooth (p q : HPlane) : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1
    (verticalCurve p q) (Icc (0:ℝ) 1) :=
  lift_smooth (fun t _ => verticalRaw_positive p q t) ((verticalRaw_smooth p q).of_le (by simp)).contDiffOn

theorem vertical_endpoints (p q : HPlane) (hx : xPos p=xPos q) :
    verticalCurve p q 0=p ∧ verticalCurve p q 1=q := by
  constructor <;> apply Subtype.ext
  · change incl (verticalCurve p q 0)=incl p
    rw [vertical_read]
    ext i
    fin_cases i
    · exact point_x _ _
    · change (verticalRaw p q 0) 1=yPos p
      rw [verticalRaw,point_y,zero_mul,add_zero,logY,Real.exp_log (y_pos p)]
  · change incl (verticalCurve p q 1)=incl q
    rw [vertical_read]
    ext i
    fin_cases i
    · exact (point_x _ _).trans hx
    · change (verticalRaw p q 1) 1=yPos q
      rw [verticalRaw,point_y,one_mul,show logY p+(logY q-logY p)=logY q by ring,
        logY,Real.exp_log (y_pos q)]

theorem vertical_deriv (p q : HPlane) (t : ℝ) :
    HasDerivAt (verticalRaw p q)
      (planePoint 0 (Real.exp (logY p+t*(logY q-logY p))*(logY q-logY p))) t := by
  have H := (Real.hasDerivAt_exp (logY p+t*(logY q-logY p))).comp t
    ((hasDerivAt_const t (logY p)).add ((hasDerivAt_id t).mul_const (logY q-logY p)))
  exact plane_hasDeriv (hasDerivAt_const t (xPos p)) (by simpa using H)

theorem norm_vertical (v : ℝ) : ‖planePoint 0 v‖=|v| := by
  have H := plane_norm_sq (planePoint 0 v)
  rw [point_x,point_y,zero_pow (by decide : (2:ℕ)≠0),zero_add] at H
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (H.trans (sq_abs v).symm)

theorem vertical_length (p q : HPlane) :
    lengthOf hyperData (verticalCurve p q) 0 1 = |logY q-logY p| := by
  have HE : incl ∘ verticalCurve p q=verticalRaw p q := funext (vertical_read p q)
  have HH : EqOn (speedOf hyperData (verticalCurve p q) 0 1)
      (fun _=>|logY q-logY p|) (Icc (0:ℝ) 1) := by
    intro t ht
    rw [true_speed zero_lt_one (vertical_smooth p q) ht,pathVel,HE,
      (vertical_deriv p q t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht),norm_vertical,abs_mul]
    have hp : 0<Real.exp (logY p+t*(logY q-logY p)) := Real.exp_pos _
    rw [abs_of_pos hp]
    change _ / incl (verticalCurve p q t) 1 = _
    rw [vertical_read,verticalRaw,point_y,mul_comm]
    exact mul_div_cancel_right₀ _ hp.ne'
  change (∫ t in Icc (0:ℝ) 1, speedOf hyperData (verticalCurve p q) 0 1 t)=_
  rw [setIntegral_congr_fun measurableSet_Icc HH,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simp

theorem vertical_distance (p q : HPlane) (hx : xPos p=xPos q) :
    distanceOf hyperData p q=|logY q-logY p| := by
  apply le_antisymm _ (distance_ge_log p q)
  rw [distanceOf_lengthInf]
  have hm : |logY q-logY p|∈lengthsOf hyperData p q := by
    refine ⟨verticalCurve p q,0,1,.cons zero_lt_one (vertical_smooth p q) (.nil 1),
      (vertical_endpoints p q hx).1,(vertical_endpoints p q hx).2,?_⟩
    change lengthOf hyperData (verticalCurve p q) 0 1+0=_
    rw [add_zero,vertical_length]
  exact csInf_le (@lengthSet_bddBelow Plane HPlane _ _ _ _ (bundleOf hyperData) p q) hm


/-- Math Workspace anchor: h-1570bb766024a8db -/
theorem vertical_distance_ratio (p q : HPlane) (hx : xPos p=xPos q) :
    distanceOf hyperData p q=|Real.log (yPos q/yPos p)| := by
  rw [vertical_distance p q hx,Real.log_div (y_pos q).ne' (y_pos p).ne']
  rfl

section Compactness
/-- The actual distance is approximated by a genuine closed C¹ path (the
one-piece competitors suffice, as proved in the existing distance module). -/
theorem exists_short_piece (p q : HPlane) {R : ℝ} (hR : distanceOf hyperData p q<R) :
    ∃ γ : ℝ → HPlane, γ 0=p ∧ γ 1=q ∧ ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc 0 1) ∧
      lengthOf hyperData γ 0 1<R := by
  letI := bundleOf hyperData
  letI := continuousBundleOf hyperData
  change (riemannianEDist (𝓘(ℝ,Plane)) p q).toReal < R at hR
  have hfin := riemannianEDist_finite (E:=Plane) p q
  have hpos : 0<R := ENNReal.toReal_nonneg.trans_lt hR
  have hlt : riemannianEDist (𝓘(ℝ,Plane)) p q < ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal hfin,ENNReal.ofReal_lt_ofReal_iff hpos]
    exact hR
  obtain ⟨γ,hp,hq,hγ,hL⟩ := exists_lt_of_riemannianEDist_lt hlt
  refine ⟨γ,hp,hq,hγ,?_⟩
  rw [← closedLength_extended zero_lt_one hγ,ENNReal.ofReal_lt_ofReal_iff hpos] at hL
  exact hL

theorem prefix_distance_le {γ : ℝ → HPlane}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc 0 1))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    distanceOf hyperData (γ 0) (γ t)≤lengthOf hyperData γ 0 1 := by
  letI := bundleOf hyperData
  letI := continuousBundleOf hyperData
  have HH := riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) rfl rfl ht.1
  have Hpref : pathELength (𝓘(ℝ,Plane)) γ 0 t ≤ pathELength (𝓘(ℝ,Plane)) γ 0 1 := by
    rw [← pathELength_add (γ:=γ) ht.1 ht.2]
    exact le_self_add
  have H := HH.trans Hpref
  rw [← closedLength_extended zero_lt_one hγ] at H
  change (riemannianEDist (𝓘(ℝ,Plane)) (γ 0) (γ t)).toReal ≤ lengthOf hyperData γ 0 1
  simpa [ENNReal.toReal_ofReal (closedLength_nonneg (E:=Plane) γ 0 1)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top H

/-- Every leading segment has log-height change bounded by the length
of the full path. This uses the true prefix path length, not a geodesic. -/
theorem path_height_bound {γ : ℝ → HPlane}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc 0 1)) {B : ℝ}
    (hL : lengthOf hyperData γ 0 1≤B) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    yPos (γ 0)*Real.exp (-B) ≤ yPos (γ t) ∧ yPos (γ t)≤yPos (γ 0)*Real.exp B := by
  have H := (distance_ge_log (γ 0) (γ t)).trans ((prefix_distance_le hγ ht).trans hL)
  obtain ⟨Hlo,Hhi⟩ := abs_le.mp H
  have HL : logY (γ 0)-B≤logY (γ t) := by linarith
  have HU : logY (γ t)≤logY (γ 0)+B := by linarith
  constructor
  · have HH := (Real.le_log_iff_exp_le (y_pos (γ t))).mp HL
    rw [logY,Real.exp_sub,Real.exp_log (y_pos (γ 0)),div_eq_mul_inv,← Real.exp_neg] at HH
    exact HH
  · have HH := (Real.log_le_iff_le_exp (y_pos (γ t))).mp HU
    rw [logY,Real.exp_add,Real.exp_log (y_pos (γ 0))] at HH
    exact HH

theorem horizontal_bound {γ : ℝ → HPlane} {a b : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) {K : ℝ}
    (hK : ∀ t∈Icc a b, yPos (γ t)≤K) :
    |xPos (γ b)-xPos (γ a)|≤K*lengthOf hyperData γ a b := by
  change |pathX γ b-pathX γ a|≤K*(∫ t in Icc a b, speedOf hyperData γ a b t)
  rw [← integral_derivWithin_closed hab (pathX_smooth hγ),← Real.norm_eq_abs,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply setIntegral_mono_on
    (((pathX_smooth hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm.integrableOn_compact isCompact_Icc)
    (((speedOf_continuous hyperData hab hγ).integrableOn_compact isCompact_Icc).const_mul _) measurableSet_Icc
  intro t ht
  rw [Real.norm_eq_abs,pathX_deriv hab hγ ht,true_speed hab hγ ht]
  calc
    _ ≤ ‖pathVel γ a b t‖ := abs_component_le_norm _ _
    _ = yPos (γ t)*(‖pathVel γ a b t‖/yPos (γ t)) := by field_simp [(y_pos (γ t)).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (hK t ht) (div_nonneg (norm_nonneg _) (y_pos _).le)

def heightLower (p : HPlane) (R : ℝ) : ℝ := yPos p*Real.exp (-(R+1))
def heightUpper (p : HPlane) (R : ℝ) : ℝ := yPos p*Real.exp (R+1)
def horizontalExtent (p : HPlane) (R : ℝ) : ℝ := heightUpper p R*(R+1)

theorem heightLower_pos (p : HPlane) (R : ℝ) : 0<heightLower p R :=
  mul_pos (y_pos _) (Real.exp_pos _)

/-- Math Workspace anchor: h-1570bb766024a8db
 The exact rectangle bounds from the paired exposition, for the
actual intrinsic distance ball. -/
theorem distance_ball_bounds (p q : HPlane) {R : ℝ} (hR : distanceOf hyperData p q≤R) :
    heightLower p R≤yPos q ∧ yPos q≤heightUpper p R ∧
    |xPos q-xPos p|≤horizontalExtent p R := by
  obtain ⟨γ,hp,hq,hγ,hL⟩ := exists_short_piece p q (show distanceOf hyperData p q<R+1 by linarith)
  have hy (t : ℝ) (ht : t∈Icc (0:ℝ) 1) := path_height_bound hγ hL.le ht
  have hyEnd := hy 1 (by simp)
  rw [hp,hq] at hyEnd
  refine ⟨hyEnd.1,hyEnd.2,?_⟩
  have H := horizontal_bound zero_lt_one hγ
    (fun t ht => by simpa [heightUpper,hp] using (hy t ht).2)
  rw [hp,hq] at H
  exact H.trans (mul_le_mul_of_nonneg_left hL.le (mul_nonneg (y_pos p).le (Real.exp_pos _).le))

def rectangle (p : HPlane) (R : ℝ) : Set (ℝ×ℝ) :=
  Icc (xPos p-horizontalExtent p R) (xPos p+horizontalExtent p R) ×ˢ
    Icc (heightLower p R) (heightUpper p R)

def rectMap (z : ℝ×ℝ) : HPlane := (coordinates upperDomain).symm (planePoint z.1 z.2)

theorem rectMap_smoothOn (p : HPlane) (R : ℝ) :
    ContinuousOn rectMap (rectangle p R) := by
  have HC : Continuous (fun z : ℝ×ℝ => planePoint z.1 z.2) := by
    unfold planePoint
    fun_prop
  have H := (coordinates upperDomain).continuousOn_symm
  exact H.comp HC.continuousOn (fun z hz => by
    change planePoint z.1 z.2∈(coordinates upperDomain).target
    rw [coordinates_target,upper_mem,point_y]
    exact (heightLower_pos p R).trans_le hz.2.1)

theorem rectangle_compact (p : HPlane) (R : ℝ) :
    IsCompact (rectMap '' rectangle p R) :=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (rectMap_smoothOn p R)

theorem bounded_ball_subset (p q : HPlane) {R : ℝ} (hR : distanceOf hyperData p q≤R) :
    q∈rectMap '' rectangle p R := by
  obtain ⟨hlo,hhi,hx⟩ := distance_ball_bounds p q hR
  refine ⟨(xPos q,yPos q),?_,?_⟩
  · change xPos q∈Icc _ _ ∧ yPos q∈Icc _ _
    have H := abs_le.mp hx
    exact ⟨⟨by linarith [H.1],by linarith [H.2]⟩,⟨hlo,hhi⟩⟩
  · apply Subtype.ext
    change incl ((coordinates upperDomain).symm (planePoint (xPos q) (yPos q))) = incl q
    have HH : planePoint (xPos q) (yPos q)=incl q := by
      ext i
      fin_cases i
      · exact point_x _ _
      · exact point_y _ _
    rw [HH]
    exact (coordinates upperDomain).left_inv (coordinates_source q) |> congrArg incl

/-- Math Workspace anchor: h-1570bb766024a8db
 Actual closed distance balls are compact in the original topology,
which equals the topology of the constructed true metric. -/
theorem upper_closedBall_compact (p : HPlane) (R : ℝ) :
    @IsCompact HPlane (metricOf hyperData).toUniformSpace.toTopologicalSpace
      (@Metric.closedBall HPlane (metricOf hyperData).toPseudoMetricSpace p R) := by
  have Hc : @IsCompact HPlane (metricOf hyperData).toUniformSpace.toTopologicalSpace
      (rectMap '' rectangle p R) := rectangle_compact p R
  apply Hc.of_isClosed_subset (@Metric.isClosed_closedBall HPlane (metricOf hyperData).toPseudoMetricSpace p R)
  intro q hq
  exact bounded_ball_subset p q (by
    change @dist HPlane (metricOf hyperData).toDist q p≤R at hq
    change @dist HPlane (metricOf hyperData).toDist p q≤R
    rw [@dist_comm HPlane (metricOf hyperData).toPseudoMetricSpace p q]; exact hq)

/-- Math Workspace anchor: h-1570bb766024a8db -/
theorem upper_closed_bounded_compact {S : Set HPlane} (hS : IsClosed S)
    (hb : ∃ p : HPlane, ∃ R : ℝ, ∀ q∈S, distanceOf hyperData p q≤R) :
    IsCompact S := by
  obtain ⟨p,R,hp⟩ := hb
  apply (upper_closedBall_compact p R).of_isClosed_subset hS
  intro q hq
  change @dist HPlane (metricOf hyperData).toDist q p≤R
  rw [@dist_comm HPlane (metricOf hyperData).toPseudoMetricSpace q p]
  exact hp q hq

theorem upper_proper : @ProperSpace HPlane (metricOf hyperData).toPseudoMetricSpace :=
  @ProperSpace.mk HPlane (metricOf hyperData).toPseudoMetricSpace upper_closedBall_compact

/-- Math Workspace anchor: h-1570bb766024a8db -/
theorem upper_distance_complete : @CompleteSpace HPlane (metricOf hyperData).toUniformSpace :=
  @complete_of_proper HPlane (metricOf hyperData).toPseudoMetricSpace upper_proper

end Compactness

section Geodesics
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicODE
open MathLibrary.DifferentialGeometry.CurvatureExamples (hyperV)

/-- The source tangent quotient and actual native tangent metric are
identified using the real coordinate derivative, not merely isomorphic
abstract inner product spaces. -/
theorem native_stripDx (p : HPlane) (v : Tangent Plane p) (i : Fin 2) :
    stripDx i p v = tangentPlane (nativeTangentEquiv p v) i := by
  have H := localDf_coordinate ((stripCoord i : Scalar upperDomain).contMDiff p)
    (chart_mem_maximalAtlas p) (mem_chart_source Plane p) v
  have HE : ((stripCoord i : Scalar upperDomain) ∘ (chartAt Plane p).symm) =ᶠ[𝓝 (incl p)]
      (fun z : Plane => z i) := by
    filter_upwards [upperDomain.isOpen.mem_nhds p.property] with z hz
    exact congrArg (fun q : Plane => q i) (local_inverse p hz)
  change stripDx i p v = fderiv ℝ ((stripCoord i : Scalar upperDomain) ∘ (chartAt Plane p).symm)
    (incl p) (coordinateLinearEquiv (chart_mem_maximalAtlas p) (mem_chart_source Plane p) v) at H
  rw [HE.fderiv_eq] at H
  change stripDx i p v = fderiv ℝ (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) (incl p) _ at H
  rw [ContinuousLinearMap.fderiv] at H
  exact H

/-- Math Workspace anchor: h-1570bb766024a8db -/
theorem metric_agreement (p : HPlane) (v w : Tangent Plane p) :
    hyperMetric.bilinear p v w = hyperData.inner p (nativeTangentEquiv p v) (nativeTangentEquiv p w) := by
  rw [hyper_reading,hyper_inner,native_stripDx,native_stripDx,native_stripDx,native_stripDx,
    PiLp.inner_apply,Fin.sum_univ_two]
  congr 1
  change _ = tangentPlane (nativeTangentEquiv p w) 0*tangentPlane (nativeTangentEquiv p v) 0+
    tangentPlane (nativeTangentEquiv p w) 1*tangentPlane (nativeTangentEquiv p v) 1
  ring

/-- a,b are the initial Cartesian components divided by initial height.
Their norm is the actual initial hyperbolic speed. -/
def rate (a b : ℝ) : ℝ := Real.sqrt (a^2+b^2)

theorem rate_sq (a b : ℝ) : rate a b ^ 2=a^2+b^2 :=
  Real.sq_sqrt (by positivity)

theorem rate_nonneg (a b : ℝ) : 0≤rate a b := Real.sqrt_nonneg _

theorem rate_zero (a b : ℝ) (h : rate a b=0) : a=0 ∧ b=0 := by
  have H := rate_sq a b
  rw [h,zero_pow (by decide : (2:ℕ)≠0)] at H
  constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]

def denom (a b t : ℝ) : ℝ :=
  Real.cosh (rate a b*t)-(b/rate a b)*Real.sinh (rate a b*t)

def denomD (a b t : ℝ) : ℝ :=
  rate a b*Real.sinh (rate a b*t)-b*Real.cosh (rate a b*t)

theorem denom_pos {a b : ℝ} (hc : 0<rate a b) (t : ℝ) : 0<denom a b t := by
  have Hs : |Real.sinh (rate a b*t)|<Real.cosh (rate a b*t) := by
    apply (sq_lt_sq₀ (abs_nonneg _) (Real.cosh_pos _).le).mp
    rw [sq_abs]
    linarith [Real.cosh_sq_sub_sinh_sq (rate a b*t)]
  have Hb : |b|≤rate a b := by
    apply (sq_le_sq₀ (abs_nonneg _) (rate_nonneg a b)).mp
    rw [sq_abs,rate_sq]
    nlinarith [sq_nonneg a]
  have Hbc : |b/rate a b|≤1 := by
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
    exact Hb
  have Hm : (b/rate a b)*Real.sinh (rate a b*t)≤|Real.sinh (rate a b*t)| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right Hbc (abs_nonneg _)).trans_eq (one_mul _)
  unfold denom
  linarith

theorem denom_smooth (a b : ℝ) : ContDiff ℝ ∞ (denom a b) := by
  unfold denom
  fun_prop

theorem denomD_smooth (a b : ℝ) : ContDiff ℝ ∞ (denomD a b) := by
  unfold denomD
  fun_prop

theorem denom_hasDeriv {a b : ℝ} (hc : 0<rate a b) (t : ℝ) :
    HasDerivAt (denom a b) (denomD a b t) t := by
  have HC := (Real.hasDerivAt_cosh (rate a b*t)).comp t ((hasDerivAt_id t).const_mul (rate a b))
  have HS := (Real.hasDerivAt_sinh (rate a b*t)).comp t ((hasDerivAt_id t).const_mul (rate a b))
  have H := HC.sub (HS.const_mul (b/rate a b))
  convert H using 1
  unfold denomD
  field_simp [hc.ne']

theorem denomD_hasDeriv {a b : ℝ} (hc : 0<rate a b) (t : ℝ) :
    HasDerivAt (denomD a b) (rate a b ^ 2 * denom a b t) t := by
  have HC := (Real.hasDerivAt_cosh (rate a b*t)).comp t ((hasDerivAt_id t).const_mul (rate a b))
  have HS := (Real.hasDerivAt_sinh (rate a b*t)).comp t ((hasDerivAt_id t).const_mul (rate a b))
  have H := (HS.const_mul (rate a b)).sub (HC.const_mul b)
  convert H using 1
  unfold denom
  field_simp [hc.ne']

theorem denom_wronskian {a b : ℝ} (hc : 0<rate a b) (t : ℝ) :
    rate a b*Real.cosh (rate a b*t)*denom a b t-
      Real.sinh (rate a b*t)*denomD a b t=rate a b := by
  calc
    _ = rate a b*(Real.cosh (rate a b*t)^2-Real.sinh (rate a b*t)^2) := by
      unfold denom denomD
      field_simp [hc.ne']
      ring
    _ = _ := by rw [Real.cosh_sq_sub_sinh_sq,mul_one]

theorem denom_energy {a b : ℝ} (hc : 0<rate a b) (t : ℝ) :
    denomD a b t ^ 2-rate a b ^ 2*denom a b t ^ 2= -a^2 := by
  calc
    _ = (b^2-rate a b ^ 2)*(Real.cosh (rate a b*t)^2-Real.sinh (rate a b*t)^2) := by
      unfold denom denomD
      field_simp [hc.ne']
      ring
    _ = _ := by rw [Real.cosh_sq_sub_sinh_sq,mul_one,rate_sq]; ring

theorem denom_zero (a b : ℝ) : denom a b 0=1 := by simp [denom]
theorem denomD_zero (a b : ℝ) : denomD a b 0= -b := by simp [denomD]

/-- Explicit genuine upper-half-plane geodesic, using the actual
hyperbolic functions in Cartesian coordinates. -/
def geoX (p : HPlane) (a b t : ℝ) : ℝ :=
  xPos p+(yPos p*a/rate a b)*(Real.sinh (rate a b*t)/denom a b t)

def geoY (p : HPlane) (a b t : ℝ) : ℝ := yPos p/denom a b t

def geoVX (p : HPlane) (a b t : ℝ) : ℝ := yPos p*a/(denom a b t)^2

def geoVY (p : HPlane) (a b t : ℝ) : ℝ := -(yPos p*denomD a b t)/(denom a b t)^2

theorem geoY_pos (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t : ℝ) :
    0<geoY p a b t := div_pos (y_pos p) (denom_pos hc t)

theorem geoX_smooth (p : HPlane) {a b : ℝ} (hc : 0<rate a b) :
    ContDiff ℝ ∞ (geoX p a b) := by
  unfold geoX
  have H : ContDiff ℝ ∞ (fun t : ℝ => Real.sinh (rate a b*t)) := by fun_prop
  exact contDiff_const.add (contDiff_const.mul (H.div (denom_smooth a b) (fun t => (denom_pos hc t).ne')))

theorem geoY_smooth (p : HPlane) {a b : ℝ} (hc : 0<rate a b) :
    ContDiff ℝ ∞ (geoY p a b) :=
  contDiff_const.div (denom_smooth a b) (fun t => (denom_pos hc t).ne')

theorem geoX_hasDeriv (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t : ℝ) :
    HasDerivAt (geoX p a b) (geoVX p a b t) t := by
  have HS := (Real.hasDerivAt_sinh (rate a b*t)).comp t ((hasDerivAt_id t).const_mul (rate a b))
  have H := (hasDerivAt_const t (xPos p)).add
    ((HS.div (denom_hasDeriv hc t) (denom_pos hc t).ne').const_mul (yPos p*a/rate a b))
  convert H using 1
  simp only [Function.comp_apply,mul_one,zero_add]
  unfold geoVX
  rw [mul_comm (Real.cosh (rate a b*t)) (rate a b),denom_wronskian hc]
  field_simp [hc.ne',(denom_pos hc t).ne']

theorem geoY_hasDeriv (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t : ℝ) :
    HasDerivAt (geoY p a b) (geoVY p a b t) t := by
  have H := (hasDerivAt_const t (yPos p)).div (denom_hasDeriv hc t) (denom_pos hc t).ne'
  convert H using 1
  unfold geoVY
  ring

theorem geoVX_hasDeriv (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t : ℝ) :
    HasDerivAt (geoVX p a b) (-2*yPos p*a*denomD a b t/(denom a b t)^3) t := by
  have H := (hasDerivAt_const t (yPos p*a)).div ((denom_hasDeriv hc t).pow 2)
    (pow_ne_zero _ (denom_pos hc t).ne')
  convert H using 1
  simp only [Pi.pow_apply,Nat.cast_ofNat,show (2-1:ℕ)=1 by decide,pow_one]
  field_simp [(denom_pos hc t).ne']
  ring

theorem geoVY_hasDeriv (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t : ℝ) :
    HasDerivAt (geoVY p a b)
      (-yPos p*rate a b ^ 2/(denom a b t)+2*yPos p*(denomD a b t)^2/(denom a b t)^3) t := by
  have H := ((denomD_hasDeriv hc t).const_mul (yPos p)).neg.div ((denom_hasDeriv hc t).pow 2)
    (pow_ne_zero _ (denom_pos hc t).ne')
  convert H using 1
  simp only [Pi.pow_apply,Pi.neg_apply,Nat.cast_ofNat,show (2-1:ℕ)=1 by decide,pow_one]
  field_simp [(denom_pos hc t).ne']
  ring

theorem geoX_accel (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t : ℝ) :
    -2*yPos p*a*denomD a b t/(denom a b t)^3 =
      2*geoVX p a b t*geoVY p a b t/geoY p a b t := by
  unfold geoVX geoVY geoY
  field_simp [(denom_pos hc t).ne',(y_pos p).ne']

theorem geoY_accel (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t : ℝ) :
    -yPos p*rate a b ^ 2/(denom a b t)+2*yPos p*(denomD a b t)^2/(denom a b t)^3 =
      ((geoVY p a b t)^2-(geoVX p a b t)^2)/geoY p a b t := by
  have H := denom_energy hc t
  unfold geoVX geoVY geoY
  field_simp [(denom_pos hc t).ne',(y_pos p).ne']
  linear_combination H


def hyperAllTime : TopologicalSpace.Opens ℝ := ⊤

theorem shift_deriv {f : ℝ → ℝ} {v t t₀ : ℝ} (h : HasDerivAt f v (t-t₀)) :
    HasDerivAt (fun r => f (r-t₀)) v t := by
  have hd : HasDerivAt (fun r : ℝ => r-t₀) 1 t := by
    simpa only [id_eq,Pi.sub_apply,sub_zero] using (hasDerivAt_id t).sub (hasDerivAt_const t t₀)
  simpa only [Function.comp_apply,mul_one] using h.comp t hd

def globalRaw (p : HPlane) (a b t₀ t : ℝ) : Plane :=
  planePoint (geoX p a b (t-t₀)) (geoY p a b (t-t₀))

theorem global_smooth (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t₀ : ℝ) :
    ContDiff ℝ ∞ (globalRaw p a b t₀) := by
  have Hs : ContDiff ℝ ∞ (fun t : ℝ => t-t₀) := contDiff_id.sub contDiff_const
  have Hx := (geoX_smooth p hc).comp Hs
  have Hy := (geoY_smooth p hc).comp Hs
  exact (Hx.smul contDiff_const).add (Hy.smul contDiff_const)

def globalCurve (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t₀ : ℝ) :
    C2Curve upperDomain hyperAllTime where
  x := globalRaw p a b t₀
  maps t ht := by rw [upper_mem,globalRaw,point_y]; exact geoY_pos p hc _
  c1 := ((global_smooth p hc t₀).of_le (by simp)).contDiffOn
  c2 := ((global_smooth p hc t₀).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffOn

theorem global_derivative (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t₀ t : ℝ) :
    deriv (globalCurve p hc t₀).x t=planePoint (geoVX p a b (t-t₀)) (geoVY p a b (t-t₀)) :=
  (plane_hasDeriv (shift_deriv (geoX_hasDeriv p hc (t-t₀)))
    (shift_deriv (geoY_hasDeriv p hc (t-t₀)))).deriv

theorem global_secondX (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t₀ t : ℝ) :
    deriv (fun s => deriv (globalCurve p hc t₀).x s 0) t =
      -2*yPos p*a*denomD a b (t-t₀)/(denom a b (t-t₀))^3 := by
  have HE : (fun s => deriv (globalCurve p hc t₀).x s 0) = (fun s => geoVX p a b (s-t₀)) := by
    funext s
    rw [global_derivative,point_x]
  rw [HE]
  exact (shift_deriv (geoVX_hasDeriv p hc (t-t₀))).deriv

theorem global_secondY (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t₀ t : ℝ) :
    deriv (fun s => deriv (globalCurve p hc t₀).x s 1) t =
      -yPos p*rate a b ^ 2/(denom a b (t-t₀))+
        2*yPos p*(denomD a b (t-t₀))^2/(denom a b (t-t₀))^3 := by
  have HE : (fun s => deriv (globalCurve p hc t₀).x s 1) = (fun s => geoVY p a b (s-t₀)) := by
    funext s
    rw [global_derivative,point_y]
  rw [HE]
  exact (shift_deriv (geoVY_hasDeriv p hc (t-t₀))).deriv

theorem global_verticalInv (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t₀ : ℝ) (t : hyperAllTime) :
    hyperVI (point (globalCurve p hc t₀).toC1Curve t) = (geoY p a b ((t:ℝ)-t₀))⁻¹ := by
  change ((planePoint (geoX p a b ((t:ℝ)-t₀)) (geoY p a b ((t:ℝ)-t₀))) 1)⁻¹=_
  rw [point_y]

/-- True Levi–Civita geodesic equation of the original hyperbolic metric,
for the global explicit formulas and every positive initial speed. -/
theorem global_isGeodesic (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t₀ : ℝ) :
    IsGeodesic hyperMetric (globalCurve p hc t₀) := by
  rw [geodesic_equation]
  intro t k
  fin_cases k
  · change deriv (fun s => deriv (globalCurve p hc t₀).x s 0) t + _=0
    rw [global_secondX,geoX_accel p hc,global_derivative]
    simp only [Fin.sum_univ_two,hyper_christoffel]
    norm_num [point_x,point_y,global_verticalInv p hc t₀ t,ContMDiffMap.coe_neg]
    ring
  · change deriv (fun s => deriv (globalCurve p hc t₀).x s 1) t + _=0
    rw [global_secondY,geoY_accel p hc,global_derivative]
    simp only [Fin.sum_univ_two,hyper_christoffel]
    norm_num [point_x,point_y,global_verticalInv p hc t₀ t,ContMDiffMap.coe_neg]
    ring

theorem global_initial_point (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t₀ : ℝ) :
    (globalCurve p hc t₀).x t₀ = incl p := by
  change planePoint (geoX p a b (t₀-t₀)) (geoY p a b (t₀-t₀))=incl p
  rw [sub_self]
  have Hx : geoX p a b 0=xPos p := by simp [geoX,denom_zero]
  have Hy : geoY p a b 0=yPos p := by simp [geoY,denom_zero]
  rw [Hx,Hy]
  ext i
  fin_cases i
  · exact point_x _ _
  · exact point_y _ _

theorem global_initial_velocity (p : HPlane) {a b : ℝ} (hc : 0<rate a b) (t₀ : ℝ) :
    deriv (globalCurve p hc t₀).x t₀=planePoint (yPos p*a) (yPos p*b) := by
  rw [global_derivative,sub_self,geoVX,geoVY,denom_zero,denomD_zero]
  simp

/-- A global genuine geodesic exists at every actual point, for every
Cartesian tangent vector and every real initial time. The zero-speed
case is the actual constant geodesic. -/
theorem all_initial_states (p : HPlane) (v : Plane) (t₀ : ℝ) :
    ∃ δ : C2Curve upperDomain hyperAllTime,
      IsGeodesic hyperMetric δ ∧ δ.x t₀=incl p ∧ deriv δ.x t₀=v := by
  let a := v 0/yPos p
  let b := v 1/yPos p
  by_cases hc : rate a b=0
  · obtain ⟨ha,hb⟩ := rate_zero a b hc
    have heq : v=0 := by
      ext i
      fin_cases i
      · change v 0=0
        exact (div_eq_zero_iff.mp ha).resolve_right (y_pos p).ne'
      · change v 1=0
        exact (div_eq_zero_iff.mp hb).resolve_right (y_pos p).ne'
    refine ⟨constantCurve p hyperAllTime,constant_geodesic hyperMetric p, rfl,?_⟩
    rw [heq]
    exact deriv_const _ _
  · have hpos : 0<rate a b := lt_of_le_of_ne (rate_nonneg _ _) (Ne.symm hc)
    refine ⟨globalCurve p hpos t₀,global_isGeodesic p hpos t₀,global_initial_point p hpos t₀,?_⟩
    rw [global_initial_velocity]
    have Hx : yPos p*a=v 0 := by dsimp [a]; field_simp [(y_pos p).ne']
    have Hy : yPos p*b=v 1 := by dsimp [b]; field_simp [(y_pos p).ne']
    rw [Hx,Hy]
    ext i
    fin_cases i
    · exact point_x _ _
    · exact point_y _ _

/-- Math Workspace anchor: h-1570bb766024a8db
 Actual source initial tangent vector (not independent coordinate data)
can be prescribed for an all-time solution, by the true coordinate
linear equivalence of the genuine tangent quotient. -/
theorem all_initial_tangents (p : HPlane) (v : Tangent Plane p) (t₀ : ℝ) :
    ∃ δ : C2Curve upperDomain hyperAllTime, IsGeodesic hyperMetric δ ∧
      point δ.toC1Curve (⟨t₀,by simp [hyperAllTime]⟩ : hyperAllTime)=p ∧
      HEq (curveVelocity δ.toC1Curve (⟨t₀,by simp [hyperAllTime]⟩ : hyperAllTime)) v := by
  obtain ⟨δ,hδ,hp,hv⟩ := all_initial_states p
    (coordinateLinearEquiv coordinates_mem (coordinates_source p) v) t₀
  have hp' : point δ.toC1Curve (⟨t₀,by simp [hyperAllTime]⟩ : hyperAllTime)=p :=
    Subtype.ext hp
  refine ⟨δ,hδ,hp',?_⟩
  subst p
  exact heq_of_eq (by rw [curveVelocity,hv,LinearEquiv.symm_apply_apply])

/-- Math Workspace anchor: h-1570bb766024a8db
 Geodesic completeness in the source's sense: every existing actual
geodesic on a nonempty connected open time interval is the restriction
of a genuine geodesic defined on ℝ. Thus a maximal one cannot have a
finite endpoint, independently of any general Hopf–Rinow theorem. -/
theorem every_geodesic_extends {J : TopologicalSpace.Opens ℝ}
    (γ : C2Curve upperDomain J) (hγ : IsGeodesic hyperMetric γ)
    (hJ : (J:Set ℝ).OrdConnected) (t₀ : J) :
    ∃ δ : C2Curve upperDomain hyperAllTime, IsGeodesic hyperMetric δ ∧ EqOn δ.x γ.x J := by
  obtain ⟨δ,hδ,hp,hv⟩ := all_initial_states (point γ.toC1Curve t₀) (deriv γ.x t₀) t₀
  have hEq := geodesic_state_unique hyperMetric γ δ hγ hδ hJ
    (by change (univ:Set ℝ).OrdConnected; infer_instance) t₀.property
    (by simp [hyperAllTime]) hp.symm hv.symm
  refine ⟨δ,hδ,?_⟩
  intro t ht
  exact (congrArg Prod.fst (hEq ⟨ht,by simp [hyperAllTime]⟩)).symm

end Geodesics
end
end MathLibrary.DifferentialGeometry.UpperHalfCompleteness
