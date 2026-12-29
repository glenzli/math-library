import MathLibrary.DifferentialGeometry.ExteriorDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The actual punctured plane form, with its genuine curve-quotient
covector reading along the unit circle and nonzero period. -/
namespace MathLibrary.DifferentialGeometry.PuncturedPlaneForm
open Set Filter Manifold ChartedSpace IsManifold
open scoped Topology ContDiff
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.AlternatingForms
open MathLibrary.DifferentialGeometry.ExteriorDerivative

def punctured : Set Plane := {0}ᶜ

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem punctured_open : IsOpen punctured := isClosed_singleton.isOpen_compl

def radiusSq (p : Plane) : ℝ := (p 0)^2 + (p 1)^2

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem radiusSq_ne {p : Plane} (hp : p ∈ punctured) : radiusSq p ≠ 0 := by
  intro hz
  change p ≠ 0 at hp
  have h0 : p 0 = 0 := by unfold radiusSq at hz; nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]
  have h1 : p 1 = 0 := by unfold radiusSq at hz; nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]
  apply hp
  ext i
  fin_cases i <;> assumption

noncomputable def coeffP (p : Plane) : ℝ := -(p 1) / radiusSq p
noncomputable def coeffQ (p : Plane) : ℝ := p 0 / radiusSq p

noncomputable def etaCovector (p : Plane) : Cotangent Plane p := abForm coeffP coeffQ p

noncomputable def eta : KForm (M:=Plane) (n:=2) 1 := planeForm coeffP coeffQ

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem radiusSq_smooth : ContDiff ℝ ∞ radiusSq := by
  exact ((modelCoord (n:=2) 0).contDiff.pow 2).add ((modelCoord (n:=2) 1).contDiff.pow 2)

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem coeffP_smooth : ContDiffOn ℝ ∞ coeffP punctured :=
  ((modelCoord (n:=2) 1).contDiff.neg.contDiffOn.div radiusSq_smooth.contDiffOn
    (fun _ hp => radiusSq_ne hp))

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem coeffQ_smooth : ContDiffOn ℝ ∞ coeffQ punctured :=
  ((modelCoord (n:=2) 0).contDiff.contDiffOn.div radiusSq_smooth.contDiffOn
    (fun _ hp => radiusSq_ne hp))

private theorem radius_fderiv (p w : Plane) :
    fderiv ℝ radiusSq p w = 2*p 0*w 0 + 2*p 1*w 1 := by
  let r0 : Plane →L[ℝ] ℝ := modelCoord 0
  let r1 : Plane →L[ℝ] ℝ := modelCoord 1
  have H0 : HasFDerivAt (fun p : Plane => p 0) r0 p := r0.hasFDerivAt
  have H1 : HasFDerivAt (fun p : Plane => p 1) r1 p := r1.hasFDerivAt
  have H := (H0.pow 2).add (H1.pow 2)
  change fderiv ℝ ((fun p : Plane => (p 0)^2) + fun p : Plane => (p 1)^2) p w = _
  rw [H.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    nsmul_eq_mul,Nat.cast_ofNat,smul_eq_mul]
  rw [show (2-1 : ℕ) = 1 by decide]
  simp only [pow_one]
  rfl

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem Q_fderiv {p : Plane} (hp : p ∈ punctured) (w : Plane) :
    fderiv ℝ coeffQ p w =
      (w 0 * radiusSq p - p 0 * (2*p 0*w 0 + 2*p 1*w 1)) / (radiusSq p)^2 := by
  have H0 := (modelCoord (n:=2) 0).hasFDerivAt (x:=p)
  have H1 := (hasDerivAt_inv (radiusSq_ne hp)).comp_hasFDerivAt p
    (radiusSq_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have HD := H0.mul H1
  have HF : ((modelCoord (n:=2) 0 : Plane → ℝ) * ((fun y : ℝ => y⁻¹) ∘ radiusSq)) = coeffQ := by
    funext x
    rfl
  -- Rewrite the product form, evaluating its derivative on an arbitrary direction.
  rw [← HF,HD.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,radius_fderiv]
  change p 0 * (-(radiusSq p ^ 2)⁻¹ * (2*p 0*w 0 + 2*p 1*w 1)) + (radiusSq p)⁻¹ * w 0 = _
  field_simp [radiusSq_ne hp]
  ring

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem P_fderiv {p : Plane} (hp : p ∈ punctured) (w : Plane) :
    fderiv ℝ coeffP p w =
      (-w 1 * radiusSq p + p 1 * (2*p 0*w 0 + 2*p 1*w 1)) / (radiusSq p)^2 := by
  have H0 := ((modelCoord (n:=2) 1).hasFDerivAt (x:=p)).neg
  have H1 := (hasDerivAt_inv (radiusSq_ne hp)).comp_hasFDerivAt p
    (radiusSq_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have HD := H0.mul H1
  have HF : (-(modelCoord (n:=2) 1 : Plane → ℝ) * ((fun y : ℝ => y⁻¹) ∘ radiusSq)) = coeffP := by
    funext x
    rfl
  rw [← HF,HD.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,ContinuousLinearMap.neg_apply,radius_fderiv]
  change -(p 1) * (-(radiusSq p ^ 2)⁻¹ * (2*p 0*w 0 + 2*p 1*w 1)) + (radiusSq p)⁻¹ * -(w 1) = _
  field_simp [radiusSq_ne hp]
  ring

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem partials_equal {p : Plane} (hp : p ∈ punctured) :
    fderiv ℝ coeffQ p (unitVec 0) = ((p 1)^2 - (p 0)^2) / (radiusSq p)^2 ∧
    fderiv ℝ coeffP p (unitVec 1) = ((p 1)^2 - (p 0)^2) / (radiusSq p)^2 := by
  rw [Q_fderiv hp,P_fderiv hp]
  constructor <;> simp [unitVec,EuclideanSpace.basisFun_apply,radiusSq] <;> ring

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem eta_reading (p : Plane) (v : Fin 1 → Tangent Plane p) :
    eta p v = etaCovector p (v 0) := rfl

private theorem eta_coefficient
    {e : OpenPartialHomeomorph Plane Plane}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Plane)
    (I : Increasing 2 1) {x : Plane} (hx : x ∈ e.target) :
    kCoeff eta e he I x =
      coeffP (e.symm x) * fderiv ℝ (xyChart ∘ e.symm) x (unitVec (I.1 0)) 0 +
      coeffQ (e.symm x) * fderiv ℝ (xyChart ∘ e.symm) x (unitVec (I.1 0)) 1 := by
  classical
  simp only [kCoeff,dif_pos hx,eta_reading,etaCovector,abForm,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,dx0,dy1]
  rw [dx_on_other_basis xy_mem (xy_source (e.symm x)) he (e.map_target hx),
    dx_on_other_basis xy_mem (xy_source (e.symm x)) he (e.map_target hx)]
  simp only [jacobian,e.right_inv hx,unitVec]

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem eta_smooth : CkOn ∞ eta punctured := by
  intro e he I
  let S := e.target ∩ e.symm ⁻¹' punctured
  have HS : IsOpen S := e.continuousOn_symm.isOpen_inter_preimage e.open_target punctured_open
  have HD : ContDiffOn ℝ ∞ (e.symm : Plane → Plane) e.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas he)
  have HT : ContDiffOn ℝ ∞ (xyChart ∘ e.symm) e.target := by
    simpa only [overlap,show xyChart.source = univ from rfl,preimage_univ,inter_univ] using transition_smooth xy_mem he
  have HJ := HT.fderiv_of_isOpen e.open_target (m:=∞) (by simp)
  have hcomp (i : Fin 2) : ContDiffOn ℝ ∞
      (fun x => fderiv ℝ (xyChart ∘ e.symm) x (unitVec (I.1 0)) i) S := by
    exact (modelCoord i).contDiff.comp_contDiffOn ((HJ.clm_apply contDiffOn_const).mono inter_subset_left)
  have HP := coeffP_smooth.comp (HD.mono (show S ⊆ e.target from inter_subset_left))
    (fun _ hx => hx.2)
  have HQ := coeffQ_smooth.comp (HD.mono (show S ⊆ e.target from inter_subset_left))
    (fun _ hx => hx.2)
  exact ((HP.mul (hcomp 0)).add (HQ.mul (hcomp 1))).congr
    (fun x hx => eta_coefficient he I hx.1)

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem eta_closed {p : Plane} (hp : p ∈ punctured) : exterior eta p = 0 := by
  obtain ⟨hQ,hP⟩ := partials_equal hp
  rw [eta,plane_exterior_formula coeffP coeffQ punctured_open coeffP_smooth coeffQ_smooth hp,
    hQ,hP,sub_self,zero_smul]

noncomputable def circle (t : ℝ) : Plane := planePoint (Real.cos t) (Real.sin t)

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem circle_x (t : ℝ) : circle t 0 = Real.cos t := by simp [circle,planePoint,planeSingle]
/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem circle_y (t : ℝ) : circle t 1 = Real.sin t := by simp [circle,planePoint,planeSingle]

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem circle_radius (t : ℝ) : radiusSq (circle t) = 1 := by
  simp only [radiusSq,circle_x,circle_y]
  rw [add_comm,Real.sin_sq_add_cos_sq]

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem circle_mem (t : ℝ) : circle t ∈ punctured := by
  intro h
  change circle t = 0 at h
  have H := circle_radius t
  rw [h] at H
  norm_num [radiusSq] at H

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem circle_smooth : ContDiff ℝ ∞ circle :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem circle_deriv (t : ℝ) :
    HasDerivAt circle (planePoint (-Real.sin t) (Real.cos t)) t :=
  ((Real.hasDerivAt_cos t).smul_const (planeSingle 0 1)).add
    ((Real.hasDerivAt_sin t).smul_const (planeSingle 1 1))

noncomputable def circleCurve (t : ℝ) : Curve Plane (circle t) where
  domain := univ
  domain_open := isOpen_univ
  domain_interval := ordConnected_univ
  zero_mem := mem_univ _
  toFun := fun s => circle (t+s)
  at_zero := by simp
  smooth := (circle_smooth.comp (contDiff_const.add contDiff_id)).contMDiff.contMDiffOn

noncomputable def circleTangent (t : ℝ) : Tangent Plane (circle t) := cls (circleCurve t)

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem circleTangent_coordinate (t : ℝ) :
    coordinateLinearEquiv xy_mem (xy_source (circle t)) (circleTangent t) =
      planePoint (-Real.sin t) (Real.cos t) := by
  change deriv (fun s => circle (t+s)) 0 = _
  have H := (circle_deriv t).scomp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add t) (by simp)
  simpa using H.deriv

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem eta_circle_reading (t : ℝ) : etaCovector (circle t) (circleTangent t) = 1 := by
  simp only [etaCovector,abForm,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,dx0,dy1,
    dx_component,circleTangent_coordinate,coeffP,coeffQ,circle_x,circle_y,circle_radius,div_one]
  simp [planePoint,planeSingle]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem circle_endpoints : circle (2*Real.pi) = circle 0 := by
  simp [circle,Real.cos_two_pi,Real.sin_two_pi]

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem eta_circle_integral :
    (∫ t in (0:ℝ)..2*Real.pi, etaCovector (circle t) (circleTangent t)) = 2*Real.pi := by
  simp only [eta_circle_reading,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]

/-- An arbitrary total extension of a smooth function on the punctured plane, with no
smoothness or prescribed value at the omitted origin. -/
def localSmooth {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f punctured) {p : Plane} (hp : p ∈ punctured) :
    ContMDiffAt (𝓘(ℝ,Plane)) (𝓘(ℝ,ℝ)) ∞ f p :=
  (hf.contDiffAt (punctured_open.mem_nhds hp)).contMDiffAt

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem primitive_circle_deriv {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f punctured)
    (H : ∀ p (hp : p ∈ punctured), localDf f (localSmooth hf hp) = etaCovector p)
    (t : ℝ) : HasDerivAt (f ∘ circle) 1 t := by
  have HD := ((hf.contDiffAt (punctured_open.mem_nhds (circle_mem t))).differentiableAt (by simp)).hasFDerivAt
  have HC := HD.comp_hasDerivAt t (circle_deriv t)
  have h := congrArg (fun l : Cotangent Plane (circle t) => l (circleTangent t)) (H (circle t) (circle_mem t))
  dsimp only at h
  rw [localDf_coordinate (localSmooth hf (circle_mem t)) xy_mem (xy_source (circle t)),circleTangent_coordinate,
    eta_circle_reading] at h
  change fderiv ℝ f (circle t) (planePoint (-Real.sin t) (Real.cos t)) = 1 at h
  rwa [h] at HC

/-- Math Workspace anchor: h-88666ba396dfcda2 -/
theorem eta_nonexact : ¬ ∃ (f : Plane → ℝ) (hf : ContDiffOn ℝ ∞ f punctured),
    ∀ p (hp : p ∈ punctured), localDf f (localSmooth hf hp) = etaCovector p := by
  rintro ⟨f,hf,H⟩
  have HD := primitive_circle_deriv hf H
  have HI : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume 0 (2*Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have HC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => HD t) HI
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,
    Function.comp_apply,circle_endpoints,sub_self] at HC
  linarith [Real.pi_pos]

end MathLibrary.DifferentialGeometry.PuncturedPlaneForm
