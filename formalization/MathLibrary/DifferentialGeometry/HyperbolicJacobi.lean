import MathLibrary.DifferentialGeometry.JacobiPairing
import MathLibrary.DifferentialGeometry.CurvatureExamples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace MathLibrary.DifferentialGeometry.HyperbolicJacobi
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicSpeed
open MathLibrary.DifferentialGeometry.LineParallel
open MathLibrary.DifferentialGeometry.WarpedCoordinate
open MathLibrary.DifferentialGeometry.WarpedSectional
open MathLibrary.DifferentialGeometry.CurvatureExamples
open MathLibrary.DifferentialGeometry.JacobiFields
open MathLibrary.DifferentialGeometry.JacobiVariation
open MathLibrary.DifferentialGeometry.FlatJacobi
open MathLibrary.DifferentialGeometry.TangentialJacobi
open MathLibrary.DifferentialGeometry.JacobiPairing

noncomputable section

abbrev warpExp := restrictedScalar realAxis expNegFun expNeg_smooth
abbrev warpExpPos := fun q : ↥(realDomain realAxis) => expNeg_pos ((q:Line) 0)

theorem warpExp_B (p : fullDomain) : B (J:=realAxis) warpExp p=Real.exp (-(p:Plane) 0) := by
  change Real.exp (-lineHomeomorph (firstPoint p : Line))=_
  rw [show lineHomeomorph (firstPoint p : Line)=(p:Plane) 0 from xLinear_real _]

theorem warpExp_B₁ (p : fullDomain) : B₁ (J:=realAxis) warpExp p= -B warpExp p := by
  rw [(warp_ordinary_derivatives warpExp p).1,
    (restricted_chart_eventual realAxis expNegFun expNeg_smooth _ p.property.1).deriv_eq,expNeg_deriv]
  rw [warpExp_B]
  rfl

theorem warpExp_B₂ (p : fullDomain) : B₂ (J:=realAxis) warpExp p=B warpExp p := by
  rw [(warp_ordinary_derivatives warpExp p).2,
    restricted_second_deriv realAxis expNegFun expNeg_smooth _ p.property.1,expNeg_second,warpExp_B]
  rfl

theorem warpExp_slope (p : fullDomain) : slope (J:=realAxis) warpExp warpExpPos p= -1 := by
  change B₁ warpExp p * (B warpExp p)⁻¹=_
  rw [warpExp_B₁,neg_mul, mul_inv_cancel₀ (B_pos warpExp warpExpPos p).ne']

theorem hyperGamma_PP (k : Fin 2) : christoffel hyperLogMetric k 0 0=0 := by
  unfold hyperLogMetric
  rw [warp_christoffel]
  simp

theorem hyperGamma_PQ (p : fullDomain) (k : Fin 2) :
    christoffel hyperLogMetric k 0 1 p = if k=1 then -1 else 0 := by
  unfold hyperLogMetric
  rw [warp_christoffel]
  fin_cases k
  · simp
  · change slope (J:=realAxis) warpExp warpExpPos p = -1
    exact warpExp_slope p

/-- The original actual geodesic γ(t)=(t,0) in the genuine logarithmic
upper-half-plane metric dx²+e^{-2x}dy². -/
def hyperLine : C2Curve fullDomain allTime where
  x t := planePoint t 0
  maps t ht := by simp [fullDomain,stripDomain,realAxis]
  c1 := by
    change ContDiffOn ℝ 1 (fun t : ℝ => t • planeSingle 0 1 + (0:ℝ) • planeSingle 1 1) allTime
    exact (contDiff_id.smul contDiff_const).add contDiff_const |>.contDiffOn
  c2 := by
    change ContDiffOn ℝ 2 (fun t : ℝ => t • planeSingle 0 1 + (0:ℝ) • planeSingle 1 1) allTime
    exact (contDiff_id.smul contDiff_const).add contDiff_const |>.contDiffOn

theorem hyperLine_velocity (t : ℝ) : deriv hyperLine.x t=planePoint 1 0 :=
  (MathLibrary.DifferentialGeometry.GeodesicPlaneExamples.plane_hasDeriv
    (hasDerivAt_id t) (hasDerivAt_const t (0:ℝ))).deriv

theorem hyperLine_velocity_component (t : ℝ) (k : Fin 2) :
    deriv hyperLine.x t k=if k=0 then 1 else 0 := by
  rw [hyperLine_velocity]
  fin_cases k <;> simp [planePoint,planeSingle]

theorem hyperLine_geodesic : IsGeodesic hyperLogMetric hyperLine := by
  rw [geodesic_equation]
  intro t k
  simp [hyperLine_velocity_component,hyperGamma_PP]

def hyperT : SmoothAlongField hyperLine.toC1Curve :=
  smoothVelocity hyperLogMetric hyperLine hyperLine_geodesic

theorem hyperT_read (t : ↥allTime) (k : Fin 2) :
    alongCoord hyperLine.toC1Curve hyperT.toFun k t=if k=0 then 1 else 0 := by
  rw [alongCoord_read,hyperT,smoothVelocity_actual,velocity_reading,hyperLine_velocity_component]

theorem hyperT_actual (t : ↥allTime) : hyperT.toFun t=tangentBasis (point hyperLine.toC1Curve t) 0 := by
  apply (tangentBasis (point hyperLine.toC1Curve t)).repr.injective
  ext k
  rw [← alongCoord_read,hyperT_read,Basis.repr_self,Finsupp.single_apply]
  by_cases h:k=0 <;> simp [h,eq_comm]

theorem hyperLine_unit (t : ↥allTime) : speed hyperLogMetric hyperLine.toC1Curve t=1 := by
  rw [speed,speedSquared_actual,← smoothVelocity_actual hyperLogMetric hyperLine hyperLine_geodesic]
  change Real.sqrt (hyperLogMetric.bilinear (point hyperLine.toC1Curve t) (hyperT.toFun t) (hyperT.toFun t))=1
  rw [hyperT_actual]
  exact (congrArg Real.sqrt (warp_basis_reading warpExp warpExpPos (point hyperLine.toC1Curve t)).1).trans Real.sqrt_one

def hyperN : SmoothAlongField hyperLine.toC1Curve :=
  smoothFromComponents hyperLine.toC1Curve (fun k t => if k=1 then Real.exp t else 0)
    (fun k => by by_cases h:k=1 <;> simp [h,Real.contDiff_exp.contDiffOn,contDiffOn_const])

theorem hyperN_read (t : ↥allTime) (k : Fin 2) :
    alongCoord hyperLine.toC1Curve hyperN.toFun k t=if k=1 then Real.exp t else 0 :=
  smoothFromComponents_reading _ _ _ t k

theorem hyperN_actual (t : ↥allTime) :
    hyperN.toFun t=Real.exp t • tangentBasis (point hyperLine.toC1Curve t) 1 := by
  apply (tangentBasis (point hyperLine.toC1Curve t)).repr.injective
  ext k
  rw [← alongCoord_read,hyperN_read,map_smul,Basis.repr_self,Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul]
  by_cases h:k=1 <;> simp [h,eq_comm]

theorem warpExp_B_line (t : ↥allTime) :
    B (J:=realAxis) warpExp (point hyperLine.toC1Curve t)=Real.exp (-(t:ℝ)) := by
  rw [warpExp_B]
  change Real.exp (-planePoint t 0 0)=_
  simp [planePoint,planeSingle]

theorem hyperN_unit_orthogonal (t : ↥allTime) :
    hyperLogMetric.bilinear (point hyperLine.toC1Curve t) (hyperN.toFun t) (hyperN.toFun t)=1 ∧
    hyperLogMetric.bilinear (point hyperLine.toC1Curve t) (hyperT.toFun t) (hyperN.toFun t)=0 := by
  obtain ⟨h00,h01,h11⟩ := warp_basis_reading warpExp warpExpPos (point hyperLine.toC1Curve t)
  change hyperLogMetric.bilinear _ _ _ = _ at h01 h11
  simp only [hyperN_actual,hyperT_actual,map_smul,LinearMap.smul_apply,smul_eq_mul,h11,warpExp_B_line,h01,mul_zero,and_true]
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero (t:ℝ)]

/-- Two true coordinate readings of the actual along-covariant derivative:
the x coefficient is an ordinary derivative and the y coefficient is
its derivative minus itself. -/
theorem hyperCov_read (Y : SmoothAlongField hyperLine.toC1Curve) (t : ↥allTime) (k : Fin 2) :
    alongCoord hyperLine.toC1Curve
      (covSmooth (leviCivita hyperLogMetric) hyperLine.toC1Curve
        (geodesic_smooth hyperLogMetric hyperLine hyperLine_geodesic) Y).toFun k t =
      deriv (alongCoord hyperLine.toC1Curve Y.toFun k) t -
        (if k=1 then alongCoord hyperLine.toC1Curve Y.toFun 1 t else 0) := by
  rw [covSmooth_reading]
  unfold smoothCovComponent
  simp only [alongScalar_value,leviCivita_coefficients,hyperLine_velocity_component,Fin.sum_univ_two]
  by_cases h:k=1 <;> simp [hyperGamma_PP,hyperGamma_PQ,h,sub_eq_add_neg]

theorem hyperN_parallel (t : ↥allTime) :
    (covSmooth (leviCivita hyperLogMetric) hyperLine.toC1Curve
      (geodesic_smooth hyperLogMetric hyperLine hyperLine_geodesic) hyperN).toFun t=0 := by
  apply (tangentBasis (point hyperLine.toC1Curve t)).repr.injective
  ext k
  rw [← alongCoord_read,hyperCov_read,map_zero,Finsupp.zero_apply]
  have he (k : Fin 2) : alongCoord hyperLine.toC1Curve hyperN.toFun k =
      fun r => if k=1 then Real.exp r else 0 := by
    funext r
    exact hyperN_read ⟨r,by simp [allTime]⟩ k
  rw [he,hyperN_read]
  fin_cases k <;> simp [Real.deriv_exp]

theorem hyperCurv_PQP (p : fullDomain) :
    curvatureAt (leviCivita hyperLogMetric) p (tangentBasis p 0) (tangentBasis p 1)
      (tangentBasis p 0)=tangentBasis p 1 := by
  rw [← unit_realization 0 p,← unit_realization 1 p,curvatureAt_fields]
  change realize (curvature (warpNabla (J:=realAxis) warpExp warpExpPos) P Q P) p = _
  rw [warp_curvature_PQP,scale_realization]
  change (B₂ warpExp p * (B warpExp p)⁻¹) • realize Q p = _
  rw [warpExp_B₂,mul_inv_cancel₀ (B_pos warpExp warpExpPos p).ne',one_smul]

theorem hyperCurv_along (Y : SmoothAlongField hyperLine.toC1Curve) (t : ↥allTime) :
    curvatureAt (leviCivita hyperLogMetric) (point hyperLine.toC1Curve t) (Y.toFun t)
      (curveVelocity hyperLine.toC1Curve t) (curveVelocity hyperLine.toC1Curve t) =
      -alongCoord hyperLine.toC1Curve Y.toFun 1 t • tangentBasis (point hyperLine.toC1Curve t) 1 := by
  have hV : curveVelocity hyperLine.toC1Curve t=tangentBasis (point hyperLine.toC1Curve t) 0 :=
    hyperT_actual t
  have hY : Y.toFun t =
    alongCoord hyperLine.toC1Curve Y.toFun 0 t • tangentBasis (point hyperLine.toC1Curve t) 0 +
    alongCoord hyperLine.toC1Curve Y.toFun 1 t • tangentBasis (point hyperLine.toC1Curve t) 1 := by
    nth_rw 1 [← components_expand hyperLine.toC1Curve Y.toFun t]
    simp [sectionFromComponents,Fin.sum_univ_two]
  rw [hV,hY,curvatureAt_add_first,curvatureAt_smul_first,curvatureAt_smul_first,
    curvature_self_zero,smul_zero,zero_add,curvatureAt_first_skew,hyperCurv_PQP]
  simp


/-- The actual expansion in the parallel orthonormal frame T,N along
the original geodesic. -/
def hyperMix (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    SmoothAlongField hyperLine.toC1Curve :=
  smoothFromComponents hyperLine.toC1Curve
    (fun k t => if k=0 then a t else b t * Real.exp t)
    (fun k => by
      by_cases h:k=0
      · simpa only [h,if_true] using ha.contDiffOn
      · simpa only [h,if_false] using (hb.mul Real.contDiff_exp).contDiffOn)

theorem hyperMix_read (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (t : ↥allTime) (k : Fin 2) :
    alongCoord hyperLine.toC1Curve (hyperMix a b ha hb).toFun k t =
      (if k=0 then a t else b t * Real.exp t) :=
  smoothFromComponents_reading _ _ _ t k

theorem hyperMix_actual (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (t : ↥allTime) :
    (hyperMix a b ha hb).toFun t=a t • hyperT.toFun t+b t • hyperN.toFun t := by
  apply (tangentBasis (point hyperLine.toC1Curve t)).repr.injective
  ext k
  rw [← alongCoord_read,hyperMix_read,map_add,Finsupp.add_apply,map_smul,map_smul,
    Finsupp.smul_apply,Finsupp.smul_apply,← alongCoord_read,← alongCoord_read,hyperT_read,hyperN_read]
  fin_cases k <;> simp [smul_eq_mul]

theorem smooth_deriv_real {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (deriv a) :=
  (show ContDiff ℝ (∞+1) a from ha).deriv'

theorem hyperMix_cov_read (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (t : ↥allTime) (k : Fin 2) :
    alongCoord hyperLine.toC1Curve
      (covSmooth (leviCivita hyperLogMetric) hyperLine.toC1Curve
        (geodesic_smooth hyperLogMetric hyperLine hyperLine_geodesic) (hyperMix a b ha hb)).toFun k t =
    if k=0 then deriv a t else deriv b t * Real.exp t := by
  rw [hyperCov_read,hyperMix_read]
  have he (k : Fin 2) : alongCoord hyperLine.toC1Curve (hyperMix a b ha hb).toFun k =
      fun r => if k=0 then a r else b r*Real.exp r := by
    funext r
    exact hyperMix_read a b ha hb ⟨r,by simp [allTime]⟩ k
  rw [he]
  fin_cases k
  · simp
  · change deriv (fun r => b r*Real.exp r) t - b t*Real.exp t = deriv b t*Real.exp t
    have H := ((hb.differentiable (by simp) t).hasDerivAt.mul (Real.hasDerivAt_exp t)).deriv
    change deriv (fun r => b r*Real.exp r) t = _ at H
    rw [H]
    ring

theorem hyperMix_cov (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    covSmooth (leviCivita hyperLogMetric) hyperLine.toC1Curve
      (geodesic_smooth hyperLogMetric hyperLine hyperLine_geodesic) (hyperMix a b ha hb) =
      hyperMix (deriv a) (deriv b) (smooth_deriv_real ha) (smooth_deriv_real hb) := by
  have he : (covSmooth (leviCivita hyperLogMetric) hyperLine.toC1Curve
      (geodesic_smooth hyperLogMetric hyperLine hyperLine_geodesic) (hyperMix a b ha hb)).toFun =
      (hyperMix (deriv a) (deriv b) (smooth_deriv_real ha) (smooth_deriv_real hb)).toFun := by
    funext t
    apply (tangentBasis (point hyperLine.toC1Curve t)).repr.injective
    ext k
    rw [← alongCoord_read,← alongCoord_read,hyperMix_cov_read,hyperMix_read]
  cases h₁ : covSmooth (leviCivita hyperLogMetric) hyperLine.toC1Curve
      (geodesic_smooth hyperLogMetric hyperLine hyperLine_geodesic) (hyperMix a b ha hb) with
  | mk f hf =>
    cases h₂ : hyperMix (deriv a) (deriv b) (smooth_deriv_real ha) (smooth_deriv_real hb) with
    | mk v hv =>
      simp only [h₁,h₂] at he
      cases he
      rfl

/-- Genuine Jacobi equation in the actual parallel orthonormal basis,
a″=0 and b″−b=0. -/
theorem hyperMix_jacobi_iff (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    IsJacobi hyperLogMetric hyperLine hyperLine_geodesic (hyperMix a b ha hb) ↔
    (∀ t : ℝ, deriv (deriv a) t=0) ∧ (∀ t : ℝ, deriv (deriv b) t=b t) := by
  constructor
  · intro H
    constructor
    · intro r
      let t : ↥allTime := ⟨r,by simp [allTime]⟩
      have h := H t
      rw [hyperMix_cov,hyperMix_cov,hyperCurv_along,hyperMix_read] at h
      have hh := congrArg (fun v => (tangentBasis (point hyperLine.toC1Curve t)).repr v 0) h
      dsimp only at hh
      simp only [map_add,Finsupp.add_apply,map_zero,Finsupp.zero_apply] at hh
      rw [← alongCoord_read,hyperMix_read] at hh
      simpa [map_smul,Basis.repr_self] using hh
    · intro r
      let t : ↥allTime := ⟨r,by simp [allTime]⟩
      have h := H t
      rw [hyperMix_cov,hyperMix_cov,hyperCurv_along,hyperMix_read] at h
      have hh := congrArg (fun v => (tangentBasis (point hyperLine.toC1Curve t)).repr v 1) h
      dsimp only at hh
      simp only [map_add,Finsupp.add_apply,map_zero,Finsupp.zero_apply] at hh
      rw [← alongCoord_read,hyperMix_read] at hh
      simp only [Fin.isValue,Fin.reduceEq,if_false,map_smul,Basis.repr_self,Finsupp.smul_apply,
        Finsupp.single_apply,if_true,smul_eq_mul,mul_one] at hh
      change deriv (deriv b) r * Real.exp r + -(b r*Real.exp r)=0 at hh
      exact (mul_right_cancel₀ (Real.exp_ne_zero r)) (by linarith)
  · rintro ⟨hA,hB⟩ t
    rw [hyperMix_cov,hyperMix_cov,hyperCurv_along,hyperMix_read]
    apply (tangentBasis (point hyperLine.toC1Curve t)).repr.injective
    ext k
    rw [map_add,Finsupp.add_apply,map_zero,Finsupp.zero_apply,← alongCoord_read,hyperMix_read]
    fin_cases k <;> simp [map_smul,Basis.repr_self,smul_eq_mul,hA,hB]

def hyperA (Y : SmoothAlongField hyperLine.toC1Curve) : ℝ→ℝ :=
  alongCoord hyperLine.toC1Curve Y.toFun 0

def hyperB (Y : SmoothAlongField hyperLine.toC1Curve) (t : ℝ) : ℝ :=
  Real.exp (-t) * alongCoord hyperLine.toC1Curve Y.toFun 1 t

theorem hyperA_smooth (Y : SmoothAlongField hyperLine.toC1Curve) : ContDiff ℝ ∞ (hyperA Y) := by
  rw [← contDiffOn_univ]
  exact Y.smooth 0

theorem hyperB_smooth (Y : SmoothAlongField hyperLine.toC1Curve) : ContDiff ℝ ∞ (hyperB Y) := by
  have H : ContDiff ℝ ∞ (alongCoord hyperLine.toC1Curve Y.toFun 1) := by
    rw [← contDiffOn_univ]
    exact Y.smooth 1
  exact (Real.contDiff_exp.comp contDiff_id.neg).mul H

theorem hyperMix_decomposition (Y : SmoothAlongField hyperLine.toC1Curve) :
    Y = hyperMix (hyperA Y) (hyperB Y) (hyperA_smooth Y) (hyperB_smooth Y) := by
  have he : Y.toFun = (hyperMix (hyperA Y) (hyperB Y) (hyperA_smooth Y) (hyperB_smooth Y)).toFun := by
    funext t
    apply (tangentBasis (point hyperLine.toC1Curve t)).repr.injective
    ext k
    rw [← alongCoord_read,← alongCoord_read,hyperMix_read]
    fin_cases k
    · simp [hyperA]
    · change alongCoord hyperLine.toC1Curve Y.toFun 1 t = hyperB Y t * Real.exp t
      rw [hyperB,Real.exp_neg]
      field_simp [Real.exp_ne_zero (t:ℝ)]
  cases Y with
  | mk f hf =>
    cases h : hyperMix (hyperA ⟨f,hf⟩) (hyperB ⟨f,hf⟩) (hyperA_smooth ⟨f,hf⟩) (hyperB_smooth ⟨f,hf⟩) with
    | mk v hv =>
      simp only [h] at he
      cases he
      rfl

/-- The actual solution with arbitrary initial derivative along the
parallel directions, and zero initial position. -/
def hyperFamily (α β : ℝ) : SmoothAlongField hyperLine.toC1Curve :=
  hyperMix (fun t => α*t) (fun t => β*Real.sinh t)
    (contDiff_const.mul contDiff_id) (contDiff_const.mul Real.contDiff_sinh)

theorem hyperFamily_actual (α β : ℝ) (t : ↥allTime) :
    (hyperFamily α β).toFun t=(α*t) • hyperT.toFun t+(β*Real.sinh t) • hyperN.toFun t :=
  hyperMix_actual _ _ _ _ t

theorem hyperFamily_isJacobi (α β : ℝ) :
    IsJacobi hyperLogMetric hyperLine hyperLine_geodesic (hyperFamily α β) := by
  rw [hyperFamily,hyperMix_jacobi_iff]
  constructor
  · intro t
    have H : deriv (fun r : ℝ => α*r) = fun _ => α := by
      funext r
      simpa using ((hasDerivAt_id' r).const_mul α).deriv
    rw [H,deriv_const]
  · intro t
    have H : deriv (fun r : ℝ => β*Real.sinh r) = fun r => β*Real.cosh r := by
      funext r
      exact ((Real.hasDerivAt_sinh r).const_mul β).deriv
    rw [H]
    exact ((Real.hasDerivAt_cosh t).const_mul β).deriv

theorem hyperFamily_zero (α β : ℝ) : (hyperFamily α β).toFun zeroTime=0 := by
  rw [hyperFamily_actual]
  change (α*0) • hyperT.toFun zeroTime + (β*Real.sinh 0) • hyperN.toFun zeroTime=0
  rw [mul_zero,Real.sinh_zero,mul_zero,zero_smul,zero_smul,add_zero]

theorem hyperFamily_cov_zero (α β : ℝ) (k : Fin 2) :
    alongCoord hyperLine.toC1Curve
      (covSmooth (leviCivita hyperLogMetric) hyperLine.toC1Curve
        (geodesic_smooth hyperLogMetric hyperLine hyperLine_geodesic) (hyperFamily α β)).toFun k zeroTime =
      if k=0 then α else β := by
  rw [hyperFamily,hyperMix_cov_read]
  fin_cases k
  · change deriv (fun t : ℝ => α*t) 0=α
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul α).deriv
  · have H := ((Real.hasDerivAt_sinh (0:ℝ)).const_mul β).deriv
    change deriv (fun r : ℝ => β*Real.sinh r) 0 * Real.exp 0=β
    rw [H,Real.cosh_zero,Real.exp_zero,mul_one,mul_one]


/-- Global uniqueness along the entire actual real geodesic, by continuing
true local uniqueness of the actual first-order state over the connected
real time domain. -/
theorem hyper_global_unique (Y Z : SmoothAlongField hyperLine.toC1Curve)
    (hY : IsJacobi hyperLogMetric hyperLine hyperLine_geodesic Y)
    (hZ : IsJacobi hyperLogMetric hyperLine hyperLine_geodesic Z)
    (h0 : Y.toFun zeroTime = Z.toFun zeroTime)
    (h1 : (covSmooth (leviCivita hyperLogMetric) hyperLine.toC1Curve
        (geodesic_smooth hyperLogMetric hyperLine hyperLine_geodesic) Y).toFun zeroTime =
      (covSmooth (leviCivita hyperLogMetric) hyperLine.toC1Curve
        (geodesic_smooth hyperLogMetric hyperLine hyperLine_geodesic) Z).toFun zeroTime) :
    Y=Z := by
  let c := leviCivita hyperLogMetric
  let S : JacobiStateSolution c hyperLine.toC1Curve allTime :=
    ⟨jacobiPath hyperLogMetric hyperLine hyperLine_geodesic Y,
      jacobiPath_maps _ _ _ _,(jacobiPath_iff _ _ _ _).mp hY⟩
  let T : JacobiStateSolution c hyperLine.toC1Curve allTime :=
    ⟨jacobiPath hyperLogMetric hyperLine hyperLine_geodesic Z,
      jacobiPath_maps _ _ _ _,(jacobiPath_iff _ _ _ _).mp hZ⟩
  have he0 : S.path 0=T.path 0 := by
    apply Prod.ext
    · rfl
    apply Prod.ext
    · funext k
      change alongCoord hyperLine.toC1Curve Y.toFun k zeroTime = alongCoord hyperLine.toC1Curve Z.toFun k zeroTime
      rw [alongCoord_read _ _ _ zeroTime,alongCoord_read _ _ _ zeroTime,h0]
    · funext k
      change alongCoord hyperLine.toC1Curve
        (covSmooth c hyperLine.toC1Curve (geodesic_smooth hyperLogMetric hyperLine hyperLine_geodesic) Y).toFun k zeroTime =
        alongCoord hyperLine.toC1Curve
        (covSmooth c hyperLine.toC1Curve (geodesic_smooth hyperLogMetric hyperLine hyperLine_geodesic) Z).toFun k zeroTime
      rw [alongCoord_read _ _ _ zeroTime,alongCoord_read _ _ _ zeroTime,h1]
  have hs : Continuous S.path := by
    rw [← continuousOn_univ]
    exact (jacobiPath_smooth hyperLogMetric hyperLine hyperLine_geodesic Y).continuousOn
  have ht : Continuous T.path := by
    rw [← continuousOn_univ]
    exact (jacobiPath_smooth hyperLogMetric hyperLine hyperLine_geodesic Z).continuousOn
  let E := {t : ℝ | S.path t = T.path t}
  have hc : IsClosed E := isClosed_eq hs ht
  have ho : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro r hr
    exact jacobiState_local_unique c hyperLine.toC1Curve
      (geodesic_smooth hyperLogMetric hyperLine hyperLine_geodesic) S T
      (by simp [allTime]) (by simp [allTime]) hr
  have hu := IsClopen.eq_univ ⟨hc,ho⟩ (show E.Nonempty from ⟨0,he0⟩)
  have he : Y.toFun=Z.toFun := by
    funext t
    apply (tangentBasis (point hyperLine.toC1Curve t)).repr.injective
    ext k
    rw [← alongCoord_read,← alongCoord_read]
    have hh : S.path t=T.path t := by
      change (t:ℝ)∈E
      rw [hu]
      trivial
    exact congrArg (fun z : JacobiState 2 => z.2.1 k) hh
  cases Y
  cases Z
  cases he
  rfl

/-- The complete actual classification of zero-position initial fields,
not just the existence of a single candidate solution. -/
theorem hyper_zero_initial_classification (Y : SmoothAlongField hyperLine.toC1Curve)
    (hY : IsJacobi hyperLogMetric hyperLine hyperLine_geodesic Y)
    (h0 : Y.toFun zeroTime=0) :
    ∃ α β : ℝ, Y=hyperFamily α β := by
  let dY := covSmooth (leviCivita hyperLogMetric) hyperLine.toC1Curve
    (geodesic_smooth hyperLogMetric hyperLine hyperLine_geodesic) Y
  let α := alongCoord hyperLine.toC1Curve dY.toFun 0 0
  let β := alongCoord hyperLine.toC1Curve dY.toFun 1 0
  refine ⟨α,β,hyper_global_unique _ _ hY (hyperFamily_isJacobi α β)
    (h0.trans (hyperFamily_zero α β).symm) ?_⟩
  apply (tangentBasis (point hyperLine.toC1Curve zeroTime)).repr.injective
  ext k
  rw [← alongCoord_read,← alongCoord_read,hyperFamily_cov_zero]
  fin_cases k <;> simp [α,β,zeroTime,dY]

/-- Math Workspace anchor: h-0310fbfc391113f6
The actual required initial field is sinh(t)N(t) with Y(0)=0 and
DY/dt(0)=N(0). -/
theorem hyper_normal_solution (t : ↥allTime) :
    (hyperFamily 0 1).toFun t = Real.sinh t • hyperN.toFun t := by
  rw [hyperFamily_actual,zero_mul,one_mul,zero_smul,zero_add]

theorem hyper_normal_initial :
    (hyperFamily 0 1).toFun zeroTime=0 ∧
      (covSmooth (leviCivita hyperLogMetric) hyperLine.toC1Curve
        (geodesic_smooth hyperLogMetric hyperLine hyperLine_geodesic) (hyperFamily 0 1)).toFun zeroTime =
      hyperN.toFun zeroTime := by
  refine ⟨hyperFamily_zero 0 1,?_⟩
  apply (tangentBasis (point hyperLine.toC1Curve zeroTime)).repr.injective
  ext k
  rw [← alongCoord_read,← alongCoord_read,hyperFamily_cov_zero,hyperN_read]
  fin_cases k <;> simp [zeroTime]

theorem hyperFamily_positive_zero (α β : ℝ) (t : ↥allTime) (ht : 0<(t:ℝ))
    (hz : (hyperFamily α β).toFun t=0) : α=0 ∧ β=0 := by
  have h (k : Fin 2) : alongCoord hyperLine.toC1Curve (hyperFamily α β).toFun k t=0 := by
    rw [alongCoord_read,hz,map_zero,Finsupp.zero_apply]
  have h₀ := h 0
  have h₁ := h 1
  rw [hyperFamily,hyperMix_read] at h₀ h₁
  change α*(t:ℝ)=0 at h₀
  change β*Real.sinh t*Real.exp t=0 at h₁
  exact ⟨(mul_eq_zero.mp h₀).resolve_right ht.ne',
    (mul_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right (Real.exp_ne_zero t))).resolve_right
      ((Real.sinh_pos_iff.mpr ht).ne')⟩

/-- No positive time is conjugate to zero along the original real
unit-speed geodesic in the negative-curvature metric. -/
theorem hyper_no_positive_conjugate (Y : SmoothAlongField hyperLine.toC1Curve)
    (hY : IsJacobi hyperLogMetric hyperLine hyperLine_geodesic Y)
    (h0 : Y.toFun zeroTime=0) (t : ↥allTime) (ht : 0<(t:ℝ))
    (hzero : Y.toFun t=0) : ∀ r : ↥allTime, Y.toFun r=0 := by
  obtain ⟨α,β,h⟩ := hyper_zero_initial_classification Y hY h0
  rw [h] at hzero
  obtain ⟨ha,hb⟩ := hyperFamily_positive_zero α β t ht hzero
  intro r
  rw [h,ha,hb,hyperFamily_actual,zero_mul,zero_mul,zero_smul,zero_smul,add_zero]

end
end MathLibrary.DifferentialGeometry.HyperbolicJacobi
