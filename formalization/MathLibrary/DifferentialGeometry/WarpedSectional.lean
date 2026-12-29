import MathLibrary.DifferentialGeometry.RicciCurvature
import MathLibrary.DifferentialGeometry.WarpedCoordinate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace MathLibrary.DifferentialGeometry.WarpedSectional
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.SectionalCurvature
open MathLibrary.DifferentialGeometry.RicciCurvature
open MathLibrary.DifferentialGeometry.LineParallel
open MathLibrary.DifferentialGeometry.WarpedCoordinate

noncomputable section
local notation "Plane" => Euclidean 2
section General
variable {I J : Opens ℝ} [Nonempty ↥I] [Nonempty ↥J]
variable (b : Scalar (realDomain I)) (hb : ∀ x, 0<b x)

theorem warp_basis_reading (p : Strip I J) :
    (warpMetric (J:=J) b hb).bilinear p (tangentBasis p 0) (tangentBasis p 0)=1 ∧
    (warpMetric (J:=J) b hb).bilinear p (tangentBasis p 0) (tangentBasis p 1)=0 ∧
    (warpMetric (J:=J) b hb).bilinear p (tangentBasis p 1) (tangentBasis p 1)=B b p ^ 2 := by
  change warpTensor b p _ _ = _ ∧ warpTensor b p _ _ = _ ∧ warpTensor b p _ _ = _
  simp [warp_reading,stripDx_basis]

theorem warp_curvature_actual (p : Strip I J) :
    curvatureAt (leviCivita (warpMetric (J:=J) b hb)) p
      (tangentBasis p 0) (tangentBasis p 1) (tangentBasis p 1) =
        (-(B b p * B₂ b p)) • tangentBasis p 0 := by
  rw [← unit_realization 0 p,← unit_realization 1 p,curvatureAt_fields]
  change realize (curvature (warpNabla b hb) P Q Q) p = _
  rw [warp_curvature_PQQ,scale_realization]
  rfl

theorem warp_gram (p : Strip I J) :
    gramDet (warpMetric (J:=J) b hb) p (tangentBasis p 0) (tangentBasis p 1)=B b p ^2 := by
  obtain ⟨h00,h01,h11⟩ := warp_basis_reading (J:=J) b hb p
  simp [gramDet,h00,h01,h11]

theorem warp_numerator (p : Strip I J) :
    curvature4 (warpMetric (J:=J) b hb) p
      (tangentBasis p 0) (tangentBasis p 1) (tangentBasis p 1) (tangentBasis p 0) =
        -(B b p * B₂ b p) := by
  obtain ⟨h00,_,_⟩ := warp_basis_reading (J:=J) b hb p
  rw [curvature4,warp_curvature_actual,map_smul,LinearMap.smul_apply,smul_eq_mul,h00,mul_one]

/-- Math Workspace anchor: h-bca5f678fe5981f1
The actual sectional curvature of the genuine warped strip metric,
using the true coordinate tangent basis and proved curvature numerator. -/
theorem warp_sectional (p : Strip I J) :
    sectionalCurvature (warpMetric (J:=J) b hb) p (wholeSection p rfl) =
      -(B₂ b p)/B b p := by
  let e := tangentBasis p
  have h : (0 : Fin 2)≠1 := by decide
  let σ := spanPlane p e 0 1 h
  have hσ := unique_section_in_two p rfl σ
  let eσ := spanPlaneBasis p e 0 1 h
  have h0 : (eσ 0 : Tangent Plane p)=e 0 := by
    change (Basis.span (pairVec_li p e 0 1 h) 0 : Tangent Plane p)=e 0
    rw [Basis.coe_span_apply]
    simp [pairVec,pairIndex]
  have h1 : (eσ 1 : Tangent Plane p)=e 1 := by
    change (Basis.span (pairVec_li p e 0 1 h) 1 : Tangent Plane p)=e 1
    rw [Basis.coe_span_apply]
    simp [pairVec,pairIndex]
  rw [← hσ,sectionalCurvature_eq _ _ σ eσ,h0,h1,sectionalRatio]
  change curvature4 _ p (tangentBasis p 0) (tangentBasis p 1) (tangentBasis p 1) (tangentBasis p 0) /
    gramDet _ p (tangentBasis p 0) (tangentBasis p 1) = _
  rw [warp_numerator,warp_gram]
  field_simp [(B_pos b hb p).ne']

theorem warp_sectional_ordinary (p : Strip I J) :
    sectionalCurvature (warpMetric (J:=J) b hb) p (wholeSection p rfl) =
      -(deriv (deriv (chartFunction b ∘ lineHomeomorph.symm)) ((p:Plane) 0))/b (firstPoint p) := by
  rw [warp_sectional,(warp_ordinary_derivatives b p).2]
  rfl

end General

/-- Restrict an actual smooth real function to the true open interval. -/
def restrictedScalar (I : Opens ℝ) (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) :
    Scalar (realDomain I) :=
  ⟨fun p => f ((p:Line) 0),
    hf.contMDiff.comp ((EuclideanSpace.proj (0:Fin 1) : Line →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_subtype_val)⟩

theorem restricted_chart_eventual (I : Opens ℝ) [Nonempty ↥I] (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f)
    (x : ℝ) (hx : x∈I) :
    chartFunction (restrictedScalar I f hf) ∘ lineHomeomorph.symm =ᶠ[𝓝 x] f := by
  filter_upwards [I.isOpen.mem_nhds hx] with t ht
  have hmem : lineHomeomorph.symm t ∈ realDomain I := by
    change lineHomeomorph (lineHomeomorph.symm t) ∈ I
    simpa only [lineHomeomorph.apply_symm_apply] using ht
  have htarget : lineHomeomorph.symm t ∈ (coordinates (realDomain I)).target := by
    rwa [coordinates_target]
  change f (((coordinates (realDomain I)).symm (lineHomeomorph.symm t) : Line) 0)=f t
  rw [← coordinates_apply ((coordinates (realDomain I)).symm (lineHomeomorph.symm t)),
    (coordinates (realDomain I)).right_inv htarget]
  change f (lineHomeomorph (lineHomeomorph.symm t))=f t
  rw [lineHomeomorph.apply_symm_apply]

theorem restricted_second_deriv (I : Opens ℝ) [Nonempty ↥I] (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f)
    (x : ℝ) (hx : x∈I) :
    deriv (deriv (chartFunction (restrictedScalar I f hf) ∘ lineHomeomorph.symm)) x =
      deriv (deriv f) x := by
  have H : deriv (chartFunction (restrictedScalar I f hf) ∘ lineHomeomorph.symm) =ᶠ[𝓝 x] deriv f := by
    filter_upwards [I.isOpen.mem_nhds hx] with t ht
    exact (restricted_chart_eventual I f hf t ht).deriv_eq
  exact H.deriv_eq

theorem restricted_sectional {I J : Opens ℝ} [Nonempty ↥I] [Nonempty ↥J]
    (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x∈I,0<f x) (p : Strip I J) :
    sectionalCurvature (warpMetric (J:=J) (restrictedScalar I f hf)
      (fun q => hpos ((q:Line) 0) q.property)) p (wholeSection p rfl) =
      -(deriv (deriv f) ((p:Plane) 0))/f ((p:Plane) 0) := by
  rw [warp_sectional_ordinary,restricted_second_deriv I f hf _ p.property.1]
  change -_ / f (lineHomeomorph (firstPoint p : Line)) = _
  rw [show lineHomeomorph (firstPoint p : Line)=(p:Plane) 0 from xLinear_real _]

def realAxis : Opens ℝ := ⊤
instance realAxis_nonempty : Nonempty ↥realAxis := ⟨⟨0,by simp [realAxis]⟩⟩

def quadFun (x : ℝ) : ℝ := 1+x^2
theorem quadFun_smooth : ContDiff ℝ ∞ quadFun := contDiff_const.add (contDiff_id.pow 2)
theorem quadFun_pos (x : ℝ) : 0<quadFun x := by unfold quadFun; positivity

theorem quad_derivative (x : ℝ) : deriv quadFun x=2*x := by
  have H := (hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id' x).pow 2)
  change HasDerivAt quadFun _ x at H
  rw [H.deriv]
  ring

theorem quad_second (x : ℝ) : deriv (deriv quadFun) x=2 := by
  have H : deriv quadFun = fun x => 2*x := funext quad_derivative
  rw [H]
  simpa using ((hasDerivAt_id' x).const_mul (2:ℝ)).deriv

def quadMetric : Metric (stripDomain realAxis realAxis) :=
  warpMetric (J:=realAxis) (restrictedScalar realAxis quadFun quadFun_smooth)
    (fun q => quadFun_pos ((q:Line) 0))

/-- Math Workspace anchor: h-4b2a380ebc4a4b4f
Actual curvature of the full-plane polynomial warped metric. -/
theorem quad_curvature (p : Strip realAxis realAxis) :
    sectionalCurvature quadMetric p (wholeSection p rfl)= -2/(1+((p:Plane) 0)^2) := by
  unfold quadMetric
  rw [restricted_sectional quadFun quadFun_smooth (fun x _ => quadFun_pos x) p,quad_second]
  rfl

theorem quad_curvature_negative (p : Strip realAxis realAxis) :
    sectionalCurvature quadMetric p (wholeSection p rfl)<0 := by
  rw [quad_curvature]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem quad_scalar (p : Strip realAxis realAxis) :
    scalarCurvature quadMetric p= -4/(1+((p:Plane) 0)^2) := by
  rw [scalar_two_dim quadMetric p rfl,quad_curvature]
  ring

theorem quad_scalar_negative (p : Strip realAxis realAxis) : scalarCurvature quadMetric p<0 := by
  rw [quad_scalar]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem quad_curvature_limit (a : ℝ) :
    Tendsto (fun x:ℝ => a/(1+x^2)) (Filter.comap abs atTop) (𝓝 0) := by
  have h : Tendsto (fun x:ℝ => |x|) (Filter.comap abs atTop) atTop := tendsto_comap
  have hden : Tendsto (fun x:ℝ => 1+x^2) (Filter.comap abs atTop) atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [h.eventually (eventually_ge_atTop (max 1 r))] with x hx
    have h1 : 1≤|x| := (le_max_left _ _).trans hx
    have hr : r≤|x| := (le_max_right _ _).trans hx
    have H := mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg x)
    rw [sub_mul,one_mul,← sq, sq_abs] at H
    linarith
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul a

theorem quad_both_limits :
    Tendsto (fun x:ℝ => -2/(1+x^2)) (Filter.comap abs atTop) (𝓝 0) ∧
    Tendsto (fun x:ℝ => -4/(1+x^2)) (Filter.comap abs atTop) (𝓝 0) :=
  ⟨quad_curvature_limit (-2),quad_curvature_limit (-4)⟩

def cosBand : Opens ℝ := ⟨Ioo (-(Real.pi/4)) (Real.pi/4),isOpen_Ioo⟩
instance cosBand_nonempty : Nonempty ↥cosBand := ⟨⟨0,by constructor <;> linarith [Real.pi_pos]⟩⟩

def bandFun (x : ℝ) : ℝ := Real.cos (2*x)
theorem bandFun_smooth : ContDiff ℝ ∞ bandFun :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

theorem bandFun_pos (x : ℝ) (hx : x ∈ cosBand) : 0<bandFun x := by
  change 0<Real.cos (2*x)
  apply Real.cos_pos_of_mem_Ioo
  have hl := hx.1
  have hu := hx.2
  constructor <;> linarith

theorem band_first (x : ℝ) : deriv bandFun x= -2*Real.sin (2*x) := by
  have H := (Real.hasDerivAt_cos (2*x)).comp x ((hasDerivAt_id' x).const_mul (2:ℝ))
  change HasDerivAt bandFun _ x at H
  rw [H.deriv]
  ring

theorem band_second (x : ℝ) : deriv (deriv bandFun) x= -4*bandFun x := by
  have H : deriv bandFun=fun x => -2*Real.sin (2*x) := funext band_first
  rw [H]
  have H' := ((Real.hasDerivAt_sin (2*x)).comp x ((hasDerivAt_id' x).const_mul (2:ℝ))).const_mul (-2:ℝ)
  change HasDerivAt (fun x : ℝ => -2*Real.sin (2*x)) _ x at H'
  rw [H'.deriv]
  unfold bandFun
  ring

def bandMetric : Metric (stripDomain cosBand realAxis) :=
  warpMetric (J:=realAxis) (restrictedScalar cosBand bandFun bandFun_smooth)
    (fun q => bandFun_pos ((q:Line) 0) q.property)

/-- Math Workspace anchor: h-a441cb83067bc59c
Actual constant sectional curvature four on the valid open strip. -/
theorem band_curvature (p : Strip cosBand realAxis) :
    sectionalCurvature bandMetric p (wholeSection p rfl)=4 := by
  unfold bandMetric
  rw [restricted_sectional bandFun bandFun_smooth bandFun_pos p,band_second]
  field_simp [(bandFun_pos ((p:Plane) 0) p.property.1).ne']

theorem band_end_values : bandFun (-(Real.pi/4))=0 ∧ bandFun (Real.pi/4)=0 := by
  unfold bandFun
  constructor
  · rw [show 2 * (-(Real.pi/4))=-(Real.pi/2) by ring,Real.cos_neg,Real.cos_pi_div_two]
  · rw [show 2 * (Real.pi/4)=Real.pi/2 by ring,Real.cos_pi_div_two]

/-- The same smooth coefficient expression can be evaluated in the full plane,
but does not define a Riemannian metric at either boundary point. -/
def bandExtensionTensor (p : Strip realAxis realAxis) : TangentBilin (ι:=Fin 2) p :=
  warpTensor (restrictedScalar realAxis bandFun bandFun_smooth) p

theorem bandExtension_warp (p : Strip realAxis realAxis) :
    B (J:=realAxis) (restrictedScalar realAxis bandFun bandFun_smooth) p = bandFun ((p:Plane) 0) := by
  change bandFun (lineHomeomorph (firstPoint p : Line)) = _
  rw [show lineHomeomorph (firstPoint p : Line)=(p:Plane) 0 from xLinear_real _]

theorem band_boundary_degenerate (p : Strip realAxis realAxis)
    (hp : (p:Plane) 0=-(Real.pi/4) ∨ (p:Plane) 0=Real.pi/4) :
    (tangentBasis p 1 : Tangent Plane p)≠0 ∧ bandExtensionTensor p (tangentBasis p 1) (tangentBasis p 1)=0 ∧
      bandExtensionTensor p (tangentBasis p 0) (tangentBasis p 0) *
        bandExtensionTensor p (tangentBasis p 1) (tangentBasis p 1) -
          (bandExtensionTensor p (tangentBasis p 0) (tangentBasis p 1))^2=0 := by
  have hz : bandFun ((p:Plane) 0)=0 := by
    rcases hp with hh|hh
    · rw [hh,band_end_values.1]
    · rw [hh,band_end_values.2]
  refine ⟨?_,?_,?_⟩
  · exact (tangentBasis p).ne_zero 1
  · simp [bandExtensionTensor,warp_reading,stripDx_basis,bandExtension_warp,hz]
  · simp [bandExtensionTensor,warp_reading,stripDx_basis,bandExtension_warp,hz]

end
end MathLibrary.DifferentialGeometry.WarpedSectional
