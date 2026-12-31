import MathLibrary.DifferentialGeometry.CigarGeometry
import MathLibrary.DifferentialGeometry.DriftHarmonic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace MathLibrary.DifferentialGeometry.CigarAreaGrowth
open Set Filter MeasureTheory
open scoped Topology ContDiff
open MathLibrary.DifferentialGeometry.CigarGeometry
open MathLibrary.DifferentialGeometry.DriftHarmonic

noncomputable section

/-- Actual ordinary radial area integral, including angular period 2π.
This is the prior source's polar metric-ball volume, not an assigned closed formula. -/
def area (a L : ℝ) : ℝ := ∫ r in (0:ℝ)..L,2*Real.pi*scale a r
def weightedArea (a L : ℝ) : ℝ :=
  ∫ r in (0:ℝ)..L,2*Real.pi*density 1 (scale a) (potential a 0) r

theorem normalized_exp (a r : ℝ) :
    Real.exp (-potential a 0 r)=(Real.cosh (a*r))^2 := by
  rw [potential,show -(-2*Real.log (Real.cosh (a*r))+0)=
    Real.log (Real.cosh (a*r))+Real.log (Real.cosh (a*r)) by ring,
    Real.exp_add,Real.exp_log (Real.cosh_pos _),pow_two]

theorem weight_density {a : ℝ} (ha : 0<a) (r : ℝ) :
    density 1 (scale a) (potential a 0) r=(1/a)*Real.sinh (a*r)*Real.cosh (a*r) := by
  rw [density,pow_one,normalized_exp,scale,Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos (a*r)).ne']

def areaPrimitive (a r : ℝ) : ℝ := (2*Real.pi/a^2)*Real.log (Real.cosh (a*r))
def weightedPrimitive (a r : ℝ) : ℝ := (Real.pi/a^2)*(Real.sinh (a*r))^2

theorem areaPrimitive_hasDeriv {a : ℝ} (ha : 0<a) (r : ℝ) :
    HasDerivAt (areaPrimitive a) (2*Real.pi*scale a r) r := by
  have HC : HasDerivAt (fun x=>Real.cosh (a*x)) (Real.sinh (a*r)*a) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (a*r)).comp r ((hasDerivAt_id r).const_mul a)
  have HL := (Real.hasDerivAt_log (Real.cosh_pos (a*r)).ne').comp r HC
  have H := HL.const_mul (2*Real.pi/a^2)
  change HasDerivAt (areaPrimitive a) _ r at H
  convert H using 1
  rw [scale,Real.tanh_eq_sinh_div_cosh]
  field_simp [ha.ne',(Real.cosh_pos (a*r)).ne']

theorem weightedPrimitive_hasDeriv {a : ℝ} (ha : 0<a) (r : ℝ) :
    HasDerivAt (weightedPrimitive a) (2*Real.pi*density 1 (scale a) (potential a 0) r) r := by
  have HS : HasDerivAt (fun x=>Real.sinh (a*x)) (Real.cosh (a*r)*a) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (a*r)).comp r ((hasDerivAt_id r).const_mul a)
  have H := (HS.pow 2).const_mul (Real.pi/a^2)
  change HasDerivAt (weightedPrimitive a) _ r at H
  convert H using 1
  rw [weight_density ha]
  field_simp [ha.ne']; ring

theorem ordinary_area_exact {a : ℝ} (ha : 0<a) (L : ℝ) :
    area a L=(2*Real.pi/a^2)*Real.log (Real.cosh (a*L)) := by
  have C : Continuous (scale a) := continuous_iff_continuousAt.mpr
    (fun r=>(scale_hasDeriv ha r).continuousAt)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r (_ : r∈uIcc (0:ℝ) L)=>areaPrimitive_hasDeriv ha r)
    ((continuous_const.mul C).intervalIntegrable 0 L)
  simpa [area,areaPrimitive] using H

theorem weighted_area_exact {a : ℝ} (ha : 0<a) (L : ℝ) :
    weightedArea a L=(Real.pi/a^2)*(Real.sinh (a*L))^2 := by
  have C : Continuous (density 1 (scale a) (potential a 0)) := by
    rw [show density 1 (scale a) (potential a 0)=fun r=>(1/a)*Real.sinh (a*r)*Real.cosh (a*r) from funext (weight_density ha)]
    exact (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r (_ : r∈uIcc (0:ℝ) L)=>weightedPrimitive_hasDeriv ha r)
    ((continuous_const.mul C).intervalIntegrable 0 L)
  simpa [weightedArea,weightedPrimitive] using H

theorem exp_decay {a : ℝ} (ha : 0<a) :
    Tendsto (fun L : ℝ=>Real.exp (-2*(a*L))) atTop (𝓝 0) := by
  have H := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (show 0<2*a by positivity))
  convert H using 1
  funext L
  change Real.exp (-2*(a*L))=Real.exp (-(2*a*L))
  congr 1
  ring

theorem logcosh_exact (x : ℝ) :
    Real.log (Real.cosh x)=x-Real.log 2+Real.log (1+Real.exp (-2*x)) := by
  have hE : Real.exp x*Real.exp (-2*x)=Real.exp (-x) := by
    rw [←Real.exp_add,show x+(-2*x)= -x by ring]
  have H : Real.cosh x=Real.exp x*(1+Real.exp (-2*x))/2 := by
    rw [Real.cosh_eq,mul_add,mul_one,hE]
  rw [H,Real.log_div (mul_pos (Real.exp_pos _) (by positivity)).ne' (by norm_num),
    Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]
  ring

theorem logcosh_remainder {a : ℝ} (ha : 0<a) :
    Tendsto (fun L=>Real.log (Real.cosh (a*L))-(a*L-Real.log 2)) atTop (𝓝 0) := by
  have H : Tendsto (fun L=>Real.log (1+Real.exp (-2*(a*L)))) atTop (𝓝 0) := by
    have H1 : Tendsto (fun L=>1+Real.exp (-2*(a*L))) atTop (𝓝 (1:ℝ)) := by
      simpa using (tendsto_const_nhds.add (exp_decay ha))
    simpa using ((Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp H1)
  exact H.congr (fun L=>by rw [logcosh_exact]; ring)

def areaError (a L : ℝ) : ℝ := -Real.log 2+Real.log (1+Real.exp (-2*(a*L)))

theorem areaError_limit {a : ℝ} (ha : 0<a) : Tendsto (areaError a) atTop (𝓝 (-Real.log 2)) := by
  have H : Tendsto (fun L=>Real.log (1+Real.exp (-2*(a*L)))) atTop (𝓝 0) := by
    have H1 : Tendsto (fun L=>1+Real.exp (-2*(a*L))) atTop (𝓝 (1:ℝ)) := by
      simpa using (tendsto_const_nhds.add (exp_decay ha))
    simpa using ((Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp H1)
  change Tendsto (fun L=> -Real.log 2+Real.log (1+Real.exp (-2*(a*L)))) atTop _
  simpa using (tendsto_const_nhds.add H)

theorem ordinary_area_asymptotic {a : ℝ} (ha : 0<a) :
    Tendsto (fun L=>area a L/((2*Real.pi/a)*L)) atTop (𝓝 1) := by
  have H0 : Tendsto (fun L=>areaError a L/(a*L)) atTop (𝓝 0) :=
    (areaError_limit ha).div_atTop (tendsto_id.const_mul_atTop ha)
  have H : Tendsto (fun L=>1+areaError a L/(a*L)) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds.add H0)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [ordinary_area_exact ha,logcosh_exact,areaError]
  field_simp [ha.ne',hL.ne',Real.pi_ne_zero]; ring

theorem sinh_exp_scaled (x : ℝ) :
    Real.sinh x=(Real.exp x/2)*(1-Real.exp (-2*x)) := by
  have hE : Real.exp x*Real.exp (-2*x)=Real.exp (-x) := by
    rw [←Real.exp_add,show x+(-2*x)= -x by ring]
  rw [Real.sinh_eq]
  calc
    _=(Real.exp x-Real.exp x*Real.exp (-2*x))/2 := by rw [hE]
    _=_ := by ring

theorem weighted_ratio_exact {a : ℝ} (ha : 0<a) (L : ℝ) :
    weightedArea a L/(Real.pi*Real.exp (2*a*L)/(4*a^2))=(1-Real.exp (-2*(a*L)))^2 := by
  rw [weighted_area_exact ha,sinh_exp_scaled,
    show 2*a*L=a*L+a*L by ring,Real.exp_add]
  field_simp [ha.ne',Real.pi_ne_zero,(Real.exp_pos (a*L)).ne']
  ring

theorem weighted_area_asymptotic {a : ℝ} (ha : 0<a) :
    Tendsto (fun L=>weightedArea a L/(Real.pi*Real.exp (2*a*L)/(4*a^2))) atTop (𝓝 1) := by
  have H : Tendsto (fun L=> (1-Real.exp (-2*(a*L)))^2) atTop (𝓝 (1:ℝ)) := by
    simpa using ((tendsto_const_nhds.sub (exp_decay ha)).pow 2 :
      Tendsto (fun L=> (1-Real.exp (-2*(a*L)))^2) atTop (𝓝 (((1:ℝ)-0)^2)))
  exact H.congr (fun L=>(weighted_ratio_exact ha L).symm)

/-- The normalized weighted measure is infinite (ball volume tends
to +∞), not merely a formal comparison of two coefficients. -/
theorem weighted_volume_infinite {a : ℝ} (ha : 0<a) :
    Tendsto (weightedArea a) atTop atTop := by
  have HE : Tendsto (fun L : ℝ=> Real.exp (2*a*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (show 0<2*a by positivity))
  have Hlow : Tendsto (fun L : ℝ=> (Real.pi/(16*a^2))*Real.exp (2*a*L)) atTop atTop :=
    HE.const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ Hlow
  have Hsoon : ∀ᶠ L in atTop,Real.exp (-2*(a*L))<1/2 :=
    (exp_decay ha).eventually_lt_const (by norm_num)
  filter_upwards [Hsoon] with L hL
  have HD : 0<Real.pi*Real.exp (2*a*L)/(4*a^2) := by positivity
  have HR := weighted_ratio_exact ha L
  have HM := (div_eq_iff HD.ne').mp HR
  rw [HM]
  calc
    _ = (Real.pi*Real.exp (2*a*L)/(4*a^2))*(1/4) := by ring
    _ ≤ _ := by
      rw [mul_comm ((1-Real.exp (-2*(a*L)))^2)]
      apply mul_le_mul_of_nonneg_left _ HD.le
      have Hh : (1/2:ℝ)≤1-Real.exp (-2*(a*L)) := by linarith
      have HS := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) Hh
      nlinarith

/-- Source's actual scalar curvature R=2K on the cigar. -/
def scalarCurvature (a r : ℝ) : ℝ := 2*gauss a r

theorem scalar_deriv (a r : ℝ) :
    deriv (scalarCurvature a) r= -8*a^3*Real.sinh (a*r)/(Real.cosh (a*r))^3 := by
  have HC : HasDerivAt (fun x=>Real.cosh (a*x)) (Real.sinh (a*r)*a) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (a*r)).comp r ((hasDerivAt_id r).const_mul a)
  have H := (hasDerivAt_const r (4*a^2)).div (HC.pow 2) (pow_ne_zero 2 (Real.cosh_pos (a*r)).ne')
  have Hf : scalarCurvature a=(fun x=>4*a^2/(Real.cosh (a*x))^2) := by
    funext x; unfold scalarCurvature gauss; ring
  rw [Hf]
  change HasDerivAt (fun x=>4*a^2/(Real.cosh (a*x))^2) _ r at H
  rw [H.deriv]
  simp only [Pi.pow_apply]
  field_simp [(Real.cosh_pos (a*r)).ne']; ring

/-- Actual weighted boundary flux of grad R through the circle.
The divergence reader is the previous radial drift operator. -/
def angularFlux (a r : ℝ) : ℝ :=
  2*Real.pi*flux 1 (scale a) (potential a 0) (scalarCurvature a) r

theorem angularFlux_exact {a : ℝ} (ha : 0<a) (r : ℝ) :
    angularFlux a r= -16*Real.pi*a^2*(Real.tanh (a*r))^2 := by
  rw [angularFlux,flux,weight_density ha,scalar_deriv,Real.tanh_eq_sinh_div_cosh]
  field_simp [ha.ne',(Real.cosh_pos (a*r)).ne']; ring

theorem angularFlux_pole {a : ℝ} (ha : 0<a) : angularFlux a 0=0 := by
  rw [angularFlux_exact ha]
  simp

theorem angularFlux_limit {a : ℝ} (ha : 0<a) :
    Tendsto (angularFlux a) atTop (𝓝 (-16*Real.pi*a^2)) := by
  have H : Tendsto (fun r=> -16*Real.pi*a^2*(Real.tanh (a*r))^2) atTop (𝓝 (-16*Real.pi*a^2)) := by
    simpa using (tendsto_const_nhds.mul ((tanh_scaled_limit ha).pow 2) :
      Tendsto (fun r=> -16*Real.pi*a^2*(Real.tanh (a*r))^2) atTop (𝓝 ((-16*Real.pi*a^2)*1^2)))
  exact H.congr (fun r=>(angularFlux_exact ha r).symm)

theorem angularFlux_smooth {a : ℝ} (ha : 0<a) : ContDiff ℝ ∞ (angularFlux a) := by
  have H : angularFlux a=fun r=> -16*Real.pi*a^2*(Real.sinh (a*r)/Real.cosh (a*r))^2 := by
    funext r
    rw [angularFlux_exact ha,Real.tanh_eq_sinh_div_cosh]
  rw [H]
  have HS : ContDiff ℝ ∞ (fun r=>Real.sinh (a*r)) := Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)
  have HC : ContDiff ℝ ∞ (fun r=>Real.cosh (a*r)) := Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul ((HS.div HC (fun r=>(Real.cosh_pos (a*r)).ne')).pow 2)

def weightedDriftScalar (a r : ℝ) : ℝ :=
  2*Real.pi*density 1 (scale a) (potential a 0) r*
    drift 1 (scale a) (potential a 0) (scalarCurvature a) r

theorem weightedDrift_is_divergence {a : ℝ} (ha : 0<a) {r : ℝ} (hr : 0<r) :
    weightedDriftScalar a r=deriv (angularFlux a) r := by
  change weightedDriftScalar a r=deriv (fun x=>2*Real.pi*flux 1 (scale a) (potential a 0) (scalarCurvature a) x) r
  rw [weightedDriftScalar,drift,deriv_const_mul_field]
  calc
    _=2*Real.pi*(density 1 (scale a) (potential a 0) r*
      integrand 1 (scale a) (potential a 0) r)*deriv (flux 1 (scale a) (potential a 0) (scalarCurvature a)) r := by ring
    _=_ := by rw [density_inv_mul 1 (scale a) (potential a 0) (scale_pos ha hr),mul_one]

/-- Actual truncated weighted integral on any positive annulus;
the boundary contribution is computed, not assumed absent. -/
theorem weighted_annulus_flux {a : ℝ} (ha : 0<a) {b L : ℝ} (hb : 0<b) (hL : 0<L) :
    (∫ r in b..L,weightedDriftScalar a r)=angularFlux a L-angularFlux a b := by
  have H : ∀ r∈uIcc b L,weightedDriftScalar a r=deriv (angularFlux a) r := by
    intro r hr
    exact weightedDrift_is_divergence ha ((lt_min hb hL).trans_le hr.1)
  rw [intervalIntegral.integral_congr H]
  have S := angularFlux_smooth ha
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _=>(S.differentiable (by simp) r).hasDerivAt)
    ((S.continuous_deriv (by simp)).intervalIntegrable b L)

/-- The actual boundary limit does not disappear; the source's
closed-manifold integration step cannot be blindly applied here. -/
theorem cigar_boundary_obstruction {a : ℝ} (ha : 0<a) :
    Tendsto (angularFlux a) atTop (𝓝 (-16*Real.pi*a^2)) ∧
    -16*Real.pi*a^2≠0 ∧ angularFlux a 0=0 := by
  have H : 0<16*Real.pi*a^2 := by positivity
  have Hne : -16*Real.pi*a^2≠0 := by
    rw [show -16*Real.pi*a^2= -(16*Real.pi*a^2) by ring]
    exact neg_ne_zero.mpr H.ne'
  exact ⟨angularFlux_limit ha,Hne,angularFlux_pole ha⟩

/-- Math Workspace anchor: h-e7cf0268ef9d0048
Ex45.4: actual growth and explicit nonvanishing boundary flux.
The source's prior geometric polar ball and weighted density readings
are retained; no claim of a general closed-manifold divergence theorem. -/
theorem cigar_area_growth {a : ℝ} (ha : 0<a) :
    Tendsto (fun L=>area a L/((2*Real.pi/a)*L)) atTop (𝓝 1) ∧
    Tendsto (fun L=>weightedArea a L/(Real.pi*Real.exp (2*a*L)/(4*a^2))) atTop (𝓝 1) ∧
    Tendsto (weightedArea a) atTop atTop ∧
    Tendsto (angularFlux a) atTop (𝓝 (-16*Real.pi*a^2)) ∧ -16*Real.pi*a^2≠0 := by
  exact ⟨ordinary_area_asymptotic ha,weighted_area_asymptotic ha,weighted_volume_infinite ha,
    angularFlux_limit ha,(cigar_boundary_obstruction ha).2.1⟩

end
end MathLibrary.DifferentialGeometry.CigarAreaGrowth
