import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.DifferentialGeometry.CigarGeometry
open Set Filter
open scoped Topology
noncomputable section

/-- Exact radius scale and potential from the source (45.4). -/
def scale (a r : ℝ) : ℝ := (1/a)*Real.tanh (a*r)
def potential (a c r : ℝ) : ℝ := -2*Real.log (Real.cosh (a*r))+c

theorem scale_zero (a : ℝ) : scale a 0=0 := by simp [scale]
theorem scale_pos {a r : ℝ} (ha : 0<a) (hr : 0<r) : 0<scale a r := by
  rw [scale,Real.tanh_eq_sinh_div_cosh]
  exact mul_pos (div_pos one_pos ha) (div_pos (Real.sinh_pos_iff.mpr (mul_pos ha hr)) (Real.cosh_pos _))

/-- Actual differentiation of the source radius scale. -/
theorem scale_hasDeriv {a : ℝ} (ha : 0<a) (r : ℝ) :
    HasDerivAt (scale a) (1/(Real.cosh (a*r))^2) r := by
  have Hx := (hasDerivAt_id r).const_mul a
  have HS : HasDerivAt (fun x=>Real.sinh (a*x)) (Real.cosh (a*r)*a) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (a*r)).comp r Hx
  have HC : HasDerivAt (fun x=>Real.cosh (a*x)) (Real.sinh (a*r)*a) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (a*r)).comp r Hx
  have HH := (HS.div HC (Real.cosh_pos (a*r)).ne').const_mul (1/a)
  convert HH using 1
  · funext x
    change (1/a)*Real.tanh (a*x)=(1/a)*(Real.sinh (a*x)/Real.cosh (a*x))
    rw [Real.tanh_eq_sinh_div_cosh]
  · calc
      1/(Real.cosh (a*r))^2=
          (1/a)*(a*((Real.cosh (a*r))^2-(Real.sinh (a*r))^2)/(Real.cosh (a*r))^2) := by
        rw [Real.cosh_sq_sub_sinh_sq]
        field_simp [ha.ne',(Real.cosh_pos (a*r)).ne']
      _=_ := by change _=(1/a)*((Real.cosh (a*r)*a*Real.cosh (a*r)-Real.sinh (a*r)*(Real.sinh (a*r)*a))/(Real.cosh (a*r))^2); ring

theorem scale_deriv {a : ℝ} (ha : 0<a) :
    deriv (scale a)=(fun r=>1/(Real.cosh (a*r))^2) := by
  funext r
  exact (scale_hasDeriv ha r).deriv

theorem scale_second {a : ℝ} (ha : 0<a) (r : ℝ) :
    deriv (deriv (scale a)) r= -2*a*Real.sinh (a*r)/(Real.cosh (a*r))^3 := by
  rw [scale_deriv ha]
  have HC : HasDerivAt (fun x=>Real.cosh (a*x)) (Real.sinh (a*r)*a) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (a*r)).comp r ((hasDerivAt_id r).const_mul a)
  have H := (hasDerivAt_const r (1:ℝ)).div (HC.pow 2) (pow_ne_zero 2 (Real.cosh_pos (a*r)).ne')
  change HasDerivAt (fun x=>1/(Real.cosh (a*x))^2) _ r at H
  rw [H.deriv]
  simp only [Pi.pow_apply]
  field_simp [(Real.cosh_pos (a*r)).ne']; ring

/-- The actual radial derivative of the potential. The source metric's
radial component equals one, so its squared gradient is the square
of this genuine derivative. -/
theorem potential_deriv (a c r : ℝ) :
    deriv (potential a c) r= -2*a*Real.tanh (a*r) := by
  have HC : HasDerivAt (fun x=>Real.cosh (a*x)) (Real.sinh (a*r)*a) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (a*r)).comp r ((hasDerivAt_id r).const_mul a)
  have HL := (Real.hasDerivAt_log (Real.cosh_pos (a*r)).ne').comp r HC
  have H := (HL.const_mul (-2 : ℝ)).add_const c
  change HasDerivAt (potential a c) _ r at H
  rw [H.deriv,Real.tanh_eq_sinh_div_cosh]
  ring

/-- The smooth expression for K matches the actual off-pole curvature
formula (45.1), rather than defining a curve's curvature arbitrarily. -/
def gauss (a r : ℝ) : ℝ := 2*a^2/(Real.cosh (a*r))^2

theorem gauss_off_pole {a r : ℝ} (ha : 0<a) (hr : 0<r) :
    -deriv (deriv (scale a)) r/scale a r=gauss a r := by
  rw [scale_second ha,scale,gauss,Real.tanh_eq_sinh_div_cosh]
  field_simp [ha.ne',(Real.cosh_pos (a*r)).ne',
    (Real.sinh_pos_iff.mpr (mul_pos ha hr)).ne']

theorem gauss_continuous (a : ℝ) : Continuous (gauss a) := by
  exact continuous_const.div (((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2))
    (fun r=>pow_ne_zero 2 (Real.cosh_pos (a*r)).ne')

theorem gauss_pole (a : ℝ) : gauss a 0=2*a^2 := by simp [gauss]

/-- Smoothly attached pole: the off-pole actual curvature has this
continuous limit. Thus the original smooth geometric reading must
have this value, without dividing by f(0)=0. -/
theorem gauss_pole_limit {a : ℝ} (ha : 0<a) :
    Tendsto (fun r=> -deriv (deriv (scale a)) r/scale a r) (𝓝[Set.Ioi 0] 0) (𝓝 (2*a^2)) := by
  have H := ((gauss_continuous a).tendsto 0).mono_left
    (nhdsWithin_le_nhds : 𝓝[Ioi (0:ℝ)] 0 ≤ 𝓝 0)
  rw [gauss_pole] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (gauss_off_pole ha hr).symm

/-- The source 2-dimensional scalar curvature is 2K, and the unit
radial coordinate identifies |∇u|² with the genuine derivative square.
The Hamilton quantity is therefore computed from actual functions. -/
def hamilton (a c r : ℝ) : ℝ := 2*gauss a r+(deriv (potential a c) r)^2

theorem hamilton_exact (a c r : ℝ) : hamilton a c r=4*a^2 := by
  rw [hamilton,gauss,potential_deriv,Real.tanh_eq_sinh_div_cosh]
  calc
    _=4*a^2*((1+(Real.sinh (a*r))^2)/(Real.cosh (a*r))^2) := by
      field_simp [(Real.cosh_pos (a*r)).ne']; ring
    _=_ := by
      rw [show 1+(Real.sinh (a*r))^2=(Real.cosh (a*r))^2 by
        linarith [Real.cosh_sq_sub_sinh_sq (a*r)],
        div_self (pow_ne_zero 2 (Real.cosh_pos (a*r)).ne'),mul_one]

/-- Standard hyperbolic quotient normalized by its positive
exponential, so the actual limiting radius is rigorous. -/
theorem tanh_exp_ratio (r : ℝ) :
    Real.tanh r=(1-Real.exp (-2*r))/(1+Real.exp (-2*r)) := by
  have HH : Real.exp (-2*r)=(Real.exp (-r))^2 := by
    rw [show -2*r= -r+ -r by ring,Real.exp_add,pow_two]
  rw [Real.tanh_eq,HH,Real.exp_neg]
  have hp:=Real.exp_pos r
  have hsum : Real.exp r+(Real.exp r)⁻¹≠0 :=
    (add_pos hp (inv_pos.mpr hp)).ne'
  have hden : 1+((Real.exp r)⁻¹)^2≠0 := by positivity
  field_simp [hp.ne',hsum,hden]

theorem tanh_scaled_limit {a : ℝ} (ha : 0<a) :
    Tendsto (fun r=>Real.tanh (a*r)) atTop (𝓝 1) := by
  have H0 : Tendsto (fun r : ℝ => Real.exp (-2*(a*r))) atTop (𝓝 0) := by
    have h2 : 0<2*a := by positivity
    have HH := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop h2)
    convert HH using 1
    funext r
    change Real.exp (-2*(a*r))=Real.exp (-(2*a*r))
    congr 1
    ring
  have HL : Tendsto (fun r : ℝ => (1-Real.exp (-2*(a*r)))/(1+Real.exp (-2*(a*r)))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub H0).div (tendsto_const_nhds.add H0)
      (show (1:ℝ)+0≠0 by norm_num)
  exact HL.congr (fun r=>(tanh_exp_ratio (a*r)).symm)

theorem scale_limit {a : ℝ} (ha : 0<a) :
    Tendsto (scale a) atTop (𝓝 (1/a)) := by
  change Tendsto (fun r=>(1/a)*Real.tanh (a*r)) atTop (𝓝 (1/a))
  simpa only [mul_one] using (tendsto_const_nhds.mul (tanh_scaled_limit ha) :
    Tendsto (fun r=> (1/a)*Real.tanh (a*r)) atTop (𝓝 ((1/a)*1)))

/-- Genuine circumference of the actual constant-radius circle
under g=dρ²+f(ρ)²dϑ², with source angular period 2π. -/
def circumference (a r : ℝ) : ℝ := 2*Real.pi*scale a r

theorem circumference_limit {a : ℝ} (ha : 0<a) :
    Tendsto (circumference a) atTop (𝓝 (2*Real.pi/a)) := by
  have H : Tendsto (fun r=>2*Real.pi*scale a r) atTop (𝓝 (2*Real.pi*(1/a))) :=
    tendsto_const_nhds.mul (scale_limit ha)
  simpa [circumference,div_eq_mul_inv] using H

/-- Math Workspace anchor: h-92c1f2830a28a772
Ex45.2: actual curvature at the attached pole, Hamilton constant
at every radial point, and the genuine infinite-end circumference. -/
theorem cigar_a_two (c : ℝ) :
    gauss 2 0=8 ∧
    Tendsto (fun r=> -deriv (deriv (scale 2)) r/scale 2 r) (𝓝[Ioi (0:ℝ)] 0) (𝓝 8) ∧
    (∀ r,hamilton 2 c r=16) ∧
    Tendsto (circumference 2) atTop (𝓝 Real.pi) := by
  refine ⟨by norm_num [gauss],?_,?_,?_⟩
  · have H:=gauss_pole_limit (a:=2) (by norm_num)
    norm_num at H
    exact H
  · intro r
    rw [hamilton_exact]
    norm_num
  · convert circumference_limit (a:=2) (by norm_num) using 1
    congr 1
    ring

end
end MathLibrary.DifferentialGeometry.CigarGeometry
