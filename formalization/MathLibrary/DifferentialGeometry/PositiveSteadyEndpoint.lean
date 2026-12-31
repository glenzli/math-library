import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace MathLibrary.DifferentialGeometry.PositiveSteadyEndpoint
open Set Filter MeasureTheory
open scoped Topology Real
noncomputable section

def parameter (C : ℝ) : ℝ := Real.sqrt (C/2)
theorem parameter_pos {C : ℝ} (hC : 0<C) : 0<parameter C := Real.sqrt_pos.2 (by positivity)
theorem parameter_exact {C : ℝ} (hC : 0<C) : 2*(parameter C)^2=C := by
  rw [parameter,Real.sq_sqrt (by positivity)]
  ring

def endpoint (a : ℝ) : ℝ := Real.pi/(2*a)
theorem endpoint_pos {a : ℝ} (ha : 0<a) : 0<endpoint a := by unfold endpoint; positivity
theorem endpoint_argument {a : ℝ} (ha : 0<a) : a*endpoint a=Real.pi/2 := by
  unfold endpoint
  field_simp [ha.ne']

/-- Actual positive-C solution's scale, not a prescribed singularity. -/
def scale (a r : ℝ) := (1/a)*Real.tan (a*r)

theorem argument_range {a r : ℝ} (ha : 0<a) (hr : r∈Ioo 0 (endpoint a)) :
    0<a*r ∧ a*r<Real.pi/2 := by
  exact ⟨mul_pos ha hr.1,
    (mul_lt_mul_of_pos_left hr.2 ha).trans_eq (endpoint_argument ha)⟩

theorem cos_pos {a r : ℝ} (ha : 0<a) (hr : r∈Ioo 0 (endpoint a)) :
    0<Real.cos (a*r) := by
  have h := argument_range ha hr
  exact Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans h.1,h.2⟩

theorem scale_pos {a r : ℝ} (ha : 0<a) (hr : r∈Ioo 0 (endpoint a)) :
    0<scale a r := by
  have h:=argument_range ha hr
  exact mul_pos (one_div_pos.mpr ha) (Real.tan_pos_of_pos_of_lt_pi_div_two h.1 h.2)

theorem scale_pole (a : ℝ) : scale a 0=0 := by simp [scale]

theorem scale_hasDeriv {a r : ℝ} (ha : 0<a) (hr : r∈Ioo 0 (endpoint a)) :
    HasDerivAt (scale a) (1/(Real.cos (a*r))^2) r := by
  have HT : HasDerivAt (fun x=>Real.tan (a*x)) ((1/(Real.cos (a*r))^2)*a) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tan (cos_pos ha hr).ne').comp r ((hasDerivAt_id r).const_mul a)
  have H := HT.const_mul (1/a)
  change HasDerivAt (scale a) _ r at H
  convert H using 1
  field_simp [ha.ne',(cos_pos ha hr).ne']

theorem scale_deriv {a r : ℝ} (ha : 0<a) (hr : r∈Ioo 0 (endpoint a)) :
    deriv (scale a) r=1/(Real.cos (a*r))^2 :=
  (scale_hasDeriv ha hr).deriv

/-- Real second derivative, using the interior formula on an actual
neighborhood; no derivative of a formula at its singular endpoint. -/
theorem scale_second {a r : ℝ} (ha : 0<a) (hr : r∈Ioo 0 (endpoint a)) :
    deriv (deriv (scale a)) r=2*a*(1/(Real.cos (a*r))^2)*Real.tan (a*r) := by
  have HE : deriv (scale a) =ᶠ[𝓝 r] (fun x=>1/(Real.cos (a*x))^2) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) (fun x hx=>scale_deriv ha hx)
  have HC : HasDerivAt (fun x=>Real.cos (a*x)) ((-Real.sin (a*r))*a) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (a*r)).comp r ((hasDerivAt_id r).const_mul a)
  have H := (hasDerivAt_const r (1:ℝ)).div (HC.pow 2) (pow_ne_zero 2 (cos_pos ha hr).ne')
  change HasDerivAt (fun x=>1/(Real.cos (a*x))^2) _ r at H
  rw [HE.deriv_eq,H.deriv,Real.tan_eq_sin_div_cos]
  simp only [Pi.pow_apply]
  field_simp [(cos_pos ha hr).ne']; ring

/-- Actual positive-C logarithmic potential and first-integral
equations; the scale really is the source solution. -/
def potential (a c r : ℝ) : ℝ := -2*Real.log (Real.cos (a*r))+c

theorem potential_deriv {a r : ℝ} (ha : 0<a) (hr : r∈Ioo 0 (endpoint a)) (c : ℝ) :
    deriv (potential a c) r=2*a^2*scale a r := by
  have HC : HasDerivAt (fun x=>Real.cos (a*x)) ((-Real.sin (a*r))*a) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (a*r)).comp r ((hasDerivAt_id r).const_mul a)
  have HL := (Real.hasDerivAt_log (cos_pos ha hr).ne').comp r HC
  have H := (HL.const_mul (-2:ℝ)).add_const c
  change HasDerivAt (potential a c) _ r at H
  rw [H.deriv,scale,Real.tan_eq_sin_div_cos]
  field_simp [ha.ne',(cos_pos ha hr).ne']

theorem first_integral {a r : ℝ} (ha : 0<a) (hr : r∈Ioo 0 (endpoint a)) :
    deriv (scale a) r=1+a^2*(scale a r)^2 := by
  rw [scale_deriv ha hr,scale,Real.tan_eq_sin_div_cos]
  field_simp [ha.ne',(cos_pos ha hr).ne']
  nlinarith [Real.sin_sq_add_cos_sq (a*r)]

/-- Actual source polar curvature K=-f''/f on its legitimate positive
scale domain (45.1). No value at the singular radius is interpreted. -/
def curvature (a r : ℝ) : ℝ := -deriv (deriv (scale a)) r/scale a r

theorem curvature_formula {a r : ℝ} (ha : 0<a) (hr : r∈Ioo 0 (endpoint a)) :
    curvature a r= -2*a^2/(Real.cos (a*r))^2 := by
  rw [curvature,scale_second ha hr,scale]
  have h := argument_range ha hr
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two h.1 h.2
  field_simp [ha.ne',ht.ne',(cos_pos ha hr).ne']

theorem argument_tendsto {a : ℝ} (ha : 0<a) :
    Tendsto (fun r=>a*r) (𝓝[<] (endpoint a)) (𝓝[<] (Real.pi/2)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have H:=((continuous_const.mul continuous_id : Continuous (fun r : ℝ=>a*r)).tendsto (endpoint a)).mono_left (nhdsWithin_le_nhds : 𝓝[<] (endpoint a) ≤ 𝓝 (endpoint a))
    change Tendsto (fun r : ℝ=>a*r) (𝓝[<] (endpoint a)) (𝓝 (a*endpoint a)) at H
    simpa only [endpoint_argument ha] using H
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change a*r<Real.pi/2
    exact (mul_lt_mul_of_pos_left hr ha).trans_eq (endpoint_argument ha)

theorem tan_limit {a : ℝ} (ha : 0<a) :
    Tendsto (fun r=>Real.tan (a*r)) (𝓝[<] (endpoint a)) atTop :=
  Real.tendsto_tan_pi_div_two.comp (argument_tendsto ha)

theorem scale_limit {a : ℝ} (ha : 0<a) :
    Tendsto (scale a) (𝓝[<] (endpoint a)) atTop := by
  exact (tan_limit ha).const_mul_atTop (one_div_pos.mpr ha)

def circumference (a r : ℝ) : ℝ := 2*Real.pi*scale a r
theorem circumference_limit {a : ℝ} (ha : 0<a) :
    Tendsto (circumference a) (𝓝[<] (endpoint a)) atTop :=
  (scale_limit ha).const_mul_atTop (by positivity)

theorem curvature_limit {a : ℝ} (ha : 0<a) :
    Tendsto (curvature a) (𝓝[<] (endpoint a)) atBot := by
  have HC : Tendsto (fun r=>Real.cos (a*r)) (𝓝[<] (endpoint a)) (𝓝[>] (0:ℝ)) :=
    Real.tendsto_cos_pi_div_two.comp (argument_tendsto ha)
  have HI : Tendsto (fun r=>(Real.cos (a*r))⁻¹) (𝓝[<] (endpoint a)) atTop :=
    HC.inv_tendsto_nhdsGT_zero
  have HS : Tendsto (fun r=>(Real.cos (a*r))⁻¹^2) (𝓝[<] (endpoint a)) atTop := by
    simpa only [pow_two] using HI.atTop_mul_atTop₀ HI
  have hneg : -2*a^2<0 := by have h := sq_pos_of_pos ha; linarith
  have H := HS.const_mul_atTop_of_neg hneg
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (endpoint_pos ha)] with r hr
  rw [curvature_formula ha hr,div_eq_mul_inv,inv_pow]

/-- Genuine radial length of the unit-speed ray in the source
gρρ=1 metric. This endpoint is finite, since a>0. -/
def radialLength (r : ℝ) : ℝ := ∫ _t in (0:ℝ)..r,(1:ℝ)
theorem radialLength_value (r : ℝ) : radialLength r=r := by simp [radialLength]
theorem radialLength_limit (a : ℝ) :
    Tendsto radialLength (𝓝[<] (endpoint a)) (𝓝 (endpoint a)) := by
  have H : radialLength=id := funext radialLength_value
  rw [H]
  exact tendsto_id.mono_left nhdsWithin_le_nhds

/-- Necessary smooth second-pole circumference collapses to zero.
The actual circumference here admits no finite limit, in particular
not its necessary zero. -/
theorem no_collapsing_pole {a : ℝ} (ha : 0<a) :
    ¬Tendsto (circumference a) (𝓝[<] (endpoint a)) (𝓝 (0:ℝ)) :=
  not_tendsto_nhds_of_tendsto_atTop (circumference_limit ha) 0

/-- The actual intrinsic polar curvature also cannot be the
restriction of any scalar curvature continuous at the endpoint.
A smooth Riemannian extension along the radial line requires such
continuity; this proves its obstruction, without assuming boundedness
of the candidate curvature. -/
theorem no_continuous_curvature_extension {a : ℝ} (ha : 0<a) (K : ℝ→ℝ)
    (HK : ∀ r∈Ioo 0 (endpoint a),K r=curvature a r) : ¬ContinuousAt K (endpoint a) := by
  intro h
  have HF := h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (endpoint a) ≤ 𝓝 (endpoint a))
  have Hdiv : Tendsto K (𝓝[<] (endpoint a)) atBot := by
    apply (curvature_limit ha).congr'
    filter_upwards [Ioo_mem_nhdsLT (endpoint_pos ha)] with r hr
    exact (HK r hr).symm
  exact (not_tendsto_atBot_of_tendsto_nhds HF) Hdiv

/-- Math Workspace anchor: h-9fcbcd643969ddf5
Exact original Ex45.5 for each positive integration constant C.
The actual first integral and positive radius branch carry the
sectional K=−f''/f formula reading from (45.1); the finite ray end has
K→−∞, circumference→∞, neither a smooth collapsed pole nor finite
continuous curvature is possible. -/
theorem positive_steady_endpoint {C : ℝ} (hC : 0<C) :
    let a:=parameter C
    0<endpoint a ∧ 2*a^2=C ∧
    (∀ r∈Ioo 0 (endpoint a),curvature a r= -2*a^2/(Real.cos (a*r))^2) ∧
    Tendsto radialLength (𝓝[<] (endpoint a)) (𝓝 (endpoint a)) ∧
    Tendsto (curvature a) (𝓝[<] (endpoint a)) atBot ∧
    Tendsto (circumference a) (𝓝[<] (endpoint a)) atTop ∧
    ¬Tendsto (circumference a) (𝓝[<] (endpoint a)) (𝓝 (0:ℝ)) := by
  dsimp
  have ha:=parameter_pos hC
  exact ⟨endpoint_pos ha,parameter_exact hC,fun r hr=>curvature_formula ha hr,
    radialLength_limit _,curvature_limit ha,circumference_limit ha,no_collapsing_pole ha⟩

end
end MathLibrary.DifferentialGeometry.PositiveSteadyEndpoint
