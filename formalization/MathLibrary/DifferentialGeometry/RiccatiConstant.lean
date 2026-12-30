import MathLibrary.DifferentialGeometry.RiccatiCutoff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace MathLibrary.DifferentialGeometry.RiccatiConstant

open Set Filter
open scoped Topology ContDiff
open MathLibrary.DifferentialGeometry.RiccatiCutoff

noncomputable section

/-- Math Workspace anchor: h-3b10dbd7df7bd970
The actual scalar transverse Jacobi equation for constant
negative curvature, with ordinary derivatives. -/
def Solution (κ : ℝ) (f : ℝ→ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ t, deriv (deriv f) t=κ^2*f t

def fundC (κ t : ℝ) : ℝ := Real.cosh (κ*t)

def fundD (κ t : ℝ) : ℝ := Real.sinh (κ*t)/κ

theorem c_hasDeriv (κ t : ℝ) :
    HasDerivAt (fundC κ) (κ*Real.sinh (κ*t)) t := by
  convert (Real.hasDerivAt_cosh (κ*t)).comp t ((hasDerivAt_id t).const_mul κ) using 1
  ring

theorem d_hasDeriv {κ : ℝ} (hκ : κ≠0) (t : ℝ) :
    HasDerivAt (fundD κ) (Real.cosh (κ*t)) t := by
  have H := ((Real.hasDerivAt_sinh (κ*t)).comp t ((hasDerivAt_id t).const_mul κ)).div_const κ
  convert H using 1
  field_simp [hκ]

theorem c_second (κ t : ℝ) :
    deriv (deriv (fundC κ)) t=κ^2*fundC κ t := by
  have h : deriv (fundC κ)=fun r => κ*Real.sinh (κ*r) := funext fun r => (c_hasDeriv κ r).deriv
  rw [h]
  have H := ((Real.hasDerivAt_sinh (κ*t)).comp t ((hasDerivAt_id t).const_mul κ)).const_mul κ
  have HD : deriv (fun r => κ*Real.sinh (κ*r)) t=κ*(Real.cosh (κ*t)*(κ*1)) := H.deriv
  rw [HD]
  unfold fundC
  ring

theorem d_second {κ : ℝ} (hκ : κ≠0) (t : ℝ) :
    deriv (deriv (fundD κ)) t=κ^2*fundD κ t := by
  have h : deriv (fundD κ)=fun r => Real.cosh (κ*r) := funext fun r => (d_hasDeriv hκ r).deriv
  rw [h]
  have H := ((Real.hasDerivAt_cosh (κ*t)).comp t ((hasDerivAt_id t).const_mul κ))
  have HD : deriv (fun r => Real.cosh (κ*r)) t=Real.sinh (κ*t)*(κ*1) := H.deriv
  rw [HD]
  unfold fundD
  field_simp [hκ]

theorem c_solution (κ : ℝ) : Solution κ (fundC κ) := by
  refine ⟨?_,c_second κ⟩
  exact Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)

theorem d_solution {κ : ℝ} (hκ : κ≠0) : Solution κ (fundD κ) := by
  refine ⟨?_,d_second hκ⟩
  exact (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const κ

theorem c_initial (κ : ℝ) :
    fundC κ 0=1 ∧ deriv (fundC κ) 0=0 := by
  rw [(c_hasDeriv κ 0).deriv]
  simp [fundC]

theorem d_initial {κ : ℝ} (hκ : κ≠0) :
    fundD κ 0=0 ∧ deriv (fundD κ) 0=1 := by
  rw [(d_hasDeriv hκ 0).deriv]
  simp [fundD]

theorem d_positive {κ T : ℝ} (hκ : 0<κ) (hT : 0<T) :
    0<fundD κ T := by
  unfold fundD
  exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hκ hT)) hκ

def family (κ x v t : ℝ) : ℝ := x*fundC κ t+v*fundD κ t

theorem family_hasDeriv {κ : ℝ} (hκ : κ≠0) (x v t : ℝ) :
    HasDerivAt (family κ x v) (x*(κ*Real.sinh (κ*t))+v*Real.cosh (κ*t)) t :=
  ((c_hasDeriv κ t).const_mul x).add ((d_hasDeriv hκ t).const_mul v)

theorem family_solution {κ : ℝ} (hκ : κ≠0) (x v : ℝ) :
    Solution κ (family κ x v) := by
  have c := c_solution κ
  have d := d_solution hκ
  refine ⟨(contDiff_const.mul c.1).add (contDiff_const.mul d.1),?_⟩
  intro t
  have h : deriv (family κ x v) =
      fun r => x*deriv (fundC κ) r+v*deriv (fundD κ) r := by
    funext r
    rw [(family_hasDeriv hκ x v r).deriv,(c_hasDeriv κ r).deriv,(d_hasDeriv hκ r).deriv]
  rw [h]
  have H := (((c.1.differentiable_deriv_two t).hasDerivAt).const_mul x).add
    (((d.1.differentiable_deriv_two t).hasDerivAt).const_mul v)
  have HD : deriv (fun r => x*deriv (fundC κ) r+v*deriv (fundD κ) r) t=
      x*deriv (deriv (fundC κ)) t+v*deriv (deriv (fundD κ)) t := H.deriv
  rw [HD,c.2,d.2]
  unfold family
  ring

theorem family_initial {κ : ℝ} (hκ : κ≠0) (x v : ℝ) :
    family κ x v 0=x ∧ deriv (family κ x v) 0=v := by
  rw [(family_hasDeriv hκ x v 0).deriv]
  simp [family,(c_initial κ).1,(d_initial hκ).1]

/-- Constant-coefficient zero initial value uniqueness, from exact
integrating-factor derivatives and connectedness of the actual real line. -/
theorem zero_solution (κ : ℝ) (f : ℝ→ℝ) (hf : Solution κ f)
    (h0 : f 0=0) (h1 : deriv f 0=0) : f=0 := by
  have hd : Differentiable ℝ f := hf.1.differentiable (by norm_num)
  have hdd : Differentiable ℝ (deriv f) := hf.1.differentiable_deriv_two
  let q : ℝ→ℝ := fun t => (deriv f t+κ*f t)*Real.exp (-κ*t)
  have hq (t : ℝ) : HasDerivAt q 0 t := by
    have H := ((hdd t).hasDerivAt.add ((hd t).hasDerivAt.const_mul κ)).mul
      (((hasDerivAt_id t).const_mul (-κ)).exp)
    convert H using 1
    simp only [id_eq,Pi.add_apply]
    rw [hf.2]
    ring
  have hconst (t : ℝ) : q t=q 0 :=
    isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun r _ => (hq r).differentiableAt.differentiableWithinAt)
      (fun r _ => (hq r).deriv) (mem_univ t) (mem_univ 0)
  have hsum (t : ℝ) : deriv f t+κ*f t=0 := by
    have H := hconst t
    dsimp [q] at H
    rw [h0,h1,mul_zero,add_zero,zero_mul] at H
    exact (mul_eq_zero.mp H).resolve_right (Real.exp_ne_zero _)
  let p : ℝ→ℝ := fun t => f t*Real.exp (κ*t)
  have hp (t : ℝ) : HasDerivAt p 0 t := by
    have H := (hd t).hasDerivAt.mul (((hasDerivAt_id t).const_mul κ).exp)
    convert H using 1
    simp only [id_eq]
    rw [show deriv f t= -(κ*f t) by linarith [hsum t]]
    ring
  have hconst' (t : ℝ) : p t=p 0 :=
    isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun r _ => (hp r).differentiableAt.differentiableWithinAt)
      (fun r _ => (hp r).deriv) (mem_univ t) (mem_univ 0)
  funext t
  change f t=0
  have H := hconst' t
  dsimp [p] at H
  rw [h0,zero_mul] at H
  exact (mul_eq_zero.mp H).resolve_right (Real.exp_ne_zero _)

theorem solution_sub {κ : ℝ} {f g : ℝ→ℝ} (hf : Solution κ f) (hg : Solution κ g) :
    Solution κ (fun t => f t-g t) := by
  have df : Differentiable ℝ f := hf.1.differentiable (by norm_num)
  have dg : Differentiable ℝ g := hg.1.differentiable (by norm_num)
  have hdf := hf.1.differentiable_deriv_two
  have hdg := hg.1.differentiable_deriv_two
  refine ⟨hf.1.sub hg.1,?_⟩
  intro t
  have H : deriv (fun r => f r-g r)=fun r => deriv f r-deriv g r := by
    funext r
    exact ((df r).hasDerivAt.sub (dg r).hasDerivAt).deriv
  have HD : deriv (fun r => deriv f r-deriv g r) t=deriv (deriv f) t-deriv (deriv g) t :=
    ((hdf t).hasDerivAt.sub (hdg t).hasDerivAt).deriv
  rw [H,HD,hf.2,hg.2]
  ring

theorem initial_unique {κ : ℝ} {f g : ℝ→ℝ} (hf : Solution κ f) (hg : Solution κ g)
    (h0 : f 0=g 0) (h1 : deriv f 0=deriv g 0) : f=g := by
  have H := zero_solution κ (fun t => f t-g t) (solution_sub hf hg)
    (sub_eq_zero.mpr h0) (by
      have H' : deriv (fun t => f t-g t) 0=deriv f 0-deriv g 0 := ((hf.1.differentiable (by norm_num) 0).hasDerivAt.sub
        (hg.1.differentiable (by norm_num) 0).hasDerivAt).deriv
      rw [H',h1,sub_self])
  funext t
  exact sub_eq_zero.mp (congrFun H t)

theorem solution_explicit {κ : ℝ} (hκ : κ≠0) (f : ℝ→ℝ) (hf : Solution κ f) :
    f=family κ (f 0) (deriv f 0) :=
  initial_unique hf (family_solution hκ _ _)
    (family_initial hκ _ _).1.symm (family_initial hκ _ _).2.symm

/-- Finite endpoint slope and actual normalized endpoint solution as
c+s_T d, exactly (33.2). -/
def finiteSlope (κ T : ℝ) : ℝ := -fundC κ T/fundD κ T

def endpoint (κ T : ℝ) : ℝ→ℝ := family κ 1 (finiteSlope κ T)

theorem endpoint_solution {κ : ℝ} (hκ : 0<κ) (T : ℝ) :
    Solution κ (endpoint κ T) := family_solution hκ.ne' _ _

theorem endpoint_start {κ : ℝ} (hκ : 0<κ) (T : ℝ) :
    endpoint κ T 0=1 ∧ deriv (endpoint κ T) 0=finiteSlope κ T :=
  family_initial hκ.ne' _ _

theorem endpoint_end {κ T : ℝ} (hκ : 0<κ) (hT : 0<T) :
    endpoint κ T T=0 := by
  unfold endpoint family finiteSlope
  rw [one_mul,div_mul_cancel₀ _ (d_positive hκ hT).ne']
  ring

theorem endpoint_unique {κ T : ℝ} (hκ : 0<κ) (hT : 0<T)
    {f : ℝ→ℝ} (hf : Solution κ f) (h0 : f 0=1) (hT0 : f T=0) :
    f=endpoint κ T := by
  have H := solution_explicit hκ.ne' f hf
  have HT := congrFun H T
  rw [hT0,h0,family,one_mul] at HT
  have hs : deriv f 0=finiteSlope κ T := by
    unfold finiteSlope
    apply (eq_div_iff (d_positive hκ hT).ne').mpr
    linarith
  calc
    f = family κ (f 0) (deriv f 0) := H
    _ = endpoint κ T := by rw [h0,hs]; rfl

theorem slope_coth {κ T : ℝ} (hκ : 0<κ) (hT : 0<T) :
    finiteSlope κ T= -κ*coth (κ*T) := by
  unfold finiteSlope fundC fundD coth
  have hd : Real.sinh (κ*T)≠0 := (Real.sinh_pos_iff.mpr (mul_pos hκ hT)).ne'
  field_simp [hκ.ne',hd]

def stableSlope (κ : ℝ) : ℝ := -κ

theorem exact_error {κ T : ℝ} (hκ : 0<κ) (hT : 0<T) :
    stableSlope κ-finiteSlope κ T=slopeBound κ T := by
  rw [slope_coth hκ hT]
  unfold stableSlope slopeBound
  ring

theorem error_lim {κ : ℝ} (hκ : 0<κ) :
    Tendsto (fun T : ℝ => slopeBound κ T) atTop (𝓝 0) := by
  have h2 : 0<2*κ := by positivity
  have HE : Tendsto (fun T : ℝ => Real.exp (2*κ*T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop h2)
  have Hden : Tendsto (fun T : ℝ => Real.exp (2*κ*T)-1) atTop atTop := by
    simpa [sub_eq_add_neg] using HE.atTop_add (tendsto_const_nhds (x := (-1:ℝ)))
  apply (Hden.const_div_atTop (2*κ)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact (slopeBound_exp hκ hT).symm

theorem stable_limit {κ : ℝ} (hκ : 0<κ) :
    Tendsto (finiteSlope κ) atTop (𝓝 (stableSlope κ)) := by
  have H := (tendsto_const_nhds (x := stableSlope κ)).sub (error_lim hκ)
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [← exact_error hκ hT]
  ring

/-- The comparison bound of (33.5) is attained at every positive finite
time in the permitted constant pinching case a=b=κ. -/
theorem sharp_bound {κ T : ℝ} (hκ : 0<κ) (hT : 0<T) :
    0<stableSlope κ-finiteSlope κ T ∧
    stableSlope κ-finiteSlope κ T=κ*(coth (κ*T)-1) := by
  rw [exact_error hκ hT]
  exact ⟨slopeBound_pos hκ hT,rfl⟩

end
end MathLibrary.DifferentialGeometry.RiccatiConstant
