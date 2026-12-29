import MathLibrary.ApproximationTheory.BernsteinEllipse
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.ENNReal.Inv
import Mathlib.Order.Filter.ENNReal
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace MathLibrary.ApproximationTheory.GeometricAnalyticContinuation
open BernsteinEllipse Set Metric Filter Polynomial Polynomial.Chebyshev ContinuousMap
open scoped Topology Polynomial BigOperators
open Function
noncomputable section

abbrev AFun := C(eInterval,ℂ)

def aRestrictLinear : ℂ[X] →ₗ[ℂ] AFun where
  toFun := eRestrict
  map_add' p q := by ext x; exact eval_add
  map_smul' c p := by ext x; simp [eRestrict,eval_smul]

def aSpace (n:ℕ):Submodule ℂ AFun := (Polynomial.degreeLE ℂ n).map aRestrictLinear

theorem a_mem_space (n:ℕ) (f:AFun) : f∈aSpace n↔∃ p:ℂ[X],p.natDegree≤n ∧ eRestrict p=f:=by
  unfold aSpace
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p,natDegree_le_iff_degree_le.mpr ((Polynomial.mem_degreeLE).mp hp),h⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,(Polynomial.mem_degreeLE).mpr (degree_le_of_natDegree_le hp),rfl⟩

theorem a_finite (n:ℕ):FiniteDimensional ℂ (aSpace n) := by
  letI:FiniteDimensional ℂ (Polynomial.degreeLE ℂ n):=by
    rw [Polynomial.degreeLE_eq_span_X_pow]
    exact FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  unfold aSpace
  infer_instance

def aError (n:ℕ) (f:AFun):ℝ := Metric.infDist f (aSpace n:Set AFun)

theorem a_error_nonneg (n:ℕ) (f:AFun):0≤aError n f:=Metric.infDist_nonneg

theorem a_candidate (n:ℕ) (f:AFun) (p:ℂ[X]) (hp:p.natDegree≤n):
    aError n f≤‖f-eRestrict p‖:=by
  rw [←dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem ((a_mem_space n _).mpr ⟨p,hp,rfl⟩)

theorem a_best_exists (n:ℕ) (f:AFun) : ∃ p:ℂ[X],p.natDegree≤n ∧
    ‖f-eRestrict p‖=aError n f ∧ ∀ q:ℂ[X],q.natDegree≤n→‖f-eRestrict p‖≤‖f-eRestrict q‖:=by
  let Y:=aSpace n
  letI:FiniteDimensional ℂ Y:=a_finite n
  let B:=Metric.closedBall (0:Y) (2*‖f‖)
  have hB:IsCompact B:=isCompact_closedBall _ _
  have hzero:(0:Y)∈B:=by simp [B]
  let err (g:Y):ℝ:=‖f-(g:AFun)‖
  have hc:Continuous err:=(continuous_const.sub continuous_subtype_val).norm
  obtain ⟨g,hg,hmin⟩:=hB.exists_isMinOn ⟨0,hzero⟩ hc.continuousOn
  have h0:err g≤‖f‖:=by simpa [err] using hmin hzero
  have hall (u:Y):err g≤err u:=by
    by_cases hu:u∈B
    · exact hmin hu
    · have hu':2*‖f‖<‖(u:AFun)‖:=by simpa only [B,Metric.mem_closedBall,dist_zero_right,not_le,Submodule.coe_norm] using hu
      have htri:‖(u:AFun)‖≤‖f‖+err u:=by
        calc
          _=‖f-(f-(u:AFun))‖:=by rw [sub_sub_cancel]
          _≤_:=norm_sub_le _ _
      linarith
  have hE:err g=aError n f:=by
    unfold aError
    refine le_antisymm ?_ ?_
    · apply (Metric.le_infDist ⟨0,Y.zero_mem⟩).mpr
      intro u hu
      simpa [err,dist_eq_norm] using hall ⟨u,hu⟩
    · change Metric.infDist f (aSpace n:Set AFun)≤‖f-(g:AFun)‖
      rw [←dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem g.property
  obtain ⟨p,hp,he⟩:=(a_mem_space n _).mp g.property
  refine ⟨p,hp,?_,?_⟩
  · rw [he];exact hE
  · intro q hq
    rw [he]
    exact hall ⟨eRestrict q,(a_mem_space n _).mpr ⟨q,hq,rfl⟩⟩

theorem a_error_le_norm (n:ℕ) (f:AFun):aError n f≤‖f‖:=by
  have h:=a_candidate n f 0 (by simp)
  have hz:eRestrict (0:ℂ[X])=0:=by ext x;simp [eRestrict]
  simpa [hz] using h

theorem a_error_antitone (n m:ℕ) (hn:n≤m) (f:AFun):aError m f≤aError n f:=by
  obtain ⟨p,hp,he,_⟩:=a_best_exists n f
  rw [←he]
  exact a_candidate m f p (hp.trans hn)

def aExtends (ρ:ℝ) (f:AFun) (F:ℂ→ℂ):Prop :=
  DifferentiableOn ℂ F (interior (eEllipse ρ)) ∧ ∀ x:eInterval,F (x.val:ℂ)=f x

def aHasExtension (ρ:ℝ) (f:AFun):Prop := ∃ F:ℂ→ℂ,aExtends ρ f F

theorem a_extension_restrict {r ρ:ℝ} (hr:1<r) (h:r<ρ) (f:AFun) (hF:aHasExtension ρ f):
    aHasExtension r f:=by
  obtain ⟨F,hD,hE⟩:=hF
  exact ⟨F,hD.mono (interior_subset.trans (e_ellipse_nested r ρ hr h)),hE⟩

theorem a_between_ellipse (ρ:ℝ) (hρ:1<ρ) (z:ℂ) (hz:z∈interior (eEllipse ρ)):
    ∃ r:ℝ,1<r ∧ r<ρ ∧ z∈interior (eEllipse r) := by
  have hA:ContinuousAt eA ρ:=by unfold eA; exact (continuousAt_id.add (continuousAt_inv₀ (by linarith))).div_const _
  have hB:ContinuousAt eB ρ:=by unfold eB; exact (continuousAt_id.sub (continuousAt_inv₀ (by linarith))).div_const _
  have hcont:ContinuousAt (fun r:ℝ=>eLevel r z) ρ:=by
    unfold eLevel
    exact ((continuousAt_const.div hA (e_A_pos ρ (by linarith)).ne').pow 2).add
      ((continuousAt_const.div hB (e_B_pos ρ hρ).ne').pow 2)
  rw [e_ellipse_interior] at hz
  have hlt:eLevel ρ z<1:=hz
  have hev:∀ᶠ r in 𝓝[<] ρ,eLevel r z<1 :=
    (hcont.tendsto.eventually (eventually_lt_nhds hlt)).filter_mono nhdsWithin_le_nhds
  have h1:∀ᶠ r in 𝓝[<] ρ,1<r:=(eventually_gt_nhds hρ).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hr1,hrρ⟩:=(hev.and (h1.and self_mem_nhdsWithin)).exists
  exact ⟨r,hr1,hrρ,by rw [e_ellipse_interior];exact hr⟩

def aDelta (p:ℕ→ℂ[X]) (n:ℕ):ℂ[X] := p (n+1)-p n

def aLimit (p:ℕ→ℂ[X]) (z:ℂ):ℂ := (p 0).eval z+∑' n:ℕ,(aDelta p n).eval z

theorem a_delta_degree (p:ℕ→ℂ[X]) (hp:∀ n,(p n).natDegree≤n) (n:ℕ) :
    (aDelta p n).natDegree≤n+1:=
  (natDegree_sub_le _ _).trans (max_le (hp (n+1)) ((hp n).trans (Nat.le_succ n)))

theorem a_delta_interval (p:ℕ→ℂ[X]) (f:AFun) (C ρ:ℝ) (hρ:1<ρ)
    (h:∀ n,‖f-eRestrict (p n)‖≤C*ρ⁻¹^n) (n:ℕ) :
    eSegNorm (aDelta p n)≤C*(1+ρ)*ρ⁻¹^(n+1):=by
  have he:eRestrict (aDelta p n)=eRestrict (p (n+1))-eRestrict (p n):=by
    ext x; simp [aDelta,eRestrict]
  have hρ0:ρ≠0:=by linarith
  unfold eSegNorm
  rw [he,show eRestrict (p (n+1))-eRestrict (p n)=(f-eRestrict (p n))-(f-eRestrict (p (n+1))) by abel]
  calc
    _≤‖f-eRestrict (p n)‖+‖f-eRestrict (p (n+1))‖:=norm_sub_le _ _
    _≤C*ρ⁻¹^n+C*ρ⁻¹^(n+1):=add_le_add (h n) (h (n+1))
    _=C*(1+ρ)*ρ⁻¹^(n+1):=by rw [pow_succ];field_simp;ring

theorem a_delta_ellipse (p:ℕ→ℂ[X]) (hp:∀ n,(p n).natDegree≤n) (f:AFun) (C ρ r:ℝ)
    (hρ:1<ρ) (hr:1<r)
    (h:∀ n,‖f-eRestrict (p n)‖≤C*ρ⁻¹^n) (n:ℕ) (z:ℂ) (hz:z∈eEllipse r):
    ‖(aDelta p n).eval z‖≤C*(1+ρ)*(r/ρ)^(n+1):=by
  have hl:=e_ell_norm_ge r hr (aDelta p n) z hz
  have hbw:=e_BW_ellipse (aDelta p n) (n+1) (a_delta_degree p hp n) r hr
  have hδ:=a_delta_interval p f C ρ hρ h n
  calc
    _≤r^(n+1)*eSegNorm (aDelta p n):=hl.trans hbw
    _≤r^(n+1)*(C*(1+ρ)*ρ⁻¹^(n+1)):=mul_le_mul_of_nonneg_left hδ (by positivity)
    _=C*(1+ρ)*(r/ρ)^(n+1):=by rw [div_eq_mul_inv,mul_pow];ring

theorem a_telescope (p:ℕ→ℂ[X]) (z:ℂ) (n:ℕ):
    (p 0).eval z+∑ i∈Finset.range n,(aDelta p i).eval z=(p n).eval z:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Finset.sum_range_succ,←add_assoc,ih,aDelta,eval_sub];ring

theorem a_delta_summable (p:ℕ→ℂ[X]) (hp:∀ n,(p n).natDegree≤n) (f:AFun) (C ρ r:ℝ)
    (_hC:0≤C) (hρ:1<ρ) (hr:1<r) (hrρ:r<ρ)
    (h:∀ n,‖f-eRestrict (p n)‖≤C*ρ⁻¹^n) (z:ℂ) (hz:z∈eEllipse r) :
    Summable (fun n:ℕ=>‖(aDelta p n).eval z‖) := by
  have hratio:0≤r/ρ:=by positivity
  have hratio1:r/ρ<1:=(div_lt_one (by linarith)).mpr hrρ
  have hs:Summable (fun n:ℕ=>C*(1+ρ)*(r/ρ)^(n+1)):=by
    simp_rw [pow_succ,←mul_assoc]
    exact ((summable_geometric_of_lt_one hratio hratio1).mul_left (C*(1+ρ))).mul_right (r/ρ)
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>a_delta_ellipse p hp f C ρ r hρ hr h n z hz) hs

theorem a_limit_tail (p:ℕ→ℂ[X]) (hp:∀ n,(p n).natDegree≤n) (f:AFun) (C ρ r:ℝ)
    (hC:0≤C) (hρ:1<ρ) (hr:1<r) (hrρ:r<ρ)
    (h:∀ n,‖f-eRestrict (p n)‖≤C*ρ⁻¹^n) (z:ℂ) (hz:z∈eEllipse r) (n:ℕ):
    ‖aLimit p z-(p n).eval z‖≤(C*(1+ρ)*(r/ρ)/(1-r/ρ))*(r/ρ)^n := by
  let s:=r/ρ
  have hs0:0≤s:=by unfold s;positivity
  have hs1:s<1:=(div_lt_one (by linarith)).mpr hrρ
  have hsum:=a_delta_summable p hp f C ρ r hC hρ hr hrρ h z hz
  have hsumC:Summable (fun i:ℕ=>(aDelta p i).eval z):=hsum.of_norm
  have ht: aLimit p z-(p n).eval z=∑' i:ℕ,(aDelta p (i+n)).eval z:=by
    unfold aLimit
    rw [←hsumC.sum_add_tsum_nat_add n,←a_telescope p z n]
    ring
  rw [ht]
  have hsumTail:Summable (fun i:ℕ=>‖(aDelta p (i+n)).eval z‖):=(summable_nat_add_iff n).mpr hsum
  have hgeom:Summable (fun i:ℕ=>C*(1+ρ)*s^(n+1)*s^i):=(summable_geometric_of_lt_one hs0 hs1).mul_left _
  calc
    _≤∑' i:ℕ,‖(aDelta p (i+n)).eval z‖:=norm_tsum_le_tsum_norm hsumTail
    _≤∑' i:ℕ,C*(1+ρ)*s^(n+1)*s^i:=hsumTail.tsum_le_tsum (fun i=>by
      have hh:=a_delta_ellipse p hp f C ρ r hρ hr h (i+n) z hz
      change ‖(aDelta p (i+n)).eval z‖≤C*(1+ρ)*s^(i+n+1) at hh
      rw [show i+n+1=n+1+i by omega,pow_add,←mul_assoc] at hh
      exact hh) hgeom
    _= _:=by rw [tsum_mul_left,tsum_geometric_of_lt_one hs0 hs1,pow_succ];unfold s;ring

theorem a_limit_uniform (p:ℕ→ℂ[X]) (hp:∀ n,(p n).natDegree≤n) (f:AFun) (C ρ r:ℝ)
    (hC:0≤C) (hρ:1<ρ) (hr:1<r) (hrρ:r<ρ)
    (h:∀ n,‖f-eRestrict (p n)‖≤C*ρ⁻¹^n):
    TendstoUniformlyOn (fun n:ℕ=>(p n).eval) (aLimit p) atTop (eEllipse r) := by
  have hs0:0≤r/ρ:=by positivity
  have hs1:r/ρ<1:=(div_lt_one (by linarith)).mpr hrρ
  have ht:= (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).const_mul (C*(1+ρ)*(r/ρ)/(1-r/ρ))
  rw [mul_zero] at ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.1 ht).2 ε hε] with n hn z hz
  rw [dist_eq_norm]
  exact (a_limit_tail p hp f C ρ r hC hρ hr hrρ h z hz n).trans_lt hn

theorem a_limit_holomorphic (p:ℕ→ℂ[X]) (hp:∀ n,(p n).natDegree≤n) (f:AFun) (C ρ:ℝ)
    (_hC:0≤C) (hρ:1<ρ) (h:∀ n,‖f-eRestrict (p n)‖≤C*ρ⁻¹^n):
    DifferentiableOn ℂ (aLimit p) (interior (eEllipse ρ)) := by
  intro z hz
  obtain ⟨r,hr,hrρ,hzr⟩:=a_between_ellipse ρ hρ z hz
  have hs0:0≤r/ρ:=by positivity
  have hs1:r/ρ<1:=(div_lt_one (by linarith)).mpr hrρ
  have hu:Summable (fun n:ℕ=>C*(1+ρ)*(r/ρ)^(n+1)):=by
    simp_rw [pow_succ]
    exact ((summable_geometric_of_lt_one hs0 hs1).mul_right (r/ρ)).mul_left _
  have hd:DifferentiableOn ℂ (fun z:ℂ=>∑' n:ℕ,(aDelta p n).eval z) (interior (eEllipse r)):=
    Complex.differentiableOn_tsum_of_summable_norm hu (fun i=>(aDelta p i).differentiable.differentiableOn)
      isOpen_interior (fun n z hz=>a_delta_ellipse p hp f C ρ r hρ hr h n z (interior_subset hz))
  have hf:DifferentiableOn ℂ (aLimit p) (interior (eEllipse r)) :=
    (p 0).differentiable.differentiableOn.add hd
  exact ((hf z hzr).differentiableAt (isOpen_interior.mem_nhds hzr)).differentiableWithinAt

theorem a_geometric_inverse (p:ℕ→ℂ[X]) (hp:∀ n,(p n).natDegree≤n) (f:AFun) (C ρ:ℝ)
    (hC:0≤C) (hρ:1<ρ) (h:∀ n,‖f-eRestrict (p n)‖≤C*ρ⁻¹^n):
    aExtends ρ f (aLimit p) ∧
    ∀ r:ℝ, 1 < r → r < ρ → TendstoUniformlyOn (fun n:ℕ=>(p n).eval) (aLimit p) atTop (eEllipse r) := by
  have hDiff:=a_limit_holomorphic p hp f C ρ hC hρ h
  constructor
  · refine ⟨hDiff,?_⟩
    intro x
    let r:ℝ:=(1+ρ)/2
    have hr:1<r:=by unfold r;linarith
    have hrρ:r<ρ:=by unfold r;linarith
    have hx:(x.val:ℂ)∈eEllipse r:= (e_segment_inner r hr (x.val:ℂ) ⟨by simp,by change |x.val|≤1;exact abs_le.mpr x.property⟩).le
    have hlim: Tendsto (fun n:ℕ=>(p n).eval (x.val:ℂ)) atTop (𝓝 (aLimit p (x.val:ℂ))) :=
      (a_limit_uniform p hp f C ρ r hC hρ hr hrρ h).tendsto_at hx
    have hlim2 : Tendsto (fun n:ℕ=>(p n).eval (x.val:ℂ)) atTop (𝓝 (f x)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hpow: Tendsto (fun n:ℕ=>C*ρ⁻¹^n) atTop (𝓝 0):=by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith : 0≤ρ)) (inv_lt_one_iff₀.mpr (Or.inr hρ))).const_mul C
      apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ hpow
      refine Eventually.of_forall fun n=>?_ 
      rw [norm_sub_rev]
      exact ((f-eRestrict (p n)).norm_coe_le_norm x).trans (h n)
    exact tendsto_nhds_unique hlim hlim2
  · intro r hr hrρ
    exact a_limit_uniform p hp f C ρ r hC hρ hr hrρ h

/-- Math Workspace anchor: h-398ab00777d4a6b4
对任意次数控制的实际 p_n，1<r<s<ρ，延拓的复导数在真实闭 E_r 上与 p_n′ 的一致误差受常数乘 (s/ρ)^n 控制且一致收敛。 -/
theorem a_derivative_tail (p:ℕ→ℂ[X]) (hp:∀ n,(p n).natDegree≤n) (f:AFun) (C ρ r s:ℝ)
    (hC:0≤C) (hρ:1<ρ) (hr:1<r) (hrs:r<s) (hsρ:s<ρ)
    (h:∀ n,‖f-eRestrict (p n)‖≤C*ρ⁻¹^n):
    ∃ K≥0,(∀ n:ℕ,∀ z∈eEllipse r,‖deriv (aLimit p) z-(p n).derivative.eval z‖≤K*(s/ρ)^n) ∧
    TendstoUniformlyOn (fun n:ℕ=>(p n).derivative.eval) (deriv (aLimit p)) atTop (eEllipse r) := by
  have hs:1<s:=hr.trans hrs
  have hsubset:=e_ellipse_nested r s hr hrs
  obtain ⟨δ,hδ,hK⟩:=(e_ellipse_compact r hr).exists_cthickening_subset_open isOpen_interior hsubset
  let B:=C*(1+ρ)*(s/ρ)/(1-s/ρ)
  have hB:0≤B:=by
    unfold B
    exact div_nonneg (by positivity) (sub_nonneg.mpr ((div_lt_one (by linarith)).mpr hsρ).le)
  let K:=B/δ
  have hKd:0≤K:=by unfold K;positivity
  have hF: DifferentiableOn ℂ (aLimit p) (interior (eEllipse ρ)) := a_limit_holomorphic p hp f C ρ hC hρ h
  have hbound(n:ℕ)(z:ℂ)(hz:z∈eEllipse r):‖deriv (aLimit p) z-(p n).derivative.eval z‖≤K*(s/ρ)^n:=by
    have hsub:closedBall z δ⊆interior (eEllipse s):=(closedBall_subset_cthickening hz δ).trans hK
    have hsubρ:closedBall z δ⊆interior (eEllipse ρ):=hsub.trans (interior_subset.trans (e_ellipse_nested s ρ hs hsρ))
    let G:=fun w:ℂ=>aLimit p w-(p n).eval w
    have hG:DifferentiableOn ℂ G (interior (eEllipse ρ)):=hF.sub (p n).differentiable.differentiableOn
    have hd:DiffContOnCl ℂ G (ball z δ):= by
      refine ⟨hG.mono (ball_subset_closedBall.trans hsubρ),?_⟩
      rw [closure_ball _ hδ.ne']
      exact hG.continuousOn.mono hsubρ
    have he:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C:=B*(s/ρ)^n) hδ hd
      (fun w hw=>a_limit_tail p hp f C ρ s hC hρ hs hsρ h w (interior_subset (hsub (sphere_subset_closedBall hw))) n)
    have hzi:z∈interior (eEllipse ρ):=hsubρ (mem_closedBall_self hδ.le)
    have hd₁:DifferentiableAt ℂ (aLimit p) z:= (hF z hzi).differentiableAt (isOpen_interior.mem_nhds hzi)
    rw [show deriv G z=deriv (aLimit p) z-(p n).derivative.eval z by exact (hd₁.hasDerivAt.sub ((p n).hasDerivAt z)).deriv] at he
    exact he.trans_eq (by unfold K;ring)
  refine ⟨K,hKd,hbound,?_⟩
  have ht:= (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0≤s/ρ) ((div_lt_one (by linarith)).mpr hsρ)).const_mul K
  rw [mul_zero] at ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.1 ht).2 ε hε] with n hn z hz
  rw [dist_eq_norm]
  exact (hbound n z hz).trans_lt hn

section Forward

open MeasureTheory Complex AddCircle
local instance : Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩
abbrev ACircle := AddCircle (2*Real.pi)

def aCosPoint (t:ACircle) : eInterval :=
  ⟨(fourier 1 t).re,abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (by rw [fourier_apply,Circle.norm_coe]))⟩

def aCircle (f:AFun) : C(ACircle,ℂ) :=
  ⟨fun t=>f (aCosPoint t),f.continuous.comp ((Complex.continuous_re.comp (fourier 1).continuous).subtype_mk _)⟩

theorem a_fourier_coe (k:ℤ) (t:ℝ):fourier (T:=2*Real.pi) k (t:ACircle)=Complex.exp ((k:ℂ)*(t:ℂ)*Complex.I):=by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

theorem a_circle_coe (f:AFun) (t:ℝ):aCircle f (t:ACircle)=f ⟨Real.cos t,Real.neg_one_le_cos _,Real.cos_le_one _⟩:=by
  change f (aCosPoint (t:ACircle))=_
  congr 1
  apply Subtype.ext
  change (fourier 1 (t:ACircle)).re=Real.cos t
  rw [a_fourier_coe]
  simp [Complex.exp_re]

def aCoeff (f:AFun) (k:ℤ):ℂ := fourierCoeff (aCircle f) k

theorem a_coeff_norm (f:AFun) (k:ℤ):‖aCoeff f k‖≤‖f‖:=by
  unfold aCoeff fourierCoeff
  have hh:=MeasureTheory.norm_integral_le_of_norm_le_const (μ:=haarAddCircle (T:=2*Real.pi))
    (Eventually.of_forall fun t:ACircle=>show ‖fourier (-k) t • aCircle f t‖≤‖f‖ from by
      rw [smul_eq_mul,norm_mul,fourier_apply,Circle.norm_coe,one_mul]
      exact f.norm_coe_le_norm (aCosPoint t))
  simpa using hh

theorem a_coeff_linear_sub (f g:AFun) (k:ℤ):aCoeff (f-g) k=aCoeff f k-aCoeff g k:=by
  have hsub:aCircle (f-g)=aCircle f-aCircle g:=by ext t;rfl
  unfold aCoeff
  rw [hsub]
  have hneg:aCircle f-aCircle g=aCircle f+(-aCircle g):=sub_eq_add_neg _ _
  rw [hneg]
  have hF:Integrable (aCircle f) haarAddCircle:=(aCircle f).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG:Integrable (-aCircle g) haarAddCircle:=((aCircle g).continuous.neg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h:=congrFun (fourierCoeff.add hF hG) k
  change fourierCoeff (⇑(aCircle f)+⇑(-aCircle g)) k = _
  rw [h]
  simp only [Pi.add_apply]
  have hNg:fourierCoeff (⇑(-aCircle g)) k= -fourierCoeff (aCircle g) k:=by
    simpa only [one_smul,neg_smul,neg_one_mul] using fourierCoeff.const_smul (aCircle g) (-1:ℂ) k
  rw [hNg,sub_eq_add_neg]

theorem a_coeff_even (f:AFun) (k:ℤ):aCoeff f (-k)=aCoeff f k:=by
  unfold aCoeff
  rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),neg_neg]
  rw [show -Real.pi+2*Real.pi=Real.pi by ring]
  congr 1
  have h:=intervalIntegral.integral_comp_neg (f:=fun t:ℝ=>fourier (-k) (t:ACircle) • aCircle f (t:ACircle)) (a:=(-Real.pi)) (b:=Real.pi)
  rw [neg_neg] at h
  rw [←h]
  apply intervalIntegral.integral_congr
  intro t _
  change fourier k (t:ACircle) • aCircle f (t:ACircle) = fourier (-k) ((-t:ℝ):ACircle) • aCircle f ((-t:ℝ):ACircle)
  rw [a_fourier_coe,a_fourier_coe,a_circle_coe,a_circle_coe]
  have he:((-k:ℤ):ℂ)*((-t:ℝ):ℂ)*Complex.I=(k:ℂ)*(t:ℂ)*Complex.I:=by push_cast;ring
  rw [he]
  congr 2
  exact Subtype.ext (Real.cos_neg t).symm

def aMaxNorm (F:ℂ→ℂ) (ρ:ℝ):ℝ := sSup ((fun z=>‖F z‖) '' eEllipse ρ)

theorem a_max_attains (F:ℂ→ℂ) (ρ:ℝ) (hρ:1<ρ) (hF:ContinuousOn F (eEllipse ρ)):
    ∃ z∈eEllipse ρ,‖F z‖=aMaxNorm F ρ:=by
  obtain ⟨z,hz,hm⟩:=(e_ellipse_compact ρ hρ).exists_isMaxOn (e_ellipse_nonempty ρ) hF.norm
  have hb:BddAbove ((fun z=>‖F z‖) '' eEllipse ρ):=⟨‖F z‖,fun x hx=>by obtain ⟨y,hy,rfl⟩:=hx;exact hm hy⟩
  refine ⟨z,hz,le_antisymm (le_csSup hb ⟨z,hz,rfl⟩) ?_⟩
  unfold aMaxNorm
  exact csSup_le ⟨_,⟨z,hz,rfl⟩⟩ (fun x hx=>by obtain ⟨y,hy,rfl⟩:=hx;exact hm hy)

theorem a_max_ge (F:ℂ→ℂ) (ρ:ℝ) (hρ:1<ρ) (hF:ContinuousOn F (eEllipse ρ))
    (z:ℂ) (hz:z∈eEllipse ρ):‖F z‖≤aMaxNorm F ρ:=by
  exact le_csSup (((e_ellipse_compact ρ hρ).image_of_continuousOn hF.norm).bddAbove) ⟨z,hz,rfl⟩

theorem a_max_nonneg (F:ℂ→ℂ) (ρ:ℝ) (hρ:1<ρ) (hF:ContinuousOn F (eEllipse ρ)):
    0≤aMaxNorm F ρ:=(norm_nonneg (F 0)).trans (a_max_ge F ρ hρ hF 0 (by simp [eEllipse,eLevel]))

def aAnnulus (R:ℝ):Set ℂ := {w| R⁻¹<‖w‖ ∧ ‖w‖<R}

theorem a_annulus_open (R:ℝ):IsOpen (aAnnulus R):=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem a_J_annulus (R:ℝ) (hR:1<R) (w:ℂ) (hw:w∈aAnnulus R) : eJ w∈interior (eEllipse R):=by
  have hwnorm:0<‖w‖:=(inv_pos.mpr (by linarith : 0<R)).trans hw.1
  rw [e_ellipse_interior]
  change eLevel R (eJ w)<1
  rcases lt_trichotomy ‖w‖ 1 with h|h|h
  · have hi:1<‖w⁻¹‖:=by rw [norm_inv];exact (one_lt_inv₀ hwnorm).mpr h
    have hiR:‖w⁻¹‖<R:=by rw [norm_inv];exact (inv_lt_comm₀ hwnorm (by linarith)).mpr hw.1
    rw [←e_J_inv w]
    exact e_J_inner w⁻¹ R hi hiR
  · exact e_segment_inner R hR _ (e_unit_segment w h)
  · exact e_J_inner w R h hw.2

def aLaurentIntegrand (F:ℂ→ℂ) (k:ℤ) (w:ℂ):ℂ:=w^(-k-1)*F (eJ w)
def aLaurent (F:ℂ→ℂ) (ρ:ℝ) (k:ℤ):ℂ:=(2*Real.pi*Complex.I:ℂ)⁻¹ • circleIntegral (aLaurentIntegrand F k) 0 ρ

theorem a_laurent_diff (F:ℂ→ℂ) (R:ℝ) (hR:1<R) (hF:DifferentiableOn ℂ F (interior (eEllipse R)))
    (k:ℤ) (w:ℂ) (hw:w∈aAnnulus R):DifferentiableAt ℂ (aLaurentIntegrand F k) w:=by
  have hw0:w≠0:=norm_pos_iff.mp ((inv_pos.mpr (by linarith : 0<R)).trans hw.1)
  have hJ:DifferentiableAt ℂ eJ w:=by
    unfold eJ
    exact (differentiableAt_id.add (differentiableAt_inv hw0)).div_const _
  have hD: DifferentiableAt ℂ F (eJ w):=(hF (eJ w) (a_J_annulus R hR w hw)).differentiableAt
    (isOpen_interior.mem_nhds (a_J_annulus R hR w hw))
  unfold aLaurentIntegrand
  exact ((differentiableAt_id.zpow (Or.inl hw0)).mul (hD.comp w hJ))

theorem a_laurent_constant (F:ℂ→ℂ) (R ρ:ℝ) (hρ:1<ρ) (hρR:ρ<R)
    (hF:DifferentiableOn ℂ F (interior (eEllipse R))) (k:ℤ):
    aLaurent F ρ k=aLaurent F 1 k:=by
  have hR:1<R:=hρ.trans hρR
  have hi:R⁻¹<1:=inv_lt_one_iff₀.mpr (Or.inr hR)
  unfold aLaurent
  congr 1
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable (c:=0) (s:=∅)
    (by norm_num) hρ.le countable_empty
  · intro z hz
    have hz' : z∈aAnnulus R:=by
      change R⁻¹<‖z‖ ∧ ‖z‖<R
      have hz1:1≤‖z‖:=by simpa [mem_ball,dist_zero_right] using hz.2
      have hz2:‖z‖≤ρ:=by simpa [mem_closedBall,dist_zero_right] using hz.1
      exact ⟨hi.trans_le hz1,hz2.trans_lt hρR⟩
    exact (a_laurent_diff F R hR hF k z hz').continuousAt.continuousWithinAt
  · intro z hz
    have hz' : z∈aAnnulus R:=by
      change R⁻¹<‖z‖ ∧ ‖z‖<R
      have hz1:1<‖z‖:=by simpa [mem_closedBall,dist_zero_right] using hz.1.2
      have hz2:‖z‖<ρ:=by simpa [mem_ball,dist_zero_right] using hz.1.1
      exact ⟨hi.trans hz1,hz2.trans hρR⟩
    exact a_laurent_diff F R hR hF k z hz'

theorem a_laurent_is_coeff (F:ℂ→ℂ) (f:AFun) (hF:∀ x:eInterval,F (x.val:ℂ)=f x)
    (k:ℤ):aLaurent F 1 k=aCoeff f k:=by
  unfold aLaurent aCoeff
  rw [fourierCoeff_eq_intervalIntegral _ _ (0:ℝ),zero_add]
  unfold circleIntegral
  simp only [deriv_circleMap,smul_eq_mul]
  have hIntegrand:∀ t:ℝ,
    circleMap 0 1 t*I*aLaurentIntegrand F k (circleMap 0 1 t)=
      I*(fourier (-k) (t:ACircle)*aCircle f (t:ACircle)):=by
    intro t
    have he:circleMap 0 1 t=Complex.exp ((t:ℂ)*I):=by simp [circleMap]
    have hw:circleMap 0 1 t≠0:=by rw [he];exact Complex.exp_ne_zero _
    have hJ:eJ (circleMap 0 1 t)=(Real.cos t:ℂ):=by
      have h:=e_J_polar 1 t (by norm_num)
      rw [he]
      simpa [eA,eB] using h
    rw [aLaurentIntegrand,hJ,a_circle_coe,hF (⟨Real.cos t,Real.neg_one_le_cos _,Real.cos_le_one _⟩ : eInterval),a_fourier_coe]
    have hexp:Complex.exp (((-k:ℤ):ℂ)*(t:ℂ)*I)=(circleMap 0 1 t)^(-k):=by
      rw [he,←Complex.exp_int_mul]
      congr 1;ring
    rw [hexp]
    rw [show -k-1=(-1:ℤ)+(-k) by ring,zpow_add₀ hw,zpow_neg_one]
    have hc:circleMap 0 1 t*(circleMap 0 1 t)⁻¹=1:=mul_inv_cancel₀ hw
    calc
      _=I*((circleMap 0 1 t*(circleMap 0 1 t)⁻¹)*((circleMap 0 1 t)^(-k)*f ⟨Real.cos t,Real.neg_one_le_cos _,Real.cos_le_one _⟩)):=by ring
      _=_:=by rw [hc,one_mul]
  change _ = ((1/(2*Real.pi):ℝ):ℂ)*(∫ t in 0..2*Real.pi, fourier (-k) (t:ACircle)*aCircle f (t:ACircle))
  rw [intervalIntegral.integral_congr (fun t _=>hIntegrand t)]
  let g : ℝ → ℂ := fun t=>fourier (-k) (t:ACircle)*aCircle f (t:ACircle)
  have hI : (∫ t in (0:ℝ)..2*Real.pi, I*g t)=I*(∫ t in (0:ℝ)..2*Real.pi, g t) :=
    intervalIntegral.integral_const_mul (μ:=volume) (a:=0) (b:=2*Real.pi) I g
  change (2*(Real.pi:ℂ)*I)⁻¹*(∫ t in (0:ℝ)..2*Real.pi, I*g t)=_
  calc
    _=(2*(Real.pi:ℂ)*I)⁻¹*(I*(∫ t in (0:ℝ)..2*Real.pi, g t)):=congrArg ((2*(Real.pi:ℂ)*I)⁻¹*·) hI
    _=_:=by
      rw [←mul_assoc]
      congr 1
      push_cast
      field_simp [Real.pi_ne_zero,Complex.I_ne_zero]

theorem a_coeff_decay (F:ℂ→ℂ) (f:AFun) (R ρ:ℝ) (hρ:1<ρ) (hρR:ρ<R)
    (hF:aExtends R f F) (n:ℕ):
    ‖aCoeff f (n:ℤ)‖≤aMaxNorm F ρ*ρ⁻¹^n:=by
  have hc:ContinuousOn F (eEllipse ρ):=hF.1.continuousOn.mono (e_ellipse_nested ρ R hρ hρR)
  rw [←a_laurent_is_coeff F f hF.2,←a_laurent_constant F R ρ hρ hρR hF.1]
  unfold aLaurent
  have hρ0:0<ρ:=by linarith
  have hh:=circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (c:=0) (R:=ρ)
    (C:=ρ⁻¹^(n+1)*aMaxNorm F ρ) hρ0.le (f:=aLaurentIntegrand F (n:ℤ)) (fun w hw=>by
      rw [mem_sphere,dist_zero_right] at hw
      unfold aLaurentIntegrand
      rw [norm_mul,norm_zpow,show -(n:ℤ)-1=-((n+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,hw,inv_pow]
      have hmem:eJ w∈eEllipse ρ:=by rw [e_annulus_image ρ hρ];exact ⟨w,by change 1≤‖w‖ ∧ ‖w‖≤ρ;rw [hw];exact ⟨hρ.le,le_rfl⟩,rfl⟩
      exact mul_le_mul_of_nonneg_left (a_max_ge F ρ hρ hc _ hmem) (by positivity))
  exact hh.trans_eq (by rw [pow_succ]; field_simp)

theorem a_coeff_summable (f:AFun) (ρ M:ℝ) (hρ:1<ρ) (_hM:0≤M)
    (h:∀ n:ℕ,‖aCoeff f (n:ℤ)‖≤M*ρ⁻¹^n):Summable (fun k:ℤ=>aCoeff f k):=by
  have hs:Summable (fun n:ℕ=>M*ρ⁻¹^n):=(summable_geometric_of_lt_one (inv_nonneg.mpr (by linarith : 0≤ρ)) (inv_lt_one_iff₀.mpr (Or.inr hρ))).mul_left _
  have hn:Summable (fun n:ℕ=>‖aCoeff f (n:ℤ)‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) h hs
  have hneg:Summable (fun n:ℕ=>‖aCoeff f (-(n:ℤ))‖):=by simpa only [a_coeff_even] using hn
  exact ((summable_int_iff_summable_nat_and_neg.mpr ⟨hn,hneg⟩) : Summable (fun k:ℤ=>‖aCoeff f k‖)).of_norm

def aChebTrunc (f:AFun) (n:ℕ):ℂ[X]:=
  C (aCoeff f 0)+∑ k∈Finset.range n,C (2*aCoeff f ((k+1:ℕ):ℤ))*T ℂ ((k+1:ℕ):ℤ)

theorem a_trunc_degree (f:AFun) (n:ℕ):(aChebTrunc f n).natDegree≤n:=by
  unfold aChebTrunc
  have hs: (∑ k∈Finset.range n,C (2*aCoeff f ((k+1:ℕ):ℤ))*T ℂ ((k+1:ℕ):ℤ)).natDegree≤n:=
    natDegree_sum_le_of_forall_le _ _ fun k hk=>(natDegree_C_mul_le _ _).trans (by rw [natDegree_T,Int.natAbs_natCast];exact Nat.succ_le_of_lt (Finset.mem_range.mp hk))
  exact (natDegree_add_le _ _).trans (max_le (by simp) hs)

theorem a_fourier_pair (f:AFun) (t:ℝ) (k:ℕ):
    aCoeff f (k:ℤ)*fourier (k:ℤ) (t:ACircle)+aCoeff f (-(k:ℤ))*fourier (-(k:ℤ)) (t:ACircle)=
      2*aCoeff f (k:ℤ)*(T ℂ (k:ℤ)).eval (Real.cos t:ℂ):=by
  rw [a_coeff_even,a_fourier_coe,a_fourier_coe]
  have he:Complex.cos (t:ℂ)=(Real.cos t:ℂ):=(Complex.ofReal_cos t).symm
  rw [←he,T_complex_cos]
  unfold Complex.cos
  push_cast
  ring_nf

set_option maxHeartbeats 1000000 in
theorem a_cheb_series (f:AFun) (ρ M:ℝ) (hρ:1<ρ) (hM:0≤M)
    (h:∀ n:ℕ,‖aCoeff f (n:ℤ)‖≤M*ρ⁻¹^n) (x:eInterval):
    f x=aCoeff f 0+∑' k:ℕ,2*aCoeff f ((k+1:ℕ):ℤ)*(T ℂ ((k+1:ℕ):ℤ)).eval (x.val:ℂ):=by
  let t:=Real.arccos x.val
  have ht:Real.cos t=x.val:=Real.cos_arccos x.property.1 x.property.2
  have hs:=a_coeff_summable f ρ M hρ hM h
  have hS:=has_pointwise_sum_fourier_series_of_summable (f:=aCircle f) hs (t:ACircle)
  have hEq:=hS.tsum_eq
  change (∑' k:ℤ,aCoeff f k*fourier k (t:ACircle))=aCircle f (t:ACircle) at hEq
  have hsum':Summable (fun k:ℤ=>aCoeff f k*fourier k (t:ACircle)):=hS.summable
  rw [tsum_int_eq_zero_add_tsum_pnat hsum',fourier_zero,mul_one] at hEq
  rw [a_circle_coe] at hEq
  have hx: (⟨Real.cos t,Real.neg_one_le_cos _,Real.cos_le_one _⟩:eInterval)=x:=Subtype.ext ht
  rw [hx] at hEq
  have hs₁:Summable (fun n:ℕ=>aCoeff f (n:ℤ)*fourier (n:ℤ) (t:ACircle)):=(summable_int_iff_summable_nat_and_neg.mp hsum').1
  have hs₂:Summable (fun n:ℕ=>aCoeff f (-(n:ℤ))*fourier (-(n:ℤ)) (t:ACircle)):=(summable_int_iff_summable_nat_and_neg.mp hsum').2
  have hs₁':Summable (fun n:ℕ=>aCoeff f ((n+1:ℕ):ℤ)*fourier ((n+1:ℕ):ℤ) (t:ACircle)):=(summable_nat_add_iff 1).mpr hs₁
  have hs₂':Summable (fun n:ℕ=>aCoeff f (-((n+1:ℕ):ℤ))*fourier (-((n+1:ℕ):ℤ)) (t:ACircle)):=(summable_nat_add_iff 1).mpr hs₂
  have hEq': f x = aCoeff f 0+
    ((∑' k:ℕ,aCoeff f ((k+1:ℕ):ℤ)*fourier ((k+1:ℕ):ℤ) (t:ACircle))+
     (∑' k:ℕ,aCoeff f (-((k+1:ℕ):ℤ))*fourier (-((k+1:ℕ):ℤ)) (t:ACircle))) := by
    rw [←tsum_pnat_eq_tsum_succ (f:=fun n:ℕ=>aCoeff f (n:ℤ)*fourier (n:ℤ) (t:ACircle)),
        ←tsum_pnat_eq_tsum_succ (f:=fun n:ℕ=>aCoeff f (-(n:ℤ))*fourier (-(n:ℤ)) (t:ACircle)),←add_assoc]
    exact hEq.symm
  rw [hEq',←hs₁'.tsum_add hs₂']
  congr 1
  apply tsum_congr
  intro k
  rw [←ht]
  exact a_fourier_pair f t (k+1)

theorem a_cheb_term_bound (f:AFun) (ρ M:ℝ) (_hM:0≤M)
    (h:∀ n:ℕ,‖aCoeff f (n:ℤ)‖≤M*ρ⁻¹^n) (x:eInterval) (k:ℕ):
    ‖2*aCoeff f ((k+1:ℕ):ℤ)*(T ℂ ((k+1:ℕ):ℤ)).eval (x.val:ℂ)‖≤2*M*ρ⁻¹^(k+1):=by
  have hT:=e_seg_norm_ge (T ℂ ((k+1:ℕ):ℤ)) (x.val:ℂ) ⟨by simp,abs_le.mpr x.property⟩
  rw [e_T_segment_norm] at hT
  rw [norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  calc
    _≤2*‖aCoeff f ((k+1:ℕ):ℤ)‖:=mul_le_of_le_one_right (by positivity) hT
    _≤_:=by nlinarith [h (k+1)]

theorem a_cheb_error (f:AFun) (ρ M:ℝ) (hρ:1<ρ) (hM:0≤M)
    (h:∀ n:ℕ,‖aCoeff f (n:ℤ)‖≤M*ρ⁻¹^n) (n:ℕ):
    ‖f-eRestrict (aChebTrunc f n)‖≤2*M/(ρ-1)*ρ⁻¹^n:=by
  have hρ0:0<ρ:=by linarith
  have hi:0≤ρ⁻¹:=inv_nonneg.mpr hρ0.le
  have hi1:ρ⁻¹<1:=inv_lt_one_iff₀.mpr (Or.inr hρ)
  apply (ContinuousMap.norm_le _ (mul_nonneg (div_nonneg (by positivity) (by linarith)) (pow_nonneg hi _))).mpr
  intro x
  let u(k:ℕ):ℂ:=2*aCoeff f ((k+1:ℕ):ℤ)*(T ℂ ((k+1:ℕ):ℤ)).eval (x.val:ℂ)
  have hgeo:Summable (fun k:ℕ=>2*M*ρ⁻¹^(k+1)):=by
    simp_rw [pow_succ]
    exact ((summable_geometric_of_lt_one hi hi1).mul_right ρ⁻¹).mul_left (2*M)
  have hu:Summable (fun k=>‖u k‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>a_cheb_term_bound f ρ M hM h x k) hgeo
  have huC:Summable u:=hu.of_norm
  have hf:f x=aCoeff f 0+∑' k:ℕ,u k:=a_cheb_series f ρ M hρ hM h x
  have hp:(eRestrict (aChebTrunc f n)) x=aCoeff f 0+∑ k∈Finset.range n,u k:=by
    change (aChebTrunc f n).eval (x.val:ℂ)=_
    simp [aChebTrunc,u,eval_finset_sum]
  have htail:(f-eRestrict (aChebTrunc f n)) x=∑' k:ℕ,u (k+n):=by
    change f x-(eRestrict (aChebTrunc f n)) x=_
    rw [hf,hp,←huC.sum_add_tsum_nat_add n]
    ring
  rw [htail]
  have hs:Summable (fun k:ℕ=>‖u (k+n)‖):=(summable_nat_add_iff n).mpr hu
  have hbound:Summable (fun k:ℕ=>2*M*ρ⁻¹^(n+1)*ρ⁻¹^k):=(summable_geometric_of_lt_one hi hi1).mul_left _
  calc
    _≤∑' k:ℕ,‖u (k+n)‖:=norm_tsum_le_tsum_norm hs
    _≤∑' k:ℕ,2*M*ρ⁻¹^(n+1)*ρ⁻¹^k:=hs.tsum_le_tsum (fun k=>by
      have hh:=a_cheb_term_bound f ρ M hM h x (k+n)
      change ‖u (k+n)‖≤2*M*ρ⁻¹^(k+n+1) at hh
      rwa [show k+n+1=n+1+k by omega,pow_add,←mul_assoc] at hh) hbound
    _=_:=by rw [tsum_mul_left,tsum_geometric_of_lt_one hi hi1,pow_succ];field_simp

/-- Math Workspace anchor: h-1eef6fc4d28df161
真实开椭圆 E_R 上的全纯延拓在环域经 Joukowski 复合，真实归一化 Laurent 积分给 Fourier 系数；a_{-k}=a_k、|a_k|≤Mρ ρ^{-k}，真正 Chebyshev 截断一致收敛且最佳一致误差≤2Mρ ρ^{-n}/(ρ−1)。 -/
theorem a_geometric_forward (F:ℂ→ℂ) (f:AFun) (R ρ:ℝ) (hρ:1<ρ) (hρR:ρ<R)
    (hF:aExtends R f F) (n:ℕ):
    ‖f-eRestrict (aChebTrunc f n)‖≤2*aMaxNorm F ρ/(ρ-1)*ρ⁻¹^n ∧
    aError n f≤2*aMaxNorm F ρ/(ρ-1)*ρ⁻¹^n:=by
  have hc:=hF.1.continuousOn.mono (e_ellipse_nested ρ R hρ hρR)
  have hm:=a_max_nonneg F ρ hρ hc
  have he:=a_cheb_error f ρ (aMaxNorm F ρ) hρ hm (a_coeff_decay F f R ρ hρ hρR hF) n
  exact ⟨he,(a_candidate n f _ (a_trunc_degree f n)).trans he⟩

end Forward

section Rate

open ENNReal

theorem a_cheb_uniform (F:ℂ→ℂ) (f:AFun) (R ρ:ℝ) (hρ:1<ρ) (hρR:ρ<R)
    (hF:aExtends R f F):
    Tendsto (fun n:ℕ=>‖f-eRestrict (aChebTrunc f n)‖) atTop (𝓝 0):=by
  have hN: Tendsto (fun n:ℕ=>2*aMaxNorm F ρ/(ρ-1)*ρ⁻¹^n) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity : 0≤ρ)) ((inv_lt_one₀ (by positivity : 0<ρ)).mpr hρ)).const_mul (2*aMaxNorm F ρ/(ρ-1))
  exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>(a_geometric_forward F f R ρ hρ hρR hF n).1) hN

def aRootRate (f:AFun):ℝ≥0∞ :=
  Filter.limsup (fun n:ℕ=>ENNReal.ofReal ((aError n f)^(1/(n:ℝ)))) atTop

def aRadiusSet (f:AFun):Set ℝ≥0∞ :=
  {1}∪ENNReal.ofReal '' {ρ:ℝ|1<ρ ∧ aHasExtension ρ f}

def aRadius (f:AFun):ℝ≥0∞ := sSup (aRadiusSet f)

theorem a_radius_ge_one (f:AFun):1≤aRadius f:=le_sSup (Or.inl rfl)

theorem a_radius_ge_extension (f:AFun) (ρ:ℝ) (hρ:1<ρ) (h:aHasExtension ρ f):
    ENNReal.ofReal ρ≤aRadius f:=le_sSup (Or.inr ⟨ρ,⟨hρ,h⟩,rfl⟩)

theorem a_nth_root_const (C:ℝ) (hC:0<C):
    Tendsto (fun n:ℕ=> C^(1/(n:ℝ))) atTop (𝓝 1):=by
  have hInv:Tendsto (fun n:ℕ=>1/(n:ℝ)) atTop (𝓝 0):=by
    simpa [one_div] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0))
  have hh:=(Real.continuousAt_rpow_of_ne (C,0) hC.ne').tendsto.comp ((tendsto_const_nhds (x:=C)).prodMk_nhds hInv)
  simpa using hh

theorem a_nth_root_geom (C s:ℝ) (hC:0<C) (hs:0≤s):
    Tendsto (fun n:ℕ=>(C*s^n)^(1/(n:ℝ))) atTop (𝓝 s):=by
  have hh:=(a_nth_root_const C hC).mul_const s
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.mul_rpow hC.le (pow_nonneg hs _),←Real.rpow_natCast_mul hs]
  rw [show (n:ℝ)*(1/(n:ℝ))=1 by field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne'],Real.rpow_one]

theorem a_rate_geom_upper (f:AFun) (C s:ℝ) (hC:0<C) (hs:0≤s)
    (h:∀ n, aError n f≤C*s^n):aRootRate f≤ENNReal.ofReal s:=by
  have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp (a_nth_root_geom C s hC hs)
  unfold aRootRate
  rw [←ht.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun n=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (a_error_nonneg n f) (h n) (by positivity))) ?_ ?_
  · exact isCoboundedUnder_le_of_le atTop (fun _=>bot_le)
  · exact ⟨⊤,Eventually.of_forall fun _=>le_top⟩

theorem a_rate_le_one (f:AFun):aRootRate f≤1:=by
  have h:=a_rate_geom_upper f (max 1 ‖f‖) 1 (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by norm_num)
    (fun n=>by rw [one_pow,mul_one];exact (a_error_le_norm n f).trans (le_max_right _ _))
  simpa using h

theorem a_rate_extension_bound (f:AFun) (R:ℝ) (hR:1<R) (he:aHasExtension R f):
    aRootRate f≤(ENNReal.ofReal R)⁻¹:=by
  obtain ⟨F,hF⟩:=he
  have hcut(ρ:ℝ)(hρ:1<ρ)(hρR:ρ<R):aRootRate f≤ENNReal.ofReal ρ⁻¹:=
    a_rate_geom_upper f (max 1 (2*aMaxNorm F ρ/(ρ-1))) ρ⁻¹
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (inv_nonneg.mpr (by linarith))
      (fun n=>(a_geometric_forward F f R ρ hρ hρR hF n).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  let r(n:ℕ):ℝ:=R-(R-1)/((n:ℝ)+2)
  have hr(n:ℕ):1<r n ∧ r n<R:=by
    have hd:0<(n:ℝ)+2:=by positivity
    have hfrac:0<(R-1)/((n:ℝ)+2):=div_pos (by linarith) hd
    have hf':(R-1)/((n:ℝ)+2)<R-1:= (div_lt_iff₀ hd).mpr (by nlinarith)
    unfold r
    constructor <;> linarith
  have htInv: Tendsto (fun n:ℕ=>((n:ℝ)+2)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have ht:Tendsto r atTop (𝓝 R):=by
    have hh:= (tendsto_const_nhds (x:=R)).sub (htInv.const_mul (R-1))
    simpa [r,div_eq_mul_inv] using hh
  have hti:Tendsto (fun n:ℕ=>ENNReal.ofReal (r n)⁻¹) atTop (𝓝 (ENNReal.ofReal R⁻¹)):=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.inv₀ (by linarith))
  have hh: aRootRate f≤ENNReal.ofReal R⁻¹:=ge_of_tendsto hti (Eventually.of_forall fun n=>hcut (r n) (hr n).1 (hr n).2)
  rwa [ENNReal.ofReal_inv_of_pos (by linarith)] at hh

theorem a_rate_le_radiusInv (f:AFun):aRootRate f≤(aRadius f)⁻¹:=by
  unfold aRadius
  rw [ENNReal.inv_sSup]
  apply le_iInf
  intro x
  apply le_iInf
  intro hx
  rcases hx with h|h
  · rw [show x=1 from h,inv_one]
    exact a_rate_le_one f
  · obtain ⟨ρ,⟨hρ,hE⟩,rfl⟩:=h
    exact a_rate_extension_bound f ρ hρ hE

theorem a_rate_implies_bound (f:AFun) (s:ℝ) (hs:0<s) (h:aRootRate f<ENNReal.ofReal s):
    ∃ C>0,∀ n:ℕ,aError n f≤C*s^n:=by
  have hev:=eventually_lt_of_limsup_lt (show Filter.limsup (fun n:ℕ=>ENNReal.ofReal ((aError n f)^(1/(n:ℝ)))) atTop<ENNReal.ofReal s from h)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hev.and (eventually_gt_atTop (0:ℕ)))
  have htail(n:ℕ)(hn:N≤n):aError n f≤s^n:=by
    obtain ⟨hh,hpos⟩:=hN n hn
    have hroot:(aError n f)^(1/(n:ℝ))<s:=(ENNReal.ofReal_lt_ofReal_iff hs).mp hh
    have he:0<(n:ℝ):=by exact_mod_cast hpos
    have hpower:=Real.rpow_le_rpow (Real.rpow_nonneg (a_error_nonneg n f) _) hroot.le he.le
    rw [←Real.rpow_mul (a_error_nonneg n f),show (1/(n:ℝ))*(n:ℝ)=1 by field_simp,Real.rpow_one,Real.rpow_natCast] at hpower
    exact hpower
  let C:=1+∑ n∈Finset.range N,aError n f/s^n
  have hC:0<C:=by
    unfold C
    have hsum:0≤∑ n∈Finset.range N,aError n f/s^n:=Finset.sum_nonneg fun k _=>div_nonneg (a_error_nonneg k f) (pow_nonneg hs.le _)
    linarith
  have hC1:1≤C:=by
    unfold C
    linarith [Finset.sum_nonneg (s:=Finset.range N) (f:=fun i:ℕ=>aError i f/s^i) (fun i _=>div_nonneg (a_error_nonneg i f) (pow_pos hs i).le)]
  refine ⟨C,hC,?_⟩
  intro n
  by_cases hn:N≤n
  · exact (htail n hn).trans (by simpa using mul_le_mul_of_nonneg_right hC1 (pow_nonneg hs.le n))
  · have hmem:n∈Finset.range N:=Finset.mem_range.mpr (lt_of_not_ge hn)
    have hh:aError n f/s^n≤∑ k∈Finset.range N,aError k f/s^k:=
      Finset.single_le_sum (f:=fun i:ℕ=>aError i f/s^i) (fun i _=>div_nonneg (a_error_nonneg i f) (pow_pos hs i).le) hmem
    have hC':aError n f/s^n≤C:=by unfold C;linarith
    exact (div_le_iff₀ (pow_pos hs n)).mp hC'

theorem a_rate_implies_extension (f:AFun) (ρ:ℝ) (hρ:1<ρ)
    (h:aRootRate f<ENNReal.ofReal ρ⁻¹):aHasExtension ρ f:=by
  obtain ⟨C,hC,hB⟩:=a_rate_implies_bound f ρ⁻¹ (inv_pos.mpr (by linarith)) h
  let p(n:ℕ):ℂ[X]:=Classical.choose (a_best_exists n f)
  have hp(n:ℕ):(p n).natDegree≤n:=(Classical.choose_spec (a_best_exists n f)).1
  have he(n:ℕ):‖f-eRestrict (p n)‖=aError n f:=(Classical.choose_spec (a_best_exists n f)).2.1
  exact ⟨aLimit p,(a_geometric_inverse p hp f C ρ hC.le hρ (fun n=>by rw [he];exact hB n)).1⟩

/-- Math Workspace anchor: h-cd7d1433a2864003
任意复值连续区间函数的实际最佳多项式一致误差 e_n，若存在次数≤n 的任意 p_n 满足 Cρ^{-n}，则延拓到整个开 Eρ，误差根上极限恰是最大开椭圆参数的倒数，含无延拓及整个复平面的端点。 -/
theorem a_rate_radius (f:AFun):aRootRate f=(aRadius f)⁻¹:=by
  apply le_antisymm (a_rate_le_radiusInv f)
  by_contra! h
  obtain ⟨s,hs0,hs1⟩:=exists_between h
  have hrad1:(aRadius f)⁻¹≤1:=by rw [←inv_one];exact ENNReal.inv_le_inv.mpr (a_radius_ge_one f)
  have hspos:0<s:=bot_le.trans_lt hs0
  have hslt:s<1:=hs1.trans_le hrad1
  have hsfin:s≠∞:=ne_top_of_lt (hslt.trans ENNReal.one_lt_top)
  let ρ:=s.toReal⁻¹
  have hst:0<s.toReal:=ENNReal.toReal_pos hspos.ne' hsfin
  have hst1:s.toReal<1:=by
    simpa using (ENNReal.toReal_lt_toReal hsfin ENNReal.one_ne_top).mpr hslt
  have hρ:1<ρ:=(one_lt_inv₀ hst).mpr hst1
  have hsi:ENNReal.ofReal ρ⁻¹=s:=by unfold ρ;rw [inv_inv,ENNReal.ofReal_toReal hsfin]
  have he:=a_rate_implies_extension f ρ hρ (by rw [hsi];exact hs0)
  have hr:=a_radius_ge_extension f ρ hρ he
  have hinv: (aRadius f)⁻¹≤(ENNReal.ofReal ρ)⁻¹:=ENNReal.inv_le_inv.mpr hr
  rw [←ENNReal.ofReal_inv_of_pos (by linarith : 0<ρ),hsi] at hinv
  exact (not_le_of_gt hs1) hinv

end Rate
section Pole
open MeasureTheory AddCircle Complex
local instance : Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩

def aPoleD (a:ℝ):ℝ:=Real.sqrt (a^2-1)
def aPoleR (a:ℝ):ℝ:=a-aPoleD a

theorem a_pole_data (a:ℝ) (ha:1<a):
    0<aPoleD a ∧ 0<aPoleR a ∧ aPoleR a<1 ∧
      (aPoleR a)⁻¹=a+aPoleD a ∧ eA (aPoleR a)⁻¹=a ∧ eB (aPoleR a)⁻¹=aPoleD a:=by
  let d:=aPoleD a
  let r:=aPoleR a
  have hd:0<d:=Real.sqrt_pos.mpr (by nlinarith)
  have hds:d^2=a^2-1:=Real.sq_sqrt (by nlinarith)
  have he:r*(a+d)=1:=by unfold r aPoleR;change (a-d)*(a+d)=1;nlinarith
  have had:0<a+d:=by linarith
  have hr:0<r:=pos_of_mul_pos_left (by rw [he];norm_num) had.le
  have hi:r⁻¹=a+d:=by
    apply (mul_left_cancel₀ hr.ne')
    rw [mul_inv_cancel₀ hr.ne',he]
  have hlt:r<1:=by
    have h₁:1<a+d:=by linarith
    have hh:(a+d)⁻¹<1:=inv_lt_one_iff₀.mpr (Or.inr h₁)
    simpa [←hi] using hh
  refine ⟨hd,hr,hlt,hi,?_,?_⟩
  · unfold eA
    rw [inv_inv,hi];change (a+d+(a-d))/2=a;ring
  · unfold eB
    rw [inv_inv,hi];change (a+d-(a-d))/2=d;ring

def aPole (a:ℝ) (ha:1<a):AFun :=
  ⟨fun x=>((a:ℂ)-(x.val:ℂ))⁻¹,((continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).inv₀
    fun x=>by change (a:ℂ)-(x.val:ℂ)≠0;exact_mod_cast sub_ne_zero.mpr (ne_of_gt (x.property.2.trans_lt ha)))⟩

def aPoleCoeff (a:ℝ) (k:ℤ):ℂ :=
  ((aPoleR a)^k.natAbs/(aPoleD a):ℝ)

theorem a_pole_coeff_summable (a:ℝ) (ha:1<a):
    Summable (fun k:ℤ=>‖aPoleCoeff a k‖):=by
  obtain ⟨hd,hr,hr1,_,_,_⟩:=a_pole_data a ha
  have h:Summable (fun n:ℕ=>aPoleR a^n/(aPoleD a)):=(summable_geometric_of_lt_one hr.le hr1).div_const _
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa [aPoleCoeff,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos hr,abs_of_pos hd] using h
  · simpa [aPoleCoeff,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos hr,abs_of_pos hd] using h

theorem a_pole_circle_identity (a:ℝ) (ha:1<a) (t:ℝ) :
    aCircle (aPole a ha) (t:ACircle)=∑' k:ℤ,aPoleCoeff a k*fourier k (t:ACircle):=by
  obtain ⟨hd,hr,hr1,hi,hA,hB⟩:=a_pole_data a ha
  let r:=aPoleR a
  let d:=aPoleD a
  let w:=Complex.exp ((t:ℂ)*I)
  have hw:w≠0:=Complex.exp_ne_zero _
  have hn:‖w‖=1:=by unfold w;rw [Complex.norm_exp,Complex.mul_I_re,Complex.ofReal_im,neg_zero,Real.exp_zero]
  have hJ:eJ w=(Real.cos t:ℂ):=by simpa [w,eA,eB] using e_J_polar 1 t (by norm_num : 0<(1:ℝ))
  have hfw(k:ℤ):fourier k (t:ACircle)=w^k:=by
    rw [a_fourier_coe,←Complex.exp_int_mul]
    congr 1;ring
  have hs:Summable (fun k:ℤ=>aPoleCoeff a k*fourier k (t:ACircle)):=by
    apply Summable.of_norm
    simpa only [norm_mul,fourier_apply,Circle.norm_coe,mul_one] using a_pole_coeff_summable a ha
  have hrw:‖(r:ℂ)*w‖<1:=by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤r from hr.le),hn,mul_one];exact hr1
  have hrwi:‖(r:ℂ)*w⁻¹‖<1:=by rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (show 0≤r from hr.le),hn,inv_one,mul_one];exact hr1
  have hgeom₁:=hasSum_geometric_of_norm_lt_one hrw
  have hgeom₂:=hasSum_geometric_of_norm_lt_one hrwi
  have htail₁: (∑' n:ℕ,((r:ℂ)*w)^(n+1))=(1-(r:ℂ)*w)⁻¹-1:=by
    have he:=hgeom₁.tsum_eq
    rw [hgeom₁.summable.tsum_eq_zero_add,pow_zero] at he
    exact eq_sub_of_add_eq (by rw [add_comm];exact he)
  have htail₂: (∑' n:ℕ,((r:ℂ)*w⁻¹)^(n+1))=(1-(r:ℂ)*w⁻¹)⁻¹-1:=by
    have he:=hgeom₂.tsum_eq
    rw [hgeom₂.summable.tsum_eq_zero_add,pow_zero] at he
    exact eq_sub_of_add_eq (by rw [add_comm];exact he)
  rw [tsum_int_eq_zero_add_tsum_pnat hs, a_circle_coe]
  simp only [fourier_zero,mul_one,aPoleCoeff,Int.natAbs_zero,pow_zero,Int.natAbs_neg,Int.natAbs_natCast,ofReal_pow,ofReal_div,ofReal_one]
  have hpos : (∑' n:ℕ+,((r:ℂ)^((n:ℕ))/(d:ℂ))*fourier ((n:ℕ):ℤ) (t:ACircle))=
      ((1-(r:ℂ)*w)⁻¹-1)/(d:ℂ):=by
    rw [tsum_pnat_eq_tsum_succ (f:=fun n:ℕ=>((r:ℂ)^n/(d:ℂ))*fourier (n:ℤ) (t:ACircle))]
    rw [←htail₁,←tsum_div_const]
    apply tsum_congr
    intro n
    rw [hfw,zpow_natCast,mul_pow]
    ring
  have hneg : (∑' n:ℕ+,((r:ℂ)^((n:ℕ))/(d:ℂ))*fourier (-((n:ℕ):ℤ)) (t:ACircle))=
      ((1-(r:ℂ)*w⁻¹)⁻¹-1)/(d:ℂ):=by
    rw [tsum_pnat_eq_tsum_succ (f:=fun n:ℕ=>((r:ℂ)^n/(d:ℂ))*fourier (-(n:ℤ)) (t:ACircle))]
    rw [←htail₂,←tsum_div_const]
    apply tsum_congr
    intro n
    rw [hfw,zpow_neg,zpow_natCast,mul_pow,inv_pow]
    ring
  change _ = (1/(d:ℂ))+(∑' n:ℕ+,((r:ℂ)^((n:ℕ))/(d:ℂ))*fourier ((n:ℕ):ℤ) (t:ACircle))+
    (∑' n:ℕ+,((r:ℂ)^((n:ℕ))/(d:ℂ))*fourier (-((n:ℕ):ℤ)) (t:ACircle))
  rw [hpos,hneg]
  change ((a:ℂ)-(Real.cos t:ℂ))⁻¹=_
  have hr0:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  have hd0:(d:ℂ)≠0:=by exact_mod_cast hd.ne'
  have hx0:(a:ℂ)-(Real.cos t:ℂ)≠0:=by exact_mod_cast sub_ne_zero.mpr (ne_of_gt ((Real.cos_le_one t).trans_lt ha))
  have h₁:1-(r:ℂ)*w≠0:=by
    intro h
    have he:‖(r:ℂ)*w‖=1:=by rw [←sub_eq_zero.mp h,norm_one]
    linarith
  have h₂:1-(r:ℂ)*w⁻¹≠0:=by
    intro h
    have he:‖(r:ℂ)*w⁻¹‖=1:=by rw [←sub_eq_zero.mp h,norm_one]
    linarith
  have hAa:(a:ℂ)=((r:ℂ)+(r:ℂ)⁻¹)/2:=by
    have h':a=(r+r⁻¹)/2:=by unfold r;rw [hi,aPoleR];ring
    exact_mod_cast h'
  have hdD:(d:ℂ)=((r:ℂ)⁻¹-(r:ℂ))/2:=by
    have h':d=(r⁻¹-r)/2:=by unfold r d;rw [hi,aPoleR];ring
    exact_mod_cast h'
  let A:ℂ:=(a:ℂ)-(Real.cos t:ℂ)
  let U:ℂ:=1-(r:ℂ)*w
  let V:ℂ:=1-(r:ℂ)*w⁻¹
  have hprod:U*V=2*(r:ℂ)*A:=by
    unfold A U V
    rw [←hJ,eJ,hAa]
    have hwr:w*w⁻¹=1:=mul_inv_cancel₀ hw
    have hrr:(r:ℂ)*(r:ℂ)⁻¹=1:=mul_inv_cancel₀ hr0
    linear_combination (r:ℂ)^2*hwr-hrr
  have hsum:U+V-U*V=2*(r:ℂ)*(d:ℂ):=by
    unfold U V
    rw [hdD]
    have hwr:w*w⁻¹=1:=mul_inv_cancel₀ hw
    have hrr:(r:ℂ)*(r:ℂ)⁻¹=1:=mul_inv_cancel₀ hr0
    linear_combination -(r:ℂ)^2*hwr-hrr
  have hmul:(d:ℂ)*(U*V)=A*(U+V-U*V):=by rw [hsum,hprod];ring
  change A⁻¹=1/(d:ℂ)+(U⁻¹-1)/(d:ℂ)+(V⁻¹-1)/(d:ℂ)
  calc
    _=(d:ℂ)*(U*V)/(A*(d:ℂ)*U*V):=by field_simp [show A≠0 from hx0,hd0,show U≠0 from h₁,show V≠0 from h₂]
    _=A*(U+V-U*V)/(A*(d:ℂ)*U*V):=by rw [hmul]
    _=_:=by field_simp [show A≠0 from hx0,hd0,show U≠0 from h₁,show V≠0 from h₂];ring

def aFourierCLM (k:ℤ):C(ACircle,ℂ)→L[ℂ] ℂ :=
  LinearMap.mkContinuous
    {toFun:=fun F=>fourierCoeff F k
     map_add':=fun F G=>by
      exact congrFun (fourierCoeff.add (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))) k
     map_smul':=fun c F=>fourierCoeff.const_smul F c k}
    1 (fun F=>by
      unfold fourierCoeff
      have hh:=MeasureTheory.norm_integral_le_of_norm_le_const (μ:=haarAddCircle (T:=2*Real.pi))
        (Eventually.of_forall fun t:ACircle=>show ‖fourier (-k) t • F t‖≤‖F‖ from by
          rw [smul_eq_mul,norm_mul,fourier_apply,Circle.norm_coe,one_mul]
          exact F.norm_coe_le_norm t)
      simpa using hh)

theorem a_pole_fourier_series (a:ℝ) (ha:1<a):
    HasSum (fun k:ℤ=>aPoleCoeff a k • fourier k) (aCircle (aPole a ha)):=by
  have hs:Summable (fun k:ℤ=>aPoleCoeff a k • fourier (T:=2*Real.pi) k):=by
    apply Summable.of_norm
    simpa [norm_smul,fourier_norm] using a_pole_coeff_summable a ha
  have he:((∑' k:ℤ,aPoleCoeff a k • fourier (T:=2*Real.pi) k):C(ACircle,ℂ))=aCircle (aPole a ha):=by
    ext x
    obtain ⟨t,rfl⟩:=QuotientAddGroup.mk_surjective x
    have h:=((ContinuousMap.evalCLM ℂ (t:ACircle)).hasSum hs.hasSum).tsum_eq
    change (∑' k:ℤ,aPoleCoeff a k*fourier k (t:ACircle))= _ at h
    exact h.symm.trans (a_pole_circle_identity a ha t).symm
  exact he ▸ hs.hasSum

theorem a_pole_coeff_exact (a:ℝ) (ha:1<a) (k:ℤ):aCoeff (aPole a ha) k=aPoleCoeff a k:=by
  have hh:=(aFourierCLM k).hasSum (a_pole_fourier_series a ha)
  have he:=hh.tsum_eq
  change (∑' i:ℤ,fourierCoeff (⇑(aPoleCoeff a i • fourier (T:=2*Real.pi) i)) k)=aCoeff (aPole a ha) k at he
  rw [←he]
  rw [tsum_eq_single k]
  · change fourierCoeff ((aPoleCoeff a k) • ⇑(fourier (T:=2*Real.pi) k)) k=_
    rw [fourierCoeff.const_smul,fourierCoeff_fourier,Pi.single_eq_same,smul_eq_mul,mul_one]
  · intro i hi
    change fourierCoeff ((aPoleCoeff a i) • ⇑(fourier (T:=2*Real.pi) i)) k=_
    rw [fourierCoeff.const_smul,fourierCoeff_fourier,Pi.single_eq_of_ne (Ne.symm hi),smul_zero]

theorem a_polynomial_high_coeff (p:ℂ[X]) (n:ℕ) (hp:p.natDegree≤n):
    aCoeff (eRestrict p) ((n+1:ℕ):ℤ)=0:=by
  by_contra hne
  let b:=‖aCoeff (eRestrict p) ((n+1:ℕ):ℤ)‖
  have hb:0<b:=norm_pos_iff.mpr hne
  let ρ:=2+eSegNorm p/b
  have hM:0≤eSegNorm p:=norm_nonneg _
  have hρ:1<ρ:=by unfold ρ;linarith [div_nonneg hM hb.le]
  have hR:ρ<ρ+1:=by linarith
  have hE:aExtends (ρ+1) (eRestrict p) p.eval:=⟨p.differentiable.differentiableOn,fun _=>rfl⟩
  have h:=a_coeff_decay p.eval (eRestrict p) (ρ+1) ρ hρ hR hE (n+1)
  change b≤eEllNorm ρ p*ρ⁻¹^(n+1) at h
  have hn:=e_BW_ellipse p n hp ρ hρ
  have hc:b≤eSegNorm p/ρ:=by
    calc
      _≤(ρ^n*eSegNorm p)*ρ⁻¹^(n+1):=h.trans (mul_le_mul_of_nonneg_right hn (by positivity))
      _=_:=by rw [pow_succ,inv_pow];field_simp
  have hmul: b*ρ≤eSegNorm p:=(le_div_iff₀ (by linarith)).mp hc
  unfold ρ at hmul
  rw [mul_add,show b*(eSegNorm p/b)=eSegNorm p by field_simp] at hmul
  linarith

/-- Math Workspace anchor: h-908f14aa70029714
任意实 a>1，r=a−√(a²−1)∈(0,1)，真实函数 1/(a−x) 的 Chebyshev 展开常数与系数逐项相符，最佳一致误差在 r^{n+1}/√(a²−1) 与 2r^{n+1}/[(1−r)√(a²−1)] 之间，n 次根收敛至 r。 -/
theorem a_pole_two_sided (a:ℝ) (ha:1<a) (n:ℕ):
    aPoleR a^(n+1)/aPoleD a≤aError n (aPole a ha) ∧
    aError n (aPole a ha)≤2*aPoleR a^(n+1)/((1-aPoleR a)*aPoleD a):=by
  obtain ⟨hd,hr,hr1,_,_,_⟩:=a_pole_data a ha
  let r:=aPoleR a
  let d:=aPoleD a
  constructor
  · obtain ⟨p,hp,he,_⟩:=a_best_exists n (aPole a ha)
    have hh:=a_coeff_norm (aPole a ha-eRestrict p) ((n+1:ℕ):ℤ)
    rw [a_coeff_linear_sub,a_polynomial_high_coeff p n hp,sub_zero,a_pole_coeff_exact,he] at hh
    simpa [aPoleCoeff,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos hr,abs_of_pos hd] using hh
  · have hρ:1<r⁻¹:=(one_lt_inv₀ hr).mpr hr1
    have hcoef(k:ℕ):‖aCoeff (aPole a ha) (k:ℤ)‖≤d⁻¹*(r⁻¹)⁻¹^k:=by
      rw [a_pole_coeff_exact,aPoleCoeff,Int.natAbs_natCast,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_inv]
      unfold r d;rw [div_eq_mul_inv,mul_comm]
    have hq:=a_cheb_error (aPole a ha) r⁻¹ d⁻¹ hρ (inv_nonneg.mpr hd.le) hcoef n
    have hq' := (a_candidate n (aPole a ha) _ (a_trunc_degree _ n)).trans hq
    apply hq'.trans_eq
    rw [inv_inv,pow_succ]
    unfold d r
    field_simp

theorem a_pole_explicit_series (a:ℝ) (ha:1<a) (x:eInterval):
    aPole a ha x=(1/(aPoleD a:ℂ))+
      ∑' k:ℕ,(2*(aPoleR a:ℂ)^(k+1)/(aPoleD a:ℂ))*(T ℂ ((k+1:ℕ):ℤ)).eval (x.val:ℂ):=by
  obtain ⟨hd,hr,hr1,_,_,_⟩:=a_pole_data a ha
  have hρ:1<(aPoleR a)⁻¹:=(one_lt_inv₀ hr).mpr hr1
  have h:=a_cheb_series (aPole a ha) (aPoleR a)⁻¹ (aPoleD a)⁻¹ hρ (inv_nonneg.mpr hd.le)
    (fun k=>by rw [a_pole_coeff_exact,aPoleCoeff,Int.natAbs_natCast,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_inv,div_eq_mul_inv,mul_comm]) x
  rw [h,a_pole_coeff_exact]
  simp only [aPoleCoeff,Int.natAbs_zero,pow_zero,ofReal_div,ofReal_one]
  congr 1
  apply tsum_congr
  intro k
  rw [a_pole_coeff_exact]
  simp only [aPoleCoeff,Int.natAbs_natCast,ofReal_div,ofReal_pow]
  ring

theorem a_pole_on_boundary (a:ℝ) (ha:1<a):(a:ℂ)∈eBoundary ((aPoleR a)⁻¹):=by
  obtain ⟨hd,hr,hr1,_,hA,hB⟩:=a_pole_data a ha
  change eLevel ((aPoleR a)⁻¹) (a:ℂ)=1
  simp [eLevel,hA,hB,show a≠0 by linarith]

theorem a_pole_rate (a:ℝ) (ha:1<a):
    Tendsto (fun n:ℕ=>aError n (aPole a ha)^(1/(n:ℝ))) atTop (𝓝 (aPoleR a)):=by
  obtain ⟨hd,hr,hr1,_,_,_⟩:=a_pole_data a ha
  have hL:=a_nth_root_geom (aPoleR a/aPoleD a) (aPoleR a) (by positivity) hr.le
  have hU:=a_nth_root_geom (2*aPoleR a/((1-aPoleR a)*aPoleD a)) (aPoleR a)
    (div_pos (mul_pos (by norm_num) hr) (mul_pos (sub_pos.mpr hr1) hd)) hr.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU ?_ ?_
  · intro n
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    have h:=(a_pole_two_sided a ha n).1
    simpa only [pow_succ,div_eq_mul_inv] using (show aPoleR a/aPoleD a*aPoleR a^n≤aError n (aPole a ha) by
      convert h using 1
      rw [pow_succ];ring)
  · intro n
    apply Real.rpow_le_rpow (a_error_nonneg n _) _ (by positivity)
    have h:=(a_pole_two_sided a ha n).2
    convert h using 1
    rw [pow_succ];ring

end Pole
section Examples
open Complex

theorem a_ellipse_convex (ρ:ℝ):Convex ℝ (interior (eEllipse ρ)):=by
  rw [e_ellipse_interior]
  intro x hx y hy a b ha hb hab
  change eLevel ρ x<1 at hx
  change eLevel ρ y<1 at hy
  change eLevel ρ (a•x+b•y)<1
  have hconv:eLevel ρ (a•x+b•y)≤a*eLevel ρ x+b*eLevel ρ y:=by
    unfold eLevel
    simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    have hr:0≤a*b*(x.re/eA ρ-y.re/eA ρ)^2:=by positivity
    have hi:0≤a*b*(x.im/eB ρ-y.im/eB ρ)^2:=by positivity
    have he:(a*(x.re/eA ρ)+b*(y.re/eA ρ))^2+(a*(x.im/eB ρ)+b*(y.im/eB ρ))^2=
      a*((x.re/eA ρ)^2+(x.im/eB ρ)^2)+b*((y.re/eA ρ)^2+(y.im/eB ρ)^2)-
      (a*b*(x.re/eA ρ-y.re/eA ρ)^2+a*b*(x.im/eB ρ-y.im/eB ρ)^2):=by
      linear_combination (a*(x.re/eA ρ)^2+b*(y.re/eA ρ)^2+a*(x.im/eB ρ)^2+b*(y.im/eB ρ)^2)*hab
    rw [show (a*x.re+b*y.re)/eA ρ=a*(x.re/eA ρ)+b*(y.re/eA ρ) by ring,
        show (a*x.im+b*y.im)/eB ρ=a*(x.im/eB ρ)+b*(y.im/eB ρ) by ring,he]
    linarith
  apply hconv.trans_lt
  by_cases ha':a=0
  · rw [ha',zero_add] at hab
    simpa [ha',hab] using hy
  · have hp:0<a:=lt_of_le_of_ne ha (Ne.symm ha')
    nlinarith [mul_lt_mul_of_pos_left hx hp,mul_le_mul_of_nonneg_left hy.le hb]

def aRationalTarget : AFun :=
  ⟨fun x=>(1+(x.val:ℂ)^2)⁻¹,by
    apply (continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).pow 2)).inv₀
    intro x
    have hh:0<(1:ℝ)+x.val^2:=by positivity
    change (1:ℂ)+(x.val:ℂ)^2≠0
    exact_mod_cast hh.ne'⟩

def aRatF (z:ℂ):ℂ:=(1+z^2)⁻¹
def aRatRadius : ℝ:=1+Real.sqrt 2

theorem a_rat_radius_data : 1<aRatRadius ∧ eB aRatRadius=1 ∧ aRatRadius⁻¹=Real.sqrt 2-1 := by
  have hd:0<Real.sqrt 2:=Real.sqrt_pos.mpr (by norm_num)
  have hsq:(Real.sqrt 2)^2=2:=Real.sq_sqrt (by norm_num)
  have hρ:1<aRatRadius:=by unfold aRatRadius;linarith
  have hprod:aRatRadius*(Real.sqrt 2-1)=1:=by unfold aRatRadius;nlinarith
  have hinv:aRatRadius⁻¹=Real.sqrt 2-1:=by
    apply mul_left_cancel₀ (by linarith : aRatRadius≠0)
    rw [mul_inv_cancel₀ (by linarith),hprod]
  exact ⟨hρ,by unfold eB;rw [hinv];unfold aRatRadius;ring,hinv⟩

theorem a_rat_poles (z:ℂ): 1+z^2=0 ↔ z=I ∨ z= -I := by
  have he:(z-I)*(z+I)=1+z^2:=by linear_combination -Complex.I_sq
  rw [←he,mul_eq_zero]
  constructor
  · rintro (h|h)
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (rfl|rfl) <;> simp

theorem a_rat_extension (ρ:ℝ) (hρ:1<ρ) (hρ0:ρ≤aRatRadius):aExtends ρ aRationalTarget aRatF:=by
  refine ⟨?_,fun _=>rfl⟩
  intro z hz
  have hB:eB ρ≤1:=by
    rcases lt_or_eq_of_le hρ0 with h|rfl
    · exact (e_axes_strict ρ aRatRadius hρ h).2.le.trans_eq a_rat_radius_data.2.1
    · exact a_rat_radius_data.2.1.le
  have hB0:=e_B_pos ρ hρ
  have hn:1+z^2≠0:=by
    intro h
    have hzB:eLevel ρ z<1:=by rwa [e_ellipse_interior] at hz
    have he:1/eB ρ≥1:=(one_le_div hB0).mpr hB
    rcases (a_rat_poles z).mp h with rfl|rfl
    · have hh:eLevel ρ I=(1/eB ρ)^2:=by unfold eLevel;simp only [I_re,I_im,zero_div,zero_pow two_ne_zero,zero_add]
      rw [hh] at hzB
      nlinarith
    · have hh:eLevel ρ (-I)=(1/eB ρ)^2:=by unfold eLevel;rw [neg_re,neg_im,I_re,I_im,neg_zero,zero_div,zero_pow two_ne_zero,zero_add,neg_div,neg_pow,even_two.neg_pow,one_pow,one_mul]
      rw [hh] at hzB
      nlinarith
  exact (((differentiableAt_const (1:ℂ)).add (differentiableAt_id.pow 2)).inv hn).differentiableWithinAt

theorem a_rat_no_extension (ρ:ℝ) (hρ:aRatRadius<ρ):¬aHasExtension ρ aRationalTarget:=by
  intro hh
  obtain ⟨F,hF,hmatch⟩:=hh
  have hρ1:1<ρ:=a_rat_radius_data.1.trans hρ
  let G:ℂ→ℂ:=fun z=>F z*(1+z^2)
  have hG:DifferentiableOn ℂ G (interior (eEllipse ρ)):=hF.mul ((differentiableOn_const (1:ℂ)).add (differentiableOn_id.pow 2))
  have hG1:EqOn G (fun _=>1) (interior (eEllipse ρ)):=by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_mem_closure (z₀:=0) (hG.analyticOnNhd isOpen_interior)
      analyticOnNhd_const (a_ellipse_convex ρ).isPreconnected
    · rw [e_ellipse_interior];change eLevel ρ 0<1;norm_num [eLevel]
    · let u(n:ℕ):ℝ:=1/((n:ℝ)+1)
      have hu:Tendsto u atTop (𝓝 0):=by
        unfold u
        simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have huC:Tendsto (fun n:ℕ=>(u n:ℂ)) atTop (𝓝 0):=by simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hu
      apply mem_closure_of_tendsto huC
      refine Eventually.of_forall fun n=>?_
      have hup:0<u n:=by unfold u;positivity
      have hu1:u n≤1:=by unfold u;apply (div_le_one (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) n]
      let x:eInterval:=⟨u n,by constructor <;> linarith⟩
      have hx:F (u n:ℂ)=((1+(u n:ℂ)^2)⁻¹):=hmatch x
      have hn:1+(u n:ℂ)^2≠0:=by exact_mod_cast (show 0<(1:ℝ)+(u n)^2 by positivity).ne'
      exact ⟨by change G (u n:ℂ)=1;unfold G;rw [hx,inv_mul_cancel₀ hn],by change (u n:ℂ)≠0;exact_mod_cast hup.ne'⟩
  have hB:1<eB ρ:=a_rat_radius_data.2.1 ▸ (e_axes_strict aRatRadius ρ a_rat_radius_data.1 hρ).2
  have hI:I∈interior (eEllipse ρ):=by
    rw [e_ellipse_interior]
    change eLevel ρ I<1
    have hi:1/eB ρ<1:=(div_lt_one (by linarith)).mpr hB
    have hi0:0≤1/eB ρ:=by positivity
    have hh:eLevel ρ I=(1/eB ρ)^2:=by unfold eLevel;simp only [I_re,I_im,zero_div,zero_pow two_ne_zero,zero_add]
    rw [hh]
    nlinarith
  have h:=hG1 hI
  change F I*(1+I^2)=1 at h
  rw [Complex.I_sq,add_neg_cancel,mul_zero] at h
  norm_num at h

/-- Math Workspace anchor: h-29dab70cb0cee7fc
对真实 1/(1+x²)，开椭圆解析延拓半径为 1+√2，根上极限 √2−1，e_{2m+1}=e_{2m}。 -/
theorem a_rat_radius_exact : aRadius aRationalTarget=ENNReal.ofReal aRatRadius ∧
    aRootRate aRationalTarget=ENNReal.ofReal (Real.sqrt 2-1):=by
  have hr:=a_rat_radius_data.1
  have hl:=a_radius_ge_extension aRationalTarget aRatRadius hr ⟨aRatF,a_rat_extension aRatRadius hr le_rfl⟩
  have hu:aRadius aRationalTarget≤ENNReal.ofReal aRatRadius:=by
    unfold aRadius
    apply sSup_le
    rintro x (h|h)
    · rw [show x=1 from h];exact ENNReal.one_le_ofReal.mpr hr.le
    · obtain ⟨ρ,⟨hρ,hE⟩,rfl⟩:=h
      exact ENNReal.ofReal_le_ofReal (le_of_not_gt (fun h=>a_rat_no_extension ρ h hE))
  have he:=le_antisymm hu hl
  refine ⟨he,?_⟩
  rw [a_rate_radius,he,←ENNReal.ofReal_inv_of_pos (by linarith),a_rat_radius_data.2.2]

def aEvenPoly (p:ℂ[X]):ℂ[X]:=C (1/2)*(p+p.comp (-X))

theorem a_even_degree (p:ℂ[X]) (m:ℕ) (hp:p.natDegree≤2*m+1):
    (aEvenPoly p).natDegree≤2*m:=by
  let q:=aEvenPoly p
  have hp':(p.comp (-X)).natDegree≤2*m+1:=natDegree_comp_le.trans (by simpa using hp)
  have hq:q.natDegree≤2*m+1:=(natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le hp hp'))
  have he:q.comp (-X)=q:=by
    unfold q aEvenPoly
    simp [Polynomial.mul_comp,Polynomial.add_comp,comp_neg_X_comp_neg_X,add_comm]
  by_contra! h
  change 2*m<q.natDegree at h
  have hdeg:q.natDegree=2*m+1:=by omega
  have hq0:q≠0:=by intro hh;rw [hh,natDegree_zero] at hdeg;omega
  have hl:=congrArg leadingCoeff he
  rw [comp_neg_X_leadingCoeff_eq,hdeg,pow_succ,pow_mul] at hl
  norm_num at hl
  have hn: q.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr hq0
  exact hn (by linear_combination -hl/2)

theorem a_rat_even_error (m:ℕ):
    aError (2*m+1) aRationalTarget=aError (2*m) aRationalTarget:=by
  apply le_antisymm (a_error_antitone _ _ (by omega) _)
  obtain ⟨p,hp,he,_⟩:=a_best_exists (2*m+1) aRationalTarget
  have hc:=a_candidate (2*m) aRationalTarget (aEvenPoly p) (a_even_degree p m hp)
  refine hc.trans ?_
  rw [←he]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  let y:eInterval:=⟨-x.val,by constructor <;> linarith [x.property.1,x.property.2]⟩
  have hxy:aRationalTarget x=aRationalTarget y:=by simp [aRationalTarget,y]
  have h1:‖aRationalTarget x-eRestrict p x‖≤‖aRationalTarget-eRestrict p‖:=(aRationalTarget-eRestrict p).norm_coe_le_norm x
  have h2:‖aRationalTarget y-eRestrict p y‖≤‖aRationalTarget-eRestrict p‖:=(aRationalTarget-eRestrict p).norm_coe_le_norm y
  have hq:(aRationalTarget-eRestrict (aEvenPoly p)) x=
    (1/2:ℂ)*((aRationalTarget x-eRestrict p x)+(aRationalTarget y-eRestrict p y)):=by
      change aRationalTarget x-(aEvenPoly p).eval (x.val:ℂ)=_
      rw [←hxy]
      simp [aEvenPoly,eRestrict,y,eval_comp]
      ring
  rw [hq,norm_mul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans (by linarith)

def aAbsTarget : AFun :=
  ⟨fun x=>(|x.val|:ℝ),Complex.continuous_ofReal.comp continuous_subtype_val.abs⟩

theorem a_abs_no_extension (ρ:ℝ) (_hρ:1<ρ):¬aHasExtension ρ aAbsTarget:=by
  rintro ⟨F,hF,hE⟩
  have h0:(0:ℂ)∈interior (eEllipse ρ):=by rw [e_ellipse_interior];change eLevel ρ 0<1;norm_num [eLevel]
  have hd:(DifferentiableAt ℂ F 0):=(hF 0 h0).differentiableAt (isOpen_interior.mem_nhds h0)
  have hreal:HasDerivAt (fun x:ℝ=>(F (x:ℂ)).re) (deriv F 0).re 0:=by simpa using hd.hasDerivAt.real_of_complex
  have he:(fun x:ℝ=>(F (x:ℂ)).re)=ᶠ[𝓝 0] (fun x=>|x|):=by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with x hx
    let y:eInterval:=⟨x,⟨hx.1.le,hx.2.le⟩⟩
    have h:F (x:ℂ)=((|x|:ℝ):ℂ):=hE y
    rw [h,Complex.ofReal_re]
  exact not_differentiableAt_abs_zero (hreal.congr_of_eventuallyEq he.symm).differentiableAt

/-- Math Workspace anchor: h-8084b744b06dfec0
真实 |x| 的几何根率为1，同时最佳一致误差趋0。 -/
theorem a_abs_rate : aRootRate aAbsTarget=1 :=by
  have hr:aRadius aAbsTarget=1:=by
    apply le_antisymm _ (a_radius_ge_one _)
    unfold aRadius
    apply sSup_le
    rintro x (h|h)
    · exact le_of_eq h
    · obtain ⟨ρ,⟨hρ,hE⟩,rfl⟩:=h
      exact False.elim (a_abs_no_extension ρ hρ hE)
  rw [a_rate_radius,hr,inv_one]

theorem a_abs_uniform : Tendsto (fun n:ℕ=>aError n aAbsTarget) atTop (𝓝 0):=by
  apply tendsto_order.2
  constructor
  · intro c hc
    exact Eventually.of_forall fun n=>hc.trans_le (a_error_nonneg _ _)
  · intro ε hε
    let f:C(eInterval,ℝ):=⟨fun x=>|x.val|,continuous_subtype_val.abs⟩
    obtain ⟨p,hp⟩:=exists_polynomial_near_continuousMap (-1) 1 f ε hε
    let q:=p.map Complex.ofRealHom
    have hq:‖aAbsTarget-eRestrict q‖<ε:=by
      have hnorm:‖aAbsTarget-eRestrict q‖≤‖f-p.toContinuousMapOn (Icc (-1:ℝ) 1)‖:=by
        apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
        intro x
        have hg:q.eval (x.val:ℂ)=(p.eval x.val:ℝ):=by unfold q;rw [eval_map];exact eval₂_at_apply Complex.ofRealHom x.val
        change ‖((|x.val|:ℝ):ℂ)-q.eval (x.val:ℂ)‖≤_
        rw [hg,←Complex.ofReal_sub,Complex.norm_real]
        exact (f-p.toContinuousMapOn (Icc (-1:ℝ) 1)).norm_coe_le_norm x
      exact hnorm.trans_lt (by rwa [norm_sub_rev])
    filter_upwards [eventually_ge_atTop q.natDegree] with n hn
    exact (a_candidate n aAbsTarget q hn).trans_lt hq

def aExpTarget : AFun :=⟨fun x=>Complex.exp (x.val:ℂ),Complex.continuous_exp.comp (Complex.continuous_ofReal.comp continuous_subtype_val)⟩

theorem a_exp_max (ρ:ℝ) (hρ:1<ρ):aMaxNorm Complex.exp ρ=Real.exp (eA ρ):=by
  have hc:ContinuousOn Complex.exp (eEllipse ρ):=Complex.continuous_exp.continuousOn
  obtain ⟨z,hz,he⟩:=a_max_attains _ ρ hρ hc
  apply le_antisymm
  · rw [←he,Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((le_abs_self z.re).trans (e_ellipse_coordinate_bounds ρ hρ z hz).1)
  · let z:ℂ:=(eA ρ:ℂ)
    have hz:z∈eEllipse ρ:=by
      change eLevel ρ z≤1
      simp [eLevel,z,div_self (e_A_pos ρ (by linarith)).ne']
    have h:=a_max_ge Complex.exp ρ hρ hc z hz
    simpa [z,Complex.norm_exp] using h

theorem a_exp_estimate (n:ℕ) (hn:0<n):
    aError n aExpTarget≤ 2*Real.exp ((n:ℝ)+1/(4*(n:ℝ)))/(2*(n:ℝ)-1)*(2*(n:ℝ))⁻¹^n:=by
  let ρ:ℝ:=2*(n:ℝ)
  have hn1:1≤(n:ℝ):=by exact_mod_cast hn
  have hρ:1<ρ:=by unfold ρ;linarith
  have h:= (a_geometric_forward Complex.exp aExpTarget (ρ+1) ρ hρ (by linarith) ⟨Complex.differentiable_exp.differentiableOn,fun _=>rfl⟩ n).2
  rw [a_exp_max ρ hρ] at h
  have he:eA ρ=(n:ℝ)+1/(4*(n:ℝ)):=by unfold eA ρ;ring
  rw [he] at h
  exact h

/-- Math Workspace anchor: h-be86ed9b2745ce01
对真实 exp，Mρ=exp((ρ+ρ⁻¹)/2)，n≥1 峰值估计 e_n≤2 exp(n+1/(4n))/(2n−1)(2n)^{-n}，从此明确估计得到根上极限0。 -/
theorem a_exp_rate : aRootRate aExpTarget=0:=by
  apply le_antisymm _ bot_le
  have hC:0<2*Real.exp (1/4):=by positivity
  have heq: Tendsto (fun n:ℕ=>(2*Real.exp (1/4))^(1/(n:ℝ))*(Real.exp 1/(2*(n:ℝ)))) atTop (𝓝 0):=by
    have hInv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht:= (a_nth_root_const _ hC).mul (hInv.const_mul (Real.exp 1/2))
    convert ht using 1
    · funext n;ring
    · simp
  have heq' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp heq
  unfold aRootRate
  change _ ≤ (0 : ENNReal)
  rw [←show ENNReal.ofReal (0:ℝ)=0 by simp,←heq'.limsup_eq]
  refine limsup_le_limsup ?_ (isCoboundedUnder_le_of_le atTop (fun _=>bot_le)) ⟨⊤,Eventually.of_forall fun _=>le_top⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hn1:1≤(n:ℝ):=by exact_mod_cast hn
  have hh:=a_exp_estimate n hn
  have hden:1≤2*(n:ℝ)-1:=by linarith
  have hExp:Real.exp ((n:ℝ)+1/(4*(n:ℝ)))≤Real.exp (1/4)*(Real.exp 1)^n:=by
    rw [←Real.exp_nat_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hdiv:1/(4*(n:ℝ))≤1/4:= (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hB:aError n aExpTarget≤(2*Real.exp (1/4))*(Real.exp 1/(2*(n:ℝ)))^n:=by
    apply hh.trans
    rw [div_pow]
    have hdiv:2*Real.exp ((n:ℝ)+1/(4*(n:ℝ)))/(2*(n:ℝ)-1)≤2*Real.exp (1/4)*(Real.exp 1)^n:=by
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith [mul_nonneg (show 0≤2*Real.exp (1/4)*(Real.exp 1)^n by positivity) (show 0≤2*(n:ℝ)-1-1 by linarith)]
    rw [inv_pow]
    calc
      _≤(2*Real.exp (1/4)*(Real.exp 1)^n)*((2*(n:ℝ))^n)⁻¹:=mul_le_mul_of_nonneg_right hdiv (by positivity)
      _=_:=by ring
  apply ENNReal.ofReal_le_ofReal
  have hroot:=Real.rpow_le_rpow (a_error_nonneg n _) hB (by positivity : 0≤1/(n:ℝ))
  rw [Real.mul_rpow hC.le (by positivity),←Real.rpow_natCast_mul (by positivity),
    show (n:ℝ)*(1/(n:ℝ))=1 by field_simp,Real.rpow_one] at hroot
  exact hroot

/-- Math Workspace anchor: h-5ffef17115c5ebb1
a=1+ε 且 ε↓0 时 log(1/r)/√(2ε)→1、r→1，几何底数趋近1因而变慢。 -/
theorem a_pole_near_endpoint :
    Tendsto (fun ε:ℝ=>Real.log ((aPoleR (1+ε))⁻¹)/Real.sqrt (2*ε)) (𝓝[>] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun ε:ℝ=>aPoleR (1+ε)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  let u(ε:ℝ):ℝ:=ε+Real.sqrt (2*ε+ε^2)
  have hu:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have hc:Continuous u:=by unfold u;fun_prop
    simpa [u] using (hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hup(ε:ℝ)(h:0<ε):0<u ε:=by unfold u;positivity
  have hrel(ε:ℝ)(h:0<ε): (aPoleR (1+ε))⁻¹=1+u ε:=by
    have hh:=(a_pole_data (1+ε) (by linarith)).2.2.2.1
    unfold aPoleD u at *
    rw [hh,show (1+ε)^2-1=2*ε+ε^2 by ring]
    ring
  have hlog: Tendsto (fun t:ℝ=>Real.log (1+t)/t) (𝓝[≠] (0:ℝ)) (𝓝 1):=by
    have hd:HasDerivAt (fun t:ℝ=>Real.log (1+t)) 1 0:=by
      have hinner:HasDerivAt (fun t:ℝ=>1+t) 1 0:= (hasDerivAt_id (0:ℝ)).const_add 1
      have houter:HasDerivAt Real.log 1 ((fun t:ℝ=>1+t) 0):=by
        change HasDerivAt Real.log 1 (1+0)
        rw [add_zero]
        simpa using Real.hasDerivAt_log (show (1:ℝ)≠0 by norm_num)
      simpa [Function.comp_def] using houter.comp 0 hinner
    simpa [Real.log_one,div_eq_inv_mul,smul_eq_mul] using hd.tendsto_slope_zero
  have hpunct:Tendsto u (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨hu,?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hup ε hε).ne'
  have hlogu:=hlog.comp hpunct
  have hratio:Tendsto (fun ε:ℝ=>u ε/Real.sqrt (2*ε)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    have hc:Continuous (fun ε:ℝ=>Real.sqrt (ε/2)+Real.sqrt (1+ε/2)):=by fun_prop
    have ht : Tendsto _ (𝓝[>] (0:ℝ)) _ := (hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simp only [zero_div,Real.sqrt_zero,add_zero,Real.sqrt_one,zero_add] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεp:0<ε:=hε
    have hp:0<Real.sqrt (2*ε):=Real.sqrt_pos.mpr (by positivity)
    have h₁:ε/Real.sqrt (2*ε)=Real.sqrt (ε/2):=by
      apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      field_simp
    have h₂:Real.sqrt (2*ε+ε^2)/Real.sqrt (2*ε)=Real.sqrt (1+ε/2):=by
      rw [←Real.sqrt_div (by positivity),show (2*ε+ε^2)/(2*ε)=1+ε/2 by field_simp]
    unfold u
    rw [add_div,h₁,h₂]
  constructor
  · have hh:=hlogu.mul hratio
    rw [one_mul] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hrel ε hε]
    change Real.log (1+u ε)/u ε*(u ε/Real.sqrt (2*ε))=_
    field_simp [(hup ε hε).ne']
  · have h:=hu.const_add 1
    rw [add_zero] at h
    have hi:=h.inv₀ (by norm_num : (1:ℝ)≠0)
    simp only [inv_one] at hi
    apply hi.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [←hrel ε hε,inv_inv]

end Examples
end
end MathLibrary.ApproximationTheory.GeometricAnalyticContinuation
