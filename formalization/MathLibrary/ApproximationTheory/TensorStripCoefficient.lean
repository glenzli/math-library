import MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.TensorStripCoefficient
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open Set MeasureTheory Function Filter
open scoped BigOperators ENNReal Topology
noncomputable section

def uOpen {d:ℕ}(a:Fin d→ℝ):Set (Fin d→ℂ):={z | ∀ i,|(z i).im|<a i}
def uClosed {d:ℕ}(a:Fin d→ℝ):Set (Fin d→ℂ):={z | ∀ i,|(z i).im|≤a i}
def uClass {d:ℕ}(M:ℝ)(a:Fin d→ℝ)(f:(Fin d→ℂ)→ℂ):Prop:=
  DifferentiableOn ℂ f (uOpen a) ∧ ContinuousOn f (uClosed a) ∧
  (∀ z∈uClosed a,∀ i,f (Function.update z i (z i+(2*Real.pi:ℝ)))=f z) ∧
  (∀ z∈uClosed a,‖f z‖≤M)
def uBox (d:ℕ):Set (Fin d→ℝ):=Icc 0 (fun _=>2*Real.pi)
def uZ {d:ℕ}(x y:Fin d→ℝ):Fin d→ℂ:=fun i=>(x i:ℂ)+(y i:ℂ)*Complex.I
def uWeight {d:ℕ}(k:Fin d→ℤ)(z:Fin d→ℂ):ℂ:=∏ i,pExp (-k i) (z i)
def uWeighted {d:ℕ}(f:(Fin d→ℂ)→ℂ)(k:Fin d→ℤ)(z:Fin d→ℂ):ℂ:=f z*uWeight k z
def uShift {d:ℕ}(f:(Fin d→ℂ)→ℂ)(y:Fin d→ℝ):ℂ:=∫ x in uBox d,f (uZ x y)
def uCoeff {d:ℕ}(f:(Fin d→ℂ)→ℂ)(k:Fin d→ℤ):ℂ:=
  (1/(2*Real.pi)^d:ℝ) • uShift (uWeighted f k) 0
def uDot {d:ℕ}(k:Fin d→ℤ)(y:Fin d→ℝ):ℝ:=∑ i,(k i:ℝ)*y i
def uExponent {d:ℕ}(a:Fin d→ℝ)(k:Fin d→ℤ):ℝ:=∑ i,a i*((k i).natAbs:ℝ)

theorem u_z_im {d:ℕ}(x y:Fin d→ℝ)(i:Fin d):(uZ x y i).im=y i:=by simp [uZ]

theorem u_z_closed {d:ℕ}(a x y:Fin d→ℝ)(hy:∀ i,|y i|≤a i):uZ x y∈uClosed a:=by
  intro i
  rw [u_z_im]
  exact hy i

theorem u_z_continuous {d:ℕ}(y:Fin d→ℝ):Continuous (fun x:Fin d→ℝ=>uZ x y):=by
  unfold uZ
  fun_prop

theorem u_shift_integrable {d:ℕ}{M:ℝ}{a:Fin d→ℝ}(f:(Fin d→ℂ)→ℂ)(hf:uClass M a f)
    (y:Fin d→ℝ)(hy:∀ i,|y i|≤a i):IntegrableOn (fun x:Fin d→ℝ=>f (uZ x y)) (uBox d):=
  (hf.2.1.comp (u_z_continuous y).continuousOn (fun x _=>u_z_closed a x y hy)).integrableOn_compact
    (by unfold uBox;exact isCompact_Icc)

theorem u_slice_class {d:ℕ}{M:ℝ}{a:Fin d→ℝ}(f:(Fin d→ℂ)→ℂ)(hf:uClass M a f)
    (z:Fin d→ℂ)(i:Fin d)(hz:∀ j, j≠i→|(z j).im|<a j):
    pClass M (a i) (fun w=>f (Function.update z i w)):=by
  have hU:Differentiable ℂ (fun w:ℂ=>Function.update z i w):=by
    apply differentiable_pi.mpr
    intro j
    by_cases h:j=i
    · subst j
      simp
    · simpa only [Function.update_of_ne h] using (differentiable_const (z j) : Differentiable ℂ (fun _:ℂ=>z j))
  have hmO:MapsTo (fun w:ℂ=>Function.update z i w) (pOpen (a i)) (uOpen a):=by
    intro w hw j
    by_cases h:j=i
    · subst j
      simpa only [Function.update_self] using hw
    · simpa only [Function.update_of_ne h] using hz j h
  have hmC:MapsTo (fun w:ℂ=>Function.update z i w) (pClosed (a i)) (uClosed a):=by
    intro w hw j
    by_cases h:j=i
    · subst j
      simpa only [Function.update_self] using hw
    · simpa only [Function.update_of_ne h] using (hz j h).le
  refine ⟨hf.1.comp hU.differentiableOn hmO,hf.2.1.comp hU.continuous.continuousOn hmC,?_,?_⟩
  · intro w hw
    have H:=hf.2.2.1 _ (hmC hw) i
    simpa only [Function.update_self,Function.update_idem] using H
  · intro w hw
    exact hf.2.2.2 _ (hmC hw)

theorem u_fubini {n:ℕ}(i:Fin (n+1))(g:(Fin (n+1)→ℝ)→ℂ)(hg:IntegrableOn g (uBox (n+1))):
    (∫ x in uBox (n+1),g x)=∫ X in uBox n,∫ t in (0:ℝ)..2*Real.pi,g (i.insertNth t X):=by
  let e:ℝ×(Fin n→ℝ) ≃ᵐ (Fin (n+1)→ℝ):=(MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) i).symm
  have hem:MeasurePreserving e:=(volume_preserving_piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i).symm
  have heπ:e ⁻¹' uBox (n+1)=Icc 0 (2*Real.pi) ×ˢ uBox n:=
    ((Fin.insertNthOrderIso (fun _=>ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  have hG:IntegrableOn (g∘e) (Icc 0 (2*Real.pi) ×ˢ uBox n) (volume.prod volume):=by
    have H:IntegrableOn (g∘e) (e ⁻¹' uBox (n+1)) volume:=(hem.integrableOn_comp_preimage e.measurableEmbedding).mpr hg
    rwa [heπ,Measure.volume_eq_prod] at H
  calc
    _=∫ p in Icc 0 (2*Real.pi) ×ˢ uBox n,g (e p) ∂(volume.prod volume):=by
      rw [←hem.map_eq,setIntegral_map_equiv,heπ,Measure.volume_eq_prod]
    _=∫ p in uBox n ×ˢ Icc 0 (2*Real.pi),(g∘e) p.swap ∂(volume.prod volume):=
      (setIntegral_prod_swap (Icc 0 (2*Real.pi)) (uBox n) (g∘e)).symm
    _=∫ X in uBox n,∫ t in Icc 0 (2*Real.pi),g (i.insertNth t X):=by
      change (∫ p in uBox n ×ˢ Icc 0 (2*Real.pi),((g∘e)∘Prod.swap) p ∂(volume.prod volume))=_
      rw [setIntegral_prod _ hG.swap]
      rfl
    _=_:=by
      simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]

theorem u_slice_shift_zero {M a v:ℝ}(ha:0<a)(hv:|v|≤a)(g:ℂ→ℂ)(hg:pClass M a g):
    (∫ t:ℝ in 0..2*Real.pi,g (t:ℂ))=∫ t:ℝ in 0..2*Real.pi,g ((t:ℂ)+(v:ℂ)*Complex.I):=by
  have H:=p_rect_shift ha hv g hg 0
  simp only [pCoeff,pShift,neg_zero,pExp,Int.cast_zero,zero_mul,Complex.exp_zero,mul_one] at H
  exact smul_right_injective ℂ (show (1/(2*Real.pi):ℝ)≠0 by positivity) H

theorem u_shift_one {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ j,0<a j)
    (f:(Fin (n+1)→ℂ)→ℂ)(hf:uClass M a f)(y:Fin (n+1)→ℝ)(hy:∀ j,|y j|<a j)
    (i:Fin (n+1))(hi:y i=0)(v:ℝ)(hv:|v|<a i):
    uShift f y=uShift f (Function.update y i v):=by
  have hy':∀ j,|Function.update y i v j|<a j:=by
    intro j
    by_cases h:j=i
    · subst j;simpa using hv
    · rw [Function.update_of_ne h];exact hy j
  unfold uShift
  rw [u_fubini i _ (u_shift_integrable f hf y (fun j=>(hy j).le)),
    u_fubini i _ (u_shift_integrable f hf _ (fun j=>(hy' j).le))]
  apply setIntegral_congr_fun (by unfold uBox;exact measurableSet_Icc)
  intro X _
  let z:=uZ (i.insertNth 0 X) y
  let g:=fun w:ℂ=>f (Function.update z i w)
  have hC:pClass M (a i) g:=u_slice_class f hf z i (fun j h=>by unfold z;rw [u_z_im];exact hy j)
  have H:=u_slice_shift_zero (ha i) hv.le g hC
  have h0:∀ t:ℝ,uZ (i.insertNth t X) y=Function.update z i (t:ℂ):=by
    intro t
    apply funext
    rw [i.forall_iff_succAbove]
    constructor
    · simp [uZ,z,hi]
    · intro j
      simp [uZ,z]
  have h1:∀ t:ℝ,uZ (i.insertNth t X) (Function.update y i v)=Function.update z i ((t:ℂ)+(v:ℂ)*Complex.I):=by
    intro t
    apply funext
    rw [i.forall_iff_succAbove]
    constructor
    · simp [uZ,z]
    · intro j
      simp [uZ,z]
  simp_rw [h0,h1]
  exact H

def uMask {d:ℕ}(s:Finset (Fin d))(y:Fin d→ℝ)(j:Fin d):ℝ:=if j∈s then y j else 0

theorem u_shift_all {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ j,0<a j)
    (f:(Fin (n+1)→ℂ)→ℂ)(hf:uClass M a f)(y:Fin (n+1)→ℝ)(hy:∀ j,|y j|<a j):
    uShift f 0=uShift f y:=by
  have H:∀ s:Finset (Fin (n+1)),uShift f 0=uShift f (uMask s y):=by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have he:uMask (∅:Finset (Fin (n+1))) y=0:=by
        funext j
        simp [uMask]
      rw [he]
    | @insert i s hi ih =>
      have hM:∀ j,|uMask s y j|<a j:=by
        intro j;unfold uMask;split_ifs
        · exact hy j
        · simpa using ha j
      have h0:uMask s y i=0:=by simp [uMask,hi]
      have he:uMask (insert i s) y=Function.update (uMask s y) i (y i):=by
        funext j
        by_cases h:j=i
        · subst j;simp [uMask]
        · simp [uMask,h]
      rw [he]
      exact ih.trans (u_shift_one ha f hf _ hM i h0 (y i) (hy i))
  have He:uMask Finset.univ y=y:=by funext j;simp [uMask]
  simpa only [He] using H Finset.univ

theorem u_weight_entire {d:ℕ}(k:Fin d→ℤ):Differentiable ℂ (uWeight k):=by
  unfold uWeight pExp
  fun_prop

theorem u_weight_real_exp {d:ℕ}(k:Fin d→ℤ)(x:Fin d→ℝ):
    uWeight k (uZ x 0)=Complex.exp (-Complex.I*(∑ i,(k i:ℂ)*(x i:ℂ))) :=by
  unfold uWeight pExp
  rw [←Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [uZ];ring

theorem u_coeff_real_formula {d:ℕ}(f:(Fin d→ℂ)→ℂ)(k:Fin d→ℤ):
    uCoeff f k=(1/(2*Real.pi)^d:ℝ) • ∫ x in uBox d,
      f (fun i=>(x i:ℂ))*Complex.exp (-Complex.I*(∑ i,(k i:ℂ)*(x i:ℂ))) :=by
  unfold uCoeff uShift uWeighted
  congr 1
  apply setIntegral_congr_fun (by unfold uBox;exact measurableSet_Icc)
  intro x _
  change f (uZ x 0)*uWeight k (uZ x 0)=_
  rw [u_weight_real_exp]
  have H:uZ x 0=(fun i=>(x i:ℂ)):=by funext i;simp [uZ]
  rw [H]

theorem u_weight_norm {d:ℕ}(k:Fin d→ℤ)(z:Fin d→ℂ):
    ‖uWeight k z‖=Real.exp (∑ i,(k i:ℝ)*(z i).im):=by
  unfold uWeight
  rw [norm_prod,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp only [p_exp_norm,Int.cast_neg,neg_neg]

theorem u_weight_periodic {d:ℕ}(k:Fin d→ℤ)(z:Fin d→ℂ)(j:Fin d):
    uWeight k (Function.update z j (z j+(2*Real.pi:ℝ)))=uWeight k z:=by
  unfold uWeight
  apply Finset.prod_congr rfl
  intro i _
  by_cases h:i=j
  · subst i
    rw [Function.update_self,p_exp_periodic]
  · rw [Function.update_of_ne h]

theorem u_weighted_class {d:ℕ}{M:ℝ}{a:Fin d→ℝ}
    (f:(Fin d→ℂ)→ℂ)(hf:uClass M a f)(k:Fin d→ℤ):
    uClass (M*Real.exp (uExponent a k)) a (uWeighted f k):=by
  refine ⟨hf.1.mul (u_weight_entire k).differentiableOn,hf.2.1.mul (u_weight_entire k).continuous.continuousOn,?_,?_⟩
  · intro z hz i
    unfold uWeighted
    rw [hf.2.2.1 z hz i,u_weight_periodic]
  · intro z hz
    have hS:∑ i,(k i:ℝ)*(z i).im≤uExponent a k:=by
      apply Finset.sum_le_sum
      intro i _
      calc
        _≤|(k i:ℝ)*(z i).im|:=le_abs_self _
        _=|(k i:ℝ)| * |(z i).im|:=abs_mul _ _
        _≤((k i).natAbs:ℝ)*a i:=by
          rw [p_abs_cast]
          exact mul_le_mul_of_nonneg_left (hz i) (Nat.cast_nonneg _)
        _=_:=mul_comm _ _
    rw [uWeighted,norm_mul,u_weight_norm]
    exact mul_le_mul (hf.2.2.2 z hz) (Real.exp_le_exp.mpr hS) (Real.exp_pos _).le (by
      have h:=hf.2.2.2 z hz
      exact (norm_nonneg _).trans h)

theorem u_coeff_shift {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i)(f:(Fin (n+1)→ℂ)→ℂ)
    (hf:uClass M a f)(k:Fin (n+1)→ℤ)(y:Fin (n+1)→ℝ)(hy:∀ i,|y i|<a i):
    uCoeff f k=(1/(2*Real.pi)^(n+1):ℝ) • uShift (uWeighted f k) y:=by
  unfold uCoeff
  rw [u_shift_all ha (uWeighted f k) (u_weighted_class f hf k) y hy]

theorem u_box_volume (d:ℕ):
    (volume (uBox d)).toReal=(2*Real.pi)^d ∧ volume (uBox d)<∞:=by
  constructor
  · unfold uBox
    rw [Real.volume_Icc_pi_toReal (by intro i;exact Real.two_pi_pos.le)]
    simp
  · unfold uBox
    exact isCompact_Icc.measure_lt_top

theorem u_coeff_shift_bound {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i)(f:(Fin (n+1)→ℂ)→ℂ)
    (hf:uClass M a f)(k:Fin (n+1)→ℤ)(y:Fin (n+1)→ℝ)(hy:∀ i,|y i|<a i):
    ‖uCoeff f k‖≤M*Real.exp (uDot k y):=by
  rw [u_coeff_shift ha f hf k y hy,Complex.real_smul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have H:=norm_setIntegral_le_of_norm_le_const (u_box_volume (n+1)).2
    (f:=fun x:Fin (n+1)→ℝ=>uWeighted f k (uZ x y)) (C:=M*Real.exp (uDot k y)) (by
      intro x _
      change ‖uWeighted f k (uZ x y)‖≤M*Real.exp (uDot k y)
      rw [uWeighted,norm_mul,u_weight_norm]
      simp_rw [u_z_im]
      exact mul_le_mul_of_nonneg_right (hf.2.2.2 _ (u_z_closed a x y (fun i=>(hy i).le))) (Real.exp_pos _).le)
  change ‖∫ x in uBox (n+1),uWeighted f k (uZ x y)‖≤
    M*Real.exp (uDot k y)*(volume (uBox (n+1))).toReal at H
  rw [(u_box_volume (n+1)).1] at H
  unfold uShift
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero])

def uY {d:ℕ}(t:ℝ)(a:Fin d→ℝ)(k:Fin d→ℤ)(i:Fin d):ℝ:=
  if 0≤k i then -t*a i else t*a i

theorem uY_open {d:ℕ}{t:ℝ}(ht:0<t)(ht':t<1)(a:Fin d→ℝ)(ha:∀ i,0<a i)(k:Fin d→ℤ)(i:Fin d):
    |uY t a k i|<a i:=by
  unfold uY
  split_ifs
  · rw [neg_mul,abs_neg,abs_of_pos (mul_pos ht (ha i))]
    nlinarith [mul_lt_mul_of_pos_right ht' (ha i)]
  · rw [abs_of_pos (mul_pos ht (ha i))]
    nlinarith [mul_lt_mul_of_pos_right ht' (ha i)]

theorem uY_dot {d:ℕ}(t:ℝ)(a:Fin d→ℝ)(k:Fin d→ℤ):
    uDot k (uY t a k)=-t*uExponent a k:=by
  unfold uDot uExponent
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold uY
  rw [←p_abs_cast]
  split_ifs with h
  · rw [abs_of_nonneg (by exact_mod_cast h)]
    ring
  · rw [abs_of_neg (by exact_mod_cast lt_of_not_ge h)]
    ring

/-- Math Workspace anchor: h-142e3e9e09ed0c5d
真实多维管状区域联合复可微、闭管连续、逐方向周期且统一有界；按真实多维 Lebesgue 盒积分定义原 Fourier 系数。对任意内管位移逐坐标 Fubini、矩形 Cauchy 位移得到完全原位移恒等式及 |c_k|≤M exp(−∑ a_i|k_i|)。 -/
theorem u_coeff_decay {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i)(f:(Fin (n+1)→ℂ)→ℂ)
    (hf:uClass M a f)(k:Fin (n+1)→ℤ):
    ‖uCoeff f k‖≤M*Real.exp (-uExponent a k):=by
  have H:∀ t∈Ioo (0:ℝ) 1,‖uCoeff f k‖≤M*Real.exp (-t*uExponent a k):=by
    intro t ht
    have h:=u_coeff_shift_bound ha f hf k (uY t a k) (uY_open ht.1 ht.2 a ha k)
    rwa [uY_dot] at h
  have Hc:Continuous (fun t:ℝ=>M*Real.exp (-t*uExponent a k)):=by fun_prop
  have H1:(1:ℝ)∈closure (Ioo (0:ℝ) 1):=by rw [closure_Ioo (by norm_num:(0:ℝ)≠1)];simp
  have H2:=le_on_closure H continuousOn_const Hc.continuousOn H1
  simpa only [neg_mul,one_mul] using H2

end
end MathLibrary.ApproximationTheory.TensorStripCoefficient
