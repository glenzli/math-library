import MathLibrary.ApproximationTheory.StripFlatPassband
import MathLibrary.ApproximationTheory.StripDerivativeTail
import MathLibrary.ApproximationTheory.NikolskiiTrig
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.StripStableDifferentiation
open MathLibrary.ApproximationTheory
open MathLibrary.ApproximationTheory.HigherJackson
open MathLibrary.ApproximationTheory.NikolskiiTrig
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.StripDerivativeTail
open MathLibrary.ApproximationTheory.StripFlatPassband
open Set
open scoped BigOperators ZMod
noncomputable section

def gDCoeff (r:ℕ)(c:ℤ→ℂ)(k:ℤ):ℂ:=(Complex.I*(k:ℂ))^r*c k
def gCircleDeriv (n r:ℕ)(c:ℤ→ℂ):HFun:=nPoly n (gDCoeff r c)

theorem g_lpoly_npoly (n:ℕ)(c:ℤ→ℂ):lPoly n c=nPoly n c:=rfl

theorem g_mode_contDiff (k:ℤ)(r:ℕ):ContDiff ℝ r (nMode k):=by
  have he:nMode k=(fun t:ℝ=>Complex.exp ((k:ℂ)*Complex.I*(t:ℂ))):=by
    funext t
    unfold nMode
    congr 1
    push_cast
    ring
  rw [he]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem g_poly_contDiff (n r:ℕ)(c:ℤ→ℂ):
    ContDiff ℝ r (fun t:ℝ=>nPoly n c (t:HCircle)):=by
  simp_rw [n_poly_lift]
  exact ContDiff.sum (fun k _=>contDiff_const.mul (g_mode_contDiff k r))

theorem g_deriv_step (n r:ℕ)(c:ℤ→ℂ)(t:ℝ):
    deriv (fun x:ℝ=>gCircleDeriv n r c (x:HCircle)) t=gCircleDeriv n (r+1) c (t:HCircle):=by
  rw [gCircleDeriv,(n_poly_deriv n (gDCoeff r c) t).deriv,gCircleDeriv,n_poly_lift]
  apply Finset.sum_congr rfl
  intro k _
  simp only [gDCoeff,pow_succ]
  ring

theorem g_iterated_eq (n r:ℕ)(c:ℤ→ℂ):
    iteratedDeriv r (fun t:ℝ=>nPoly n c (t:HCircle))=fun t:ℝ=>gCircleDeriv n r c (t:HCircle):=by
  induction r with
  | zero =>
    have h0:gDCoeff 0 c=c:=by funext k;simp [gDCoeff]
    funext t
    simp [iteratedDeriv_zero,gCircleDeriv,h0]
  | succ r ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    exact g_deriv_step n r c t

theorem g_zero_degree (c:ℤ→ℂ)(r:ℕ):
    gCircleDeriv 0 (r+1) c=0:=by
  simp [gCircleDeriv,nPoly,hFreqs,gDCoeff,zero_pow]

theorem g_iterated_norm (n r:ℕ)(c:ℤ→ℂ):
    ‖gCircleDeriv n r c‖≤(n:ℝ)^r*‖nPoly n c‖:=by
  induction r with
  | zero =>
    have h0:gDCoeff 0 c=c:=by funext k;simp [gDCoeff]
    simp [gCircleDeriv,h0]
  | succ r ih =>
    by_cases hn:n=0
    · subst n
      rw [g_zero_degree,norm_zero]
      positivity
    · have hn':0<n:=Nat.pos_of_ne_zero hn
      have H:‖gCircleDeriv n (r+1) c‖≤(n:ℝ)*‖gCircleDeriv n r c‖:=by
        apply (ContinuousMap.norm_le _ (by positivity)).mpr
        intro z
        obtain ⟨t,rfl⟩:=Quotient.exists_rep z
        rw [←g_deriv_step]
        exact n_phase_bernstein n hn' (gDCoeff r c) t
      exact H.trans ((mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg n)).trans_eq (by rw [pow_succ];ring))

theorem g_bernstein (n r:ℕ)(c:ℤ→ℂ)(x:ℝ):
    ‖iteratedDeriv r (fun t:ℝ=>nPoly n c (t:HCircle)) x‖≤(n:ℝ)^r*‖nPoly n c‖:=by
  rw [g_iterated_eq]
  exact (gCircleDeriv n r c).norm_coe_le_norm _ |>.trans (g_iterated_norm n r c)

variable {N:ℕ} [NeZero N]

def gD (K r:ℕ)(y:ZMod N→ℂ)(x:ℝ):ℂ:=
  iteratedDeriv r (fun t:ℝ=>lFilter K y (t:VPCircle)) x

/-- Math Workspace anchor: h-c2d955809858dbf1
真实任意复三角多项式 n 次频带的 r 阶迭代实导数仍在同一频带，一致范数 ≤n^r 原范数；真实平坦通带滤波导数增益 ≤3(2K)^r。 -/
theorem g_filter_gain (K r:ℕ)(hK:0<K)(hN:2*K≤N)(y:ZMod N→ℂ)(x:ℝ):
    ‖gD K r y x‖≤3*((2*K:ℕ):ℝ)^r*lDataMax y:=by
  unfold gD
  rw [l_filter_degree,g_lpoly_npoly]
  have H:=g_bernstein (2*K-1) r (lCoeff K y) x
  rw [←g_lpoly_npoly,←l_filter_degree] at H
  have hpow:((2*K-1:ℕ):ℝ)^r≤((2*K:ℕ):ℝ)^r:=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le (2*K) 1) _
  calc
    _≤((2*K-1:ℕ):ℝ)^r*‖lFilter K y‖:=H
    _≤((2*K:ℕ):ℝ)^r*(3*lDataMax y):=
      mul_le_mul hpow (l_filter_sup K hK hN y) (norm_nonneg _) (by positivity)
    _=_:=by ring

def gTrue (f:ℂ→ℂ)(K:ℕ):C(VPCircle,ℂ):=lPoly K (pCoeff f)
def gObs (f:ℂ→ℂ)(η:ZMod N→ℂ):ZMod N→ℂ:=fun j=>f (sampleAngle j:ℂ)+η j
def gResidual (f:ℂ→ℂ)(K:ℕ)(η:ZMod N→ℂ):ZMod N→ℂ:=
  fun j=>f (sampleAngle j:ℂ)-pPoly f K (sampleAngle j:ℂ)+η j
def gTailUpper (M a:ℝ)(r K:ℕ):ℝ:=2*tC a r*M*((K+1:ℕ):ℝ)^r*Real.exp (-a*(K+1:ℕ))
def gA (a:ℝ)(r:ℕ):ℝ:=6*(2:ℝ)^r*tC a 0+2*tC a r+3*(2:ℝ)^r

theorem g_true_apply (f:ℂ→ℂ)(K:ℕ)(x:ℝ):gTrue f K (x:VPCircle)=pPoly f K (x:ℂ):=by
  rw [gTrue,l_poly_real]
  rfl

theorem g_tail_real {M a:ℝ}(hM:0≤M)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)(r K:ℕ)(x:ℝ):
    ‖iteratedDeriv r (fun t:ℝ=>f (t:ℂ)) x-
      iteratedDeriv r (fun t:ℝ=>pPoly f K (t:ℂ)) x‖≤gTailUpper M a r K:=by
  exact (t_point_error hM ha f hf r K x).trans
    ((mul_le_mul_of_nonneg_left (t_tail_C ha r K) (by positivity)).trans_eq (by unfold gTailUpper;ring))

theorem g_residual_data {M a δ:ℝ}(hM:0≤M)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)
    (K:ℕ)(η:ZMod N→ℂ)(hη:∀ j,‖η j‖≤δ):
    lDataMax (gResidual f K η)≤gTailUpper M a 0 K+δ:=by
  apply l_data_bound
  intro j
  unfold gResidual
  refine (norm_add_le _ _).trans ?_
  exact add_le_add (by simpa [iteratedDeriv_zero] using g_tail_real hM ha f hf 0 K (sampleAngle j)) (hη j)

theorem g_filter_diff (K:ℕ)(hK:0<K)(hN:3*K≤N)(f:ℂ→ℂ)(η:ZMod N→ℂ):
    lFilter K (gObs f η)-gTrue f K=lFilter K (gResidual f K η):=by
  have he:gObs f η=gResidual f K η+sampleComplex (gTrue f K):=by
    funext j
    change f (sampleAngle j:ℂ)+η j=
      f (sampleAngle j:ℂ)-pPoly f K (sampleAngle j:ℂ)+η j+gTrue f K (sampleAngle j:VPCircle)
    rw [g_true_apply]
    ring
  rw [he]
  change lLinear K (gResidual f K η+sampleComplex (gTrue f K))-gTrue f K=lLinear K (gResidual f K η)
  rw [map_add]
  change lFilter K (gResidual f K η)+lFilter K (sampleComplex (gTrue f K))-gTrue f K=lFilter K (gResidual f K η)
  rw [gTrue,l_reproduce_all K hK hN]
  exact add_sub_cancel_right _ _

theorem g_derivative_diff (K r:ℕ)(hK:0<K)(hN:3*K≤N)(f:ℂ→ℂ)(η:ZMod N→ℂ)(x:ℝ):
    gD K r (gObs f η) x-iteratedDeriv r (fun t:ℝ=>pPoly f K (t:ℂ)) x=
      gD K r (gResidual f K η) x:=by
  have hf:ContDiff ℝ r (fun t:ℝ=>lFilter K (gObs f η) (t:VPCircle)):=by
    rw [l_filter_degree,g_lpoly_npoly]
    exact g_poly_contDiff _ _ _
  have hg:ContDiff ℝ r (fun t:ℝ=>gTrue f K (t:VPCircle)):=by
    rw [gTrue,g_lpoly_npoly]
    exact g_poly_contDiff _ _ _
  have he:(fun t:ℝ=>lFilter K (gObs f η) (t:VPCircle)-gTrue f K (t:VPCircle))=
      (fun t:ℝ=>lFilter K (gResidual f K η) (t:VPCircle)):=by
    funext t
    exact congrArg (fun g:C(VPCircle,ℂ)=>g (t:VPCircle)) (g_filter_diff K hK hN f η)
  have H:=iteratedDeriv_fun_sub (x:=x) (n:=r) hf.contDiffAt hg.contDiffAt
  rw [he] at H
  have ht:(fun t:ℝ=>gTrue f K (t:VPCircle))=(fun t:ℝ=>pPoly f K (t:ℂ)):=funext (g_true_apply f K)
  rw [ht] at H
  exact H.symm

theorem g_residual_true_sup {M a δ:ℝ}(hM:0≤M)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)
    (K:ℕ)(η:ZMod N→ℂ)(hη:∀ j,‖η j‖≤δ):
    lDataMax (gResidual f K η)≤tSupError f 0 K+δ:=by
  apply l_data_bound
  intro j
  unfold gResidual
  refine (norm_add_le _ _).trans (add_le_add ?_ (hη j))
  have hb:BddAbove (Set.range (fun x:ℝ=>‖iteratedDeriv 0 (fun y:ℝ=>f (y:ℂ)) x-
    iteratedDeriv 0 (fun y:ℝ=>pPoly f K (y:ℂ)) x‖)):=by
    refine ⟨gTailUpper M a 0 K,?_⟩
    rintro _ ⟨x,rfl⟩
    exact g_tail_real hM ha f hf 0 K x
  have H:=le_csSup hb (Set.mem_range_self (sampleAngle j))
  simpa only [iteratedDeriv_zero,tSupError] using H

theorem g_stable_true_sup {M a δ:ℝ}(hM:0≤M)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)
    (K r:ℕ)(hK:0<K)(hN:3*K≤N)(η:ZMod N→ℂ)(hη:∀ j,‖η j‖≤δ)(x:ℝ):
    ‖gD K r (gObs f η) x-iteratedDeriv r (fun t:ℝ=>pPoly f K (t:ℂ)) x‖≤
      3*((2*K:ℕ):ℝ)^r*(tSupError f 0 K+δ):=by
  rw [g_derivative_diff K r hK hN f η x]
  exact (g_filter_gain K r hK (by omega) (gResidual f K η) x).trans
    (mul_le_mul_of_nonneg_left (g_residual_true_sup hM ha f hf K η hη) (by positivity))

theorem g_stable_intermediate {M a δ:ℝ}(hM:0≤M)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)
    (K r:ℕ)(hK:0<K)(hN:3*K≤N)(η:ZMod N→ℂ)(hη:∀ j,‖η j‖≤δ)(x:ℝ):
    ‖gD K r (gObs f η) x-iteratedDeriv r (fun t:ℝ=>pPoly f K (t:ℂ)) x‖≤
      3*((2*K:ℕ):ℝ)^r*(gTailUpper M a 0 K+δ):=by
  rw [g_derivative_diff K r hK hN f η x]
  exact (g_filter_gain K r hK (by omega) (gResidual f K η) x).trans
    (mul_le_mul_of_nonneg_left (g_residual_data hM ha f hf K η hη) (by positivity))

theorem g_stable_algebra {M a δ:ℝ}(hM:0≤M)(hδ:0≤δ)(r K:ℕ):
    3*((2*K:ℕ):ℝ)^r*(gTailUpper M a 0 K+δ)+gTailUpper M a r K≤
      gA a r*(M*((K+1:ℕ):ℝ)^r*Real.exp (-a*(K+1:ℕ))+δ*(K:ℝ)^r):=by
  let T:=M*((K+1:ℕ):ℝ)^r*Real.exp (-a*(K+1:ℕ))
  let U:=δ*(K:ℝ)^r
  have hT:0≤T:=by unfold T;positivity
  have hU:0≤U:=by unfold U;positivity
  have hC0:=t_C_nonneg a 0
  have hCr:=t_C_nonneg a r
  have hk:(K:ℝ)^r≤((K+1:ℕ):ℝ)^r:=
    pow_le_pow_left₀ (Nat.cast_nonneg K) (by exact_mod_cast Nat.le_succ K) _
  have hE:0≤6*(2:ℝ)^r*tC a 0*M*Real.exp (-a*(K+1:ℕ)):=by positivity
  have hB:=mul_le_mul_of_nonneg_left hk hE
  calc
    _=6*(2:ℝ)^r*tC a 0*M*Real.exp (-a*(K+1:ℕ))*(K:ℝ)^r+
        3*(2:ℝ)^r*U+2*tC a r*T:=by
      unfold gTailUpper T U
      push_cast
      rw [mul_pow,pow_zero]
      ring
    _≤6*(2:ℝ)^r*tC a 0*M*Real.exp (-a*(K+1:ℕ))*((K+1:ℕ):ℝ)^r+
        3*(2:ℝ)^r*U+2*tC a r*T:=add_le_add (add_le_add hB le_rfl) le_rfl
    _=(6*(2:ℝ)^r*tC a 0+2*tC a r)*T+3*(2:ℝ)^r*U:=by unfold T;ring
    _≤_:=by
      change _≤gA a r*(T+U)
      unfold gA
      have h1:0≤(6*(2:ℝ)^r*tC a 0+2*tC a r)*U:=by positivity
      have h2:0≤3*(2:ℝ)^r*T:=by positivity
      linarith

/-- Math Workspace anchor: h-d79179017a820296
实转复精确 Bernstein 已由冻结 n_phase_bernstein 完整执行；再结合真实滤波剩余、原中间误差界与 A_ar 两组成常数的逐项代数比较，获得最终一致范数。 -/
theorem g_stable_error {M a δ:ℝ}(hM:0≤M)(hδ:0≤δ)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)
    (K r:ℕ)(hK:0<K)(hN:3*K≤N)(η:ZMod N→ℂ)(hη:∀ j,‖η j‖≤δ)(x:ℝ):
    ‖gD K r (gObs f η) x-iteratedDeriv r (fun t:ℝ=>f (t:ℂ)) x‖≤
      gA a r*(M*((K+1:ℕ):ℝ)^r*Real.exp (-a*(K+1:ℕ))+δ*(K:ℝ)^r):=by
  let P:=iteratedDeriv r (fun t:ℝ=>pPoly f K (t:ℂ)) x
  let F:=iteratedDeriv r (fun t:ℝ=>f (t:ℂ)) x
  have H:=norm_sub_le (gD K r (gObs f η) x-P) (F-P)
  rw [show gD K r (gObs f η) x-P-(F-P)=gD K r (gObs f η) x-F by ring] at H
  exact H.trans ((add_le_add (g_stable_intermediate hM ha f hf K r hK hN η hη x)
    (g_tail_real hM ha f hf r K x)).trans (g_stable_algebra hM hδ r K))

def gSupError (f:ℂ→ℂ)(K r:ℕ)(η:ZMod N→ℂ):ℝ:=
  sSup (Set.range (fun x:ℝ=>‖gD K r (gObs f η) x-iteratedDeriv r (fun t:ℝ=>f (t:ℂ)) x‖))

/-- Math Workspace anchor: h-accd0c843970a850
N≥3K：V_K(y)−p_K=V_K((f−p_K)|grid+η)；真实导数估计算法、原精确中间一致误差与最终 A_ar[M(K+1)^r exp(−a(K+1))+δ K^r]。 -/
theorem g_stable_sup {M a δ:ℝ}(hM:0≤M)(hδ:0≤δ)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)
    (K r:ℕ)(hK:0<K)(hN:3*K≤N)(η:ZMod N→ℂ)(hη:∀ j,‖η j‖≤δ):
    gSupError f K r η≤gA a r*(M*((K+1:ℕ):ℝ)^r*Real.exp (-a*(K+1:ℕ))+δ*(K:ℝ)^r):=by
  unfold gSupError
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  exact g_stable_error hM hδ ha f hf K r hK hN η hη x

end
end MathLibrary.ApproximationTheory.StripStableDifferentiation
