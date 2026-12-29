import MathLibrary.ApproximationTheory.OptimalStrongUnicity

namespace MathLibrary.ApproximationTheory.DirectionalBestApproximation
open Polynomial Set Filter ContinuousMap Topology OptimalStrongUnicity
open scoped Polynomial BigOperators Topology
noncomputable section

section General
variable {a b : ℝ} {n : ℕ}

def dBestPoly (n:ℕ) (f:OFun a b) : ℝ[X] :=
  Classical.choose (best_polynomial a b n f)
def dBest (n:ℕ) (f:OFun a b) : OFun a b :=
  (dBestPoly n f).toContinuousMapOn (Icc a b)

theorem d_best_poly (n:ℕ) (f:OFun a b) : IsBestPolynomial n f (dBestPoly n f) := by
  exact ⟨(Classical.choose_spec (best_polynomial a b n f)).1,
    (Classical.choose_spec (best_polynomial a b n f)).2.2⟩

theorem d_best_eq (hab:a<b) (f:OFun a b) (p:ℝ[X]) (hp:IsBestPolynomial n f p) :
    dBestPoly n f=p := by
  obtain ⟨q,hq,hu⟩:=(best_polynomial_alternation hab n f).1
  exact (hu _ (d_best_poly n f)).trans (hu _ hp).symm

theorem d_best_mem (n:ℕ) (f:OFun a b) : dBest n f∈OP a b n :=
  mem_poly_space.mpr ⟨dBestPoly n f,(d_best_poly n f).1,rfl⟩

theorem d_best_error (n:ℕ) (f:OFun a b) : ‖f-dBest n f‖=best_error a b n f :=
  sn_best_eq (d_best_poly n f)

theorem d_error_le (f q:OFun a b) (hq:q∈OP a b n) : best_error a b n f≤‖f-q‖ := by
  obtain ⟨p,hp,rfl⟩:=mem_poly_space.mp hq
  rw [←d_best_error n f]
  exact (d_best_poly n f).2 p hp

theorem d_error_zero_iff (f:OFun a b) : best_error a b n f=0 ↔ f∈OP a b n := by
  constructor
  · intro h
    have hf:f=dBest n f:=sub_eq_zero.mp (norm_eq_zero.mp ((d_best_error n f).trans h))
    rw [hf]; exact d_best_mem n f
  · intro hf
    exact le_antisymm (by simpa using d_error_le f f hf) (best_error_bounds a b n f).1

def dObj (r v q:OFun a b) : ℝ := oSupport r (v-q)

def dQuot (n:ℕ) (f v:OFun a b) (t:ℝ) : OFun a b :=
  t⁻¹ • (dBest n (f+t•v)-dBest n f)

def dErrQuot (n:ℕ) (f v:OFun a b) (t:ℝ) : ℝ :=
  (best_error a b n (f+t•v)-best_error a b n f)/t

theorem d_quot_mem (n:ℕ) (f v:OFun a b) (t:ℝ) : dQuot n f v t∈OP a b n :=
  (OP a b n).smul_mem _ ((OP a b n).sub_mem (d_best_mem n _) (d_best_mem n _))

theorem d_quot_residual (n:ℕ) (f v:OFun a b) (t:ℝ) (ht:t≠0) :
    f-dBest n f+t•(v-dQuot n f v t)=f+t•v-dBest n (f+t•v) := by
  unfold dQuot
  rw [smul_sub,smul_smul,mul_inv_cancel₀ ht,one_smul]
  abel

theorem d_quot_bound (f v:OFun a b) (t:ℝ) (ht:0<t)
    (c:ℝ) (hc:0<c) (hS:snStrong n f (dBestPoly n f) c) :
    ‖dQuot n f v t‖≤2*‖v‖/c := by
  have h:=sn_sensitivity f (f+t•v) (dBestPoly n f) (dBestPoly n (f+t•v)) (d_best_poly n f) (d_best_poly n _) c hc hS
  rw [sn_norm_poly_sub,show f+t•v-f=t•v by abel,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at h
  unfold dQuot
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  apply (le_div_iff₀ hc).mpr
  calc
    _= (t⁻¹*c)*‖dBest n (f+t•v)-dBest n f‖:=by ring
    _≤(t⁻¹*c)*(2*c⁻¹*(t*‖v‖)):=mul_le_mul_of_nonneg_left h (by positivity)
    _=2*‖v‖:=by field_simp

variable [Nonempty (OInterval a b)]

theorem d_obj_coercive (r v q:OFun a b) (hE:0<‖r‖) (c:ℝ)
    (hc:oStrongR r n c) (hq:q∈OP a b n) :
    c*‖q‖-‖v‖≤dObj r v q := by
  have h:=o_support_lip_one r (-q) (v-q) hE
  rw [show -q-(v-q) = -v by abel,norm_neg] at h
  have hb:=o_B_ge_strong r n hE c hc q hq
  unfold dObj oB at *
  linarith

theorem d_obj_upper_zero (r v:OFun a b) (hE:0<‖r‖) : dObj r v 0≤‖v‖ := by
  unfold dObj
  obtain ⟨x,hx,h⟩:=o_support_attains r (v-0) hE
  rw [←h,sub_zero]
  calc
    _≤|oSign r x*v x|:=le_abs_self _
    _=|v x|:=by rw [abs_mul,o_sign_abs r hE hx,one_mul]
    _≤‖v‖:=o_abs_le v x

theorem d_obj_min_attains (r v:OFun a b) (hE:0<‖r‖) (c:ℝ) (hc:0<c)
    (hS:oStrongR r n c) :
    ∃ q∈OP a b n,∀ u∈OP a b n,dObj r v q≤dObj r v u := by
  let P:=OP a b n
  letI:FiniteDimensional ℝ P:=o_finite a b n
  let R:=2*‖v‖/c
  have hR:0≤R:=by unfold R; positivity
  let B:=Metric.closedBall (0:P) R
  have hzero:(0:P)∈B:=by simpa [B] using hR
  have hcont:Continuous (fun q:P=>dObj r v (q:OFun a b)):=
    (o_support_lipschitz r hE).continuous.comp (continuous_const.sub continuous_subtype_val)
  obtain ⟨q,hq,hmin⟩:=(isCompact_closedBall (0:P) R).exists_isMinOn ⟨0,hzero⟩ hcont.continuousOn
  refine ⟨q,q.property,?_⟩
  intro u hu
  let w:P:=⟨u,hu⟩
  by_cases h:w∈B
  · exact hmin h
  · have huR:R<‖u‖:=by simpa [B,w,Metric.mem_closedBall,dist_zero_right,Submodule.coe_norm] using h
    have hcR:2*‖v‖<c*‖u‖:=by
      unfold R at huR
      have hh:2*‖v‖<‖u‖*c:=(div_lt_iff₀ hc).mp huR
      linarith
    have hq0:dObj r v q≤dObj r v 0:=hmin hzero
    have hco:=d_obj_coercive r v u hE c hS hu
    linarith [d_obj_upper_zero r v hE]

theorem d_obj_le_err_quot (n:ℕ) (f v:OFun a b) (hE:0<best_error a b n f)
    (t:ℝ) (ht:0<t) :
    dObj (f-dBest n f) v (dQuot n f v t)≤dErrQuot n f v t := by
  have hE':0<‖f-dBest n f‖:=by rwa [d_best_error]
  have h:=o_support_lower (f-dBest n f) (v-dQuot n f v t) hE' t ht.le
  rw [d_quot_residual n f v t ht.ne',d_best_error,d_best_error] at h
  unfold dObj dErrQuot
  exact (le_div_iff₀ ht).mpr (by linarith)

omit [Nonempty (OInterval a b)] in
theorem d_err_quot_le_fixed (n:ℕ) (f v q:OFun a b) (hq:q∈OP a b n)
    (t:ℝ) (ht:0<t) :
    dErrQuot n f v t≤(‖(f-dBest n f)+t•(v-q)‖-‖f-dBest n f‖)/t := by
  have h:=d_error_le (f+t•v) (dBest n f+t•q)
    ((OP a b n).add_mem (d_best_mem n f) ((OP a b n).smul_mem t hq))
  rw [show f+t•v-(dBest n f+t•q)=f-dBest n f+t•(v-q) by rw [smul_sub];abel] at h
  unfold dErrQuot
  rw [d_best_error]
  exact div_le_div_of_nonneg_right (sub_le_sub_right h _) ht.le

theorem d_direction_of_min (n:ℕ) (f v q:OFun a b) (hE:0<best_error a b n f)
    (hq:q∈OP a b n) (hm:∀ u∈OP a b n,dObj (f-dBest n f) v q≤dObj (f-dBest n f) v u) :
    Tendsto (dErrQuot n f v) (𝓝[>] (0:ℝ)) (𝓝 (dObj (f-dBest n f) v q)) := by
  have hd:=o_direction (f-dBest n f) (v-q) (by rwa [d_best_error])
  apply tendsto_order.2
  constructor
  · intro c hc
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hc.trans_le ((hm _ (d_quot_mem n f v t)).trans (d_obj_le_err_quot n f v hE t ht))
  · intro c hc
    have he:= (tendsto_order.1 hd).2 c hc
    filter_upwards [self_mem_nhdsWithin,he] with t ht h
    exact (d_err_quot_le_fixed n f v q hq t ht).trans_lt h

/-- Math Workspace anchor: h-bcd5d640cf15ed39
任意非退化闭区间、实际次数≤n最佳多项式 P_n(f)、任意连续 v，E_n(f)>0 时真实右方向差商趋向接触集 max σ(v−q) 在全多项式限制空间上的实际最小值。 -/
theorem d_direction_min (hab:a<b) (n:ℕ) (f v:OFun a b)
    (hE:0<best_error a b n f) :
    ∃ q∈OP a b n,(∀ u∈OP a b n,dObj (f-dBest n f) v q≤dObj (f-dBest n f) v u) ∧
      Tendsto (dErrQuot n f v) (𝓝[>] (0:ℝ)) (𝓝 (dObj (f-dBest n f) v q)) := by
  obtain ⟨c,hc,hS⟩:=sn_strong_exists hab n f (dBestPoly n f) (d_best_poly n f)
  have hS':oStrongR (f-dBest n f) n c:=(o_resStrong_iff f (dBestPoly n f) n (d_best_poly n f) c).mp hS
  obtain ⟨q,hq,hm⟩:=d_obj_min_attains (f-dBest n f) v (by rwa [d_best_error]) c hc hS'
  exact ⟨q,hq,hm,d_direction_of_min n f v q hE hq hm⟩

omit [Nonempty (OInterval a b)] in
theorem d_poly_perturbation (hab:a<b) (f v:OFun a b) (hv:v∈OP a b n) (t:ℝ) :
    best_error a b n (f+t•v)=best_error a b n f ∧ dBest n (f+t•v)=dBest n f+t•v := by
  obtain ⟨p,hp,hv'⟩:=mem_poly_space.mp ((OP a b n).smul_mem t hv)
  rw [←hv']
  have h:=sn_translation_best f (dBestPoly n f) p (d_best_poly n f) hp
  exact ⟨sn_translation_error f (dBestPoly n f) p (d_best_poly n f) hp,
    by unfold dBest; rw [d_best_eq hab _ _ h,sn_poly_add_map]⟩

end General

section EqualPeaks
variable {a b:ℝ} {n:ℕ}

def dSamples (x:Fin (n+2)→OInterval a b) (σ:ℝ) (v:OFun a b) (i:Fin (n+2)) : ℝ :=
  v (x i)-snSign σ i*snL x σ v

def dInterpolant (x:Fin (n+2)→OInterval a b) (σ:ℝ) (v:OFun a b) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (fun i=>(x i).val) (dSamples x σ v)

theorem d_interpolant_eval (x:Fin (n+2)→OInterval a b) (hx:StrictMono (fun i=>(x i).val))
    (σ:ℝ) (v:OFun a b) (i:Fin (n+2)) :
    (dInterpolant x σ v).eval (x i).val=dSamples x σ v i :=
  Lagrange.eval_interpolate_at_node _ hx.injective.injOn (Finset.mem_univ i)

theorem d_samples_annihilated (x:Fin (n+2)→OInterval a b) (hx:StrictMono (fun i=>(x i).val))
    (σ:ℝ) (hσ:σ=1∨σ= -1) (v:OFun a b) :
    ∑ i,snWeight (fun j=>(x j).val) i*snSign σ i*dSamples x σ v i=0 := by
  unfold dSamples
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [←sn_L_eval]
  have he : (∑ i,snWeight (fun j=>(x j).val) i*snSign σ i*(snSign σ i*snL x σ v))=snL x σ v := by
    calc
      _ = ∑ i,snWeight (fun j=>(x j).val) i*snL x σ v := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show snWeight (fun j=>(x j).val) i*snSign σ i*(snSign σ i*snL x σ v)=
          snWeight (fun j=>(x j).val) i*(snSign σ i)^2*snL x σ v by ring,sn_sign_sq σ hσ i,mul_one]
      _=_:=by rw [←Finset.sum_mul,sn_weight_sum _ hx.injective,one_mul]
  rw [he,sub_self]

theorem d_interpolant_degree (x:Fin (n+2)→OInterval a b) (hx:StrictMono (fun i=>(x i).val))
    (σ:ℝ) (hσ:σ=1∨σ= -1) (v:OFun a b) : (dInterpolant x σ v).natDegree≤n := by
  have hd : (dInterpolant x σ v).natDegree≤n+1 := by
    rw [natDegree_le_iff_degree_le]
    have h:=Lagrange.degree_interpolate_le (s:=Finset.univ) (dSamples x σ v) hx.injective.injOn
    simpa [dInterpolant,Finset.card_univ,Fintype.card_fin] using h
  have hdeg : (dInterpolant x σ v).degree<(Finset.univ:Finset (Fin (n+2))).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact (degree_le_of_natDegree_le hd).trans_lt (by exact_mod_cast (show n+1<n+2 by omega))
  let z:=fun i=>(x i).val
  have hg:=d_samples_annihilated x hx σ hσ v
  change (∑ i,snWeight z i*snSign σ i*dSamples x σ v i)=0 at hg
  simp only [sn_signed_weight_gamma z hx σ,mul_assoc,←Finset.mul_sum] at hg
  have hfactor:σ*(-1:ℝ)^(n+1)/snTotal z≠0:=by
    rcases hσ with rfl|rfl <;> apply div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) (sn_total_pos z hx.injective).ne'
  have hzero:∑ i,snGamma z i*dSamples x σ v i=0:=(mul_eq_zero.mp hg).resolve_left hfactor
  have hc:=Lagrange.coeff_eq_sum (s:=Finset.univ) (v:=z) hx.injective.injOn hdeg
  simp only [Finset.card_univ,Fintype.card_fin,show n+2-1=n+1 by omega] at hc
  have hce:(dInterpolant x σ v).coeff (n+1)=0:=by
    rw [hc]
    calc
      _ = ∑ i,snGamma z i*dSamples x σ v i:=by
        apply Finset.sum_congr rfl; intro i _
        rw [d_interpolant_eval x hx σ v i]
        simp only [snGamma,snDenom,div_eq_mul_inv]
        ring
      _=0:=hzero
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  by_cases h:k=n+1
  · rwa [h]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem d_interp_unique (x:Fin (n+2)→OInterval a b) (hx:StrictMono (fun i=>(x i).val))
    (σ:ℝ) (hσ:σ=1∨σ= -1) (v:OFun a b) (q:ℝ[X]) (hq:q.natDegree≤n)
    (he:∀ i,q.eval (x i).val=dSamples x σ v i) : q=dInterpolant x σ v :=
  o_poly_eq_nodes (fun i=>(x i).val) hx.injective q _ hq (d_interpolant_degree x hx σ hσ v)
    (fun i=>(he i).trans (d_interpolant_eval x hx σ v i).symm)

def dInterpMap (x:Fin (n+2)→OInterval a b) (σ:ℝ) (v:OFun a b) : OFun a b :=
  (dInterpolant x σ v).toContinuousMapOn (Icc a b)

theorem d_interp_mem (x:Fin (n+2)→OInterval a b) (hx:StrictMono (fun i=>(x i).val))
    (σ:ℝ) (hσ:σ=1∨σ= -1) (v:OFun a b) : dInterpMap x σ v∈OP a b n :=
  mem_poly_space.mpr ⟨_,d_interpolant_degree x hx σ hσ v,rfl⟩

variable [Nonempty (OInterval a b)]

omit [Nonempty (OInterval a b)] in
theorem d_interp_peak (x:Fin (n+2)→OInterval a b) (hx:StrictMono (fun i=>(x i).val))
    (σ:ℝ) (hσ:σ=1∨σ= -1) (v:OFun a b) (i:Fin (n+2)) :
    snSign σ i*(v (x i)-dInterpMap x σ v (x i))=snL x σ v := by
  change snSign σ i*(v (x i)-(dInterpolant x σ v).eval (x i).val)=_
  rw [d_interpolant_eval x hx σ v i,dSamples]
  calc
    _=(snSign σ i)^2*snL x σ v:=by ring
    _=_:=by rw [sn_sign_sq σ hσ i,one_mul]

theorem d_obj_equal_peaks (r:OFun a b) (hE:0<‖r‖) (x:Fin (n+2)→OInterval a b)
    (hx:StrictMono (fun i=>(x i).val)) (σ:ℝ) (hσ:σ=1∨σ= -1)
    (hA:oContact r=Set.range x) (hs:∀ i,oSign r (x i)=snSign σ i)
    (v q:OFun a b) :
    dObj r v q=snL x σ v+oB r (q-dInterpMap x σ v) := by
  have he (i:Fin (n+2)) : oSign r (x i)*(v-q) (x i)=
        snL x σ v+oSign r (x i)*(-(q-dInterpMap x σ v)) (x i) := by
    simp only [ContinuousMap.sub_apply,ContinuousMap.neg_apply,hs i]
    linarith [d_interp_peak x hx σ hσ v i]
  unfold dObj oB
  apply le_antisymm
  · apply o_support_le _ _ hE
    intro z hz
    rw [hA] at hz
    obtain ⟨i,rfl⟩:=hz
    rw [he]
    exact add_le_add_right (o_support_ge r _ hE (show x i∈oContact r by rw [hA];exact ⟨i,rfl⟩)) _
  · obtain ⟨z,hz,hmax⟩:=o_support_attains r (-(q-dInterpMap x σ v)) hE
    have hz':z∈Set.range x:=by rwa [←hA]
    obtain ⟨i,rfl⟩:=hz'
    rw [←hmax,←he i]
    exact o_support_ge r _ hE hz

theorem d_B_zero (r:OFun a b) (hE:0<‖r‖) : oB r 0=0 := by
  obtain ⟨z,_,h⟩:=o_support_attains r (-(0:OFun a b)) hE
  simpa [oB] using h.symm

theorem d_exact_contact_direction (hab:a<b) (f v:OFun a b) (hE:0<best_error a b n f)
    (x:Fin (n+2)→OInterval a b) (hx:StrictMono (fun i=>(x i).val)) (σ:ℝ) (hσ:σ=1∨σ= -1)
    (hA:oContact (f-dBest n f)=Set.range x) (hs:∀i,oSign (f-dBest n f) (x i)=snSign σ i) :
    (∀ q∈OP a b n,snL x σ v≤dObj (f-dBest n f) v q ∧
      (dObj (f-dBest n f) v q=snL x σ v↔q=dInterpMap x σ v)) ∧
    Tendsto (dErrQuot n f v) (𝓝[>] (0:ℝ)) (𝓝 (snL x σ v)) ∧
    Tendsto (dQuot n f v) (𝓝[>] (0:ℝ)) (𝓝 (dInterpMap x σ v)) := by
  let r:=f-dBest n f
  let Q:=dInterpMap x σ v
  have hr:0<‖r‖:=by unfold r; rwa [d_best_error]
  obtain ⟨c,hc,hS⟩:=sn_strong_exists hab n f (dBestPoly n f) (d_best_poly n f)
  have hS':oStrongR r n c:=(o_resStrong_iff f (dBestPoly n f) n (d_best_poly n f) c).mp hS
  have hQ:Q∈OP a b n:=d_interp_mem x hx σ hσ v
  have hco (q:OFun a b) (hq:q∈OP a b n): c*‖q-Q‖≤dObj r v q-snL x σ v := by
    rw [d_obj_equal_peaks r hr x hx σ hσ hA hs v q,add_sub_cancel_left]
    exact o_B_ge_strong r n hr c hS' (q-Q) ((OP a b n).sub_mem hq hQ)
  have heQ:dObj r v Q=snL x σ v:=by
    rw [d_obj_equal_peaks r hr x hx σ hσ hA hs v Q,sub_self,d_B_zero r hr,add_zero]
  have hmin (q:OFun a b) (hq:q∈OP a b n):snL x σ v≤dObj r v q:=by
    linarith [hco q hq,mul_nonneg hc.le (norm_nonneg (q-Q))]
  have herr:=d_direction_of_min n f v Q hE hQ (fun q hq=>by rw [heQ];exact hmin q hq)
  rw [heQ] at herr
  refine ⟨?_,herr,?_⟩
  · intro q hq
    refine ⟨hmin q hq,?_⟩
    constructor
    · intro he
      have h:=hco q hq
      rw [he,sub_self] at h
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hc) (norm_nonneg _)))
    · rintro rfl;exact heQ
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hz:Tendsto (fun t:ℝ=>(dErrQuot n f v t-snL x σ v)/c) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      have hh:=(herr.sub (tendsto_const_nhds (x:=snL x σ v))).div_const c
      simpa using hh
    apply squeeze_zero' _ _ hz
    · exact Filter.Eventually.of_forall fun t=>norm_nonneg (dQuot n f v t-Q)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h:=hco (dQuot n f v t) (d_quot_mem n f v t)
      have hd:=d_obj_le_err_quot n f v hE t ht
      apply (le_div_iff₀ hc).mpr
      linarith

/-- Math Workspace anchor: h-3645f78733a79ef4
全接触集恰有 n+2 个互异点时，d_v 为真交错正权泛函，q_v 为满足 q_v(x_i)=v(x_i)−σ_i d_v 的唯一次数≤n插值，真实最佳误差与最佳多项式的右差商分别收敛到 d_v、q_v；例 f=x²,v=x³ 给 d_v=0、q_v=x。 -/
theorem d_exact_num_contacts (hab:a<b) (f v:OFun a b) (hE:0<best_error a b n f)
    (z:Fin (n+2)→OInterval a b) (hz:Function.Injective z) (hA:oContact (f-dBest n f)=Set.range z) :
    ∃ x:Fin (n+2)→OInterval a b,StrictMono (fun i=>(x i).val) ∧
      ∃ σ:ℝ,(σ=1∨σ= -1) ∧ oContact (f-dBest n f)=Set.range x ∧
        (∀ i,oSign (f-dBest n f) (x i)=snSign σ i) ∧
        (∀ q∈OP a b n,snL x σ v≤dObj (f-dBest n f) v q ∧
          (dObj (f-dBest n f) v q=snL x σ v↔q=dInterpMap x σ v)) ∧
        Tendsto (dErrQuot n f v) (𝓝[>] (0:ℝ)) (𝓝 (snL x σ v)) ∧
        Tendsto (dQuot n f v) (𝓝[>] (0:ℝ)) (𝓝 (dInterpMap x σ v)) := by
  have hE':0 < intervalError f (dBestPoly n f):=by rwa [sn_best_eq (d_best_poly n f)]
  obtain ⟨x,hx,σ,hσ,hA',hs,_,_⟩:=o_best_all_contacts hab n f (dBestPoly n f) (d_best_poly n f) hE' z hz hA
  exact ⟨x,hx,σ,hσ,hA',hs,d_exact_contact_direction hab f v hE x hx σ hσ hA' hs⟩

end EqualPeaks

section Exact
variable {a b:ℝ} {n:ℕ}

theorem d_zero_residual_error (f v:OFun a b) (hf:f∈OP a b n) (t:ℝ) :
    best_error a b n (f+t•v)= |t| * best_error a b n v := by
  by_cases ht:t=0
  · subst t
    simpa using (d_error_zero_iff f).mpr hf
  have hupper:=d_error_le (f+t•v) (f+t•dBest n v) ((OP a b n).add_mem hf ((OP a b n).smul_mem t (d_best_mem n v)))
  rw [show f+t•v-(f+t•dBest n v)=t•(v-dBest n v) by rw [smul_sub];abel,norm_smul,Real.norm_eq_abs,d_best_error] at hupper
  have hq:(t⁻¹•(dBest n (f+t•v)-f))∈OP a b n:=(OP a b n).smul_mem _ ((OP a b n).sub_mem (d_best_mem n _) hf)
  have hlower:=d_error_le v _ hq
  have he : t•(v-t⁻¹•(dBest n (f+t•v)-f))=f+t•v-dBest n (f+t•v) := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ ht,one_smul]
    abel
  have hh:=congrArg norm he
  rw [norm_smul,Real.norm_eq_abs,d_best_error] at hh
  exact le_antisymm hupper ((mul_le_mul_of_nonneg_left hlower (abs_nonneg t)).trans_eq hh)

/-- Math Workspace anchor: h-30bfc122b9eed4c3
若 f 属于实际多项式限制空间，则任意连续 v 与实数 t 满足 E_n(f+tv)=|t|E_n(v)（含 t=0）；真实左右误差差商分别为 −E_n(v)、E_n(v)。 -/
theorem d_zero_residual_sides (f v:OFun a b) (hf:f∈OP a b n) :
    Tendsto (dErrQuot n f v) (𝓝[>] (0:ℝ)) (𝓝 (best_error a b n v)) ∧
    Tendsto (dErrQuot n f v) (𝓝[<] (0:ℝ)) (𝓝 (-best_error a b n v)) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp:0<t:=ht
    unfold dErrQuot
    rw [d_zero_residual_error f v hf,(d_error_zero_iff f).mpr hf,abs_of_pos hp,sub_zero]
    field_simp
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp:t<0:=ht
    unfold dErrQuot
    rw [d_zero_residual_error f v hf,(d_error_zero_iff f).mpr hf,abs_of_neg hp,sub_zero]
    field_simp [hp.ne]

theorem d_right_subset_punctured : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] (0:ℝ) :=
  nhdsWithin_mono _ (fun _ hx=>ne_of_gt hx)

theorem d_left_subset_punctured : 𝓝[<] (0:ℝ) ≤ 𝓝[≠] (0:ℝ) :=
  nhdsWithin_mono _ (fun _ hx=>ne_of_lt hx)

/-- Math Workspace anchor: h-28d7d5dbd6637bd0
f 属于 P_n 时，沿任意连续 v 的实际两侧误差导数存在当且仅当 v 也属于 P_n。 -/
theorem d_zero_residual_two_sided (f v:OFun a b) (hf:f∈OP a b n) :
    (∃ d:ℝ,Tendsto (dErrQuot n f v) (𝓝[≠] (0:ℝ)) (𝓝 d))↔v∈OP a b n := by
  constructor
  · rintro ⟨d,hd⟩
    have hsides:=d_zero_residual_sides f v hf
    have h₁:=tendsto_nhds_unique (hd.mono_left d_right_subset_punctured) hsides.1
    have h₂:=tendsto_nhds_unique (hd.mono_left d_left_subset_punctured) hsides.2
    exact (d_error_zero_iff v).mp (by linarith)
  · intro hv
    refine ⟨0,?_⟩
    have h : ∀ t:ℝ,dErrQuot n f v t=0 := by
      intro t
      unfold dErrQuot
      rw [d_zero_residual_error f v hf,(d_error_zero_iff f).mpr hf,(d_error_zero_iff v).mpr hv,mul_zero,sub_zero,zero_div]
    exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun t=> (h t).symm)

end Exact

section Examples
local instance : Nonempty OI := ⟨⟨0,by norm_num⟩⟩

def dSquareResid : OC := snSquare-dBest 1 snSquare

theorem d_square_best_poly : dBestPoly 1 snSquare=snHalf :=
  d_best_eq (by norm_num) snSquare snHalf sn_square_best

theorem d_square_resid_eval (x:OI) : dSquareResid x=x.val^2-1/2 := by
  unfold dSquareResid dBest
  rw [d_square_best_poly]
  simp [snSquare,snHalf]

theorem d_square_resid_norm : ‖dSquareResid‖=1/2 := (d_best_error 1 snSquare).trans sn_square_best_error

theorem d_square_contact : oContact dSquareResid=Set.range snThreeNodes := by
  ext x
  constructor
  · intro hx
    change |dSquareResid x|=‖dSquareResid‖ at hx
    rw [d_square_resid_eval,d_square_resid_norm] at hx
    rcases (abs_eq (by norm_num : (0:ℝ)≤1/2)).mp hx with he|he
    · have h: x.val^2=1:=by linarith
      have hmul:(x.val-1)*(x.val+1)=0:=by nlinarith
      rcases mul_eq_zero.mp hmul with h1|h1
      · refine ⟨2,Subtype.ext ?_⟩
        norm_num [snThreeNodes,snThree];linarith
      · refine ⟨0,Subtype.ext ?_⟩
        norm_num [snThreeNodes,snThree];linarith
    · have h : x.val^2=0:=by linarith
      have h0:x.val=0:=eq_zero_of_pow_eq_zero h
      refine ⟨1,Subtype.ext ?_⟩
      norm_num [snThreeNodes,snThree];exact h0.symm
  · rintro ⟨i,rfl⟩
    change |dSquareResid (snThreeNodes i)|=‖dSquareResid‖
    rw [d_square_resid_eval,d_square_resid_norm]
    fin_cases i <;> norm_num [snThreeNodes,snThree]

theorem d_square_sign (i:Fin 3) : oSign dSquareResid (snThreeNodes i)=snSign 1 i := by
  rw [oSign,d_square_resid_eval,d_square_resid_norm]
  fin_cases i <;> norm_num [snSign,snThreeNodes,snThree]

def dPolyMap (p:ℝ[X]) : OC := p.toContinuousMapOn (Icc (-1:ℝ) 1)

theorem d_square_support (v:OC) (d:ℝ)
    (h:∀ i:Fin 3,snSign 1 i*v (snThreeNodes i)≤d)
    (he:∃ i:Fin 3,snSign 1 i*v (snThreeNodes i)=d) : oSupport dSquareResid v=d := by
  have hE:0<‖dSquareResid‖:=by rw [d_square_resid_norm];norm_num
  apply le_antisymm
  · apply o_support_le dSquareResid v hE
    intro x hx
    rw [d_square_contact] at hx
    obtain ⟨i,rfl⟩:=hx
    rw [d_square_sign]
    exact h i
  · obtain ⟨i,hi⟩:=he
    rw [←hi,←d_square_sign]
    exact o_support_ge dSquareResid v hE (by rw [d_square_contact];exact ⟨i,rfl⟩)

theorem d_pos_support : oSupport dSquareResid (dPolyMap X)=1 := by
  apply d_square_support
  · intro i;fin_cases i <;> norm_num [dPolyMap,snSign,snThreeNodes,snThree]
  · exact ⟨2,by norm_num [dPolyMap,snSign,snThreeNodes,snThree]⟩

theorem d_neg_support : oSupport dSquareResid (-dPolyMap X)=1 := by
  apply d_square_support
  · intro i;fin_cases i <;> norm_num [dPolyMap,snSign,snThreeNodes,snThree]
  · exact ⟨0,by norm_num [dPolyMap,snSign,snThreeNodes,snThree]⟩

theorem d_other_support : oSupport dSquareResid (dPolyMap (1-C 2*X^2))= -1 := by
  apply d_square_support
  · intro i;fin_cases i <;> norm_num [dPolyMap,snSign,snThreeNodes,snThree]
  · exact ⟨0,by norm_num [dPolyMap,snSign,snThreeNodes,snThree]⟩

theorem d_neg_left_right : Tendsto (fun t:ℝ=>-t) (𝓝[<] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_pos.mpr (show t<0 from ht)

theorem d_norm_left (r v:OC) (hE:0<‖r‖) :
    Tendsto (fun t:ℝ=>(‖r+t•v‖-‖r‖)/t) (𝓝[<] (0:ℝ)) (𝓝 (-oSupport r (-v))) := by
  have h:=((o_direction r (-v) hE).comp d_neg_left_right).neg
  convert h using 1
  funext t
  change (‖r+t•v‖-‖r‖)/t= -((‖r+(-t)•(-v)‖-‖r‖)/(-t))
  rw [neg_smul_neg,div_neg,neg_neg]

/-- Math Workspace anchor: h-1d0ca67ab2886cf9
真实 r=x²−1/2 在[-1,1]，沿 x、−x、1−2x² 的 sup 范数右方向导数分别 1、1、−1；沿 x 的左导数为−1，因此两侧导数不存在。 -/
theorem d_ex01 :
    Tendsto (fun t:ℝ=>(‖dSquareResid+t•dPolyMap X‖-‖dSquareResid‖)/t) (𝓝[>] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun t:ℝ=>(‖dSquareResid+t•(-dPolyMap X)‖-‖dSquareResid‖)/t) (𝓝[>] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun t:ℝ=>(‖dSquareResid+t•dPolyMap (1-C 2*X^2)‖-‖dSquareResid‖)/t) (𝓝[>] (0:ℝ)) (𝓝 (-1)) ∧
    Tendsto (fun t:ℝ=>(‖dSquareResid+t•dPolyMap X‖-‖dSquareResid‖)/t) (𝓝[<] (0:ℝ)) (𝓝 (-1)) ∧
    ¬∃ d:ℝ,Tendsto (fun t:ℝ=>(‖dSquareResid+t•dPolyMap X‖-‖dSquareResid‖)/t) (𝓝[≠] (0:ℝ)) (𝓝 d) := by
  have hE:0<‖dSquareResid‖:=by rw [d_square_resid_norm];norm_num
  have h₁:=o_direction dSquareResid (dPolyMap X) hE
  have h₂:=o_direction dSquareResid (-dPolyMap X) hE
  have h₃:=o_direction dSquareResid (dPolyMap (1-C 2*X^2)) hE
  have h₄:=d_norm_left dSquareResid (dPolyMap X) hE
  rw [d_pos_support] at h₁
  rw [d_neg_support] at h₂ h₄
  rw [d_other_support] at h₃
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  rintro ⟨d,hd⟩
  have he₁:=tendsto_nhds_unique (hd.mono_left d_right_subset_punctured) h₁
  have he₂:=tendsto_nhds_unique (hd.mono_left d_left_subset_punctured) h₄
  linarith

theorem d_square_direction (v:OC) :
    Tendsto (dErrQuot 1 snSquare v) (𝓝[>] (0:ℝ)) (𝓝 (snL snThreeNodes 1 v)) ∧
    Tendsto (dQuot 1 snSquare v) (𝓝[>] (0:ℝ)) (𝓝 (dInterpMap snThreeNodes 1 v)) := by
  exact (d_exact_contact_direction (by norm_num) snSquare v (by rw [sn_square_best_error];norm_num)
      snThreeNodes sn_three_mono 1 (Or.inl rfl) d_square_contact d_square_sign).2

theorem d_square_direction_data (v:OC) (A B d:ℝ)
    (hd:snL snThreeNodes 1 v=d)
    (hdata:∀ i:Fin 3, (snLinear A B).eval (snThreeNodes i).val=v (snThreeNodes i)-snSign 1 i*d) :
    dInterpolant snThreeNodes 1 v=snLinear A B ∧
    Tendsto (dErrQuot 1 snSquare v) (𝓝[>] (0:ℝ)) (𝓝 d) ∧
    Tendsto (dQuot 1 snSquare v) (𝓝[>] (0:ℝ)) (𝓝 (dPolyMap (snLinear A B))) := by
  have hq:snLinear A B=dInterpolant snThreeNodes 1 v:=d_interp_unique snThreeNodes sn_three_mono 1
    (Or.inl rfl) v _ (sn_linear_degree _ _) (fun i=>by rw [dSamples,hd];exact hdata i)
  have h:=d_square_direction v
  rw [hd] at h
  rw [dInterpMap,←hq] at h
  exact ⟨hq.symm,h⟩

theorem d_cubic_example :
    snL snThreeNodes 1 (dPolyMap (X^3))=0 ∧
    dInterpolant snThreeNodes 1 (dPolyMap (X^3))=X ∧
    Tendsto (dErrQuot 1 snSquare (dPolyMap (X^3))) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (dQuot 1 snSquare (dPolyMap (X^3))) (𝓝[>] (0:ℝ)) (𝓝 (dPolyMap X)) := by
  have h:=d_square_direction_data (dPolyMap (X^3)) 0 1 0
    (by rw [sn_three_L];norm_num [dPolyMap,snThreeNodes,snThree])
    (by intro i;fin_cases i <;> norm_num [dPolyMap,snSign,snThreeNodes,snThree,sn_linear_eval])
  exact ⟨by rw [sn_three_L];norm_num [dPolyMap,snThreeNodes,snThree],by simpa [snLinear] using h⟩

theorem d_ex02_direction :
    snL snThreeNodes 1 (dPolyMap (X^4))=1/2 ∧
    dInterpolant snThreeNodes 1 (dPolyMap (X^4))=snHalf ∧
    Tendsto (dErrQuot 1 snSquare (dPolyMap (X^4))) (𝓝[>] (0:ℝ)) (𝓝 (1/2)) ∧
    Tendsto (dQuot 1 snSquare (dPolyMap (X^4))) (𝓝[>] (0:ℝ)) (𝓝 (dPolyMap snHalf)) := by
  have h:=d_square_direction_data (dPolyMap (X^4)) (1/2) 0 (1/2)
    (by rw [sn_three_L];norm_num [dPolyMap,snThreeNodes,snThree])
    (by intro i;fin_cases i <;> norm_num [dPolyMap,snSign,snThreeNodes,snThree,sn_linear_eval])
  exact ⟨by rw [sn_three_L];norm_num [dPolyMap,snThreeNodes,snThree],by simpa [snLinear,snHalf] using h⟩

/-- Math Workspace anchor: h-0dbdbc43aa6c3290
x² 与一次以下逼近沿 v=x⁴ 的 d_v=1/2、q_v=1/2；对整个 t≥0 精确最佳误差 (1+t)/2、最佳多项式常数 (1+t)/2。 -/
theorem d_quartic_exact (t:ℝ) (ht:0≤t) :
    best_error (-1) 1 1 (snSquare+t•dPolyMap (X^4))=(1+t)/2 ∧
    dBestPoly 1 (snSquare+t•dPolyMap (X^4))=C ((1+t)/2) := by
  let f:=snSquare+t•dPolyMap (X^4)
  let p:ℝ[X]:=C ((1+t)/2)
  have hp:p.natDegree≤1:=by simp [p]
  have hnorm:intervalError f p=(1+t)/2:=by
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (by positivity : 0≤(1+t)/2)).mpr
      intro x
      simp [f,p,snSquare,dPolyMap]
      have hx: x.val^2≤1:=by nlinarith [mul_nonneg (show 0≤1-x.val by linarith [x.property.2]) (show 0≤1+x.val by linarith [x.property.1])]
      have hx4:x.val^4≤1:=by nlinarith [mul_nonneg (show 0≤1-x.val^2 by linarith) (show 0≤1+x.val^2 by positivity)]
      have h₁:=mul_nonneg ht (pow_nonneg (sq_nonneg x.val) 2)
      have h₂:=mul_le_mul_of_nonneg_left hx4 ht
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg x.val],by nlinarith⟩
    · have h:=o_abs_le (oResidual f p) (snThreeNodes 2)
      change |f (snThreeNodes 2)-p.eval (snThreeNodes 2).val| ≤ intervalError f p at h
      norm_num [f,p,snSquare,dPolyMap,snThreeNodes,snThree] at h
      have hp':0≤(1+t)/2:=by positivity
      rw [show 1+t-(1+t)/2=(1+t)/2 by ring,abs_of_nonneg hp'] at h
      exact h
  have halt:HasPolynomialAlternation 1 f p:=by
    refine ⟨by change 0 < intervalError f p;rw [hnorm];positivity,snThreeNodes,sn_three_mono,1,Or.inl rfl,?_⟩
    intro i
    change f (snThreeNodes i)-p.eval (snThreeNodes i).val=snSign 1 i*intervalError f p
    rw [hnorm]
    fin_cases i <;> norm_num [f,p,snSquare,dPolyMap,snThreeNodes,snThree,snSign] <;> ring
  have hbest:IsBestPolynomial 1 f p:=⟨hp,fun q hq=>(polynomial_alternation_sufficient_unique f p hp halt q hq).1⟩
  exact ⟨(sn_best_eq hbest).symm.trans hnorm,d_best_eq (by norm_num) f p hbest⟩

/-- Math Workspace anchor: h-798c7c5d7264cc36
当任意连续 v 在 −1,0,1 处取 −3,1,5 时，误差方向 d_v=0，多项式方向 q_v=1+4x；不需 v 的可微性。 -/
theorem d_ex03 (v:OC) (h0:v (snThreeNodes 0)= -3) (h1:v (snThreeNodes 1)=1) (h2:v (snThreeNodes 2)=5) :
    snL snThreeNodes 1 v=0 ∧ dInterpolant snThreeNodes 1 v=snLinear 1 4 ∧
    Tendsto (dErrQuot 1 snSquare v) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (dQuot 1 snSquare v) (𝓝[>] (0:ℝ)) (𝓝 (dPolyMap (snLinear 1 4))) := by
  have hL:snL snThreeNodes 1 v=0:=by rw [sn_three_L,h0,h1,h2];norm_num
  refine ⟨hL,d_square_direction_data v 1 4 0 hL ?_⟩
  intro i
  fin_cases i <;> norm_num [sn_linear_eval,snSign,snThreeNodes,snThree] at * <;> symm <;> assumption

def dFlatDir : OC := dPolyMap (X*(1-X^2))

theorem d_flat_data (i:Fin 3) : dFlatDir (snThreeNodes i)=0 := by
  fin_cases i <;> norm_num [dFlatDir,dPolyMap,snThreeNodes,snThree]

theorem d_flat_L : snL snThreeNodes 1 dFlatDir=0 := by
  rw [sn_three_L,d_flat_data,d_flat_data,d_flat_data];norm_num

/-- Math Workspace anchor: h-c2880bc506c31091
v=x(1−x²)，真实最佳误差右导数0；对每个 |t|≤1，0≤E_1(x²+t v)−1/2≤t²/4。只主张上界，不主张二次系数等于1/4。 -/
theorem d_ex04 :
    Tendsto (dErrQuot 1 snSquare dFlatDir) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    (∀ t:ℝ, |t|≤1 → 0≤best_error (-1) 1 1 (snSquare+t•dFlatDir)-1/2 ∧
      best_error (-1) 1 1 (snSquare+t•dFlatDir)-1/2≤t^2/4) := by
  refine ⟨by simpa [d_flat_L] using (d_square_direction dFlatDir).1,?_⟩
  intro t ht
  have hl:=sn_L_lower snThreeNodes sn_three_mono 1 (Or.inl rfl) (snSquare+t•dFlatDir)
  rw [map_add,map_smul,d_flat_L,smul_zero,add_zero,sn_square_L,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at hl
  refine ⟨by linarith,?_⟩
  have hcandidate:=d_error_le (n:=1) (snSquare+t•dFlatDir) (dPolyMap snHalf)
    (mem_poly_space.mpr ⟨snHalf,by simp [snHalf],rfl⟩)
  have hnorm:‖snSquare+t•dFlatDir-dPolyMap snHalf‖≤1/2+t^2/4:=by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    simp [snSquare,dFlatDir,dPolyMap,snHalf]
    have hx2:x.val^2≤1:=by nlinarith [mul_nonneg (show 0≤1-x.val by linarith [x.property.2]) (show 0≤1+x.val by linarith [x.property.1])]
    have hxabs:|x.val|≤1:=abs_le.mpr x.property
    have htx:|t*x.val|≤|t|:=by rw [abs_mul];exact (mul_le_mul_of_nonneg_left hxabs (abs_nonneg t)).trans_eq (mul_one _)
    have hup:=mul_le_mul_of_nonneg_right ((le_abs_self (t*x.val)).trans (htx.trans ht)) (show 0≤1-x.val^2 by linarith)
    have hdown:=mul_le_mul_of_nonneg_right (neg_abs_le (t*x.val)) (show 0≤1-x.val^2 by linarith)
    rw [abs_mul] at hdown
    have hdn2:-(|t| * |x.val|)≤-(|t| * |x.val|)*(1-x.val^2):=by
      have hh:=mul_le_mul_of_nonpos_left (show 1-x.val^2≤1 by nlinarith) (neg_nonpos.mpr (mul_nonneg (abs_nonneg t) (abs_nonneg x.val)))
      simpa only [mul_one] using hh
    have hsq:=sq_nonneg (|x.val|-|t|/2)
    have hsq':x.val^2-|t| * |x.val|≥ -(t^2/4):=by nlinarith [sq_abs x.val,sq_abs t]
    exact abs_le.mpr ⟨by nlinarith only [hdown,hdn2,hsq'],by nlinarith only [hup,sq_nonneg t]⟩
  linarith

end Examples
end
end MathLibrary.ApproximationTheory.DirectionalBestApproximation
