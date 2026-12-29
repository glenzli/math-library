import MathLibrary.ApproximationTheory.StrongUnicity

namespace MathLibrary.ApproximationTheory.OptimalStrongUnicity
open Polynomial Set Filter ContinuousMap Topology
open scoped Polynomial BigOperators Topology
noncomputable section

abbrev OInterval (a b:ℝ) := Icc a b
abbrev OFun (a b:ℝ) := C(OInterval a b,ℝ)

section Direction
variable {X:Type*} [TopologicalSpace X] [CompactSpace X]

def oContact (r:C(X,ℝ)) : Set X := {x | |r x|=‖r‖}
def oSign (r:C(X,ℝ)) (x:X) : ℝ := r x/‖r‖
def oSupport (r v:C(X,ℝ)) : ℝ := sSup ((fun x=>oSign r x*v x) '' oContact r)

theorem o_abs_le (r:C(X,ℝ)) (x:X) : |r x|≤‖r‖ := by
  simpa [Real.norm_eq_abs] using r.norm_coe_le_norm x

theorem o_contact_closed (r:C(X,ℝ)) : IsClosed (oContact r) :=
  isClosed_eq r.continuous.abs continuous_const

theorem o_contact_compact (r:C(X,ℝ)) : IsCompact (oContact r) :=
  (o_contact_closed r).isCompact

theorem o_contact_nonempty [Nonempty X] (r:C(X,ℝ)) : (oContact r).Nonempty := by
  obtain ⟨x,_,hx⟩:=isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (Set.univ:Set X).Nonempty)
    r.continuous.abs.continuousOn
  refine ⟨x,le_antisymm (o_abs_le r x) ?_⟩
  exact (ContinuousMap.norm_le _ (abs_nonneg _)).2 (fun y=>by simpa [Real.norm_eq_abs] using hx (Set.mem_univ y))

theorem o_sign_abs (r:C(X,ℝ)) (hE:0<‖r‖) {x:X} (hx:x∈oContact r) : |oSign r x|=1 := by
  rw [oSign,abs_div,abs_of_pos hE,show |r x|=‖r‖ from hx,div_self hE.ne']

theorem o_sign_cases (r:C(X,ℝ)) (hE:0<‖r‖) {x:X} (hx:x∈oContact r) :
    oSign r x=1 ∨ oSign r x= -1 := by
  have h:=o_sign_abs r hE hx
  exact (abs_eq (by norm_num : (0:ℝ)≤1)).mp h

theorem o_sign_mul_r (r:C(X,ℝ)) (hE:0<‖r‖) {x:X} (hx:x∈oContact r) :
    oSign r x*r x=‖r‖ := by
  unfold oSign
  have hh : r x^2=‖r‖^2 := by nlinarith [sq_abs (r x),show |r x|=‖r‖ from hx]
  field_simp
  nlinarith

theorem o_support_cont_on (r v:C(X,ℝ)) : Continuous (fun x=>oSign r x*v x) := by
  unfold oSign
  fun_prop

theorem o_support_bounded [Nonempty X] (r v:C(X,ℝ)) (hE:0<‖r‖) :
    BddAbove ((fun x=>oSign r x*v x) '' oContact r) := by
  refine ⟨‖v‖,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  calc
    oSign r x*v x≤|oSign r x*v x| := le_abs_self _
    _ = |v x| := by rw [abs_mul,o_sign_abs r hE hx,one_mul]
    _ ≤ ‖v‖ := o_abs_le v x

theorem o_support_attains [Nonempty X] (r v:C(X,ℝ)) (hE:0<‖r‖) :
    ∃ x∈oContact r,oSign r x*v x=oSupport r v := by
  obtain ⟨x,hx,hmax⟩:=(o_contact_compact r).exists_isMaxOn (o_contact_nonempty r)
    (o_support_cont_on r v).continuousOn
  refine ⟨x,hx,le_antisymm (le_csSup (o_support_bounded r v hE) ⟨x,hx,rfl⟩) ?_⟩
  apply csSup_le (show ((fun x=>oSign r x*v x) '' oContact r).Nonempty from ⟨_,⟨x,hx,rfl⟩⟩)
  rintro _ ⟨y,hy,rfl⟩
  exact hmax hy

theorem o_support_ge [Nonempty X] (r v:C(X,ℝ)) (hE:0<‖r‖) {x:X} (hx:x∈oContact r) :
    oSign r x*v x≤oSupport r v := le_csSup (o_support_bounded r v hE) ⟨x,hx,rfl⟩

theorem o_support_le [Nonempty X] (r v:C(X,ℝ)) (hE:0<‖r‖) (c:ℝ)
    (h:∀ x∈oContact r,oSign r x*v x≤c) : oSupport r v≤c := by
  obtain ⟨x,hx,he⟩:=o_support_attains r v hE
  rw [←he]
  exact h x hx

theorem o_support_lower [Nonempty X] (r v:C(X,ℝ)) (hE:0<‖r‖) (t:ℝ) (_ht:0≤t) :
    ‖r‖+t*oSupport r v≤‖r+t•v‖ := by
  obtain ⟨x,hx,he⟩:=o_support_attains r v hE
  have h : oSign r x*(r x+t*v x)≤|r x+t*v x| := by
    rcases o_sign_cases r hE hx with h|h
    · simpa [h] using le_abs_self (r x+t*v x)
    · simpa [h] using neg_le_abs (r x+t*v x)
  have hn:=o_abs_le (r+t•v) x
  change |r x+t*v x|≤‖r+t•v‖ at hn
  rw [mul_add,show oSign r x*(t*v x)=t*(oSign r x*v x) by ring,o_sign_mul_r r hE hx,he] at h
  exact h.trans hn

theorem o_support_upper_eventual [Nonempty X] (r v:C(X,ℝ)) (hE:0<‖r‖) (c:ℝ)
    (hc:oSupport r v<c) : ∃ δ>0,∀ t:ℝ,0<t→t<δ→‖r+t•v‖≤‖r‖+t*c := by
  let E:=‖r‖
  let V:=‖v‖
  let g (x:X):=max (E^2-(r x)^2) (E*c-r x*v x)
  have hg (x:X):0<g x := by
    by_cases hx:x∈oContact r
    · have h:=o_support_ge r v hE hx
      have h' : r x*v x<E*c := by
        have hmul := mul_lt_mul_of_pos_left (h.trans_lt hc) hE
        unfold oSign at hmul
        change ‖r‖*(r x/‖r‖*v x)<_ at hmul
        rw [show ‖r‖*(r x/‖r‖*v x)=r x*v x by field_simp] at hmul
        exact hmul
      exact (sub_pos.mpr h').trans_le (le_max_right _ _)
    · have hlt:|r x|<E:=lt_of_le_of_ne (o_abs_le r x) hx
      have hp:(r x)^2<E^2:=by nlinarith [sq_abs (r x),abs_nonneg (r x)]
      exact (sub_pos.mpr hp).trans_le (le_max_left _ _)
  obtain ⟨x,_,hmin⟩:=isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ:Set X).Nonempty)
    (f:=g) (by apply Continuous.continuousOn;unfold g;fun_prop)
  let d:=g x
  have hd:0<d:=hg x
  have hdl (y:X):d≤g y:=hmin (Set.mem_univ y)
  let C₀:=2*(E*|c|+E*V)+V^2+1
  have hC₀:0<C₀:=by unfold C₀ E V;positivity
  let δ:=min 1 (min (d/(2*C₀)) (E/(2*(|c|+1))))
  have hδ:0<δ:=lt_min (by norm_num) (lt_min (div_pos hd (by positivity)) (div_pos hE (by positivity)))
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ
  have ht1:t≤1:=htδ.le.trans (min_le_left _ _)
  have htd:t≤d/(2*C₀):=htδ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htE:t≤E/(2*(|c|+1)):=htδ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have htC:t*C₀≤d/2:=by
    have h:= (le_div_iff₀ (show 0<2*C₀ by positivity)).mp htd
    linarith
  have htEc:t*(|c|+1)≤E/2:=by
    have h:= (le_div_iff₀ (show 0<2*(|c|+1) by positivity)).mp htE
    linarith
  have htAbs:t*|c|≤E/2:=by nlinarith
  have htc:t*c≥-(t*|c|):=by nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le c) ht.le]
  have hpos:0<E+t*c:=by linarith
  apply (ContinuousMap.norm_le _ hpos.le).mpr
  intro y
  change |r y+t*v y|≤E+t*c
  have hr:=o_abs_le r y
  have hv:=o_abs_le v y
  have hrsq:(r y)^2≤E^2:=by nlinarith [sq_abs (r y),abs_nonneg (r y)]
  have hvsq:(v y)^2≤V^2:=by nlinarith [sq_abs (v y),abs_nonneg (v y)]
  have hprod:r y*v y≤E*V:=by
    exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul hr hv (abs_nonneg _) (norm_nonneg _))
  have hEc:E*c≥-(E*|c|):=by nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le c) (show 0≤E from norm_nonneg _)]
  have htcross:2*t*(E*c-r y*v y)≥ -2*t*(E*|c|+E*V):=by
    have h:=mul_le_mul_of_nonneg_left (show -(E*|c|+E*V)≤E*c-r y*v y by linarith) (show 0≤2*t by positivity)
    nlinarith
  have htVsq:t^2*(v y)^2≤t*V^2:=by
    exact (mul_le_mul_of_nonneg_left hvsq (sq_nonneg t)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg V))
  have hCdom:2*(E*|c|+E*V)+V^2≤C₀:=by unfold C₀;linarith
  have hcase:=hdl y
  change d≤max (E^2-(r y)^2) (E*c-r y*v y) at hcase
  have hsq:(r y+t*v y)^2≤(E+t*c)^2 := by
    rcases le_max_iff.mp hcase with hslack|hcross
    · have hbig:=mul_le_mul_of_nonneg_left hCdom ht.le
      nlinarith only [hslack,htcross,htVsq,hbig,htC,hd.le,sq_nonneg (t*c)]
    · have hbig: V^2≤C₀:=by
        have hh : 0≤2*(E*|c|+E*V) := by unfold E V;positivity
        unfold C₀
        linarith
      have htv:t*V^2≤d/2:=(mul_le_mul_of_nonneg_left hbig ht.le).trans htC
      have htvv:t^2*(v y)^2≤t*(d/2):=by
        calc
          _≤t^2*V^2:=mul_le_mul_of_nonneg_left hvsq (sq_nonneg t)
          _=t*(t*V^2):=by ring
          _≤_:=mul_le_mul_of_nonneg_left htv ht.le
      have hh:=mul_le_mul_of_nonneg_left hcross (show 0≤2*t by positivity)
      nlinarith only [hh,hrsq,htvv,sq_nonneg (t*c),mul_nonneg ht.le hd.le]
  have habs:=sq_abs (r y+t*v y)
  nlinarith only [habs,hsq,abs_nonneg (r y+t*v y),hpos]

/-- Math Workspace anchor: h-73159a7f48d411bc
任意真实非空紧空间上的连续实函数 r,v（特别是闭区间），E=‖r‖∞>0，绝对峰值集 A={|r|=E} 紧非空、符号 σ=r/E 为±1，真实 sup 范数右方向差商极限恰为 max_A σv。 -/
theorem o_direction [Nonempty X] (r v:C(X,ℝ)) (hE:0<‖r‖) :
    Tendsto (fun t:ℝ=>(‖r+t•v‖-‖r‖)/t) (𝓝[>] (0:ℝ)) (𝓝 (oSupport r v)) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp:0<t:=ht
    apply lt_of_lt_of_le hc
    exact (le_div_iff₀ hp).2 (by linarith [o_support_lower r v hE t hp.le])
  · intro c hc
    let m:=(c+oSupport r v)/2
    have hm:oSupport r v<m:=by unfold m;linarith
    obtain ⟨δ,hδ,hup⟩:=o_support_upper_eventual r v hE m hm
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with t ht htδ
    have hp:0<t:=ht
    have h:(‖r+t•v‖-‖r‖)/t≤m:=(div_le_iff₀ hp).2 (by linarith [hup t hp htδ])
    exact h.trans_lt (by unfold m;linarith)

theorem o_support_smul [Nonempty X] (r v:C(X,ℝ)) (hE:0<‖r‖) (t:ℝ) (ht:0≤t) :
    oSupport r (t•v)=t*oSupport r v := by
  apply le_antisymm
  · apply o_support_le r (t•v) hE
    intro x hx
    change oSign r x*(t*v x)≤_
    rw [show oSign r x*(t*v x)=t*(oSign r x*v x) by ring]
    exact mul_le_mul_of_nonneg_left (o_support_ge r v hE hx) ht
  · obtain ⟨x,hx,he⟩:=o_support_attains r v hE
    have h:=o_support_ge r (t•v) hE hx
    change oSign r x*(t*v x)≤_ at h
    rwa [show oSign r x*(t*v x)=t*(oSign r x*v x) by ring,he] at h

theorem o_support_lip_one [Nonempty X] (r v w:C(X,ℝ)) (hE:0<‖r‖) :
    oSupport r v-oSupport r w≤‖v-w‖ := by
  obtain ⟨x,hx,he⟩:=o_support_attains r v hE
  have h:=o_support_ge r w hE hx
  have hnorm:=o_abs_le (v-w) x
  change |v x-w x|≤‖v-w‖ at hnorm
  have hb:oSign r x*(v x-w x)≤‖v-w‖ := by
    exact (le_abs_self _).trans (by rw [abs_mul,o_sign_abs r hE hx,one_mul];exact hnorm)
  linarith [mul_sub (oSign r x) (v x) (w x)]

theorem o_support_lipschitz [Nonempty X] (r:C(X,ℝ)) (hE:0<‖r‖) :
    LipschitzWith 1 (oSupport r) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul,abs_le]
  exact ⟨by linarith [o_support_lip_one r w v hE,norm_sub_rev v w],o_support_lip_one r v w hE⟩

end Direction

section Optimal
variable {a b:ℝ}

abbrev OP (a b:ℝ) (n:ℕ) := poly_space a b n
def oResidual (f:OFun a b) (p:ℝ[X]) : OFun a b := f-p.toContinuousMapOn (Icc a b)
def oB (r q:OFun a b) : ℝ := oSupport r (-q)
def oStrongR (r:OFun a b) (n:ℕ) (c:ℝ) : Prop :=
  ∀ q∈OP a b n,‖r‖+c*‖q‖≤‖r-q‖

theorem o_finite (a b:ℝ) (n:ℕ) : FiniteDimensional ℝ (OP a b n) := by
  letI : FiniteDimensional ℝ (degreeLE ℝ n) := by
    rw [degreeLE_eq_span_X_pow]
    exact FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
  unfold OP poly_space
  infer_instance

theorem o_mem_one (a b:ℝ) (n:ℕ) : (1:OFun a b)∈OP a b n := by
  apply mem_poly_space.mpr
  exact ⟨1,by simp,by ext x;simp⟩

theorem o_resStrong_iff (f:OFun a b) (p:ℝ[X]) (n:ℕ) (hp:IsBestPolynomial n f p) (c:ℝ) :
    snStrong n f p c ↔ oStrongR (oResidual f p) n c := by
  unfold oStrongR
  rw [show ‖oResidual f p‖=best_error a b n f from sn_best_eq hp]
  constructor
  · intro h q hq
    obtain ⟨u,hu,rfl⟩:=mem_poly_space.mp hq
    have hh:=h (p+u) ((natDegree_add_le _ _).trans (max_le hp.1 hu))
    rw [show p+u-p=u by ring,snNorm,intervalError,sn_poly_add_map,sub_add_eq_sub_sub] at hh
    exact hh
  · intro h q hq
    have hh:=h ((q-p).toContinuousMapOn (Icc a b)) (mem_poly_space.mpr ⟨q-p,sn_difference_degree q p hq hp.1,rfl⟩)
    rw [sn_poly_sub_map,show oResidual f p-(q.toContinuousMapOn (Icc a b)-p.toContinuousMapOn (Icc a b))=f-q.toContinuousMapOn (Icc a b) by unfold oResidual;abel] at hh
    simpa [snNorm,sn_poly_sub_map,intervalError] using hh

variable [Nonempty (OInterval a b)]

theorem o_B_smul (r q:OFun a b) (hE:0<‖r‖) (t:ℝ) (ht:0≤t) :
    oB r (t•q)=t*oB r q := by
  unfold oB
  rw [←smul_neg,o_support_smul r (-q) hE t ht]

theorem o_B_cont (r:OFun a b) (hE:0<‖r‖) : Continuous (oB r) :=
  ((o_support_lipschitz r hE).continuous.comp continuous_neg)

theorem o_B_residual_lower (r q:OFun a b) (hE:0<‖r‖) : ‖r‖+oB r q≤‖r-q‖ := by
  simpa [oB,sub_eq_add_neg] using o_support_lower r (-q) hE 1 (by norm_num)

theorem o_B_ge_strong (r:OFun a b) (n:ℕ) (hE:0<‖r‖) (c:ℝ)
    (hc:oStrongR r n c) (q:OFun a b) (hq:q∈OP a b n) :
    c*‖q‖≤oB r q := by
  apply ge_of_tendsto (f:=fun t:ℝ=>(‖r+t•(-q)‖-‖r‖)/t) (o_direction r (-q) hE)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp:0<t:=ht
  have h:=hc (t•q) ((OP a b n).smul_mem t hq)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at h
  apply (le_div_iff₀ hp).2
  rw [smul_neg,←sub_eq_add_neg]
  nlinarith only [h]

theorem o_optimal_residual (r:OFun a b) (n:ℕ) (hE:0<‖r‖)
    (c₀:ℝ) (hc₀:0<c₀) (hS:oStrongR r n c₀) :
    ∃ c>0,
      IsLeast {s:ℝ|∃ q:OFun a b,q∈OP a b n ∧ ‖q‖=1 ∧ s=oB r q} c ∧
      IsGreatest {s:ℝ|oStrongR r n s} c ∧
      IsGreatest {s:ℝ|∃ q:OFun a b,q∈OP a b n ∧ oB r q≤1 ∧ s=‖q‖} c⁻¹ := by
  let P := OP a b n
  letI : FiniteDimensional ℝ P:=o_finite a b n
  let v₁:P:=⟨1,o_mem_one a b n⟩
  have hv₁:‖v₁‖=1:=by change ‖(1:OFun a b)‖=1; simp
  have hcont:Continuous (fun q:P=>oB r (q:OFun a b)):=(o_B_cont r hE).comp continuous_subtype_val
  obtain ⟨v,hv,hmin⟩:=(isCompact_sphere (0:P) 1).exists_isMinOn
    ⟨v₁,by simpa [Metric.mem_sphere,dist_zero_right] using hv₁⟩ hcont.continuousOn
  have hv':‖(v:OFun a b)‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hv
  let c:=oB r (v:OFun a b)
  have hc:0<c:=by
    have h:=o_B_ge_strong r n hE c₀ hS v v.property
    rw [hv',mul_one] at h
    exact hc₀.trans_le h
  have hunit (q:OFun a b) (hq:q∈P) (hqn:‖q‖=1) : c≤oB r q := by
    let u:P:=⟨q,hq⟩
    have hu:u∈Metric.sphere (0:P) 1:=by simpa [Metric.mem_sphere,dist_zero_right,u] using hqn
    exact hmin hu
  have hbound (q:OFun a b) (hq:q∈P) : c*‖q‖≤oB r q := by
    by_cases hz:q=0
    · subst q
      have h:=o_B_ge_strong r n hE c₀ hS 0 (P.zero_mem)
      simpa using h
    · have hqpos:0<‖q‖:=norm_pos_iff.mpr hz
      let u:OFun a b:=‖q‖⁻¹ • q
      have hu:u∈P:=P.smul_mem _ hq
      have hun:‖u‖=1:=by
        unfold u
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hqpos),inv_mul_cancel₀ hqpos.ne']
      have hh:=hunit u hu hun
      rw [show u=‖q‖⁻¹ • q from rfl,o_B_smul r q hE _ (inv_nonneg.mpr hqpos.le),←div_eq_inv_mul] at hh
      exact (le_div_iff₀ hqpos).mp hh
  refine ⟨c,hc,⟨⟨v,v.property,hv',rfl⟩,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro s ⟨q,hq,hqn,rfl⟩
    exact hunit q hq hqn
  · intro q hq
    exact (add_le_add_right (hbound q hq) _).trans (o_B_residual_lower r q hE)
  · intro s hs
    have h:=o_B_ge_strong r n hE s hs v v.property
    simpa [hv',c] using h
  · refine ⟨c⁻¹ • (v:OFun a b),P.smul_mem _ v.property,?_,?_⟩
    · rw [o_B_smul r _ hE _ (inv_nonneg.mpr hc.le),←show c=oB r (v:OFun a b) from rfl,inv_mul_cancel₀ hc.ne']
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),hv',mul_one]
  · rintro s ⟨q,hq,hb,rfl⟩
    have hh: c*‖q‖≤1:=(hbound q hq).trans hb
    rw [←one_div]
    exact (le_div_iff₀ hc).2 (by linarith)

/-- Math Workspace anchor: h-466b56da51b05365
实际最佳多项式残差 E>0 时，最优强唯一常数 c_f>0 是单位多项式球面 B(q)=max_A(−σq) 的最小值，且倒数是全接触约束体 B(q)≤1 的最大均匀范数；E=0 时最优常数恰为1。 -/
theorem o_optimal_best (n:ℕ) (f:OFun a b) (p:ℝ[X]) (hab:a<b)
    (hp:IsBestPolynomial n f p) (hE:0 < intervalError f p) :
    ∃ c>0,
      IsLeast {s:ℝ|∃ q:OFun a b,q∈OP a b n ∧ ‖q‖=1 ∧ s=oB (oResidual f p) q} c ∧
      IsGreatest {s:ℝ|snStrong n f p s} c ∧
      IsGreatest {s:ℝ|∃ q:OFun a b,q∈OP a b n ∧ oB (oResidual f p) q≤1 ∧ s=‖q‖} c⁻¹ := by
  obtain ⟨c₀,hc₀,h₀⟩:=sn_strong_exists hab n f p hp
  obtain ⟨c,hc,hmin,hmax,hrecip⟩:=o_optimal_residual (oResidual f p) n hE c₀ hc₀ ((o_resStrong_iff f p n hp c₀).mp h₀)
  refine ⟨c,hc,hmin,⟨(o_resStrong_iff f p n hp c).mpr hmax.1,?_⟩,hrecip⟩
  intro z hz
  exact hmax.2 ((o_resStrong_iff f p n hp z).mp hz)

theorem o_optimal_exact (n:ℕ) (f:OFun a b) (p:ℝ[X]) (hp:IsBestPolynomial n f p)
    (hE:best_error a b n f=0) : IsGreatest {s:ℝ|snStrong n f p s} 1 := by
  refine ⟨sn_exact_target_strong f p hp hE,?_⟩
  intro s hs
  have hh: oStrongR (oResidual f p) n s:=(o_resStrong_iff f p n hp s).mp hs
  have hz:oResidual f p=0:=norm_eq_zero.mp (by rwa [←sn_best_eq hp] at hE)
  have h:=hh 1 (o_mem_one a b n)
  simpa [hz] using h

omit [Nonempty (OInterval a b)] in
/-- Math Workspace anchor: h-f240b69f2bccbaaf
对于真实最佳 f 多项式、g 上距最优误差至多η的候选，‖p−p*(f)‖∞≤(2δ+η)/c_f。 -/
theorem o_inexact_sensitivity (n:ℕ) (f g:OFun a b) (pstar p:ℝ[X]) (hpstar:IsBestPolynomial n f pstar)
    (hp:p.natDegree≤n) (c δ η:ℝ) (hc:0<c) (hs:snStrong n f pstar c)
    (hd:‖f-g‖≤δ) (he:intervalError g p≤best_error a b n g+η) :
    snNorm (a:=a) (b:=b) (p-pstar)≤(2*δ+η)/c := by
  have h₁:intervalError f p≤‖f-g‖+intervalError g p:=by
    unfold intervalError
    rw [show f-p.toContinuousMapOn (Icc a b)=f-g+(g-p.toContinuousMapOn (Icc a b)) by abel]
    exact norm_add_le _ _
  have h₂:best_error a b n g≤‖g-f‖+best_error a b n f:=by
    have hmin:=best_error_glb a b n g
    have hh:=hmin.1 ⟨⟨pstar.toContinuousMapOn (Icc a b),mem_poly_space.mpr ⟨pstar,hpstar.1,rfl⟩⟩,rfl⟩
    change best_error a b n g≤ intervalError g pstar at hh
    apply hh.trans
    rw [←sn_best_eq hpstar]
    unfold intervalError
    rw [show g-pstar.toContinuousMapOn (Icc a b)=g-f+(f-pstar.toContinuousMapOn (Icc a b)) by abel]
    exact norm_add_le _ _
  rw [norm_sub_rev g f] at h₂
  have h:=hs p hp
  apply (le_div_iff₀ hc).2
  nlinarith only [h,h₁,h₂,he,hd]

end Optimal


section Simplex
variable {n:ℕ} {a b:ℝ}

def oVertex (v:Fin (n+2)→ℝ) (σ:ℝ) (i:Fin (n+2)) : ℝ[X] :=
  Lagrange.interpolate (Finset.univ.erase i) v (fun j=>-snSign σ j)

theorem o_vertex_degree (v:Fin (n+2)→ℝ) (hv:Function.Injective v) (σ:ℝ) (i:Fin (n+2)) :
    (oVertex v σ i).natDegree≤n := by
  rw [natDegree_le_iff_degree_le]
  have h:=Lagrange.degree_interpolate_le (s:=Finset.univ.erase i) (fun j=>-snSign σ j) hv.injOn
  simpa [oVertex,Finset.card_erase_of_mem (Finset.mem_univ i)] using h

theorem o_vertex_eval (v:Fin (n+2)→ℝ) (hv:Function.Injective v) (σ:ℝ)
    (i j:Fin (n+2)) (hij:j≠i) : (oVertex v σ i).eval (v j)= -snSign σ j := by
  exact Lagrange.eval_interpolate_at_node _ hv.injOn (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩)

theorem o_vertex_other (v:Fin (n+2)→ℝ) (hv:Function.Injective v) (σ:ℝ) (hσ:σ=1∨σ= -1)
    (i j:Fin (n+2)) (hij:j≠i) : snV v σ (oVertex v σ i) j=1 := by
  unfold snV
  rw [o_vertex_eval v hv σ i j hij,neg_mul_neg,←pow_two,sn_sign_sq σ hσ]

theorem o_vertex_coord (v:Fin (n+2)→ℝ) (hv:StrictMono v) (σ:ℝ) (hσ:σ=1∨σ= -1)
    (i j:Fin (n+2)) : snV v σ (oVertex v σ i) j=1-(if i=j then (snWeight v j)⁻¹ else 0) := by
  by_cases hij:i=j
  · subst i
    have hh:=sn_weighted_V_zero v hv σ (oVertex v σ j) (o_vertex_degree v hv.injective σ j)
    have he:=Finset.sum_erase_add Finset.univ (fun k=>snWeight v k*snV v σ (oVertex v σ j) k) (Finset.mem_univ j)
    rw [hh] at he
    have hsum : ∑ k∈Finset.univ.erase j,snWeight v k*snV v σ (oVertex v σ j) k=1-snWeight v j := by
      rw [←sn_weight_erase_sum v hv.injective j]
      exact Finset.sum_congr rfl fun k hk=>by rw [o_vertex_other v hv.injective σ hσ j k (Finset.mem_erase.mp hk).1,mul_one]
    rw [hsum] at he
    rw [if_pos rfl]
    have hw:0<snWeight v j:=sn_weight_pos v hv.injective j
    apply (mul_left_cancel₀ hw.ne')
    rw [mul_sub,mul_one,mul_inv_cancel₀ hw.ne']
    linarith
  · rw [if_neg hij,sub_zero]
    exact o_vertex_other v hv.injective σ hσ i j (Ne.symm hij)

theorem o_vertex_feasible (v:Fin (n+2)→ℝ) (hv:StrictMono v) (σ:ℝ) (hσ:σ=1∨σ= -1) (i j:Fin (n+2)) :
    snV v σ (oVertex v σ i) j≤1 := by
  rw [o_vertex_coord v hv σ hσ]
  apply sub_le_self
  split_ifs
  · exact inv_nonneg.mpr (sn_weight_pos v hv.injective j).le
  · rfl

def oLambda (v:Fin (n+2)→ℝ) (σ:ℝ) (p:ℝ[X]) (i:Fin (n+2)) : ℝ :=
  snWeight v i*(1-snV v σ p i)

theorem o_lambda_sum (v:Fin (n+2)→ℝ) (hv:StrictMono v) (σ:ℝ) (p:ℝ[X]) (hp:p.natDegree≤n) :
    ∑ i,oLambda v σ p i=1 := by
  simp only [oLambda,mul_sub,mul_one,Finset.sum_sub_distrib,sn_weight_sum v hv.injective,sn_weighted_V_zero v hv σ p hp,sub_zero]

theorem o_lambda_nonneg (v:Fin (n+2)→ℝ) (hv:StrictMono v) (σ:ℝ) (p:ℝ[X])
    (h:∀ i,snV v σ p i≤1) (i:Fin (n+2)) : 0≤oLambda v σ p i :=
  mul_nonneg (sn_weight_pos v hv.injective i).le (sub_nonneg.mpr (h i))

def oCombo (v:Fin (n+2)→ℝ) (σ:ℝ) (w:Fin (n+2)→ℝ) : ℝ[X] :=
  ∑ i,w i • oVertex v σ i

theorem o_combo_degree (v:Fin (n+2)→ℝ) (hv:Function.Injective v) (σ:ℝ) (w:Fin (n+2)→ℝ) :
    (oCombo v σ w).natDegree≤n := by
  unfold oCombo
  exact natDegree_sum_le_of_forall_le _ _ (fun i _=>(natDegree_smul_le _ _).trans (o_vertex_degree v hv σ i))

theorem o_combo_coord (v:Fin (n+2)→ℝ) (hv:StrictMono v) (σ:ℝ) (hσ:σ=1∨σ= -1)
    (w:Fin (n+2)→ℝ) (hw:∑ i,w i=1) (j:Fin (n+2)) :
    snV v σ (oCombo v σ w) j=1-w j*(snWeight v j)⁻¹ := by
  have he : snV v σ (oCombo v σ w) j=∑ i,w i*snV v σ (oVertex v σ i) j := by
    unfold snV oCombo
    rw [eval_finset_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_smul,smul_eq_mul]
    ring
  rw [he]
  simp_rw [o_vertex_coord v hv σ hσ,mul_sub,mul_one,Finset.sum_sub_distrib,hw]
  congr 1
  rw [Finset.sum_eq_single j (fun i _ hij=>by rw [if_neg hij,mul_zero]) (by simp),if_pos rfl]

theorem o_poly_eq_nodes (v:Fin (n+2)→ℝ) (hv:Function.Injective v) (p q:ℝ[X])
    (hp:p.natDegree≤n) (hq:q.natDegree≤n) (he:∀ i,p.eval (v i)=q.eval (v i)) : p=q := by
  have hp' : p.degree < (Finset.univ:Finset (Fin (n+2))).card := by rw [Finset.card_univ,Fintype.card_fin];exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast (show n<n+2 by omega))
  have hq' : q.degree < (Finset.univ:Finset (Fin (n+2))).card := by rw [Finset.card_univ,Fintype.card_fin];exact (degree_le_of_natDegree_le hq).trans_lt (by exact_mod_cast (show n<n+2 by omega))
  rw [Lagrange.eq_interpolate (s:=Finset.univ) hv.injOn hp',Lagrange.eq_interpolate (s:=Finset.univ) hv.injOn hq']
  exact Lagrange.interpolate_eq_of_values_eq_on _ _ (fun i _=>he i)

theorem o_combo_recover (v:Fin (n+2)→ℝ) (hv:StrictMono v) (σ:ℝ) (hσ:σ=1∨σ= -1)
    (p:ℝ[X]) (hp:p.natDegree≤n) : p=oCombo v σ (oLambda v σ p) := by
  apply o_poly_eq_nodes v hv.injective p _ hp (o_combo_degree v hv.injective σ _)
  intro j
  have h:=o_combo_coord v hv σ hσ (oLambda v σ p) (o_lambda_sum v hv σ p hp) j
  unfold oLambda at h
  have hw:0<snWeight v j:=sn_weight_pos v hv.injective j
  rw [show snWeight v j*(1-snV v σ p j)*(snWeight v j)⁻¹=1-snV v σ p j by field_simp,sub_sub_cancel] at h
  unfold snV at h
  have hs: -snSign σ j≠0:=by have h:=sn_sign_sq σ hσ j;intro hh;nlinarith
  exact (mul_left_cancel₀ hs h).symm

theorem o_simplex_hull (v:Fin (n+2)→ℝ) (hv:StrictMono v) (σ:ℝ) (hσ:σ=1∨σ= -1) :
    {p:ℝ[X]|p.natDegree≤n ∧ ∀ j,snV v σ p j≤1}=convexHull ℝ (Set.range (oVertex v σ)) := by
  apply le_antisymm
  · rintro p ⟨hp,h⟩
    apply mem_convexHull_of_exists_fintype (s:=Set.range (oVertex v σ)) (oLambda v σ p) (oVertex v σ)
      (o_lambda_nonneg v hv σ p h) (o_lambda_sum v hv σ p hp) (fun i=>⟨i,rfl⟩)
    exact (o_combo_recover v hv σ hσ p hp).symm
  · apply convexHull_min
    · rintro p ⟨i,rfl⟩
      exact ⟨o_vertex_degree v hv.injective σ i,o_vertex_feasible v hv σ hσ i⟩
    · intro p hp q hq s t hs ht hst
      obtain ⟨hp',hpv⟩:=hp
      obtain ⟨hq',hqv⟩:=hq
      refine ⟨(natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans hp') ((natDegree_smul_le _ _).trans hq')),?_⟩
      intro j
      have hlin : snV v σ (s•p+t•q) j=s*snV v σ p j+t*snV v σ q j:=by
        simp only [snV,eval_add,eval_smul,smul_eq_mul]
        ring
      rw [hlin]
      have h₁:=mul_le_mul_of_nonneg_left (hpv j) hs
      have h₂:=mul_le_mul_of_nonneg_left (hqv j) ht
      linarith

def oVertexMax (v:Fin (n+2)→ℝ) (σ:ℝ) (a b:ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i=>snNorm (a:=a) (b:=b) (oVertex v σ i))

theorem o_vertex_le_max (v:Fin (n+2)→ℝ) (σ:ℝ) (a b:ℝ) (i:Fin (n+2)) :
    snNorm (a:=a) (b:=b) (oVertex v σ i)≤oVertexMax v σ a b:=by
  unfold oVertexMax
  exact Finset.le_sup' (fun j=>snNorm (a:=a) (b:=b) (oVertex v σ j)) (Finset.mem_univ i)

theorem o_vertex_max_attains (v:Fin (n+2)→ℝ) (σ:ℝ) (a b:ℝ) :
    ∃ i:Fin (n+2),snNorm (a:=a) (b:=b) (oVertex v σ i)=oVertexMax v σ a b := by
  obtain ⟨i,_,hi⟩:=Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i=>snNorm (a:=a) (b:=b) (oVertex v σ i))
  exact ⟨i,hi.symm⟩

theorem o_simplex_norm_max (v:Fin (n+2)→ℝ) (hv:StrictMono v) (σ:ℝ) (hσ:σ=1∨σ= -1) (a b:ℝ) :
    IsGreatest {s:ℝ|∃ p:ℝ[X],p.natDegree≤n ∧ (∀j,snV v σ p j≤1) ∧ s=snNorm (a:=a) (b:=b) p} (oVertexMax v σ a b) := by
  constructor
  · obtain ⟨i,hi⟩:=o_vertex_max_attains v σ a b
    exact ⟨oVertex v σ i,o_vertex_degree v hv.injective σ i,o_vertex_feasible v hv σ hσ i,hi.symm⟩
  · rintro s ⟨p,hp,hv',rfl⟩
    let w:=oLambda v σ p
    have hw:∀ i,0≤w i:=o_lambda_nonneg v hv σ p hv'
    have hsum:∑ i,w i=1:=o_lambda_sum v hv σ p hp
    rw [o_combo_recover v hv σ hσ p hp]
    change snNorm (a:=a) (b:=b) (oCombo v σ w)≤_
    unfold snNorm
    have hmap :(oCombo v σ w).toContinuousMapOn (Icc a b)=∑ i,w i • (oVertex v σ i).toContinuousMapOn (Icc a b) := by
      ext x
      simp [oCombo,eval_finset_sum,Polynomial.eval_smul]
    rw [hmap]
    calc
      _≤∑ i,‖w i • (oVertex v σ i).toContinuousMapOn (Icc a b)‖:=norm_sum_le _ _
      _≤∑ i,w i*oVertexMax v σ a b:=by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (o_vertex_le_max v σ a b i) (hw i)
      _=_:=by rw [←Finset.sum_mul,hsum,one_mul]

variable [Nonempty (OInterval a b)]

theorem o_contact_coord_iff (r:OFun a b) (hE:0<‖r‖) (x:Fin (n+2)→OInterval a b)
    (σ:ℝ) (hA:oContact r=Set.range x) (hsign:∀i,oSign r (x i)=snSign σ i) (p:ℝ[X]) :
    oB r (p.toContinuousMapOn (Icc a b))≤1↔∀ i,snV (fun j=>(x j).val) σ p i≤1 := by
  constructor
  · intro h i
    have hh:=o_support_ge r (-p.toContinuousMapOn (Icc a b)) hE (show x i∈oContact r by rw [hA];exact ⟨i,rfl⟩)
    change oSign r (x i)*(-p.eval (x i).val)≤oB r (p.toContinuousMapOn (Icc a b)) at hh
    rw [hsign i] at hh
    unfold snV
    linarith
  · intro h
    apply o_support_le r (-p.toContinuousMapOn (Icc a b)) hE
    intro y hy
    rw [hA] at hy
    obtain ⟨i,rfl⟩:=hy
    change oSign r (x i)*(-p.eval (x i).val)≤1
    rw [hsign i]
    have hh:=h i
    unfold snV at hh
    linarith

theorem o_contact_simplex (f:OFun a b) (p:ℝ[X]) (hp:IsBestPolynomial n f p) (hab:a<b)
    (hE:0 < intervalError f p) (x:Fin (n+2)→OInterval a b) (hx:StrictMono (fun i=>(x i).val))
    (σ:ℝ) (hσ:σ=1∨σ= -1) (hA:oContact (oResidual f p)=Set.range x)
    (hsign:∀i,oSign (oResidual f p) (x i)=snSign σ i) :
    {q:ℝ[X]|q.natDegree≤n ∧ oB (oResidual f p) (q.toContinuousMapOn (Icc a b))≤1}=
      convexHull ℝ (Set.range (oVertex (fun i=>(x i).val) σ)) ∧
    IsGreatest {c:ℝ|snStrong n f p c} ((oVertexMax (fun i=>(x i).val) σ a b)⁻¹) := by
  let v:=fun i=>(x i).val
  constructor
  · rw [←o_simplex_hull v hx σ hσ]
    ext q
    simp only [Set.mem_setOf_eq,and_congr_right_iff]
    intro _
    exact o_contact_coord_iff (oResidual f p) hE x σ hA hsign q
  · obtain ⟨c,hc,_,hm,hr⟩:=o_optimal_best n f p hab hp hE
    have hmax:=o_simplex_norm_max v hx σ hσ a b
    have hset : {s:ℝ|∃ q:OFun a b,q∈OP a b n ∧ oB (oResidual f p) q≤1 ∧ s=‖q‖}=
      {s:ℝ|∃ q:ℝ[X],q.natDegree≤n ∧ (∀ j,snV v σ q j≤1) ∧ s=snNorm (a:=a) (b:=b) q} := by
      ext s
      constructor
      · rintro ⟨q,hq,hB,rfl⟩
        obtain ⟨u,hu,rfl⟩:=mem_poly_space.mp hq
        exact ⟨u,hu,(o_contact_coord_iff (oResidual f p) hE x σ hA hsign u).mp hB,rfl⟩
      · rintro ⟨q,hq,hv',rfl⟩
        exact ⟨q.toContinuousMapOn (Icc a b),mem_poly_space.mpr ⟨q,hq,rfl⟩,(o_contact_coord_iff (oResidual f p) hE x σ hA hsign q).mpr hv',rfl⟩
    rw [hset] at hr
    have he:c⁻¹=oVertexMax v σ a b:=le_antisymm (hmax.2 hr.1) (hr.2 hmax.1)
    rw [←he,inv_inv]
    exact hm

end Simplex


/-- Math Workspace anchor: h-9907819361b98c42
恰有 n+2 个接触点时，由真实最佳交错推出严格有序符号交替，逐个删点的唯一插值多项式 q_i 的凸包恰是全接触 B(q)≤1、次数≤n 的约束体，c_f=1/max_i‖q_i‖∞。 -/
theorem o_best_all_contacts {a b:ℝ} (hab:a<b) (n:ℕ) (f:OFun a b) (p:ℝ[X])
    (hp:IsBestPolynomial n f p) (hE:0 < intervalError f p)
    (z:Fin (n+2)→OInterval a b) (hz:Function.Injective z)
    (hA:oContact (oResidual f p)=Set.range z) :
    ∃ x:Fin (n+2)→OInterval a b,StrictMono (fun i=>(x i).val) ∧
      ∃ σ:ℝ,(σ=1∨σ= -1) ∧ oContact (oResidual f p)=Set.range x ∧
        (∀ i,oSign (oResidual f p) (x i)=snSign σ i) ∧
        {q:ℝ[X]|q.natDegree≤n ∧ oB (oResidual f p) (q.toContinuousMapOn (Icc a b))≤1}=
          convexHull ℝ (Set.range (oVertex (fun i=>(x i).val) σ)) ∧
        IsGreatest {c:ℝ|snStrong n f p c} ((oVertexMax (fun i=>(x i).val) σ a b)⁻¹) := by
  classical
  letI:Nonempty (OInterval a b):=⟨⟨a,le_rfl,hab.le⟩⟩
  have hn:∀ q:ℝ[X],q.natDegree≤n→f≠q.toContinuousMapOn (Icc a b):=by
    intro q hq h
    have hh:=hp.2 q hq
    unfold intervalError at hh hE
    rw [h,sub_self,norm_zero] at hh
    rw [h] at hE
    exact not_lt_of_ge hh hE
  obtain ⟨_,x,hx,σ,hσ,hres⟩:=((best_polynomial_alternation hab n f).2 hn p hp.1).mp hp
  have hxinj:Function.Injective x:=fun i j h=>hx.injective (congrArg Subtype.val h)
  have hsign:∀i,oSign (oResidual f p) (x i)=snSign σ i:=by
    intro i
    unfold oSign oResidual snSign
    rw [hres i]
    exact mul_div_cancel_right₀ _ hE.ne'
  have hxA:∀i,x i∈oContact (oResidual f p):=by
    intro i
    change |(f-p.toContinuousMapOn (Icc a b)) (x i)|=_
    rw [hres i,abs_mul]
    change |snSign σ i| * |‖oResidual f p‖|=‖oResidual f p‖
    rw [sn_sign_abs σ hσ i,abs_of_nonneg (norm_nonneg _),one_mul]
  have hsubset : Finset.univ.image x ⊆ Finset.univ.image z := by
    intro u hu
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu
    have h:=hxA i
    rw [hA] at h
    obtain ⟨j,hj⟩:=h
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  have hcard : (Finset.univ.image z).card≤(Finset.univ.image x).card := by
    rw [Finset.card_image_of_injective _ hz,Finset.card_image_of_injective _ hxinj]
  have he:=Finset.eq_of_subset_of_card_le hsubset hcard
  have hAx:oContact (oResidual f p)=Set.range x:=by
    rw [hA]
    ext y
    constructor
    · rintro ⟨j,rfl⟩
      have h: z j∈Finset.univ.image z:=Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      rw [←he] at h
      obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h
      exact ⟨i,hi⟩
    · rintro ⟨i,rfl⟩
      rw [←hA]
      exact hxA i
  exact ⟨x,hx,σ,hσ,hAx,hsign,o_contact_simplex f p hp hab hE x hx σ hσ hAx hsign⟩

section ExampleCubic

abbrev OI := OInterval (-1) 1
abbrev OC := OFun (-1) 1
local instance : Nonempty OI := ⟨⟨0,by norm_num⟩⟩

def oCubicPoly : ℝ[X] := X^3-Polynomial.C (3/4)*X
def oCubic : OC := oCubicPoly.toContinuousMapOn (Icc (-1:ℝ) 1)
def oCubicDirection : OC := ((1:ℝ[X])+X).toContinuousMapOn (Icc (-1:ℝ) 1)

def oFourNodes (i:Fin 4) : OI :=
  ⟨if i.val=0 then -1 else if i.val=1 then -1/2 else if i.val=2 then 1/2 else 1,by split_ifs <;> norm_num⟩

theorem o_four_sorted : StrictMono (fun i:Fin 4=>(oFourNodes i).val) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [oFourNodes]

theorem o_cubic_eval (x:OI) : oCubic x=x.val^3-3*x.val/4 := by
  simp [oCubic,oCubicPoly,eval_sub,eval_mul,eval_pow]
  ring

theorem o_cubic_factors (x:OI) :
    oCubic x-1/4=(x.val-1)*(x.val+1/2)^2 ∧
    oCubic x+1/4=(x.val+1)*(x.val-1/2)^2 := by
  rw [o_cubic_eval]
  constructor <;> ring

theorem o_cubic_bound (x:OI) : |oCubic x|≤1/4 := by
  obtain ⟨h₁,h₂⟩:=o_cubic_factors x
  have hL:0≤(x.val+1)*(x.val-1/2)^2 := mul_nonneg (by linarith [x.property.1]) (sq_nonneg _)
  have hU:(x.val-1)*(x.val+1/2)^2≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [x.property.2]) (sq_nonneg _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem o_cubic_norm : ‖oCubic‖=1/4 := by
  apply le_antisymm ((ContinuousMap.norm_le _ (by norm_num)).2 (fun x=>by rw [Real.norm_eq_abs];exact o_cubic_bound x))
  have h:=o_abs_le oCubic (oFourNodes 3)
  rw [o_cubic_eval] at h
  norm_num [oFourNodes] at h
  exact h

theorem o_cubic_contact : oContact oCubic=Set.range oFourNodes := by
  ext x
  constructor
  · intro hx
    change |oCubic x|=‖oCubic‖ at hx
    rw [o_cubic_norm] at hx
    obtain ⟨h₁,h₂⟩:=o_cubic_factors x
    rcases (abs_eq (by norm_num : (0:ℝ)≤1/4)).mp hx with h|h
    · have hz:(x.val-1)*(x.val+1/2)^2=0:=by linarith
      rcases mul_eq_zero.mp hz with hz|hz
      · exact ⟨3,Subtype.ext (by norm_num [oFourNodes];linarith)⟩
      · have he:x.val+1/2=0:=sq_eq_zero_iff.mp hz
        exact ⟨1,Subtype.ext (by norm_num [oFourNodes];linarith)⟩
    · have hz:(x.val+1)*(x.val-1/2)^2=0:=by linarith
      rcases mul_eq_zero.mp hz with hz|hz
      · exact ⟨0,Subtype.ext (by norm_num [oFourNodes];linarith)⟩
      · have he:x.val-1/2=0:=sq_eq_zero_iff.mp hz
        exact ⟨2,Subtype.ext (by norm_num [oFourNodes];linarith)⟩
  · rintro ⟨i,rfl⟩
    change |oCubic (oFourNodes i)|=‖oCubic‖
    rw [o_cubic_norm,o_cubic_eval]
    fin_cases i <;> norm_num [oFourNodes]

theorem o_cubic_sign (i:Fin 4) : oSign oCubic (oFourNodes i)=snSign (-1) i := by
  rw [oSign,o_cubic_eval,o_cubic_norm]
  fin_cases i <;> norm_num [oFourNodes,snSign]

theorem o_cubic_direction_eval (x:OI) : oCubicDirection x=1+x.val := by simp [oCubicDirection]

theorem o_cubic_direction_support :
    oSupport oCubic oCubicDirection=2 ∧ oSupport oCubic (-oCubicDirection)=3/2 := by
  have hE:0<‖oCubic‖:=by rw [o_cubic_norm];norm_num
  constructor
  · apply le_antisymm
    · apply o_support_le _ _ hE
      intro x hx
      rw [o_cubic_contact] at hx
      obtain ⟨i,rfl⟩:=hx
      rw [o_cubic_sign,o_cubic_direction_eval]
      fin_cases i <;> norm_num [oFourNodes,snSign]
    · have h:=o_support_ge oCubic oCubicDirection hE (show oFourNodes 3∈oContact oCubic by rw[o_cubic_contact];exact ⟨3,rfl⟩)
      rw [o_cubic_sign,o_cubic_direction_eval] at h
      norm_num [oFourNodes,snSign] at h
      exact h
  · apply le_antisymm
    · apply o_support_le _ _ hE
      intro x hx
      rw [o_cubic_contact] at hx
      obtain ⟨i,rfl⟩:=hx
      change oSign oCubic (oFourNodes i)*(-oCubicDirection (oFourNodes i))≤_
      rw [o_cubic_sign,o_cubic_direction_eval]
      fin_cases i <;> norm_num [oFourNodes,snSign]
    · have h:=o_support_ge oCubic (-oCubicDirection) hE (show oFourNodes 2∈oContact oCubic by rw[o_cubic_contact];exact ⟨2,rfl⟩)
      change oSign oCubic (oFourNodes 2)*(-oCubicDirection (oFourNodes 2))≤_ at h
      rw [o_cubic_sign,o_cubic_direction_eval] at h
      norm_num [oFourNodes,snSign] at h
      exact h

/-- Math Workspace anchor: h-ffc146cc1006588a
真实 r=x³−3x/4 在[-1,1] 的范数1/4，接触点 −1,−1/2,1/2,1 及交替符号；方向1+x、−(1+x) 向右范数导数恰2与3/2。 -/
theorem o_cubic_right_derivatives :
    Tendsto (fun t:ℝ=>(‖oCubic+t•oCubicDirection‖-‖oCubic‖)/t) (𝓝[>] (0:ℝ)) (𝓝 2) ∧
    Tendsto (fun t:ℝ=>(‖oCubic+t•(-oCubicDirection)‖-‖oCubic‖)/t) (𝓝[>] (0:ℝ)) (𝓝 (3/2)) := by
  have hE:0<‖oCubic‖:=by rw[o_cubic_norm];norm_num
  exact ⟨o_cubic_direction_support.1 ▸ o_direction oCubic oCubicDirection hE,
    o_cubic_direction_support.2 ▸ o_direction oCubic (-oCubicDirection) hE⟩

end ExampleCubic


section ExampleBestCubic
local instance : Nonempty OI := ⟨⟨0,by norm_num⟩⟩

def oCubicTarget : OC := (X^3:ℝ[X]).toContinuousMapOn (Icc (-1:ℝ) 1)
def oCubicBestPoly : ℝ[X] := Polynomial.C (3/4)*X

theorem o_cubic_residual : oResidual oCubicTarget oCubicBestPoly=oCubic := by
  ext x
  simp [oResidual,oCubicTarget,oCubicBestPoly,oCubic,oCubicPoly,eval_mul]

theorem o_cubic_best_degree : oCubicBestPoly.natDegree≤2 := by
  unfold oCubicBestPoly
  exact (natDegree_C_mul_le _ _).trans (by simp)

theorem o_cubic_best : IsBestPolynomial 2 oCubicTarget oCubicBestPoly := by
  have hE:0 < intervalError oCubicTarget oCubicBestPoly:=by change 0<‖oResidual oCubicTarget oCubicBestPoly‖;rw[o_cubic_residual,o_cubic_norm];norm_num
  have halt:HasPolynomialAlternation 2 oCubicTarget oCubicBestPoly := by
    change ResidualAlternation 2 (oResidual oCubicTarget oCubicBestPoly)
    rw [o_cubic_residual]
    refine ⟨by rw[o_cubic_norm];norm_num,oFourNodes,o_four_sorted,-1,Or.inr rfl,?_⟩
    intro i
    rw [o_cubic_norm,o_cubic_eval]
    fin_cases i <;> norm_num [oFourNodes]
  exact ⟨o_cubic_best_degree,fun q hq=>(polynomial_alternation_sufficient_unique oCubicTarget oCubicBestPoly o_cubic_best_degree halt q hq).1⟩

def oFourPoly (i:Fin 4) : ℝ[X] :=
  if i.val=0 then Polynomial.C (-4)*X^2+Polynomial.C 2*X+Polynomial.C 1
  else if i.val=1 then Polynomial.C (-2)*X^2+Polynomial.C (-1)*X+Polynomial.C 2
  else if i.val=2 then Polynomial.C 2*X^2+Polynomial.C (-1)*X+Polynomial.C (-2)
  else Polynomial.C 4*X^2+Polynomial.C 2*X+Polynomial.C (-1)

theorem o_quad_deg (A B D:ℝ) :
    (Polynomial.C A*X^2+Polynomial.C B*X+Polynomial.C D).natDegree≤2 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow,natDegree_X])
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  · simp

theorem o_four_poly_degree (i:Fin 4) : (oFourPoly i).natDegree≤2 := by
  fin_cases i
  · exact o_quad_deg (-4) 2 1
  · exact o_quad_deg (-2) (-1) 2
  · exact o_quad_deg 2 (-1) (-2)
  · exact o_quad_deg 4 2 (-1)

theorem o_four_vertex_eq (i:Fin 4) :
    oVertex (fun j=>(oFourNodes j).val) (-1) i=oFourPoly i := by
  symm
  unfold oVertex
  apply Lagrange.eq_interpolate_of_eval_eq (s:=Finset.univ.erase i) (fun j=>-snSign (-1) j) o_four_sorted.injective.injOn
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    exact (degree_le_of_natDegree_le (o_four_poly_degree i)).trans_lt (by norm_num)
  · intro j hj
    have hji: j≠i:=(Finset.mem_erase.mp hj).1
    fin_cases i <;> fin_cases j <;> simp [oFourPoly,oFourNodes,snSign] at hji ⊢ <;> norm_num

theorem o_four_poly_eval (i:Fin 4) (x:ℝ) :
    (oFourPoly i).eval x=(if i.val=0 then -4*x^2+2*x+1 else if i.val=1 then -2*x^2-x+2
      else if i.val=2 then 2*x^2-x-2 else 4*x^2+2*x-1) := by
  fin_cases i <;> norm_num [oFourPoly,sub_eq_add_neg]

def oFourPolyNorm (i:Fin 4) : ℝ := if i.val=0 then 5 else if i.val=1 then 17/8 else if i.val=2 then 17/8 else 5

theorem o_four_poly_norms (i:Fin 4) : snNorm (a:=(-1:ℝ)) (b:=1) (oFourPoly i)=oFourPolyNorm i := by
  have hpos:0≤oFourPolyNorm i:=by unfold oFourPolyNorm;split_ifs <;> norm_num
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ hpos).2
    intro x
    change |(oFourPoly i).eval x.val|≤oFourPolyNorm i
    rw [o_four_poly_eval]
    have hsq:x.val^2≤1:=by nlinarith [mul_nonneg (show 0≤x.val+1 by linarith [x.property.1]) (show 0≤1-x.val by linarith [x.property.2])]
    have hq:0≤x.val^2:=sq_nonneg _
    fin_cases i
    · norm_num [oFourPolyNorm]
      apply abs_le.mpr
      constructor <;> nlinarith only [hsq,hq,x.property.1,x.property.2]
    · norm_num [oFourPolyNorm]
      apply abs_le.mpr
      constructor
      · nlinarith only [hsq,hq,x.property.1,x.property.2]
      · nlinarith only [sq_nonneg (x.val+1/4)]
    · norm_num [oFourPolyNorm]
      apply abs_le.mpr
      constructor
      · nlinarith only [sq_nonneg (x.val-1/4)]
      · nlinarith only [hsq,hq,x.property.1,x.property.2]
    · norm_num [oFourPolyNorm]
      apply abs_le.mpr
      constructor <;> nlinarith only [hsq,hq,x.property.1,x.property.2]
  · let x:OI:=⟨if i.val=0 then -1 else if i.val=1 then -1/4 else if i.val=2 then 1/4 else 1,by split_ifs <;> norm_num⟩
    have hh:=o_abs_le ((oFourPoly i).toContinuousMapOn (Icc (-1:ℝ) 1)) x
    change |(oFourPoly i).eval x.val|≤_ at hh
    rw [o_four_poly_eval] at hh
    fin_cases i <;> norm_num [x,oFourPolyNorm] at hh ⊢ <;> exact hh

theorem o_four_vertex_max : oVertexMax (fun i=>(oFourNodes i).val) (-1) (-1) 1=5 := by
  apply le_antisymm
  · unfold oVertexMax
    apply Finset.sup'_le
    intro i _
    rw [o_four_vertex_eq,o_four_poly_norms]
    fin_cases i <;> norm_num [oFourPolyNorm]
  · have h:=o_vertex_le_max (fun i=>(oFourNodes i).val) (-1) (-1) 1 (0:Fin 4)
    rw [o_four_vertex_eq,o_four_poly_norms] at h
    norm_num [oFourPolyNorm] at h
    exact h

/-- Math Workspace anchor: h-16e57a7e39be1f97
f=x³,n=2 时真正最佳多项式 p*=3x/4；依次删去四接触点生成四个指定二次式，精确范数5、17/8、17/8、5，最优强唯一常数1/5。 -/
theorem o_cubic_optimal_constant : IsGreatest {c:ℝ|snStrong 2 oCubicTarget oCubicBestPoly c} (1/5) := by
  have hE:0 < intervalError oCubicTarget oCubicBestPoly:=by
    change 0<‖oResidual oCubicTarget oCubicBestPoly‖
    rw [o_cubic_residual,o_cubic_norm]
    norm_num
  have h:= (o_contact_simplex oCubicTarget oCubicBestPoly o_cubic_best (by norm_num) hE
    oFourNodes o_four_sorted (-1) (Or.inr rfl) (by rw[o_cubic_residual,o_cubic_contact])
    (by intro i;rw[o_cubic_residual,o_cubic_sign])).2
  rw [o_four_vertex_max] at h
  norm_num at h ⊢
  exact h

end ExampleBestCubic


section ExampleTiny
local instance : Nonempty OI := ⟨⟨0,by norm_num⟩⟩

def oTiny (ε:ℝ) : OC where
  toFun x := min (2*|x.val|/ε-1) ((1-|x.val|)/(1-ε))
  continuous_toFun := by fun_prop

theorem o_tiny_inner (ε:ℝ) (hε:0<ε) (hε1:ε<1) (x:OI) (hx:|x.val|≤ε) :
    oTiny ε x=2*|x.val|/ε-1 := by
  unfold oTiny
  change min _ _=_
  apply min_eq_left
  have h₁:2*|x.val|/ε≤2:=(div_le_iff₀ hε).2 (by linarith)
  have h₂:1≤(1-|x.val|)/(1-ε):=(le_div_iff₀ (by linarith)).2 (by linarith)
  linarith

theorem o_tiny_outer (ε:ℝ) (hε:0<ε) (hε1:ε<1) (x:OI) (hx:ε≤|x.val|) :
    oTiny ε x=(1-|x.val|)/(1-ε) := by
  unfold oTiny
  change min _ _=_
  apply min_eq_right
  have h₁:2≤2*|x.val|/ε:=(le_div_iff₀ hε).2 (by linarith)
  have h₂:(1-|x.val|)/(1-ε)≤1:=(div_le_iff₀ (by linarith)).2 (by linarith)
  linarith

theorem o_tiny_abs (ε:ℝ) (hε:0<ε) (hε1:ε<1) (x:OI) : |oTiny ε x|≤1 := by
  by_cases hx:|x.val|≤ε
  · rw [o_tiny_inner ε hε hε1 x hx]
    have h₁:0≤2*|x.val|/ε:=by positivity
    have h₂:2*|x.val|/ε≤2:=(div_le_iff₀ hε).2 (by linarith)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [o_tiny_outer ε hε hε1 x (le_of_not_ge hx)]
    have h₁:0≤(1-|x.val|)/(1-ε):=div_nonneg (by linarith [(abs_le.mpr x.property : |x.val|≤1)]) (by linarith)
    have h₂:(1-|x.val|)/(1-ε)≤1:=(div_le_iff₀ (by linarith)).2 (by linarith)
    exact abs_le.mpr ⟨by linarith, h₂⟩

theorem o_tiny_zero (ε:ℝ) (hε:0<ε) (hε1:ε<1) : oTiny ε ⟨0,by norm_num⟩= -1 := by
  rw [o_tiny_inner ε hε hε1 _ (by simpa using hε.le)]
  norm_num

theorem o_tiny_norm (ε:ℝ) (hε:0<ε) (hε1:ε<1) : ‖oTiny ε‖=1 := by
  apply le_antisymm ((ContinuousMap.norm_le _ (by norm_num)).2 (fun x=>by rw[Real.norm_eq_abs];exact o_tiny_abs ε hε hε1 x))
  have h:=o_abs_le (oTiny ε) ⟨0,by norm_num⟩
  rw [o_tiny_zero ε hε hε1] at h
  simpa using h

theorem o_tiny_peaks (ε:ℝ) (hε:0<ε) (hε1:ε<1) (x:OI) :
    (oTiny ε x=1↔|x.val|=ε) ∧ (oTiny ε x= -1↔x.val=0) := by
  by_cases hx:|x.val|≤ε
  · rw [o_tiny_inner ε hε hε1 x hx]
    constructor
    · constructor
      · intro h
        have hh:2*|x.val|/ε=2:=by linarith
        have hh':2*|x.val|=2*ε:=(div_eq_iff hε.ne').1 hh
        linarith
      · intro h
        rw [h];field_simp;norm_num
    · constructor
      · intro h
        have hh:2*|x.val|/ε=0:=by linarith
        have h0 : 2*|x.val|=0:=(div_eq_iff hε.ne').1 hh |>.trans (by ring)
        exact abs_eq_zero.mp (by linarith)
      · intro h
        simp [h]
  · have hx' : ε < |x.val| := lt_of_not_ge hx
    rw [o_tiny_outer ε hε hε1 x hx'.le]
    constructor
    · constructor
      · intro h
        have hh:1-|x.val|=1*(1-ε):=(div_eq_iff (show 1-ε≠0 by linarith)).1 h
        linarith
      · intro h
        rw [h]; exact div_self (by linarith)
    · have hp:0≤(1-|x.val|)/(1-ε):=div_nonneg (by linarith [(abs_le.mpr x.property : |x.val|≤1)]) (by linarith)
      constructor
      · intro h;linarith
      · intro h; rw [h,abs_zero] at hx';linarith

theorem o_tiny_contact (ε:ℝ) (hε:0<ε) (hε1:ε<1) (x:OI) :
    x∈oContact (oTiny ε) ↔ x.val= -ε∨x.val=0∨x.val=ε := by
  change |oTiny ε x|=‖oTiny ε‖↔_
  rw [o_tiny_norm ε hε hε1,abs_eq (by norm_num : (0:ℝ)≤1),(o_tiny_peaks ε hε hε1 x).1,(o_tiny_peaks ε hε hε1 x).2,abs_eq hε.le]
  tauto

def oTinyNodes (ε:ℝ) (hε:0<ε) (hε1:ε<1) (i:Fin 3) : OI :=
  ⟨if i.val=0 then -ε else if i.val=1 then 0 else ε,by split_ifs <;> constructor <;> linarith⟩

theorem o_tiny_nodes_sorted (ε:ℝ) (hε:0<ε) (hε1:ε<1) :
    StrictMono (fun i:Fin 3=>(oTinyNodes ε hε hε1 i).val) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [oTinyNodes] <;> linarith

theorem o_tiny_best (ε:ℝ) (hε:0<ε) (hε1:ε<1) : IsBestPolynomial 1 (oTiny ε) 0 := by
  have hres : oResidual (oTiny ε) 0=oTiny ε:=by ext x;simp[oResidual]
  have hE:0<‖oTiny ε‖:=by rw[o_tiny_norm ε hε hε1];norm_num
  have halt:HasPolynomialAlternation 1 (oTiny ε) 0 := by
    change ResidualAlternation 1 (oResidual (oTiny ε) 0)
    rw [hres]
    refine ⟨hE,oTinyNodes ε hε hε1,o_tiny_nodes_sorted ε hε hε1,1,Or.inl rfl,?_⟩
    intro i
    rw [o_tiny_norm ε hε hε1]
    fin_cases i
    · norm_num [oTinyNodes]
      apply (o_tiny_peaks ε hε hε1 _).1.mpr
      norm_num [abs_of_pos hε]
    · norm_num [oTinyNodes]
      exact (o_tiny_peaks ε hε hε1 _).2.mpr rfl
    · norm_num [oTinyNodes]
      apply (o_tiny_peaks ε hε hε1 _).1.mpr
      norm_num [abs_of_pos hε]
  exact ⟨by simp,fun q hq=>(polynomial_alternation_sufficient_unique (oTiny ε) 0 (by simp) halt q hq).1⟩

def oX : OC := (X:ℝ[X]).toContinuousMapOn (Icc (-1:ℝ) 1)

theorem o_X_eval (x:OI) : oX x=x.val := by simp [oX]

theorem o_X_norm : ‖oX‖=1 := by
  apply le_antisymm ((ContinuousMap.norm_le _ (by norm_num)).2 (fun x=>by
    rw [o_X_eval,Real.norm_eq_abs];exact abs_le.mpr x.property))
  have h:=o_abs_le oX (⟨1,by norm_num⟩:OI)
  rw [o_X_eval] at h
  change |(1:ℝ)|≤_ at h
  simpa using h

theorem o_tiny_B_X (ε:ℝ) (hε:0<ε) (hε1:ε<1) : oB (oTiny ε) oX=ε := by
  have hE:0<‖oTiny ε‖:=by rw[o_tiny_norm ε hε hε1];norm_num
  apply le_antisymm
  · apply o_support_le _ _ hE
    intro x hx
    rw [oSign,ContinuousMap.neg_apply,o_X_eval]
    rw [o_tiny_norm ε hε hε1,div_one]
    rcases (o_tiny_contact ε hε hε1 x).mp hx with h|h|h
    · rw [(o_tiny_peaks ε hε hε1 x).1.mpr (by rw[h,abs_neg,abs_of_pos hε]),h]
      ring_nf
      linarith
    · rw [h,neg_zero,mul_zero]
      exact hε.le
    · rw [(o_tiny_peaks ε hε hε1 x).1.mpr (by rw[h,abs_of_pos hε]),h]
      linarith
  · let x:OI:=⟨-ε,by constructor <;> linarith⟩
    have hx:x∈oContact (oTiny ε):=(o_tiny_contact ε hε hε1 x).mpr (Or.inl rfl)
    have hh:=o_support_ge (oTiny ε) (-oX) hE hx
    rw [oSign,ContinuousMap.neg_apply,o_X_eval] at hh
    rw [o_tiny_norm ε hε hε1,div_one,(o_tiny_peaks ε hε hε1 x).1.mpr (by change |-ε|=ε;rw[abs_neg,abs_of_pos hε])] at hh
    simpa [x,oB] using hh

theorem o_tiny_constant_upper (ε:ℝ) (hε:0<ε) (hε1:ε<1) (c:ℝ)
    (hc:snStrong 1 (oTiny ε) 0 c) : c≤ε := by
  have hr : oResidual (oTiny ε) 0=oTiny ε:=by ext x;simp[oResidual]
  have hE:0<‖oTiny ε‖:=by rw[o_tiny_norm ε hε hε1];norm_num
  have hh: oStrongR (oResidual (oTiny ε) 0) 1 c:=(o_resStrong_iff (oTiny ε) 0 1 (o_tiny_best ε hε hε1) c).mp hc
  rw [hr] at hh
  have h:=o_B_ge_strong (oTiny ε) 1 hE c hh oX (mem_poly_space.mpr ⟨X,by simp,rfl⟩)
  rw [o_X_norm,mul_one,o_tiny_B_X ε hε hε1] at h
  exact h

/-- Math Workspace anchor: h-d5829b580217be4a
任意 0<ε<1，真实五点分段线性函数范数1、最佳一次以下多项式0、全接触集{−ε,0,ε}，单位方向 x 的 B=ε；每项存在正强唯一常数但整个族不存在共同正下界。 -/
theorem o_tiny_no_uniform :
    (∀ ε:ℝ,0<ε→ε<1→∃ c>0,snStrong 1 (oTiny ε) 0 c) ∧
      ¬∃ c>0,∀ ε:ℝ,0<ε→ε<1→snStrong 1 (oTiny ε) 0 c := by
  constructor
  · intro ε hε hε1
    exact sn_strong_exists (by norm_num) 1 (oTiny ε) 0 (o_tiny_best ε hε hε1)
  · rintro ⟨c,hc,h⟩
    let ε:=min (c/2) (1/2)
    have hε:0<ε:=lt_min (by positivity) (by norm_num)
    have hε1:ε<1:=lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hb:=o_tiny_constant_upper ε hε hε1 c (h ε hε hε1)
    have hlt:ε<c:=(min_le_left _ _).trans_lt (by linarith)
    exact not_lt_of_ge hb hlt

end ExampleTiny

section ExampleExtraPeaks
local instance : Nonempty OI := ⟨⟨0,by norm_num⟩⟩

def oRho (ρ:ℝ) : OC where
  toFun x:=max (-1) (2*(|x.val|-ρ)/(1-ρ)-1)
  continuous_toFun:=by fun_prop

theorem o_rho_abs (ρ:ℝ) (_hρ:0≤ρ) (hρ1:ρ<1) (x:OI) : |oRho ρ x|≤1 := by
  have hd:0<1-ρ:=by linarith
  have hx:|x.val|≤1:=abs_le.mpr x.property
  have hh:2*(|x.val|-ρ)/(1-ρ)≤2:=(div_le_iff₀ hd).2 (by linarith)
  change |max (-1) (2*(|x.val|-ρ)/(1-ρ)-1)|≤1
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (by linarith)⟩

theorem o_rho_peaks (ρ:ℝ) (_hρ:0≤ρ) (hρ1:ρ<1) (x:OI) :
    (oRho ρ x=1↔|x.val|=1) ∧ (oRho ρ x= -1↔|x.val|≤ρ) := by
  have hd:0<1-ρ:=by linarith
  have hh:|x.val|≤1:=abs_le.mpr x.property
  unfold oRho
  change (max (-1) (2*(|x.val|-ρ)/(1-ρ)-1)=1↔_)∧(max (-1) (2*(|x.val|-ρ)/(1-ρ)-1)= -1↔_)
  constructor
  · constructor
    · intro he
      rcases max_cases (-1:ℝ) (2*(|x.val|-ρ)/(1-ρ)-1) with h|h
      · rw [he] at h;linarith [h.1]
      · have hh':2*(|x.val|-ρ)/(1-ρ)=2:=by rw[he] at h;linarith [h.1]
        have hval:2*(|x.val|-ρ)=2*(1-ρ):=(div_eq_iff hd.ne').1 hh'
        linarith
    · intro h
      rw [h]
      have he:2*(1-ρ)/(1-ρ)=2:=mul_div_cancel_right₀ _ hd.ne'
      rw [he]
      norm_num
  · constructor
    · intro he
      have h:=le_max_right (-1:ℝ) (2*(|x.val|-ρ)/(1-ρ)-1)
      rw [he] at h
      have h' : 2*(|x.val|-ρ)/(1-ρ)≤0:=by linarith
      have hh':2*(|x.val|-ρ)≤0:=by simpa using (div_le_iff₀ hd).mp h'
      linarith
    · intro he
      have h:2*(|x.val|-ρ)/(1-ρ)≤0:=div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
      exact max_eq_left (by linarith)

theorem o_rho_norm (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ<1) : ‖oRho ρ‖=1 := by
  apply le_antisymm ((ContinuousMap.norm_le _ (by norm_num)).2 (fun x=>by rw[Real.norm_eq_abs];exact o_rho_abs ρ hρ hρ1 x))
  have h:=o_abs_le (oRho ρ) (⟨1,by norm_num⟩:OI)
  rw [(o_rho_peaks ρ hρ hρ1 _).1.mpr (by norm_num)] at h
  simpa using h

theorem o_rho_contact (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ<1) (x:OI) :
    x∈oContact (oRho ρ) ↔ |x.val|=1∨|x.val|≤ρ := by
  change |oRho ρ x|=‖oRho ρ‖↔_
  rw [o_rho_norm ρ hρ hρ1,abs_eq (by norm_num : (0:ℝ)≤1),(o_rho_peaks ρ hρ hρ1 x).1,(o_rho_peaks ρ hρ hρ1 x).2]

def oEnds (i:Fin 3) : OI :=
  ⟨if i.val=0 then -1 else if i.val=1 then 0 else 1,by split_ifs <;> norm_num⟩

theorem o_ends_sorted : StrictMono (fun i:Fin 3=>(oEnds i).val) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [oEnds]

theorem o_rho_best (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ<1) : IsBestPolynomial 1 (oRho ρ) 0 := by
  have hres:oResidual (oRho ρ) 0=oRho ρ:=by ext x;simp[oResidual]
  have halt:HasPolynomialAlternation 1 (oRho ρ) 0:=by
    change ResidualAlternation 1 (oResidual (oRho ρ) 0)
    rw [hres]
    refine ⟨by rw[o_rho_norm ρ hρ hρ1];norm_num,oEnds,o_ends_sorted,1,Or.inl rfl,?_⟩
    intro i
    rw [o_rho_norm ρ hρ hρ1]
    fin_cases i
    · norm_num [oEnds]
      exact (o_rho_peaks ρ hρ hρ1 _).1.mpr (by norm_num)
    · norm_num [oEnds]
      exact (o_rho_peaks ρ hρ hρ1 _).2.mpr (by simpa using hρ)
    · norm_num [oEnds]
      exact (o_rho_peaks ρ hρ hρ1 _).1.mpr (by norm_num)
  exact ⟨by simp,fun q hq=>(polynomial_alternation_sufficient_unique (oRho ρ) 0 (by simp) halt q hq).1⟩

def oAffine (A B:ℝ) : ℝ[X] := Polynomial.C A+Polynomial.C B*X

theorem o_affine_degree (A B:ℝ) : (oAffine A B).natDegree≤1 := by
  unfold oAffine
  exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

theorem o_affine_eval (A B x:ℝ) : (oAffine A B).eval x=A+B*x := by simp [oAffine]

theorem o_affine_norm (A B:ℝ) : snNorm (a:=(-1:ℝ)) (b:=1) (oAffine A B)=|A|+|B| := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (add_nonneg (abs_nonneg _) (abs_nonneg _))).2
    intro x
    change |(oAffine A B).eval x.val|≤_
    rw [o_affine_eval]
    have hx:|x.val|≤1:=abs_le.mpr x.property
    calc
      _≤|A|+|B*x.val|:=abs_add_le _ _
      _≤_:=by rw[abs_mul];nlinarith [mul_le_mul_of_nonneg_left hx (abs_nonneg B)]
  · have h₁:=o_abs_le ((oAffine A B).toContinuousMapOn (Icc (-1:ℝ) 1)) (⟨1,by norm_num⟩:OI)
    have h₂:=o_abs_le ((oAffine A B).toContinuousMapOn (Icc (-1:ℝ) 1)) (⟨-1,by norm_num⟩:OI)
    change |(oAffine A B).eval 1|≤snNorm (a:=(-1:ℝ)) (b:=1) (oAffine A B) at h₁
    change |(oAffine A B).eval (-1)|≤snNorm (a:=(-1:ℝ)) (b:=1) (oAffine A B) at h₂
    rw [o_affine_eval,mul_one] at h₁
    rw [o_affine_eval,mul_neg_one] at h₂
    by_cases ha:0≤A <;> by_cases hb:0≤B
    · rw [abs_of_nonneg ha,abs_of_nonneg hb]
      simpa [abs_of_nonneg (add_nonneg ha hb)] using h₁
    · have hb':B≤0:=le_of_not_ge hb
      rw [abs_of_nonneg (by linarith : 0≤A + -B)] at h₂
      simpa [abs_of_nonneg ha,abs_of_nonpos hb'] using h₂
    · have ha':A≤0:=le_of_not_ge ha
      rw [abs_of_nonpos (by linarith : A + -B≤0)] at h₂
      simp [abs_of_nonpos ha',abs_of_nonneg hb]
      linarith
    · have ha':A≤0:=le_of_not_ge ha
      have hb':B≤0:=le_of_not_ge hb
      rw [abs_of_nonpos (by linarith : A+B≤0)] at h₁
      simp [abs_of_nonpos ha',abs_of_nonpos hb']
      linarith

theorem o_rho_B_affine (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ<1) (A B:ℝ) :
    oB (oRho ρ) ((oAffine A B).toContinuousMapOn (Icc (-1:ℝ) 1))=max (-A+|B|) (A+ρ*|B|) := by
  have hE:0<‖oRho ρ‖:=by rw[o_rho_norm ρ hρ hρ1];norm_num
  apply le_antisymm
  · apply o_support_le _ _ hE
    intro x hx
    rw [oSign,o_rho_norm ρ hρ hρ1,div_one,ContinuousMap.neg_apply]
    change oRho ρ x*(-(oAffine A B).eval x.val)≤_
    rw [o_affine_eval]
    rcases (o_rho_contact ρ hρ hρ1 x).mp hx with hpos|hneg
    · rw [(o_rho_peaks ρ hρ hρ1 x).1.mpr hpos,one_mul]
      have hh:-(B*x.val)≤|B|:=by
        have h:=neg_le_abs (B*x.val)
        rwa [abs_mul,hpos,mul_one] at h
      exact (show -(A+B*x.val)≤ -A+|B| by linarith).trans (le_max_left _ _)
    · rw [(o_rho_peaks ρ hρ hρ1 x).2.mpr hneg,neg_mul_neg,one_mul]
      have h: B*x.val≤ρ*|B|:=by
        exact (le_abs_self _).trans (by rw[abs_mul,mul_comm];exact mul_le_mul_of_nonneg_right hneg (abs_nonneg _))
      exact (show A+B*x.val≤A+ρ*|B| by linarith).trans (le_max_right _ _)
  · apply max_le
    · let x:OI:=⟨if 0≤B then -1 else 1,by split_ifs <;> norm_num⟩
      have hxpos:|x.val|=1:=by unfold x;split_ifs <;> norm_num
      have hx:x∈oContact (oRho ρ):=(o_rho_contact ρ hρ hρ1 x).mpr (Or.inl hxpos)
      have hh:=o_support_ge (oRho ρ) (-((oAffine A B).toContinuousMapOn (Icc (-1:ℝ) 1))) hE hx
      rw [oSign,o_rho_norm ρ hρ hρ1,div_one,ContinuousMap.neg_apply,(o_rho_peaks ρ hρ hρ1 x).1.mpr hxpos] at hh
      change 1*(-(oAffine A B).eval x.val)≤_ at hh
      rw [o_affine_eval,one_mul] at hh
      change -(A+B*x.val)≤oB (oRho ρ) ((oAffine A B).toContinuousMapOn (Icc (-1:ℝ) 1)) at hh
      by_cases h:0≤B
      · have hv:x.val= -1:=by simp [x,h]
        rw [hv,mul_neg_one] at hh
        rw [abs_of_nonneg h]
        linarith only [hh]
      · have hv:x.val=1:=by simp [x,h]
        rw [hv,mul_one] at hh
        rw [abs_of_nonpos (le_of_not_ge h)]
        linarith only [hh]
    · let x:OI:=⟨if 0≤B then ρ else -ρ,by split_ifs <;> constructor <;> linarith⟩
      have hxneg:|x.val|≤ρ:=by unfold x;split_ifs <;> simp [abs_of_nonneg hρ]
      have hx:x∈oContact (oRho ρ):=(o_rho_contact ρ hρ hρ1 x).mpr (Or.inr hxneg)
      have hh:=o_support_ge (oRho ρ) (-((oAffine A B).toContinuousMapOn (Icc (-1:ℝ) 1))) hE hx
      rw [oSign,o_rho_norm ρ hρ hρ1,div_one,ContinuousMap.neg_apply,(o_rho_peaks ρ hρ hρ1 x).2.mpr hxneg] at hh
      change (-1:ℝ)*(-(oAffine A B).eval x.val)≤_ at hh
      rw [o_affine_eval,neg_mul_neg,one_mul] at hh
      change A+B*x.val≤oB (oRho ρ) ((oAffine A B).toContinuousMapOn (Icc (-1:ℝ) 1)) at hh
      by_cases h:0≤B
      · have hv:x.val=ρ:=by simp [x,h]
        rw [hv] at hh
        rw [abs_of_nonneg h,mul_comm ρ B]
        exact hh
      · have hv:x.val= -ρ:=by simp [x,h]
        rw [hv] at hh
        rw [abs_of_nonpos (le_of_not_ge h)]
        linarith only [hh]

theorem o_rho_ratio_lower (ρ:ℝ) (_hρ:0≤ρ) (hρ1:ρ<1) (A β:ℝ) (hβ:0≤β) :
    ((1+ρ)/(3-ρ))*(|A|+β)≤max (-A+β) (A+ρ*β) := by
  have hd:0<3-ρ:=by linarith
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).2
  by_cases hA:0≤A
  · rw [abs_of_nonneg hA]
    by_cases h:2*A≤(1-ρ)*β
    · have hh:=mul_le_mul_of_nonneg_right (le_max_left (-A+β) (A+ρ*β)) hd.le
      nlinarith only [h,hh]
    · have hh:=mul_le_mul_of_nonneg_right (le_max_right (-A+β) (A+ρ*β)) hd.le
      have h':(1-ρ)*β≤2*A:=le_of_not_ge h
      have hh':(1-ρ)*((1-ρ)*β)≤(1-ρ)*(2*A):=mul_le_mul_of_nonneg_left h' (by linarith)
      nlinarith only [hh,hh']
  · have hA':A≤0:=le_of_not_ge hA
    rw [abs_of_nonpos hA']
    have hh:=mul_le_mul_of_nonneg_right (le_max_left (-A+β) (A+ρ*β)) hd.le
    have hc:=mul_le_mul_of_nonneg_right (show 1+ρ≤3-ρ by linarith) (show 0≤-A+β by linarith)
    nlinarith only [hh,hc]

theorem o_rho_ratio_attains (ρ:ℝ) (_hρ:0≤ρ) (hρ1:ρ<1) :
    max (-(1-ρ)/2+1) ((1-ρ)/2+ρ)=((1+ρ)/(3-ρ))*(|(1-ρ)/2|+1) := by
  rw [abs_of_nonneg (by linarith : 0≤(1-ρ)/2),max_eq_left (by linarith)]
  field_simp [show 3-ρ≠0 by linarith]
  ring

theorem o_rho_optimum (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ<1) :
    IsGreatest {c:ℝ|snStrong 1 (oRho ρ) 0 c} ((1+ρ)/(3-ρ)) := by
  let c:ℝ:=(1+ρ)/(3-ρ)
  have hc:0<c:=div_pos (by linarith) (by linarith)
  have hp:=o_rho_best ρ hρ hρ1
  have hr:oResidual (oRho ρ) 0=oRho ρ:=by ext x;simp[oResidual]
  have hE:0<‖oRho ρ‖:=by rw[o_rho_norm ρ hρ hρ1];norm_num
  constructor
  · apply (o_resStrong_iff (oRho ρ) 0 1 hp c).mpr
    rw [hr]
    intro q hq
    obtain ⟨p,hp',rfl⟩:=mem_poly_space.mp hq
    obtain ⟨B,A,rfl⟩:=exists_eq_X_add_C_of_natDegree_le_one hp'
    have he:Polynomial.C B*X+Polynomial.C A=oAffine A B:=by unfold oAffine;ring
    rw [he]
    have hh:=o_rho_ratio_lower ρ hρ hρ1 A |B| (abs_nonneg _)
    rw [←o_affine_norm A B,←o_rho_B_affine ρ hρ hρ1 A B] at hh
    exact (add_le_add_right hh ‖oRho ρ‖).trans (o_B_residual_lower _ _ hE)
  · intro d hd
    have hs:= (o_resStrong_iff (oRho ρ) 0 1 hp d).mp hd
    rw [hr] at hs
    let A:ℝ:=(1-ρ)/2
    let q:OC:=(oAffine A 1).toContinuousMapOn (Icc (-1:ℝ) 1)
    have hq:q∈OP (-1) 1 1:=mem_poly_space.mpr ⟨oAffine A 1,o_affine_degree A 1,rfl⟩
    have h:=o_B_ge_strong (oRho ρ) 1 hE d hs q hq
    change d*snNorm (a:=(-1:ℝ)) (b:=1) (oAffine A 1)≤oB (oRho ρ) q at h
    change _≤oB (oRho ρ) ((oAffine A 1).toContinuousMapOn (Icc (-1:ℝ) 1)) at h
    rw [o_affine_norm A 1,o_rho_B_affine ρ hρ hρ1 A 1,abs_one] at h
    have he: max (-A+1) (A+ρ*1)=c*(|A|+1):=by unfold A c;simpa only [neg_div,mul_one] using o_rho_ratio_attains ρ hρ hρ1
    rw [he] at h
    exact le_of_mul_le_mul_right h (by positivity)

def oF1 : OC where
  toFun x:=2*|x.val|-1
  continuous_toFun:=by fun_prop

def oF2 : OC where
  toFun x:=max (-1) (4*|x.val|-3)
  continuous_toFun:=by fun_prop

theorem o_f1_eq : oF1=oRho 0 := by
  ext x
  change 2*|x.val|-1=max (-1) (2*(|x.val|-0)/(1-0)-1)
  simp only [sub_zero,div_one]
  exact (max_eq_right (by nlinarith [abs_nonneg x.val])).symm

theorem o_f2_eq : oF2=oRho (1/2) := by
  ext x
  change max (-1) (4*|x.val|-3)=max (-1) (2*(|x.val|-1/2)/(1-1/2)-1)
  congr 1
  ring

/-- Math Workspace anchor: h-bd36c66537fb8d1c
真实 f₁=2|x|−1 与 f₂=max(−1,4|x|−3) 在一次空间均以0最佳、E=1；全接触峰不同，最优强常数分别1/3和3/5。 -/
theorem o_extra_contact_constants :
    IsBestPolynomial 1 oF1 0 ∧ IsBestPolynomial 1 oF2 0 ∧
    IsGreatest {c:ℝ|snStrong 1 oF1 0 c} (1/3) ∧ IsGreatest {c:ℝ|snStrong 1 oF2 0 c} (3/5) := by
  rw [o_f1_eq,o_f2_eq]
  refine ⟨o_rho_best 0 (by norm_num) (by norm_num),o_rho_best (1/2) (by norm_num) (by norm_num),?_,?_⟩
  · have h:=o_rho_optimum 0 (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · have h:=o_rho_optimum (1/2) (by norm_num) (by norm_num)
    norm_num at h
    exact h

end ExampleExtraPeaks

theorem o_vertex_unique {n:ℕ} (v:Fin (n+2)→ℝ) (hv:Function.Injective v) (σ:ℝ)
    (i:Fin (n+2)) (p:ℝ[X]) (hp:p.natDegree≤n)
    (h:∀ j,j≠i→p.eval (v j)= -snSign σ j) : p=oVertex v σ i := by
  unfold oVertex
  apply Lagrange.eq_interpolate_of_eval_eq (s:=Finset.univ.erase i) (fun j=>-snSign σ j) hv.injOn
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast (show n<n+2-1 by omega))
  · intro j hj
    exact h j (Finset.mem_erase.mp hj).1

theorem o_cubic_derivative (x:ℝ) :
    HasDerivAt (fun y:ℝ=>y^3-3*y/4) (3*x^2-3/4) x := by
  convert (hasDerivAt_pow 3 x).sub (((hasDerivAt_id x).const_mul (3:ℝ)).div_const 4) using 1; norm_num

theorem o_tiny_five_data (ε:ℝ) (hε:0<ε) (hε1:ε<1) :
    oTiny ε (⟨-1,by norm_num⟩:OI)=0 ∧
    oTiny ε (⟨-ε,by constructor <;> linarith⟩:OI)=1 ∧
    oTiny ε (⟨0,by norm_num⟩:OI)= -1 ∧
    oTiny ε (⟨ε,by constructor <;> linarith⟩:OI)=1 ∧
    oTiny ε (⟨1,by norm_num⟩:OI)=0 := by
  refine ⟨?_,?_,o_tiny_zero ε hε hε1,?_,?_⟩
  · rw [o_tiny_outer ε hε hε1 _ (by norm_num;linarith)]
    norm_num
  · exact (o_tiny_peaks ε hε hε1 _).1.mpr (by norm_num [abs_of_pos hε])
  · exact (o_tiny_peaks ε hε hε1 _).1.mpr (by norm_num [abs_of_pos hε])
  · rw [o_tiny_outer ε hε hε1 _ (by norm_num;linarith)]
    norm_num

end
end MathLibrary.ApproximationTheory.OptimalStrongUnicity
