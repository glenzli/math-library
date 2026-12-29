import MathLibrary.MathematicalEconomics.SupportingPrices
open Set Filter Topology BigOperators
namespace MathLibrary.MathematicalEconomics

noncomputable def fixed_line_cost (F κ q : ℝ) : ℝ :=
  if q=0 then 0 else F+κ*q
noncomputable def fixed_line_profit (F κ p q : ℝ) : ℝ :=
  p*q-fixed_line_cost F κ q
noncomputable def fixed_line_threshold (K F κ : ℝ) : ℝ := κ+F/K

theorem fixed_line_profit_zero (F κ p : ℝ) : fixed_line_profit F κ p 0=0 := by
  simp [fixed_line_profit,fixed_line_cost]

theorem fixed_line_profit_nonzero (F κ p q : ℝ) (hq:q≠0) :
    fixed_line_profit F κ p q=(p-κ)*q-F := by
  simp [fixed_line_profit,fixed_line_cost,hq]
  ring

theorem fixed_line_threshold_positive (K F κ : ℝ) (hK:0<K) (hF:0<F) :
    κ<fixed_line_threshold K F κ := by
  unfold fixed_line_threshold
  linarith [div_pos hF hK]

theorem fixed_line_threshold_profit (K F κ p : ℝ) (hK:0<K) :
    fixed_line_profit F κ p K=(p-fixed_line_threshold K F κ)*K := by
  rw [fixed_line_profit_nonzero F κ p K hK.ne']
  unfold fixed_line_threshold
  field_simp [hK.ne']
  ring

theorem fixed_line_below_threshold (K F κ p : ℝ) (hK:0<K) (hF:0<F)
    (hp:p<fixed_line_threshold K F κ) {q:ℝ} (hq:q∈Icc 0 K) (hpos:0<q) :
    fixed_line_profit F κ p q<0 := by
  rw [fixed_line_profit_nonzero F κ p q hpos.ne']
  by_cases h:p≤κ
  · have H:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hpos.le
    linarith
  · have H:=mul_le_mul_of_nonneg_left hq.2 (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))
    have hk := fixed_line_threshold_profit K F κ p hK
    rw [fixed_line_profit_nonzero F κ p K hK.ne'] at hk
    have HH := mul_neg_of_neg_of_pos (sub_neg.mpr hp) hK
    linarith

theorem fixed_line_threshold_interior (K F κ : ℝ) (hK:0<K) (hF:0<F)
    {q:ℝ} (hq:0<q) (hqK:q<K) :
    fixed_line_profit F κ (fixed_line_threshold K F κ) q<0 := by
  rw [fixed_line_profit_nonzero F κ _ q hq.ne']
  unfold fixed_line_threshold
  have H := mul_lt_mul_of_pos_left hqK (div_pos hF hK)
  have he : F/K*K=F := div_mul_cancel₀ _ hK.ne'
  linarith

theorem fixed_line_above_threshold (K F κ p : ℝ) (hK:0<K) (hF:0<F)
    (hp:fixed_line_threshold K F κ<p) {q:ℝ} (hq:q∈Icc 0 K) (hlt:q<K) :
    fixed_line_profit F κ p q<fixed_line_profit F κ p K := by
  by_cases hz:q=0
  · subst q
    rw [fixed_line_profit_zero,fixed_line_threshold_profit K F κ p hK]
    exact mul_pos (sub_pos.mpr hp) hK
  · rw [fixed_line_profit_nonzero F κ p q hz,fixed_line_profit_nonzero F κ p K hK.ne']
    have H := (fixed_line_threshold_positive K F κ hK hF).trans hp
    linarith [mul_lt_mul_of_pos_left hlt (sub_pos.mpr H)]

/-- Math Workspace anchor: h-4067122f3e8bd3e6 — fixed_line_supply_jump. -/
theorem fixed_line_supply_jump (K F κ p : ℝ) (hK:0<K) (hF:0<F) (_hκ:0≤κ) :
    (p<fixed_line_threshold K F κ →
      profit_maximizers (fixed_line_profit F κ p) (Icc 0 K)={0}) ∧
    (fixed_line_threshold K F κ<p →
      profit_maximizers (fixed_line_profit F κ p) (Icc 0 K)={K}) ∧
    (p=fixed_line_threshold K F κ →
      profit_maximizers (fixed_line_profit F κ p) (Icc 0 K)={0,K}) := by
  refine ⟨?_,?_,?_⟩
  · intro hp
    ext q
    constructor
    · rintro ⟨hq,hm⟩
      by_contra hn
      rw [mem_singleton_iff] at hn
      have hpq := fixed_line_below_threshold K F κ p hK hF hp hq
        (lt_of_le_of_ne hq.1 (Ne.symm hn))
      have H := hm 0 ⟨le_rfl,hK.le⟩
      rw [fixed_line_profit_zero] at H
      linarith
    · rintro rfl
      refine ⟨⟨le_rfl,hK.le⟩,?_⟩
      intro r hr
      rw [fixed_line_profit_zero]
      rcases eq_or_lt_of_le hr.1 with h|h
      · simp [←h,fixed_line_profit_zero]
      · exact (fixed_line_below_threshold K F κ p hK hF hp hr h).le
  · intro hp
    ext q
    constructor
    · rintro ⟨hq,hm⟩
      by_contra hn
      rw [mem_singleton_iff] at hn
      have H := fixed_line_above_threshold K F κ p hK hF hp hq (lt_of_le_of_ne hq.2 hn)
      exact (not_le_of_gt H) (hm K ⟨hK.le,le_rfl⟩)
    · intro hq
      rw [mem_singleton_iff] at hq
      subst q
      refine ⟨⟨hK.le,le_rfl⟩,?_⟩
      intro r hr
      rcases eq_or_lt_of_le hr.2 with h|h
      · rw [h]
      · exact (fixed_line_above_threshold K F κ p hK hF hp hr h).le
  · rintro rfl
    have hz := fixed_line_profit_zero F κ (fixed_line_threshold K F κ)
    have htop : fixed_line_profit F κ (fixed_line_threshold K F κ) K=0 := by
      rw [fixed_line_threshold_profit K F κ _ hK,sub_self,zero_mul]
    ext q
    constructor
    · rintro ⟨hq,hm⟩
      rcases eq_or_lt_of_le hq.1 with h|h
      · simp [←h]
      · rcases eq_or_lt_of_le hq.2 with h'|h'
        · simp [h']
        · have H := fixed_line_threshold_interior K F κ hK hF h h'
          have HH := hm 0 ⟨le_rfl,hK.le⟩
          rw [hz] at HH
          linarith
    · intro h
      have hq : q=0 ∨ q=K := by simpa using h
      have hmem : q∈Icc 0 K := by rcases hq with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
      have hval : fixed_line_profit F κ (fixed_line_threshold K F κ) q=0 := by
        rcases hq with rfl|rfl
        · exact hz
        · exact htop
      refine ⟨hmem,?_⟩
      intro r hr
      rw [hval]
      rcases eq_or_lt_of_le hr.1 with h|h
      · rw [←h,hz]
      · rcases eq_or_lt_of_le hr.2 with h'|h'
        · rw [h',htop]
        · exact (fixed_line_threshold_interior K F κ hK hF h h').le

theorem fixed_line_profit_value (K F κ p : ℝ) (hK:0<K) (hF:0<F) (hκ:0≤κ) :
    IsGreatest (fixed_line_profit F κ p '' Icc 0 K) (max 0 ((p-fixed_line_threshold K F κ)*K)) := by
  have hz := fixed_line_profit_zero F κ p
  have htop := fixed_line_threshold_profit K F κ p hK
  rcases le_total p (fixed_line_threshold K F κ) with h|h
  · have H : (p-fixed_line_threshold K F κ)*K≤0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hK.le
    rw [max_eq_left H]
    refine ⟨⟨0,⟨le_rfl,hK.le⟩,hz⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    rcases eq_or_lt_of_le h with he|hl
    · have hm : (0:ℝ)∈profit_maximizers (fixed_line_profit F κ p) (Icc 0 K) := by
        rw [(fixed_line_supply_jump K F κ p hK hF hκ).2.2 he]; simp
      have HH := hm.2 q hq
      rwa [hz] at HH
    · have hm : (0:ℝ)∈profit_maximizers (fixed_line_profit F κ p) (Icc 0 K) := by
        rw [(fixed_line_supply_jump K F κ p hK hF hκ).1 hl]; simp
      have HH := hm.2 q hq
      rwa [hz] at HH
  · have H : 0≤(p-fixed_line_threshold K F κ)*K := mul_nonneg (sub_nonneg.mpr h) hK.le
    rw [max_eq_right H]
    refine ⟨⟨K,⟨hK.le,le_rfl⟩,htop⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    rcases eq_or_lt_of_le h with he|hl
    · have hm : K∈profit_maximizers (fixed_line_profit F κ p) (Icc 0 K) := by
        rw [(fixed_line_supply_jump K F κ p hK hF hκ).2.2 he.symm]; simp
      have HH := hm.2 q hq
      rwa [htop] at HH
    · have hm : K∈profit_maximizers (fixed_line_profit F κ p) (Icc 0 K) := by
        rw [(fixed_line_supply_jump K F κ p hK hF hκ).2.1 hl]; simp
      have HH := hm.2 q hq
      rwa [htop] at HH


theorem strict_concave_qty_tangent {v : ℝ→ℝ} {K q d : ℝ}
    (hC : StrictConcaveOn ℝ (Icc 0 K) v) (hq:q∈Icc 0 K)
    (hd:HasDerivWithinAt v d (Icc 0 K) q) {z:ℝ} (hz:z∈Icc 0 K) (hne:z≠q) :
    v z<v q+d*(z-q) := by
  rcases lt_or_gt_of_ne hne with h|h
  · have H := hC.lt_slope_of_hasDerivWithinAt hz hq h hd
    rw [slope_def_field] at H
    have HH := (lt_div_iff₀ (sub_pos.mpr h)).mp H
    linarith
  · have H := hC.slope_lt_of_hasDerivWithinAt hq hz h hd
    rw [slope_def_field] at H
    have HH := (div_lt_iff₀ (sub_pos.mpr h)).mp H
    linarith

theorem fixed_line_social_unique (K F κ q : ℝ) (v : ℝ→ℝ)
    (hq:q∈Ioo 0 K) (hconc : StrictConcaveOn ℝ (Icc 0 K) v)
    (hder : HasDerivWithinAt v κ (Icc 0 K) q)
    (hv0:v 0=0) (hgap:F<v q-κ*q) :
    ∀ z∈Icc 0 K, v z-fixed_line_cost F κ z≤v q-fixed_line_cost F κ q ∧
      (v z-fixed_line_cost F κ z=v q-fixed_line_cost F κ q ↔ z=q) := by
  have hq' : q∈Icc 0 K := ⟨hq.1.le,hq.2.le⟩
  intro z hz
  by_cases he:z=q
  · subst z
    simp
  · have H : v z-fixed_line_cost F κ z<v q-fixed_line_cost F κ q := by
      by_cases hzero:z=0
      · subst z
        simp [fixed_line_cost,hq.1.ne',hv0]
        linarith
      · simp only [fixed_line_cost,if_neg hzero,if_neg hq.1.ne']
        have HH:=strict_concave_qty_tangent hconc hq' hder hz he
        linarith
    exact ⟨H.le,⟨fun heq=>False.elim (H.ne heq),fun heq=>False.elim (he heq)⟩⟩

theorem fixed_line_endpoint_derivatives (K F κ q : ℝ) (v d : ℝ→ℝ)
    (hK:0<K) (hF:0<F) (hq:q∈Ioo 0 K)
    (hconc:StrictConcaveOn ℝ (Icc 0 K) v)
    (hd:∀ z∈Icc 0 K,HasDerivWithinAt v (d z) (Icc 0 K) z)
    (hder:d q=κ) (hv0:v 0=0) (hgap:F<v q-κ*q) :
    d K<κ ∧ fixed_line_threshold K F κ<d 0 := by
  have hq' : q∈Icc 0 K := ⟨hq.1.le,hq.2.le⟩
  have hK' : K∈Icc 0 K := ⟨hK.le,le_rfl⟩
  have h0' : (0:ℝ)∈Icc 0 K := ⟨le_rfl,hK.le⟩
  have h1 := hconc.lt_slope_of_hasDerivWithinAt hq' hK' hq.2 (hd K hK')
  have h2 := hconc.slope_lt_of_hasDerivWithinAt hq' hK' hq.2 (hd q hq')
  have h3 := hconc.concaveOn.slope_le_of_hasDerivWithinAt h0' hq' hq.1 (hd 0 h0')
  rw [hder] at h2
  rw [slope_def_field,hv0,sub_zero,sub_zero] at h3
  have H := (div_le_iff₀ hq.1).mp h3
  have hp : 0<d 0-κ := by
    have hh : F<(d 0-κ)*q := by linarith
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hq.1.le]
  have HH:=mul_lt_mul_of_pos_left hq.2 hp
  refine ⟨h1.trans h2,?_⟩
  unfold fixed_line_threshold
  have HH' : F<(d 0-κ)*K := by linarith
  have HH'' := (div_lt_iff₀ hK).mpr HH'
  linarith

/-- Math Workspace anchor: h-a1a35cf74f9d631c — fixed_line_no_clearing. -/
theorem fixed_line_no_clearing (K F κ q : ℝ) (v d : ℝ→ℝ)
    (hK:0<K) (hF:0<F) (hκ:0≤κ) (hq:q∈Ioo 0 K)
    (hconc:StrictConcaveOn ℝ (Icc 0 K) v)
    (hd:∀ z∈Icc 0 K,HasDerivWithinAt v (d z) (Icc 0 K) z)
    (hder:d q=κ) (hv0:v 0=0) (hgap:F<v q-κ*q) :
    (∀ z∈Icc 0 K, v z-fixed_line_cost F κ z≤v q-fixed_line_cost F κ q ∧
      (v z-fixed_line_cost F κ z=v q-fixed_line_cost F κ q ↔ z=q)) ∧
    d K<κ ∧ fixed_line_threshold K F κ<d 0 ∧
    ¬∃ p z, scalar_quasilinear_clearing v (fixed_line_cost F κ) K K p z := by
  have hq' : q∈Icc 0 K := ⟨hq.1.le,hq.2.le⟩
  have H := hd q hq'
  rw [hder] at H
  have Hsoc := fixed_line_social_unique K F κ q v hq hconc H hv0 hgap
  obtain ⟨hdK,hd0⟩ := fixed_line_endpoint_derivatives K F κ q v d hK hF hq hconc hd hder hv0 hgap
  refine ⟨Hsoc,hdK,hd0,?_⟩
  rintro ⟨p,z,hcl⟩
  have hopt := scalar_clearing_welfare v (fixed_line_cost F κ) K K p z hcl
  have hm := hopt (show q∈Icc 0 (min K K) by simpa)
  change v q-fixed_line_cost F κ q≤v z-fixed_line_cost F κ z at hm
  have he := (Hsoc z hcl.2.1).2.mp (le_antisymm (Hsoc z hcl.2.1).1 hm)
  subst z
  have Hfirm : q∈profit_maximizers (fixed_line_profit F κ p) (Icc 0 K) := ⟨hq',hcl.2.2.2.2⟩
  rcases lt_trichotomy p (fixed_line_threshold K F κ) with h|h|h
  · rw [(fixed_line_supply_jump K F κ p hK hF hκ).1 h,mem_singleton_iff] at Hfirm
    exact hq.1.ne' Hfirm
  · rw [(fixed_line_supply_jump K F κ p hK hF hκ).2.2 h] at Hfirm
    rcases (show q=0 ∨ q=K by simpa using Hfirm) with H|H
    · exact hq.1.ne' H
    · exact hq.2.ne H
  · rw [(fixed_line_supply_jump K F κ p hK hF hκ).2.1 h,mem_singleton_iff] at Hfirm
    exact hq.2.ne Hfirm

noncomputable def convexified_line_cost (K F κ q : ℝ) : ℝ := fixed_line_threshold K F κ*q
noncomputable def convexified_line_profit (K F κ p q : ℝ) : ℝ := p*q-convexified_line_cost K F κ q

/-- Math Workspace anchor: h-1a0d2d065c00bef9 — fixed_line_convex_underbound. -/
theorem fixed_line_convex_underbound (K F κ : ℝ) (hK:0<K) (hF:0<F) :
    ConvexOn ℝ (Icc 0 K) (convexified_line_cost K F κ) ∧
    (∀ q∈Icc 0 K,convexified_line_cost K F κ q≤fixed_line_cost F κ q) ∧
    (∀ G : ℝ→ℝ, ConvexOn ℝ (Icc 0 K) G →
      (∀ q∈Icc 0 K,G q≤fixed_line_cost F κ q) →
      ∀ q∈Icc 0 K,G q≤convexified_line_cost K F κ q) := by
  refine ⟨⟨convex_Icc _ _,?_⟩,?_,?_⟩
  · intro x _ y _ a b _ _ _
    unfold convexified_line_cost
    simp only [smul_eq_mul]
    ring_nf
    rfl
  · intro q hq
    by_cases hzero:q=0
    · simp [hzero,convexified_line_cost,fixed_line_cost]
    · unfold convexified_line_cost fixed_line_cost fixed_line_threshold
      rw [if_neg hzero]
      have H := mul_le_mul_of_nonneg_left hq.2 (div_nonneg hF.le hK.le)
      have he : F/K*K=F := div_mul_cancel₀ _ hK.ne'
      linarith
  · intro G hG hbound q hq
    let b:=q/K
    have hb:0≤b := div_nonneg hq.1 hK.le
    have hb1:b≤1 := (div_le_iff₀ hK).mpr (by simpa using hq.2)
    have h0 : (0:ℝ)∈Icc 0 K := ⟨le_rfl,hK.le⟩
    have hK' : K∈Icc 0 K := ⟨hK.le,le_rfl⟩
    have he : (1-b) • (0:ℝ)+b • K=q := by
      simp [b,smul_eq_mul,div_mul_cancel₀ _ hK.ne']
    have H := hG.2 h0 hK' (by linarith : 0≤1-b) hb (by ring : (1-b)+b=1)
    rw [he] at H
    simp only [smul_eq_mul] at H
    have h1 := hbound 0 h0
    have h2 := hbound K hK'
    simp [fixed_line_cost,hK.ne'] at h1 h2
    have H' : (1-b)*G 0+b*G K≤b*(F+κ*K) := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤1-b by linarith) h1,
        mul_le_mul_of_nonneg_left h2 hb]
    have hE : b*(F+κ*K)=convexified_line_cost K F κ q := by
      unfold b convexified_line_cost fixed_line_threshold
      field_simp [hK.ne']
      ring
    exact H.trans (H'.trans_eq hE)

theorem convexified_line_profit_value (K F κ p : ℝ) (hK:0<K) :
    IsGreatest (convexified_line_profit K F κ p '' Icc 0 K)
      (max 0 ((p-fixed_line_threshold K F κ)*K)) := by
  have he (q:ℝ) : convexified_line_profit K F κ p q=(p-fixed_line_threshold K F κ)*q := by
    unfold convexified_line_profit convexified_line_cost
    ring
  rcases le_total p (fixed_line_threshold K F κ) with h|h
  · have H := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hK.le
    rw [max_eq_left H]
    refine ⟨⟨0,⟨le_rfl,hK.le⟩,by simp [he]⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hz.1
  · have H := mul_nonneg (sub_nonneg.mpr h) hK.le
    rw [max_eq_right H]
    refine ⟨⟨K,⟨hK.le,le_rfl⟩,he K⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [he]
    exact mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr h)

theorem fixed_line_convexified_same_profit (K F κ p : ℝ) (hK:0<K) (hF:0<F) (hκ:0≤κ) :
    sSup (fixed_line_profit F κ p '' Icc 0 K)=sSup (convexified_line_profit K F κ p '' Icc 0 K) ∧
    profit_maximizers (convexified_line_profit K F κ (fixed_line_threshold K F κ)) (Icc 0 K)=Icc 0 K ∧
    profit_maximizers (fixed_line_profit F κ (fixed_line_threshold K F κ)) (Icc 0 K)={0,K} := by
  refine ⟨(fixed_line_profit_value K F κ p hK hF hκ).csSup_eq.trans
    (convexified_line_profit_value K F κ p hK).csSup_eq.symm,?_,
    (fixed_line_supply_jump K F κ (fixed_line_threshold K F κ) hK hF hκ).2.2 rfl⟩
  ext q
  constructor
  · exact And.left
  · intro hq
    exact ⟨hq,by intro z _; simp [convexified_line_profit,convexified_line_cost]⟩


noncomputable def fixed_example_benefit (q:ℝ) : ℝ := 5*q-q^2/2

theorem fixed_example_strict_concave :
    StrictConcaveOn ℝ (Icc 0 4) fixed_example_benefit := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ hxy a b ha hb hab
  unfold fixed_example_benefit
  simp only [smul_eq_mul]
  have H : 0<a*b*(x-y)^2/2 := div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))) (by norm_num)
  have he : 5*(a*x+b*y)-(a*x+b*y)^2/2-
      (a*(5*x-x^2/2)+b*(5*y-y^2/2)) = a*b*(x-y)^2/2 := by
    have hA : a=1-b := by linarith
    rw [hA]
    ring
  linarith

theorem fixed_example_deriv (q : ℝ) :
    HasDerivAt fixed_example_benefit (5-q) q := by
  unfold fixed_example_benefit
  convert ((hasDerivAt_const q (5:ℝ)).mul (hasDerivAt_id q)).sub
    (((hasDerivAt_id q).pow 2).div_const 2) using 1
  simp only [id_eq]
  ring

theorem fixed_example_buyer_price :
    ∀ p : ℝ, IsMaxOn (fun z=>fixed_example_benefit z-p*z) (Icc 0 4) 3 ↔ p=2 := by
  intro p
  constructor
  · intro hm
    have hlocal := hm.isLocalMax (Icc_mem_nhds (by norm_num:(0:ℝ)<3) (by norm_num:(3:ℝ)<4))
    have hd := (fixed_example_deriv 3).sub ((hasDerivAt_const (3:ℝ) p).mul (hasDerivAt_id (3:ℝ)))
    have H := hlocal.hasDerivAt_eq_zero hd
    simp at H
    linarith
  · rintro rfl z _
    change fixed_example_benefit z-2*z≤fixed_example_benefit 3-2*3
    unfold fixed_example_benefit
    nlinarith [sq_nonneg (z-3)]

/-- Math Workspace anchor: h-05ee1f768314c874 — fixed_example_no_equilibrium. -/
theorem fixed_example_no_equilibrium :
    (∀ q∈Icc (0:ℝ) 4,
      fixed_example_benefit q-fixed_line_cost 2 2 q≤5/2 ∧
      (fixed_example_benefit q-fixed_line_cost 2 2 q=5/2 ↔ q=3)) ∧
    ¬(∃ p q,scalar_quasilinear_clearing fixed_example_benefit (fixed_line_cost 2 2) 4 4 p q) ∧
    fixed_line_threshold 4 2 2=5/2 ∧
    (∀ p,IsMaxOn (fun z=>fixed_example_benefit z-p*z) (Icc 0 4) 3 ↔ p=2) := by
  have H := fixed_line_no_clearing 4 2 2 3 fixed_example_benefit (fun q=>5-q)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fixed_example_strict_concave
    (fun q _=>(fixed_example_deriv q).hasDerivWithinAt) (by norm_num)
    (by norm_num [fixed_example_benefit]) (by norm_num [fixed_example_benefit])
  have he : fixed_example_benefit 3-fixed_line_cost 2 2 3=5/2 := by
    norm_num [fixed_example_benefit,fixed_line_cost]
  refine ⟨?_,H.2.2.2,by norm_num [fixed_line_threshold],fixed_example_buyer_price⟩
  intro q hq
  simpa [he] using H.1 q hq

/-- Math Workspace anchor: h-a2290eab261ef745 — fixed_startup_exercise_13_1. -/
theorem fixed_startup_exercise_13_1 :
    profit_maximizers (fixed_line_profit 2 2 2) (Icc 0 4)={0} ∧
    sSup (fixed_line_profit 2 2 2 '' Icc 0 4)=0 ∧
    profit_maximizers (fixed_line_profit 2 2 (5/2)) (Icc 0 4)={0,4} ∧
    sSup (fixed_line_profit 2 2 (5/2) '' Icc 0 4)=0 ∧
    fixed_line_profit 2 2 (5/2) 2 = -1 ∧
    profit_maximizers (fixed_line_profit 2 2 3) (Icc 0 4)={4} ∧
    sSup (fixed_line_profit 2 2 3 '' Icc 0 4)=2 := by
  have hK : (0:ℝ)<4 := by norm_num
  have hF : (0:ℝ)<2 := by norm_num
  have hκ : (0:ℝ)≤2 := by norm_num
  have hthreshold : fixed_line_threshold 4 2 2=5/2 := by norm_num [fixed_line_threshold]
  refine ⟨(fixed_line_supply_jump 4 2 2 2 hK hF hκ).1 (by rw [hthreshold]; norm_num),?_,
    (fixed_line_supply_jump 4 2 2 (5/2) hK hF hκ).2.2 hthreshold.symm,?_,
    by norm_num [fixed_line_profit,fixed_line_cost],
    (fixed_line_supply_jump 4 2 2 3 hK hF hκ).2.1 (by rw [hthreshold]; norm_num),?_⟩
  · rw [(fixed_line_profit_value 4 2 2 2 hK hF hκ).csSup_eq,hthreshold]
    norm_num
  · rw [(fixed_line_profit_value 4 2 2 (5/2) hK hF hκ).csSup_eq,hthreshold]
    norm_num
  · rw [(fixed_line_profit_value 4 2 2 3 hK hF hκ).csSup_eq,hthreshold]
    norm_num

theorem convexified_example_surplus_unique (q:ℝ) (_hq:q∈Icc 0 4) :
    fixed_example_benefit q-convexified_line_cost 4 2 2 q≤25/8 ∧
      (fixed_example_benefit q-convexified_line_cost 4 2 2 q=25/8 ↔ q=5/2) := by
  norm_num [fixed_example_benefit,convexified_line_cost,fixed_line_threshold]
  have H : (25:ℝ)/8-(5*q-q^2/2-(5/2)*q)=(q-5/2)^2/2 := by ring
  refine ⟨by nlinarith [sq_nonneg (q-5/2)],?_⟩
  constructor
  · intro he
    have HH : (q-5/2)^2=0 := by nlinarith
    linarith [sq_eq_zero_iff.mp HH]
  · rintro rfl; norm_num

theorem convexified_example_clearing :
    scalar_quasilinear_clearing fixed_example_benefit (convexified_line_cost 4 2 2) 4 4 (5/2) (5/2) ∧
    ∀ p q, scalar_quasilinear_clearing fixed_example_benefit (convexified_line_cost 4 2 2) 4 4 p q →
      p=5/2 ∧ q=5/2 := by
  refine ⟨?_,?_⟩
  · refine ⟨by norm_num,by norm_num,by norm_num,?_,?_⟩
    · intro z _
      change fixed_example_benefit z-(5/2)*z≤fixed_example_benefit (5/2)-(5/2)*(5/2)
      unfold fixed_example_benefit
      nlinarith [sq_nonneg (z-5/2)]
    · intro z _
      change (5/2)*z-convexified_line_cost 4 2 2 z≤(5/2)*(5/2)-convexified_line_cost 4 2 2 (5/2)
      norm_num [convexified_line_cost,fixed_line_threshold]
  · intro p q H
    have hopt := scalar_clearing_welfare _ _ _ _ _ _ H
    have Hq := hopt (show (5/2:ℝ)∈Icc 0 (min 4 4) by norm_num)
    change fixed_example_benefit (5/2)-convexified_line_cost 4 2 2 (5/2)≤
      fixed_example_benefit q-convexified_line_cost 4 2 2 q at Hq
    have he : fixed_example_benefit (5/2)-convexified_line_cost 4 2 2 (5/2)=25/8 := by
      norm_num [fixed_example_benefit,convexified_line_cost,fixed_line_threshold]
    rw [he] at Hq
    have hq := (convexified_example_surplus_unique q H.2.1).2.mp
      (le_antisymm (convexified_example_surplus_unique q H.2.1).1 Hq)
    subst q
    have hb:=H.2.2.2.1.isLocalMax (Icc_mem_nhds (by norm_num:(0:ℝ)<5/2) (by norm_num:(5/2:ℝ)<4))
    have hd := (fixed_example_deriv (5/2)).sub ((hasDerivAt_const (5/2:ℝ) p).mul
      (hasDerivAt_id (5/2:ℝ)))
    have hh := hb.hasDerivAt_eq_zero hd
    simp at hh
    exact ⟨by linarith,rfl⟩

/-- Math Workspace anchor: h-f9cd7e725e4c918a — fixed_startup_exercise_13_2. -/
theorem fixed_startup_exercise_13_2 :
    (∀ q∈Icc (0:ℝ) 4,
      fixed_example_benefit q-fixed_line_cost 2 2 q≤5/2 ∧
      (fixed_example_benefit q-fixed_line_cost 2 2 q=5/2 ↔ q=3)) ∧
    (∀ q∈Icc (0:ℝ) 4,
      fixed_example_benefit q-convexified_line_cost 4 2 2 q≤25/8 ∧
      (fixed_example_benefit q-convexified_line_cost 4 2 2 q=25/8 ↔ q=5/2)) ∧
    (25/8:ℝ)-5/2=5/8 ∧
    scalar_quasilinear_clearing fixed_example_benefit (convexified_line_cost 4 2 2) 4 4 (5/2) (5/2) ∧
    (∀ p q, scalar_quasilinear_clearing fixed_example_benefit (convexified_line_cost 4 2 2) 4 4 p q →
      p=5/2 ∧ q=5/2) ∧
    ¬∃ p q,scalar_quasilinear_clearing fixed_example_benefit (fixed_line_cost 2 2) 4 4 p q := by
  exact ⟨fixed_example_no_equilibrium.1,convexified_example_surplus_unique,by norm_num,
    convexified_example_clearing.1,convexified_example_clearing.2,fixed_example_no_equilibrium.2.1⟩

noncomputable def fixed_line_start_subsidy (F κ p S q : ℝ) : ℝ :=
  fixed_line_profit F κ p q + if q=0 then 0 else S

theorem startup_subsidy_at_marginal {K F κ S q : ℝ} (hK:0<K) (hq:q∈Ioo 0 K) :
    q∈profit_maximizers (fixed_line_start_subsidy F κ κ S) (Icc 0 K) ↔ F≤S := by
  have hq':q∈Icc 0 K := ⟨hq.1.le,hq.2.le⟩
  have hzero : fixed_line_start_subsidy F κ κ S 0=0 := by
    simp [fixed_line_start_subsidy,fixed_line_profit_zero]
  have hp {t:ℝ} (ht:t≠0) : fixed_line_start_subsidy F κ κ S t=S-F := by
    simp [fixed_line_start_subsidy,fixed_line_profit_nonzero F κ κ t ht,ht]
    ring
  constructor
  · rintro ⟨_,hm⟩
    have H := hm 0 ⟨le_rfl,hK.le⟩
    rw [hzero,hp hq.1.ne'] at H
    linarith
  · intro h
    refine ⟨hq',?_⟩
    intro z _
    rw [hp hq.1.ne']
    by_cases hz:z=0
    · subst z; rw [hzero]; linarith
    · rw [hp hz]

theorem fixed_line_unconditional_equiv (K F κ p S : ℝ) :
    profit_maximizers (fun q=>fixed_line_profit F κ p q+S) (Icc 0 K)=
      profit_maximizers (fixed_line_profit F κ p) (Icc 0 K) := by
  ext q
  simp [profit_maximizers]

theorem fixed_buyer_constant_balance_equiv (v : ℝ→ℝ) (K p A : ℝ) :
    profit_maximizers (fun q=>v q-p*q-A) (Icc 0 K)=
      profit_maximizers (fun q=>v q-p*q) (Icc 0 K) := by
  exact startup_sunk_cost_irrelevant _ _ _

/-- Math Workspace anchor: h-a02c26807078fe0c — fixed_startup_exercise_13_4. -/
theorem fixed_startup_exercise_13_4 :
    (∀ p,IsMaxOn (fun z=>fixed_example_benefit z-p*z) (Icc 0 4) 3 ↔ p=2) ∧
    (∀ S, (3:ℝ)∈profit_maximizers (fixed_line_start_subsidy 2 2 2 S) (Icc 0 4) ↔ 2≤S) ∧
    profit_maximizers (fixed_line_start_subsidy 2 2 2 2) (Icc 0 4)=Icc 0 4 ∧
    profit_maximizers (fun q=>fixed_line_profit 2 2 2 q+2) (Icc 0 4)={0} ∧
    profit_maximizers (fun q=>fixed_example_benefit q-2*q-2) (Icc 0 4)=
      profit_maximizers (fun q=>fixed_example_benefit q-2*q) (Icc 0 4) := by
  refine ⟨fixed_example_buyer_price,?_,?_,?_,fixed_buyer_constant_balance_equiv _ _ _ _⟩
  · intro S
    exact startup_subsidy_at_marginal (by norm_num) (by norm_num)
  · have hval (q:ℝ) : fixed_line_start_subsidy 2 2 2 2 q=0 := by
      by_cases hz:q=0
      · simp [hz,fixed_line_start_subsidy,fixed_line_profit_zero]
      · simp [fixed_line_start_subsidy,fixed_line_profit_nonzero 2 2 2 q hz,hz]
    ext q
    simp [profit_maximizers,hval]
  · rw [fixed_line_unconditional_equiv]
    exact fixed_startup_exercise_13_1.1

end MathLibrary.MathematicalEconomics
