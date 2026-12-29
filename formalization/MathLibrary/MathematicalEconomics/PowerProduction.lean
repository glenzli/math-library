import MathLibrary.MathematicalEconomics.WelfareTransfers
import Mathlib.Analysis.MeanInequalities

open Set Filter Topology BigOperators
namespace MathLibrary.MathematicalEconomics

noncomputable def production_power (A a b : ℝ) (x : Goods 1) : ℝ :=
  A*(x 0)^a*(x 1)^b

def production_target (A a b q : ℝ) : Set (Goods 1) :=
  {x | 0≤x ∧ q≤production_power A a b x}

noncomputable def production_cost (A a b r w q : ℝ) : ℝ :=
  sInf (finite_spend (two_goods r w) '' production_target A a b q)

noncomputable def production_optimum (A a b r w q : ℝ) : Set (Goods 1) :=
  {x∈production_target A a b q | finite_spend (two_goods r w) x=production_cost A a b r w q}

noncomputable def unit_power_cost (A a b r w : ℝ) : ℝ :=
  (r/(a/(a+b)))^(a/(a+b))*(w/(b/(a+b)))^(b/(a+b))*A^(-(1/(a+b)))

theorem weights_sum (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    a/(a+b)+b/(a+b)=1 := by
  have h : a+b≠0 := by positivity
  field_simp [h]

theorem two_weight_amgm_equal (t u k l : ℝ) (ht : 0<t) (hu : 0<u) (hs : t+u=1)
    (hk : 0≤k) (hl : 0≤l) :
    k^t*l^u=t*k+u*l ↔ k=l := by
  let weight := two_goods t u
  let z := two_goods k l
  have H := Real.geom_mean_eq_arith_mean_weighted_iff' (Finset.univ : Finset (Fin 2)) weight z
    (fun i _=>two_goods_positive t u ht hu i)
    (by rw [Fin.sum_univ_two]; simpa [weight] using hs)
    (fun i _=>two_goods_nonnegative k l hk hl i)
  rw [Fin.prod_univ_two,Fin.sum_univ_two] at H
  change k^t*l^u=t*k+u*l ↔
    ∀ j∈(Finset.univ : Finset (Fin 2)),z j=t*k+u*l at H
  constructor
  · intro h
    have E := H.mp h
    exact (E 0 (Finset.mem_univ _)).trans (E 1 (Finset.mem_univ _)).symm
  · intro he
    apply H.mpr
    intro j _
    rw [←he,←add_mul,hs,one_mul]
    fin_cases j <;> simp [z,he]

theorem weighted_power_cost_bound (θ η r w k l : ℝ)
    (hθ : 0<θ) (hη : 0<η) (hs : θ+η=1)
    (hr : 0<r) (hw : 0<w) (hk : 0≤k) (hl : 0≤l) :
    ((r/θ)^θ*(w/η)^η)*(k^θ*l^η)≤r*k+w*l ∧
    (((r/θ)^θ*(w/η)^η)*(k^θ*l^η)=r*k+w*l ↔ r*k/θ=w*l/η) := by
  have hk' : 0≤r*k/θ := div_nonneg (mul_nonneg hr.le hk) hθ.le
  have hl' : 0≤w*l/η := div_nonneg (mul_nonneg hw.le hl) hη.le
  have E₁ : r*k/θ=(r/θ)*k := by ring
  have E₂ : w*l/η=(w/η)*l := by ring
  have E₃ : θ*(r*k/θ)+η*(w*l/η)=r*k+w*l := by field_simp [hθ.ne',hη.ne']
  have E₄ : (r*k/θ)^θ*(w*l/η)^η=((r/θ)^θ*(w/η)^η)*(k^θ*l^η) := by
    rw [E₁,E₂,Real.mul_rpow (div_nonneg hr.le hθ.le) hk,Real.mul_rpow (div_nonneg hw.le hη.le) hl]
    ring
  have H := Real.geom_mean_le_arith_mean2_weighted hθ.le hη.le hk' hl' hs
  have H' := two_weight_amgm_equal θ η (r*k/θ) (w*l/η) hθ hη hs hk' hl'
  rw [E₃,E₄] at H H'
  exact ⟨H,H'⟩

theorem power_homogeneity (A a b : ℝ) (x : Goods 1)
    (ha : 0<a) (hb : 0<b) (hx : 0≤x) :
    production_power A a b x=A*((x 0)^(a/(a+b))*(x 1)^(b/(a+b)))^(a+b) := by
  have hs : a+b≠0 := by positivity
  have h₁ : a/(a+b)*(a+b)=a := by field_simp [hs]
  have h₂ : b/(a+b)*(a+b)=b := by field_simp [hs]
  rw [Real.mul_rpow (Real.rpow_nonneg (hx 0) _) (Real.rpow_nonneg (hx 1) _),
    ←Real.rpow_mul (hx 0),←Real.rpow_mul (hx 1),h₁,h₂]
  unfold production_power
  ring

theorem power_target_lower (A a b q : ℝ) (x : Goods 1)
    (hA : 0<A) (ha : 0<a) (hb : 0<b) (hq : 0≤q)
    (hx : x∈production_target A a b q) :
    (q/A)^(1/(a+b))≤(x 0)^(a/(a+b))*(x 1)^(b/(a+b)) := by
  let g := (x 0)^(a/(a+b))*(x 1)^(b/(a+b))
  have hg : 0≤g := mul_nonneg (Real.rpow_nonneg (hx.1 0) _) (Real.rpow_nonneg (hx.1 1) _)
  have hq' : 0≤q/A := div_nonneg hq hA.le
  have hs : 0<a+b := by positivity
  have H := hx.2
  rw [power_homogeneity A a b x ha hb hx.1] at H
  have H' : q/A≤g^(a+b) := (div_le_iff₀ hA).mpr (by linarith)
  have H'' := Real.rpow_le_rpow hq' H' (by positivity : 0≤1/(a+b))
  have E : (g^(a+b))^(1/(a+b))=g := by
    rw [←Real.rpow_mul hg,show (a+b)*(1/(a+b))=1 by field_simp [hs.ne'],Real.rpow_one]
  rw [E] at H''
  exact H''

theorem power_cost_formula_eng (A a b r w q : ℝ)
    (hA : 0<A) (ha : 0<a) (hb : 0<b) (hr : 0<r) (hw : 0<w) (hq : 0≤q) :
    let θ := a/(a+b)
    let η := b/(a+b)
    let C := unit_power_cost A a b r w * q^(1/(a+b))
    production_cost A a b r w q=C ∧
    (q>0 → production_optimum A a b r w q={two_goods (θ*C/r) (η*C/w)}) ∧
    (q=0 → (0:Goods 1)∈production_optimum A a b r w q) := by
  dsimp only
  let s := a+b
  let θ := a/s
  let η := b/s
  let D := (r/θ)^θ*(w/η)^η
  let C := unit_power_cost A a b r w*q^(1/s)
  let Q := (q/A)^(1/s)
  have hs : 0<s := by positivity
  have hθ : 0<θ := div_pos ha hs
  have hη : 0<η := div_pos hb hs
  have hsum : θ+η=1 := weights_sum a b ha hb
  have hD : 0<D := mul_pos (Real.rpow_pos_of_pos (div_pos hr hθ) _) (Real.rpow_pos_of_pos (div_pos hw hη) _)
  have hQ : 0≤Q := Real.rpow_nonneg (div_nonneg hq hA.le) _
  have hC : C=D*Q := by
    unfold C D Q unit_power_cost θ η
    rw [Real.div_rpow hq hA.le,Real.rpow_neg hA.le]
    ring
  have hc : 0≤C := hC.symm ▸ mul_nonneg hD.le hQ
  have hlow (x : Goods 1) (hx : x∈production_target A a b q) :
      C≤finite_spend (two_goods r w) x := by
    have H := weighted_power_cost_bound θ η r w (x 0) (x 1) hθ hη hsum hr hw (hx.1 0) (hx.1 1)
    have HB := power_target_lower A a b q x hA ha hb hq hx
    rw [hC,two_goods_spend]
    simp only [two_goods_zero,two_goods_one]
    exact (mul_le_mul_of_nonneg_left HB hD.le).trans H.1
  let x := two_goods (θ*C/r) (η*C/w)
  have hx0 : 0≤x := two_goods_nonnegative _ _ (by positivity) (by positivity)
  have hcost : finite_spend (two_goods r w) x=C := by
    rw [two_goods_spend]
    simp only [x,two_goods_zero,two_goods_one]
    calc
      r*(θ*C/r)+w*(η*C/w)=θ*C+η*C := by field_simp [hr.ne',hw.ne']
      _=C := by rw [←add_mul,hsum,one_mul]
  have hsp₁ : r*x 0/θ=C := by
    simp only [x,two_goods_zero]
    field_simp [hr.ne',hθ.ne']
  have hsp₂ : w*x 1/η=C := by
    simp only [x,two_goods_one]
    field_simp [hw.ne',hη.ne']
  have hG : D*((x 0)^θ*(x 1)^η)=C := by
    have H := (weighted_power_cost_bound θ η r w (x 0) (x 1) hθ hη hsum hr hw (hx0 0) (hx0 1)).2.mpr
      (hsp₁.trans hsp₂.symm)
    rw [two_goods_spend] at hcost
    exact H.trans hcost
  have hg : (x 0)^θ*(x 1)^η=Q := by
    apply (mul_left_cancel₀ hD.ne')
    rw [hG,hC]
  have hxprod : production_power A a b x=q := by
    rw [power_homogeneity A a b x ha hb hx0]
    change A*((x 0)^θ*(x 1)^η)^s=q
    rw [hg]
    unfold Q
    rw [one_div,Real.rpow_inv_rpow (div_nonneg hq hA.le) hs.ne']
    field_simp [hA.ne']
  have hxT : x∈production_target A a b q := ⟨hx0,hxprod.ge⟩
  have hLeast : IsLeast (finite_spend (two_goods r w) '' production_target A a b q) C :=
    ⟨⟨x,hxT,hcost⟩,by rintro _ ⟨y,hy,rfl⟩; exact hlow y hy⟩
  have hV : production_cost A a b r w q=C := hLeast.csInf_eq
  refine ⟨hV,?_,?_⟩
  · intro _
    ext y
    constructor
    · intro hy
      have hycost := hy.2
      rw [hV,two_goods_spend] at hycost
      simp only [two_goods_zero,two_goods_one] at hycost
      have H := weighted_power_cost_bound θ η r w (y 0) (y 1) hθ hη hsum hr hw (hy.1.1 0) (hy.1.1 1)
      have HL := power_target_lower A a b q y hA ha hb hq hy.1
      have hg' : C≤D*((y 0)^θ*(y 1)^η) := by rw [hC]; exact mul_le_mul_of_nonneg_left HL hD.le
      have heq : D*((y 0)^θ*(y 1)^η)=r*y 0+w*y 1 := le_antisymm H.1 (hycost ▸ hg')
      have hratio := H.2.mp heq
      apply mem_singleton_iff.mpr
      funext j
      fin_cases j
      · change y 0=θ*C/r
        have H₁ : r*y 0*η=w*y 1*θ := (div_eq_div_iff hθ.ne' hη.ne').mp hratio
        apply (eq_div_iff hr.ne').mpr
        calc
          y 0*r=r*y 0 := mul_comm _ _
          _=(θ+η)*(r*y 0) := by rw [hsum,one_mul]
          _=θ*(r*y 0)+η*(r*y 0) := by ring
          _=θ*(r*y 0)+θ*(w*y 1) := by rw [mul_comm η (r*y 0),H₁,mul_comm (w*y 1) θ]
          _=θ*(r*y 0+w*y 1) := by ring
          _=θ*C := congrArg (fun z=>θ*z) hycost
      · change y 1=η*C/w
        have H₁ : r*y 0*η=w*y 1*θ := (div_eq_div_iff hθ.ne' hη.ne').mp hratio
        apply (eq_div_iff hw.ne').mpr
        calc
          y 1*w=w*y 1 := mul_comm _ _
          _=(θ+η)*(w*y 1) := by rw [hsum,one_mul]
          _=θ*(w*y 1)+η*(w*y 1) := by ring
          _=η*(r*y 0)+η*(w*y 1) := by rw [mul_comm θ (w*y 1),←H₁,mul_comm (r*y 0) η]
          _=η*(r*y 0+w*y 1) := by ring
          _=η*C := congrArg (fun z=>η*z) hycost
    · intro hy
      rw [mem_singleton_iff] at hy
      rw [hy]
      exact ⟨hxT,hcost.trans hV.symm⟩
  · intro hq0
    have hCZ : C=0 := by
      unfold C
      rw [hq0,Real.zero_rpow (by positivity : (1/s:ℝ)≠0),mul_zero]
    have hprod0 : production_power A a b (0:Goods 1)=0 := by
      unfold production_power
      simp [Real.zero_rpow ha.ne',Real.zero_rpow hb.ne']
    refine ⟨⟨le_rfl,by rw [hq0,hprod0]⟩,?_⟩
    rw [hV,hCZ]
    simp [finite_spend]


theorem production_eta (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    b/(a+b)=1-a/(a+b) := by linarith [weights_sum a b ha hb]

theorem unit_power_cost_positive (A a b r w : ℝ)
    (hA : 0<A) (ha : 0<a) (hb : 0<b) (hr : 0<r) (hw : 0<w) :
    0<unit_power_cost A a b r w := by
  unfold unit_power_cost
  positivity

/-- Math Workspace anchor: h-cfdb20c0afc80830 幂函数的成本与投入份额. -/
theorem production_power_cost_theorem (A a b r w q : ℝ)
    (hA : 0<A) (ha : 0<a) (hb : 0<b) (hr : 0<r) (hw : 0<w)
    (hq : 0≤q) (hs : a+b≤1) :
    let θ := a/(a+b)
    let c := (r/θ)^θ*(w/(1-θ))^(1-θ)*A^(-(1/(a+b)))
    let C := c*q^(1/(a+b))
    production_cost A a b r w q=C ∧
    (q>0 → production_optimum A a b r w q={two_goods (θ*C/r) ((1-θ)*C/w)}) ∧
    (q=0 → (0:Goods 1)∈production_optimum A a b r w q) := by
  have _ := hs
  have h := power_cost_formula_eng A a b r w q hA ha hb hr hw hq
  dsimp only at h ⊢
  unfold unit_power_cost at h
  rw [production_eta a b ha hb] at h
  exact h

noncomputable def output_profit (A a b r w p : ℝ) (q : ℝ) : ℝ :=
  p*q-production_cost A a b r w q

def profit_maximizers (f : ℝ→ℝ) (Q : Set ℝ) : Set ℝ :=
  {q∈Q | ∀ y∈Q,f y≤f q}

noncomputable def output_profit_value (A a b r w p : ℝ) (Q : Set ℝ) : ℝ :=
  sSup ((output_profit A a b r w p) '' Q)

theorem profit_maximizers_congr (f g : ℝ→ℝ) (Q : Set ℝ) (h : ∀ q∈Q,f q=g q) :
    profit_maximizers f Q=profit_maximizers g Q := by
  ext q
  constructor
  · intro hq
    refine ⟨hq.1,?_⟩
    intro y hy
    rw [←h y hy,←h q hq.1]
    exact hq.2 y hy
  · intro hq
    refine ⟨hq.1,?_⟩
    intro y hy
    rw [h y hy,h q hq.1]
    exact hq.2 y hy

theorem output_profit_formula (A a b r w p q : ℝ)
    (hA : 0<A) (ha : 0<a) (hb : 0<b) (hr : 0<r) (hw : 0<w) (hq : 0≤q) :
    output_profit A a b r w p q=p*q-unit_power_cost A a b r w*q^(1/(a+b)) := by
  unfold output_profit
  rw [(power_cost_formula_eng A a b r w q hA ha hb hr hw hq).1]

theorem linear_profit_bounded (p c Q : ℝ) (hQ : 0≤Q) :
    (p<c → profit_maximizers (fun q=>(p-c)*q) (Icc 0 Q)={0}) ∧
    (c<p → profit_maximizers (fun q=>(p-c)*q) (Icc 0 Q)={Q}) ∧
    (p=c → profit_maximizers (fun q=>(p-c)*q) (Icc 0 Q)=Icc 0 Q) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    ext q
    constructor
    · intro hq
      have H := hq.2 0 ⟨le_rfl,hQ⟩
      change (p-c)*0≤(p-c)*q at H
      apply mem_singleton_iff.mpr
      by_contra hn
      have hpos : 0<q := lt_of_le_of_ne hq.1.1 (Ne.symm hn)
      nlinarith [mul_pos (sub_pos.mpr h) hpos]
    · intro hq
      rw [mem_singleton_iff] at hq
      rw [hq]
      refine ⟨⟨le_rfl,hQ⟩,?_⟩
      intro y hy
      change (p-c)*y≤(p-c)*0
      exact mul_le_mul_of_nonpos_left hy.1 (sub_nonpos.mpr h.le)
  · intro h
    ext q
    constructor
    · intro hq
      have H := hq.2 Q ⟨hQ,le_rfl⟩
      change (p-c)*Q≤(p-c)*q at H
      exact mem_singleton_iff.mpr (le_antisymm hq.1.2 (le_of_mul_le_mul_left H (sub_pos.mpr h)))
    · intro hq
      rw [mem_singleton_iff] at hq
      rw [hq]
      refine ⟨⟨hQ,le_rfl⟩,?_⟩
      intro y hy
      exact mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr h.le)
  · intro h
    ext q
    simp [profit_maximizers,h]

theorem linear_profit_unbounded (p c : ℝ) (h : c<p) :
    (∀ M : ℝ,∃ q∈Ici (0:ℝ),M<(p-c)*q) ∧
    profit_maximizers (fun q=>(p-c)*q) (Ici 0)=∅ := by
  have hp : 0<p-c := sub_pos.mpr h
  have H (M : ℝ) : ∃ q∈Ici (0:ℝ),M<(p-c)*q := by
    let q := (max M 0+1)/(p-c)
    have hq : 0≤q := div_nonneg (by linarith [le_max_right M 0]) hp.le
    have he : (p-c)*q=max M 0+1 := by dsimp [q]; field_simp [hp.ne']
    refine ⟨q,hq,?_⟩
    rw [he]
    linarith [le_max_left M 0]
  refine ⟨H,?_⟩
  ext q
  constructor
  · intro hq
    obtain ⟨y,hy,hgt⟩ := H ((p-c)*q)
    exact False.elim (not_lt_of_ge (hq.2 y hy) hgt)
  · simp

/-- Math Workspace anchor: h-2599d443293c4717 规模报酬不变与产能. -/
theorem production_constant_returns (A a b r w p Q : ℝ)
    (hA : 0<A) (ha : 0<a) (hb : 0<b) (hr : 0<r) (hw : 0<w)
    (hs : a+b=1) (hQ : 0≤Q) :
    let c := unit_power_cost A a b r w
    (p<c → profit_maximizers (output_profit A a b r w p) (Icc 0 Q)={0}) ∧
    (c<p → profit_maximizers (output_profit A a b r w p) (Icc 0 Q)={Q}) ∧
    (p=c → profit_maximizers (output_profit A a b r w p) (Icc 0 Q)=Icc 0 Q) ∧
    (c<p → (∀ M : ℝ,∃ q∈Ici (0:ℝ),M<output_profit A a b r w p q) ∧
      profit_maximizers (output_profit A a b r w p) (Ici 0)=∅) := by
  dsimp only
  let c := unit_power_cost A a b r w
  have h (q : ℝ) (hq : 0≤q) : output_profit A a b r w p q=(p-c)*q := by
    rw [output_profit_formula A a b r w p q hA ha hb hr hw hq,hs]
    norm_num
    change p*q-c*q=(p-c)*q
    ring
  have h1 : profit_maximizers (output_profit A a b r w p) (Icc 0 Q)=
      profit_maximizers (fun q=>(p-c)*q) (Icc 0 Q) := profit_maximizers_congr _ _ _ fun q hq=>h q hq.1
  have h2 : profit_maximizers (output_profit A a b r w p) (Ici 0)=
      profit_maximizers (fun q=>(p-c)*q) (Ici 0) := profit_maximizers_congr _ _ _ h
  rw [h1,h2]
  refine ⟨(linear_profit_bounded p c Q hQ).1,(linear_profit_bounded p c Q hQ).2.1,(linear_profit_bounded p c Q hQ).2.2,?_⟩
  intro hp
  have H := linear_profit_unbounded p c hp
  refine ⟨?_,H.2⟩
  intro M
  obtain ⟨q,hq,Hq⟩ := H.1 M
  exact ⟨q,hq,(h q hq).symm ▸ Hq⟩

noncomputable def decreasing_supply (s p c : ℝ) : ℝ := (p*s/c)^(s/(1-s))

theorem decreasing_supply_cost_identity (s p c : ℝ)
    (hs : 0<s) (hs' : s<1) (hp : 0<p) (hc : 0<c) :
    let q := decreasing_supply s p c
    0<q ∧ c*q^(1/s)=s*p*q := by
  dsimp only
  let q := decreasing_supply s p c
  let t := p*s/c
  have ht : 0<t := by dsimp [t]; positivity
  have hq : 0<q := Real.rpow_pos_of_pos ht _
  refine ⟨hq,?_⟩
  have hpow : q^(1/s-1)=t := by
    change (t^(s/(1-s)))^(1/s-1)=t
    rw [←Real.rpow_mul ht.le,show s/(1-s)*(1/s-1)=1 by field_simp [hs.ne',sub_ne_zero.mpr hs'.ne'],Real.rpow_one]
  calc
    c*q^(1/s)=c*(q^(1/s-1)*q^(1:ℝ)) := by rw [←Real.rpow_add hq]; congr 2; ring
    _=s*p*q := by rw [hpow,Real.rpow_one]; dsimp [t]; field_simp [hc.ne']

theorem decreasing_supply_profit_gap (s p c y : ℝ)
    (hs : 0<s) (hs' : s<1) (hp : 0<p) (hc : 0<c) (hy : 0≤y) :
    let q := decreasing_supply s p c
    p*y-c*y^(1/s)≤(1-s)*p*q ∧
    (p*y-c*y^(1/s)=(1-s)*p*q ↔ y=q) := by
  dsimp only
  let q := decreasing_supply s p c
  have H := decreasing_supply_cost_identity s p c hs hs' hp hc
  have hq : 0<q := H.1
  let t := y/q
  have ht : 0≤t := div_nonneg hy hq.le
  have hz : 0≤t^(1/s) := Real.rpow_nonneg ht _
  have hgeom : (t^(1/s))^s*(1:ℝ)^(1-s)=t := by
    rw [Real.one_rpow,mul_one,one_div,Real.rpow_inv_rpow ht hs.ne']
  have hAM := Real.geom_mean_le_arith_mean2_weighted hs.le (sub_nonneg.mpr hs'.le) hz zero_le_one
    (by ring : s+(1-s)=1)
  rw [hgeom,mul_one] at hAM
  have hEQ := two_weight_amgm_equal s (1-s) (t^(1/s)) 1 hs (sub_pos.mpr hs') (by ring) hz zero_le_one
  rw [hgeom,mul_one] at hEQ
  have hyT : y=t*q := by dsimp [t]; field_simp [hq.ne']
  have hyPow : y^(1/s)=t^(1/s)*q^(1/s) := by rw [hyT,Real.mul_rpow ht hq.le]
  have hprofit : p*y-c*y^(1/s)=p*q*(t-s*t^(1/s)) := by
    rw [hyT,Real.mul_rpow ht hq.le]
    calc
      p*(t*q)-c*(t^(1/s)*q^(1/s))=p*q*t-(c*q^(1/s))*t^(1/s) := by ring
      _=_ := by rw [H.2]; ring
  have hpos : 0<p*q := mul_pos hp hq
  refine ⟨?_,?_⟩
  · rw [hprofit,show (1-s)*p*q=(p*q)*(1-s) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
  · constructor
    · intro h
      have E : t-s*t^(1/s)=1-s := by
        rw [hprofit,show (1-s)*p*q=(p*q)*(1-s) by ring] at h
        exact mul_left_cancel₀ hpos.ne' h
      have he : t^(1/s)=1 := hEQ.mp (by linarith)
      have ht1 : t=1 := by
        have H₁ := congrArg (fun z:ℝ=>z^s) he
        change (t^(1/s))^s=(1:ℝ)^s at H₁
        rw [one_div,Real.rpow_inv_rpow ht hs.ne',Real.one_rpow] at H₁
        exact H₁
      rw [hyT,ht1,one_mul]
    · intro he
      rw [he,H.2]
      ring

/-- Math Workspace anchor: h-e006ee7802f21849 规模报酬递减的内部供给. -/
theorem production_decreasing_returns (A a b r w p : ℝ)
    (hA : 0<A) (ha : 0<a) (hb : 0<b) (hr : 0<r) (hw : 0<w)
    (hs : a+b<1) (_hp : 0≤p) :
    let s := a+b
    let c := unit_power_cost A a b r w
    let q := decreasing_supply s p c
    (p=0 → profit_maximizers (output_profit A a b r w p) (Ici 0)={0} ∧
      output_profit_value A a b r w p (Ici 0)=0) ∧
    (p>0 → 0<q ∧ profit_maximizers (output_profit A a b r w p) (Ici 0)={q} ∧
      output_profit_value A a b r w p (Ici 0)=(1-s)*p*q) := by
  dsimp only
  let s := a+b
  let c := unit_power_cost A a b r w
  let q := decreasing_supply s p c
  have hs0 : 0<s := by positivity
  have hc : 0<c := unit_power_cost_positive A a b r w hA ha hb hr hw
  have hformula (y : ℝ) (hy : 0≤y) : output_profit A a b r w p y=p*y-c*y^(1/s) :=
    output_profit_formula A a b r w p y hA ha hb hr hw hy
  have h0 : output_profit A a b r w p 0=0 := by
    rw [hformula 0 le_rfl,Real.zero_rpow (by positivity : (1/s:ℝ)≠0),mul_zero,mul_zero,sub_zero]
  refine ⟨?_,?_⟩
  · intro hp0
    have hlt (y : ℝ) (hy : 0<y) : output_profit A a b r w p y<0 := by
      rw [hformula y hy.le,hp0,zero_mul,zero_sub]
      exact neg_neg_of_pos (mul_pos hc (Real.rpow_pos_of_pos hy _))
    have hle (y : ℝ) (hy : 0≤y) : output_profit A a b r w p y≤0 := by
      rcases eq_or_lt_of_le hy with hy'|hy'
      · rw [←hy',h0]
      · exact (hlt y hy').le
    have H : IsGreatest (output_profit A a b r w p '' Ici 0) 0 :=
      ⟨⟨0,(by simp : (0:ℝ)∈Ici 0),h0⟩,by rintro _ ⟨y,hy,rfl⟩; exact hle y hy⟩
    refine ⟨?_,H.csSup_eq⟩
    ext y
    constructor
    · intro hy
      apply mem_singleton_iff.mpr
      by_contra hn
      exact (not_lt_of_ge (h0 ▸ hy.2 0 (by simp))) (hlt y (lt_of_le_of_ne hy.1 (Ne.symm hn)))
    · intro hy
      rw [mem_singleton_iff] at hy
      rw [hy]
      refine ⟨by simp,?_⟩
      intro y hy
      rw [h0]
      exact hle y hy
  · intro hp0
    have hq : 0<q := (decreasing_supply_cost_identity s p c hs0 hs hp0 hc).1
    have hmax (y : ℝ) (hy : 0≤y) :
      output_profit A a b r w p y≤(1-s)*p*q ∧ (output_profit A a b r w p y=(1-s)*p*q ↔ y=q) := by
      rw [hformula y hy]
      exact decreasing_supply_profit_gap s p c y hs0 hs hp0 hc hy
    have hqval := (hmax q hq.le).2.mpr rfl
    have H : IsGreatest (output_profit A a b r w p '' Ici 0) ((1-s)*p*q) :=
      ⟨⟨q,hq.le,hqval⟩,by rintro _ ⟨y,hy,rfl⟩; exact (hmax y hy).1⟩
    refine ⟨hq,?_,H.csSup_eq⟩
    ext y
    constructor
    · intro hy
      have H₁ := hy.2 q hq.le
      rw [hqval] at H₁
      exact mem_singleton_iff.mpr ((hmax y hy.1).2.mp (le_antisymm (hmax y hy.1).1 H₁))
    · intro hy
      rw [mem_singleton_iff] at hy
      rw [hy]
      refine ⟨hq.le,?_⟩
      intro z hz
      rw [hqval]
      exact (hmax z hz).1


noncomputable def startup_cost (A a b r w F q : ℝ) : ℝ :=
  if q=0 then 0 else F+production_cost A a b r w q

noncomputable def startup_profit (A a b r w F p : ℝ) (q : ℝ) : ℝ :=
  p*q-startup_cost A a b r w F q

theorem startup_profit_zero (A a b r w F p : ℝ) : startup_profit A a b r w F p 0=0 := by
  simp [startup_profit,startup_cost]

theorem startup_profit_positive (A a b r w F p q : ℝ) (hq : 0<q) :
    startup_profit A a b r w F p q=output_profit A a b r w p q-F := by
  unfold startup_profit startup_cost output_profit
  rw [if_neg hq.ne']
  ring

theorem startup_choice_general (f : ℝ→ℝ) (q B F : ℝ) (hq : 0<q)
    (hf0 : f 0=0)
    (hf : ∀ y : ℝ,0<y → f y≤B-F ∧ (f y=B-F ↔ y=q)) :
    (F<B → profit_maximizers f (Ici 0)={q}) ∧
    (B<F → profit_maximizers f (Ici 0)={0}) ∧
    (B=F → profit_maximizers f (Ici 0)={0,q}) := by
  have hqf : f q=B-F := (hf q hq).2.mpr rfl
  refine ⟨?_,?_,?_⟩
  · intro h
    ext y
    constructor
    · intro hy
      have H := hy.2 q hq.le
      rw [hqf] at H
      have hypos : 0<y := by
        have hy0 : 0≤y := hy.1
        by_contra hh
        have he : y=0 := le_antisymm (not_lt.mp hh) hy0
        rw [he,hf0] at H
        linarith
      exact mem_singleton_iff.mpr ((hf y hypos).2.mp (le_antisymm (hf y hypos).1 H))
    · intro hy
      rw [mem_singleton_iff] at hy
      rw [hy]
      refine ⟨hq.le,?_⟩
      intro z hz
      rw [hqf]
      rcases eq_or_lt_of_le (show 0≤z from hz) with hz'|hz'
      · rw [←hz',hf0]
        linarith
      · exact (hf z hz').1
  · intro h
    ext y
    constructor
    · intro hy
      have H := hy.2 0 (by simp)
      rw [hf0] at H
      apply mem_singleton_iff.mpr
      by_contra hn
      have hypos : 0<y := lt_of_le_of_ne hy.1 (Ne.symm hn)
      linarith [(hf y hypos).1]
    · intro hy
      rw [mem_singleton_iff] at hy
      rw [hy]
      refine ⟨by simp,?_⟩
      intro z hz
      rw [hf0]
      rcases eq_or_lt_of_le (show 0≤z from hz) with hz'|hz'
      · rw [←hz',hf0]
      · linarith [(hf z hz').1]
  · intro h
    ext y
    constructor
    · intro hy
      have H := hy.2 0 (by simp)
      rw [hf0] at H
      rcases eq_or_lt_of_le (show 0≤y from hy.1) with hy'|hy'
      · exact mem_insert_iff.mpr (Or.inl hy'.symm)
      · have hval : f y=B-F := le_antisymm (hf y hy').1 (by linarith)
        exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr ((hf y hy').2.mp hval)))
    · intro hy
      have hval : f y=0 := by
        rcases mem_insert_iff.mp hy with hy'|hy'
        · rw [hy',hf0]
        · rw [mem_singleton_iff.mp hy',hqf,h,sub_self]
      refine ⟨?_,?_⟩
      · rcases mem_insert_iff.mp hy with hy'|hy'
        · rw [hy']; simp
        · rw [mem_singleton_iff.mp hy']; exact hq.le
      · intro z hz
        rw [hval]
        rcases eq_or_lt_of_le (show 0≤z from hz) with hz'|hz'
        · rw [←hz',hf0]
        · linarith [(hf z hz').1]

/-- Math Workspace anchor: h-251ac50a0f7ee712 开工与停工的两份候选. -/
theorem production_startup_example (A a b r w F p : ℝ)
    (hA : 0<A) (ha : 0<a) (hb : 0<b) (hr : 0<r) (hw : 0<w)
    (hs : a+b<1) (_hF : 0<F) (hp : 0<p) :
    let s := a+b
    let c := unit_power_cost A a b r w
    let q := decreasing_supply s p c
    let B := (1-s)*p*q
    (F<B → profit_maximizers (startup_profit A a b r w F p) (Ici 0)={q}) ∧
    (B<F → profit_maximizers (startup_profit A a b r w F p) (Ici 0)={0}) ∧
    (B=F → profit_maximizers (startup_profit A a b r w F p) (Ici 0)={0,q}) := by
  dsimp only
  let s := a+b
  let c := unit_power_cost A a b r w
  let q := decreasing_supply s p c
  have hs0 : 0<s := by positivity
  have hc : 0<c := unit_power_cost_positive A a b r w hA ha hb hr hw
  have hq : 0<q := (decreasing_supply_cost_identity s p c hs0 hs hp hc).1
  apply startup_choice_general _ q _ F hq (startup_profit_zero A a b r w F p)
  intro y hy
  rw [startup_profit_positive A a b r w F p y hy,output_profit_formula A a b r w p y hA ha hb hr hw hy.le]
  have H := decreasing_supply_profit_gap s p c y hs0 hs hp hc hy.le
  exact ⟨sub_le_sub_right H.1 F,sub_left_inj.trans H.2⟩

theorem positive_power_cost (A a b r w q : ℝ)
    (hA : 0<A) (ha : 0<a) (hb : 0<b) (hr : 0<r) (hw : 0<w) (hq : 0<q) :
    0<production_cost A a b r w q := by
  rw [(power_cost_formula_eng A a b r w q hA ha hb hr hw hq.le).1]
  exact mul_pos (unit_power_cost_positive A a b r w hA ha hb hr hw) (Real.rpow_pos_of_pos hq _)

theorem production_square_root_model (x : Goods 1) (hx : 0≤x) :
    production_power 1 (1/2) (1/2) x=Real.sqrt (x 0*x 1) := by
  unfold production_power
  rw [one_mul,Real.sqrt_eq_rpow,Real.mul_rpow (hx 0) (hx 1)]

theorem production_fourth_root_model (x : Goods 1) (hx : 0≤x) :
    production_power 1 (1/4) (1/4) x=(x 0*x 1)^(1/4:ℝ) := by
  unfold production_power
  rw [one_mul,Real.mul_rpow (hx 0) (hx 1)]

theorem square_root_unit_cost : unit_power_cost 1 (1/2) (1/2) 4 1=4 := by
  unfold unit_power_cost
  have E₁ : (1/2:ℝ)+(1/2)=1 := by norm_num
  rw [E₁]
  norm_num only [div_one,div_div_eq_mul_div,mul_one,Real.one_rpow]
  rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤8) (by norm_num : (0:ℝ)≤2)]
  norm_num [←Real.sqrt_eq_rpow]

theorem fourth_root_unit_cost : unit_power_cost 1 (1/4) (1/4) 1 1=2 := by
  unfold unit_power_cost
  have E₁ : (1/4:ℝ)+(1/4)=1/2 := by norm_num
  have E₂ : (1/4:ℝ)/(1/2)=1/2 := by norm_num
  rw [E₁,E₂]
  norm_num only [Real.one_rpow,mul_one]
  rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤2)]
  norm_num [←Real.sqrt_eq_rpow]

theorem square_root_cost (q : ℝ) (hq : 0≤q) :
    production_cost 1 (1/2) (1/2) 4 1 q=4*q := by
  rw [(power_cost_formula_eng 1 (1/2) (1/2) 4 1 q
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq).1,
    square_root_unit_cost,show (1:ℝ)/((1/2)+(1/2))=1 by norm_num,Real.rpow_one]

theorem fourth_root_cost (q : ℝ) (hq : 0≤q) :
    production_cost 1 (1/4) (1/4) 1 1 q=2*q^2 := by
  rw [(power_cost_formula_eng 1 (1/4) (1/4) 1 1 q
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq).1,
    fourth_root_unit_cost,show (1:ℝ)/((1/4)+(1/4))=2 by norm_num,←Real.rpow_natCast q 2]
  norm_num

/-- Math Workspace anchor: h-87a3f24ff2255f55 练习10.1. -/
theorem production_exercise_10_1 :
    production_cost 1 (1/2) (1/2) 4 1 3=12 ∧
    production_optimum 1 (1/2) (1/2) 4 1 3={two_goods (3/2) 6} ∧
    Real.sqrt ((two_goods (3/2) 6) 0*(two_goods (3/2) 6) 1)=3 ∧
    finite_spend (two_goods 4 1) (two_goods (3/2) 6)=12 := by
  have H := (power_cost_formula_eng 1 (1/2) (1/2) 4 1 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 (by norm_num)
  refine ⟨by rw [square_root_cost 3 (by norm_num)]; norm_num,?_,by norm_num,by norm_num [two_goods_spend]⟩
  rw [H,square_root_unit_cost,show (1:ℝ)/((1/2)+(1/2))=1 by norm_num,Real.rpow_one]
  norm_num

/-- Math Workspace anchor: h-9d261204f18ebae7 练习10.2. -/
theorem production_exercise_10_2 :
    let f := fun p=>output_profit 1 (1/2) (1/2) 4 1 p
    profit_maximizers (f 3) (Icc 0 3)={0} ∧
    profit_maximizers (f 4) (Icc 0 3)=Icc 0 3 ∧
    profit_maximizers (f 5) (Icc 0 3)={3} ∧
    f 3 0=0 ∧ (∀ q∈Icc 0 3,f 4 q=0) ∧ f 5 3=3 ∧
    (∀ M : ℝ,∃ q∈Ici 0,M<f 5 q) ∧ profit_maximizers (f 5) (Ici 0)=∅ := by
  dsimp only
  have H (p : ℝ) := production_constant_returns 1 (1/2) (1/2) 4 1 p 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [square_root_unit_cost] at H
  have C (p q : ℝ) (hq : 0≤q) : output_profit 1 (1/2) (1/2) 4 1 p q=p*q-4*q := by
    unfold output_profit
    rw [square_root_cost q hq]
  have h3 := (H 3).1 (by norm_num)
  have h4 := (H 4).2.2.1 rfl
  have h5 := (H 5).2.1 (by norm_num)
  have h5' := (H 5).2.2.2 (by norm_num)
  exact ⟨h3,h4,h5,by rw [C 3 0 le_rfl]; norm_num,fun q hq=>by rw [C 4 q hq.1]; ring,
    by rw [C 5 3 (by norm_num)]; norm_num,h5'.1,h5'.2⟩

/-- Math Workspace anchor: h-e8d3f045a13b293d 练习10.3. -/
theorem production_exercise_10_3 :
    (∀ q : ℝ,0≤q → production_cost 1 (1/4) (1/4) 1 1 q=2*q^2) ∧
    profit_maximizers (output_profit 1 (1/4) (1/4) 1 1 6) (Ici 0)={3/2} ∧
    output_profit_value 1 (1/4) (1/4) 1 1 6 (Ici 0)=9/2 := by
  have H := (production_decreasing_returns 1 (1/4) (1/4) 1 1 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  have hq : decreasing_supply ((1/4)+(1/4)) 6 (unit_power_cost 1 (1/4) (1/4) 1 1)=3/2 := by
    rw [fourth_root_unit_cost]
    unfold decreasing_supply
    rw [show ((1/4:ℝ)+(1/4))/(1-((1/4)+(1/4)))=1 by norm_num,Real.rpow_one]
    norm_num
  rw [hq] at H
  refine ⟨fourth_root_cost,H.2.1,?_⟩
  have hv := H.2.2
  norm_num at hv
  exact hv


theorem startup_sunk_cost_irrelevant (f : ℝ→ℝ) (Q : Set ℝ) (S : ℝ) :
    profit_maximizers (fun q=>f q-S) Q=profit_maximizers f Q := by
  ext q
  simp only [profit_maximizers,mem_setOf_eq,sub_le_sub_iff_right]

theorem fourth_root_supply (p : ℝ) :
    decreasing_supply ((1/4)+(1/4)) p (unit_power_cost 1 (1/4) (1/4) 1 1)=p/4 := by
  rw [fourth_root_unit_cost]
  unfold decreasing_supply
  rw [show ((1/4:ℝ)+(1/4))/(1-((1/4)+(1/4)))=1 by norm_num,Real.rpow_one]
  ring

theorem fourth_root_startup_choice (p : ℝ) (hp : 0<p) :
    let f := startup_profit 1 (1/4) (1/4) 1 1 5 p
    (5<p^2/8 → profit_maximizers f (Ici 0)={p/4}) ∧
    (p^2/8<5 → profit_maximizers f (Ici 0)={0}) ∧
    (p^2/8=5 → profit_maximizers f (Ici 0)={0,p/4}) := by
  have H := production_startup_example 1 (1/4) (1/4) 1 1 5 p
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp
  dsimp only at H ⊢
  rw [fourth_root_supply,show (1-((1/4)+(1/4)))*p*(p/4)=p^2/8 by ring] at H
  exact H

theorem fourth_root_startup_profit (p q : ℝ) (hq : 0<q) :
    startup_profit 1 (1/4) (1/4) 1 1 5 p q=p*q-2*q^2-5 := by
  rw [startup_profit_positive 1 (1/4) (1/4) 1 1 5 p q hq]
  unfold output_profit
  rw [fourth_root_cost q hq.le]

/-- Math Workspace anchor: h-6ee227f2900af85f 练习10.4. -/
theorem production_exercise_10_4 :
    profit_maximizers (startup_profit 1 (1/4) (1/4) 1 1 5 6) (Ici 0)={0} ∧
    profit_maximizers (startup_profit 1 (1/4) (1/4) 1 1 5 8) (Ici 0)={2} ∧
    startup_profit 1 (1/4) (1/4) 1 1 5 6 0=0 ∧ startup_profit 1 (1/4) (1/4) 1 1 5 8 2=3 ∧
    (∀ p : ℝ,0<p → (p^2/8=5 ↔ p=Real.sqrt 40)) ∧
    profit_maximizers (startup_profit 1 (1/4) (1/4) 1 1 5 (Real.sqrt 40)) (Ici 0)
      ={0,Real.sqrt 40/4} ∧
    startup_profit 1 (1/4) (1/4) 1 1 5 (Real.sqrt 40) 0=0 ∧
    startup_profit 1 (1/4) (1/4) 1 1 5 (Real.sqrt 40) (Real.sqrt 40/4)=0 := by
  have h6 := (fourth_root_startup_choice 6 (by norm_num)).2.1 (by norm_num)
  have h8 := (fourth_root_startup_choice 8 (by norm_num)).1 (by norm_num)
  have hp : 0<Real.sqrt 40 := Real.sqrt_pos.2 (by norm_num)
  have hp2 : (Real.sqrt 40)^2=40 := Real.sq_sqrt (by norm_num)
  have ht : (Real.sqrt 40)^2/8=5 := by rw [hp2]; norm_num
  have hmax := (fourth_root_startup_choice (Real.sqrt 40) hp).2.2 ht
  refine ⟨h6,by norm_num at h8; exact h8,startup_profit_zero 1 (1/4) (1/4) 1 1 5 6,?_,?_,hmax,
    startup_profit_zero 1 (1/4) (1/4) 1 1 5 (Real.sqrt 40),?_⟩
  · rw [fourth_root_startup_profit 8 2 (by norm_num)]; norm_num
  · intro p hp'
    constructor
    · intro h
      have H : p^2=(Real.sqrt 40)^2 := by linarith
      nlinarith [sq_nonneg (p-Real.sqrt 40)]
    · intro h
      rwa [h]
  · rw [fourth_root_startup_profit (Real.sqrt 40) (Real.sqrt 40/4) (by positivity)]
    nlinarith

theorem power_cost_scale_r (A a b r w : ℝ)
    (ha : 0<a) (hb : 0<b) (hr : 0<r) :
    unit_power_cost A a b (4*r) w=(4:ℝ)^(a/(a+b))*unit_power_cost A a b r w := by
  have hs : 0<a+b := by positivity
  have hθ : 0<a/(a+b) := by positivity
  unfold unit_power_cost
  rw [show 4*r/(a/(a+b))=4*(r/(a/(a+b))) by ring,
    Real.mul_rpow (by norm_num : (0:ℝ)≤4) (div_nonneg hr.le hθ.le)]
  ring

theorem power_input_ratio (θ η r w C : ℝ)
    (hθ : 0<θ) (hη : 0<η) (hr : 0<r) (hw : 0<w) (hC : 0<C) :
    two_goods (θ*C/r) (η*C/w) 0 / two_goods (θ*C/r) (η*C/w) 1=θ*w/(η*r) := by
  rw [two_goods_zero,two_goods_one]
  field_simp [hη.ne',hr.ne',hw.ne',hC.ne']

/-- Math Workspace anchor: h-15ed046b9359a9d0 练习10.5. -/
theorem production_exercise_10_5 (A a b r w q : ℝ)
    (hA : 0<A) (ha : 0<a) (hb : 0<b) (hr : 0<r) (hw : 0<w)
    (hq : 0<q) (_hs : a+b≤1) :
    let θ := a/(a+b)
    let η := 1-θ
    let C := production_cost A a b r w q
    let C' := production_cost A a b (4*r) w q
    let x := two_goods (θ*C/r) (η*C/w)
    let x' := two_goods (θ*C'/(4*r)) (η*C'/w)
    C'=(4:ℝ)^θ*C ∧
    production_optimum A a b r w q={x} ∧ production_optimum A a b (4*r) w q={x'} ∧
    positive_prices x ∧ positive_prices x' ∧ x 0/x 1=θ*w/(η*r) ∧ x' 0/x' 1=(1/4)*(x 0/x 1) := by
  dsimp only
  let θ := a/(a+b)
  let η := 1-θ
  let C := production_cost A a b r w q
  let C' := production_cost A a b (4*r) w q
  let x := two_goods (θ*C/r) (η*C/w)
  let x' := two_goods (θ*C'/(4*r)) (η*C'/w)
  have hθ : 0<θ := by dsimp [θ]; positivity
  have hη : 0<η := by rw [show η=b/(a+b) by exact (production_eta a b ha hb).symm]; positivity
  have hC : 0<C := positive_power_cost A a b r w q hA ha hb hr hw hq
  have hC' : 0<C' := positive_power_cost A a b (4*r) w q hA ha hb (by positivity) hw hq
  have H := power_cost_formula_eng A a b r w q hA ha hb hr hw hq.le
  have H' := power_cost_formula_eng A a b (4*r) w q hA ha hb (by positivity) hw hq.le
  have hform : C=unit_power_cost A a b r w*q^(1/(a+b)) := H.1
  have hform' : C'=unit_power_cost A a b (4*r) w*q^(1/(a+b)) := H'.1
  have hscale : C'=(4:ℝ)^θ*C := by
    rw [hform',power_cost_scale_r A a b r w ha hb hr,hform]
    ring
  have hx : production_optimum A a b r w q={x} := by
    have h := H.2.1 hq
    rw [←hform,production_eta a b ha hb] at h
    exact h
  have hx' : production_optimum A a b (4*r) w q={x'} := by
    have h := H'.2.1 hq
    rw [←hform',production_eta a b ha hb] at h
    exact h
  have hxpos : positive_prices x := two_goods_positive _ _ (by positivity) (by positivity)
  have hxpos' : positive_prices x' := two_goods_positive _ _ (by positivity) (by positivity)
  have hratio : x 0/x 1=θ*w/(η*r) := power_input_ratio θ η r w C hθ hη hr hw hC
  have hratio' : x' 0/x' 1=θ*w/(η*(4*r)) := power_input_ratio θ η (4*r) w C' hθ hη (by positivity) hw hC'
  refine ⟨hscale,hx,hx',hxpos,hxpos',hratio,?_⟩
  rw [hratio,hratio']
  field_simp [hη.ne',hr.ne']

end MathLibrary.MathematicalEconomics
