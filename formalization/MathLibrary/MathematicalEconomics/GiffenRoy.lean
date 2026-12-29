import MathLibrary.MathematicalEconomics.SlutskyCompensation

open Set Filter Topology BigOperators Asymptotics
namespace MathLibrary.MathematicalEconomics

def giffen_box : Set (Goods 1) := {x | 0≤x ∧ x 0≤21/10 ∧ x 1≤11/10}

noncomputable def giffen_utility (x : Goods 1) : ℝ :=
  13*x 0+6*x 1-1/2*(5*(x 0)^2+4*x 0*x 1+(x 1)^2)

def giffen_gradient (x : Goods 1) : Goods 1 :=
  two_goods (13-5*x 0-2*x 1) (6-2*x 0-x 1)

noncomputable def giffen_hess : Goods 1 →L[ℝ] Goods 1 :=
  ContinuousLinearMap.pi fun i=>if i=0 then (-5:ℝ) • ContinuousLinearMap.proj 0+(-2:ℝ) • ContinuousLinearMap.proj 1
    else (-2:ℝ) • ContinuousLinearMap.proj 0+(-1:ℝ) • ContinuousLinearMap.proj 1

@[simp] theorem giffen_hess_zero (v : Goods 1) : giffen_hess v 0= -5*v 0-2*v 1 := by
  simp [giffen_hess]; ring

@[simp] theorem giffen_hess_one (v : Goods 1) : giffen_hess v 1= -2*v 0-v 1 := by
  simp [giffen_hess]; ring

theorem giffen_gradient_formula (x : Goods 1) :
    HasFDerivAt giffen_utility (spend_linear (giffen_gradient x)) x := by
  let P : Goods 1→L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let Q : Goods 1→L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hP : HasFDerivAt (fun z : Goods 1=>z 0) P x := P.hasFDerivAt
  have hQ : HasFDerivAt (fun z : Goods 1=>z 1) Q x := Q.hasFDerivAt
  have h := ((hP.const_mul 13).add (hQ.const_mul 6)).sub
    ((((hP.pow 2).const_mul 5).add ((hP.const_mul 4).mul hQ)).add (hQ.pow 2) |>.const_mul (1/2))
  convert h using 1
  ext v
  simp [spend_linear_apply,two_goods_spend,giffen_gradient,P,Q]; ring

theorem giffen_grad_derivative (x : Goods 1) :
    HasFDerivAt giffen_gradient giffen_hess x := by
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · change HasFDerivAt (fun x : Goods 1=>13-5*x 0-2*x 1) _ x
    have h := ((hasFDerivAt_const (13:ℝ) x).sub (((ContinuousLinearMap.proj 0 : Goods 1→L[ℝ] ℝ).hasFDerivAt (x:=x)).const_mul 5)).sub
      (((ContinuousLinearMap.proj 1 : Goods 1→L[ℝ] ℝ).hasFDerivAt (x:=x)).const_mul 2)
    convert h using 1
    ext v
    simp [giffen_hess]; ring
  · change HasFDerivAt (fun x : Goods 1=>6-2*x 0-x 1) _ x
    have h := ((hasFDerivAt_const (6:ℝ) x).sub (((ContinuousLinearMap.proj 0 : Goods 1→L[ℝ] ℝ).hasFDerivAt (x:=x)).const_mul 2)).sub
      ((ContinuousLinearMap.proj 1 : Goods 1→L[ℝ] ℝ).hasFDerivAt (x:=x))
    convert h using 1
    ext v
    simp [giffen_hess]; ring

theorem giffen_hessian (x : Goods 1) :
    (∀ v w, (fderiv ℝ (fderiv ℝ giffen_utility) x v) w=finite_spend w (giffen_hess v)) ∧
    (∀ v : Goods 1, v≠0 → finite_spend v (giffen_hess v)<0) ∧
    (∀ x∈giffen_box, 3/10≤giffen_gradient x 0 ∧ 7/10≤giffen_gradient x 1) := by
  have heq : (fun z=>fderiv ℝ giffen_utility z)=(fun z=>spend_operator (giffen_gradient z)) := by
    funext z
    rw [spend_operator_apply,(giffen_gradient_formula z).fderiv]
  have h := spend_operator.hasFDerivAt.comp x (giffen_grad_derivative x)
  refine ⟨?_,?_,?_⟩
  · intro v w
    change (fderiv ℝ (fun z=>fderiv ℝ giffen_utility z) x v) w=_
    rw [heq]
    change (fderiv ℝ (spend_operator ∘ giffen_gradient) x v) w=_
    rw [h.fderiv]
    simp
  · intro v hv
    rw [two_goods_spend,giffen_hess_zero,giffen_hess_one]
    have hn : v 0≠0 ∨ 2*v 0+v 1≠0 := by
      by_contra hn
      push Not at hn
      exact hv (two_goods_ext v 0 hn.1 (by change v 1=0; linarith [hn.2,hn.1]))
    rcases hn with h₀|h₁
    · nlinarith [sq_pos_of_ne_zero h₀,sq_nonneg (2*v 0+v 1)]
    · nlinarith [sq_nonneg (v 0),sq_pos_of_ne_zero h₁]
  · intro x hx
    change (0≤x ∧ x 0≤21/10 ∧ x 1≤11/10) at hx
    simp [giffen_gradient]
    constructor <;> linarith [hx.2.1,hx.2.2]

theorem giffen_difference (x y : Goods 1) :
    giffen_utility y-giffen_utility x=finite_spend (giffen_gradient x) (y-x)-
      1/2*((2*(y 0-x 0)+(y 1-x 1))^2+(y 0-x 0)^2) := by
  rw [two_goods_spend]
  simp [giffen_utility,giffen_gradient,Pi.sub_apply]
  ring

theorem giffen_strict_gap (x y : Goods 1) (h : x≠y) :
    0<(2*(y 0-x 0)+(y 1-x 1))^2+(y 0-x 0)^2 := by
  by_cases h₀ : y 0=x 0
  · have h₁ : y 1≠x 1 := fun hh=>h (two_goods_ext x y h₀.symm hh.symm)
    rw [h₀,sub_self,mul_zero,zero_add]
    simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr h₁)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h₀))

def giffen_budget (p : Goods 1) (m : ℝ) : Set (Goods 1) :=
  {x∈giffen_box | finite_spend p x≤m}

def giffen_target (u : ℝ) : Set (Goods 1) :=
  {x∈giffen_box | u≤giffen_utility x}

noncomputable def giffen_value (p : Goods 1) (m : ℝ) : ℝ :=
  sSup (giffen_utility '' giffen_budget p m)

noncomputable def giffen_expenditure (p : Goods 1) (u : ℝ) : ℝ :=
  sInf (finite_spend p '' giffen_target u)

noncomputable def giffen_Marshall (p : Goods 1) (m : ℝ) : Set (Goods 1) :=
  {x∈giffen_budget p m | giffen_utility x=giffen_value p m}

noncomputable def giffen_Hicks (p : Goods 1) (u : ℝ) : Set (Goods 1) :=
  {x∈giffen_target u | finite_spend p x=giffen_expenditure p u}

noncomputable def giffen_M_choice (p : Goods 1) (m : ℝ) : Goods 1 := by
  classical
  exact if H : (giffen_Marshall p m).Nonempty then Classical.choose H else 0

noncomputable def giffen_H_choice (p : Goods 1) (u : ℝ) : Goods 1 := by
  classical
  exact if H : (giffen_Hicks p u).Nonempty then Classical.choose H else 0

theorem giffen_M_choice_eq (p : Goods 1) (m : ℝ) (x : Goods 1) (h : giffen_Marshall p m={x}) :
    giffen_M_choice p m=x := by
  classical
  unfold giffen_M_choice
  rw [h]
  have H : ({x}:Set (Goods 1)).Nonempty := ⟨x,mem_singleton x⟩
  rw [dif_pos H]
  exact mem_singleton_iff.mp (Classical.choose_spec H)

theorem giffen_H_choice_eq (p : Goods 1) (u : ℝ) (x : Goods 1) (h : giffen_Hicks p u={x}) :
    giffen_H_choice p u=x := by
  classical
  unfold giffen_H_choice
  rw [h]
  have H : ({x}:Set (Goods 1)).Nonempty := ⟨x,mem_singleton x⟩
  rw [dif_pos H]
  exact mem_singleton_iff.mp (Classical.choose_spec H)

def giffen_denom (r : ℝ) : ℝ := 5-4*r+r^2

theorem giffen_denom_pos (r : ℝ) : 0<giffen_denom r := by
  unfold giffen_denom
  nlinarith [sq_nonneg (r-2)]

noncomputable def giffen_x1 (r m : ℝ) : ℝ := (13-6*r+(r-2)*m)/giffen_denom r
noncomputable def giffen_candidate (r m : ℝ) : Goods 1 :=
  two_goods (giffen_x1 r m) (m-r*giffen_x1 r m)

theorem giffen_candidate_base : giffen_candidate 1 3=two_goods 2 1 := by
  apply two_goods_ext <;> norm_num [giffen_candidate,giffen_x1,giffen_denom]

theorem giffen_utility_base : giffen_utility (two_goods 2 1)=35/2 := by norm_num [giffen_utility]

theorem giffen_gradient_base : giffen_gradient (two_goods 2 1)=two_goods 1 1 := by
  apply two_goods_ext <;> norm_num [giffen_gradient]

theorem giffen_candidate_spend (r m : ℝ) :
    finite_spend (two_goods r 1) (giffen_candidate r m)=m := by
  rw [two_goods_spend]
  simp [giffen_candidate]

theorem giffen_candidate_stationary (r m : ℝ) :
    giffen_gradient (giffen_candidate r m) 0=r*giffen_gradient (giffen_candidate r m) 1 := by
  simp [giffen_gradient,giffen_candidate,giffen_x1]
  field_simp [(giffen_denom_pos r).ne']
  unfold giffen_denom
  ring

theorem giffen_stationary_M (r m : ℝ) (hbox : giffen_candidate r m∈giffen_box) :
    giffen_value (two_goods r 1) m=giffen_utility (giffen_candidate r m) ∧
    giffen_Marshall (two_goods r 1) m={giffen_candidate r m} := by
  let p := two_goods r 1
  let x := giffen_candidate r m
  have hx : x∈giffen_budget p m := ⟨hbox,(giffen_candidate_spend r m).le⟩
  have H₂ : 0<giffen_gradient x 1 := by
    have h := (giffen_hessian x).2.2 x hbox
    linarith [h.2]
  have H₁ : giffen_gradient x 0=r*giffen_gradient x 1 := giffen_candidate_stationary r m
  have diff (y : Goods 1) (hy : y∈giffen_budget p m) :
      giffen_utility y≤giffen_utility x ∧ (y≠x→giffen_utility y<giffen_utility x) := by
    have h := giffen_difference x y
    have hh : finite_spend (giffen_gradient x) (y-x)=giffen_gradient x 1*(finite_spend p y-m) := by
      have hg : giffen_gradient x=(giffen_gradient x 1) • p := by
        apply two_goods_ext
        · simpa [p,mul_comm] using H₁
        · simp [p]
      rw [hg,finite_spend_pscale,finite_spend_xsub,show finite_spend p x=m from giffen_candidate_spend r m]
      simp [p]
    rw [hh] at h
    have hz := mul_nonpos_of_nonneg_of_nonpos H₂.le (sub_nonpos.mpr hy.2)
    refine ⟨by nlinarith [sq_nonneg (2*(y 0-x 0)+(y 1-x 1)),sq_nonneg (y 0-x 0)],?_⟩
    intro hn
    have hg := giffen_strict_gap x y hn.symm
    linarith
  have H : IsGreatest (giffen_utility '' giffen_budget p m) (giffen_utility x) :=
    ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact (diff y hy).1⟩
  have V : giffen_value p m=giffen_utility x := H.csSup_eq
  refine ⟨V,?_⟩
  ext y
  constructor
  · intro hy
    apply mem_singleton_iff.mpr
    by_contra hn
    have h := (diff y hy.1).2 hn
    exact (ne_of_lt h) (hy.2.trans V)
  · intro hy
    rw [mem_singleton_iff] at hy
    subst y
    exact ⟨hx,V.symm⟩

theorem giffen_candidate_continuous : Continuous (fun z : ℝ×ℝ=>giffen_candidate z.1 z.2) := by
  have h : Continuous (fun z : ℝ×ℝ=>giffen_x1 z.1 z.2) := by
    unfold giffen_x1
    apply Continuous.div
    · fun_prop
    · unfold giffen_denom; fun_prop
    · intro z; exact (giffen_denom_pos z.1).ne'
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun z : ℝ×ℝ=>giffen_candidate z.1 z.2 0)
    simpa [giffen_candidate] using h
  · change Continuous (fun z : ℝ×ℝ=>giffen_candidate z.1 z.2 1)
    simpa [giffen_candidate] using continuous_snd.sub (continuous_fst.mul h)

theorem giffen_local_M :
    ∀ᶠ z : ℝ×ℝ in 𝓝 ((1:ℝ),(3:ℝ)), 0<z.1 ∧ 0<z.2 ∧
      0<giffen_candidate z.1 z.2 0 ∧ giffen_candidate z.1 z.2 0<21/10 ∧
      0<giffen_candidate z.1 z.2 1 ∧ giffen_candidate z.1 z.2 1<11/10 ∧
      giffen_value (two_goods z.1 1) z.2=giffen_utility (giffen_candidate z.1 z.2) ∧
      giffen_Marshall (two_goods z.1 1) z.2={giffen_candidate z.1 z.2} := by
  have h₀ := ((continuous_apply (0:Fin 2)).comp giffen_candidate_continuous).continuousAt (x:=((1:ℝ),(3:ℝ)))
  have h₁ := ((continuous_apply (1:Fin 2)).comp giffen_candidate_continuous).continuousAt (x:=((1:ℝ),(3:ℝ)))
  have e₀ : giffen_candidate 1 3 0=2 := by rw [giffen_candidate_base]; simp
  have e₁ : giffen_candidate 1 3 1=1 := by rw [giffen_candidate_base]; simp
  have hr := (continuous_fst (X:=ℝ) (Y:=ℝ)).continuousAt (x:=((1:ℝ),(3:ℝ))).tendsto.eventually_const_lt (by norm_num : (0:ℝ)<1)
  have hm := (continuous_snd (X:=ℝ) (Y:=ℝ)).continuousAt (x:=((1:ℝ),(3:ℝ))).tendsto.eventually_const_lt (by norm_num : (0:ℝ)<3)
  have hpos₀ : ∀ᶠ z : ℝ×ℝ in 𝓝 ((1:ℝ),(3:ℝ)), 0<giffen_candidate z.1 z.2 0 :=
    h₀.tendsto.eventually_const_lt (by simp [e₀])
  have hlt₀ : ∀ᶠ z : ℝ×ℝ in 𝓝 ((1:ℝ),(3:ℝ)), giffen_candidate z.1 z.2 0<21/10 :=
    h₀.tendsto.eventually_lt_const (by norm_num [Function.comp_def,e₀])
  have hpos₁ : ∀ᶠ z : ℝ×ℝ in 𝓝 ((1:ℝ),(3:ℝ)), 0<giffen_candidate z.1 z.2 1 :=
    h₁.tendsto.eventually_const_lt (by simp [e₁])
  have hlt₁ : ∀ᶠ z : ℝ×ℝ in 𝓝 ((1:ℝ),(3:ℝ)), giffen_candidate z.1 z.2 1<11/10 :=
    h₁.tendsto.eventually_lt_const (by norm_num [Function.comp_def,e₁])
  filter_upwards [hr,hm,hpos₀,hlt₀,hpos₁,hlt₁] with z hr' hm' h0 h0' h1 h1'
  have hb : giffen_candidate z.1 z.2∈giffen_box := by
    refine ⟨?_,h0'.le,h1'.le⟩
    intro i
    fin_cases i
    · exact h0.le
    · exact h1.le
  exact ⟨hr',hm',h0,h0',h1,h1',giffen_stationary_M z.1 z.2 hb⟩


theorem giffen_center_identity (x : Goods 1) :
    giffen_utility x=37/2-1/2*((x 0-1)^2+(2*(x 0-1)+(x 1-4))^2) := by
  unfold giffen_utility
  ring

noncomputable def giffen_alpha (r u : ℝ) : ℝ :=
  Real.sqrt ((37-2*u)/giffen_denom r)

noncomputable def giffen_h_candidate (r u : ℝ) : Goods 1 :=
  two_goods (1-giffen_alpha r u*(r-2)) (4-giffen_alpha r u*(5-2*r))

theorem giffen_alpha_square (r u : ℝ) (hu : u≤37/2) :
    (giffen_alpha r u)^2*giffen_denom r=37-2*u := by
  unfold giffen_alpha
  rw [Real.sq_sqrt (div_nonneg (by linarith) (giffen_denom_pos r).le)]
  field_simp [(giffen_denom_pos r).ne']

theorem giffen_H_candidate_value (r u : ℝ) (hu : u≤37/2) :
    giffen_utility (giffen_h_candidate r u)=u := by
  rw [giffen_center_identity]
  simp only [giffen_h_candidate,two_goods_zero,two_goods_one]
  have H := giffen_alpha_square r u hu
  unfold giffen_denom at H
  linear_combination -H/2

theorem giffen_H_candidate_spend (r u : ℝ) :
    finite_spend (two_goods r 1) (giffen_h_candidate r u)=r+4-giffen_alpha r u*giffen_denom r := by
  rw [two_goods_spend]
  simp [giffen_h_candidate,giffen_denom]; ring

theorem giffen_H_candidate_base : giffen_h_candidate 1 (35/2)=two_goods 2 1 := by
  apply two_goods_ext <;> norm_num [giffen_h_candidate,giffen_alpha,giffen_denom]

theorem giffen_H_cost_bound (r u : ℝ) (hu : u≤37/2) (y : Goods 1) (hy : u≤giffen_utility y) :
    finite_spend (two_goods r 1) (giffen_h_candidate r u)≤finite_spend (two_goods r 1) y ∧
    (finite_spend (two_goods r 1) (giffen_h_candidate r u)=finite_spend (two_goods r 1) y →
      y=giffen_h_candidate r u) := by
  let a := r-2
  let z := y 0-1
  let w := 2*z+(y 1-4)
  let d := giffen_denom r
  let k := giffen_alpha r u
  have hd : 0<d := giffen_denom_pos r
  have hk : 0≤k := Real.sqrt_nonneg _
  have hd' : d=a^2+1 := by dsimp [d,a,giffen_denom]; ring
  have hk' : k^2*d=37-2*u := giffen_alpha_square r u hu
  have hnorm : z^2+w^2≤k^2*d := by
    rw [giffen_center_identity] at hy
    change u≤37/2-1/2*(z^2+w^2) at hy
    rw [hk']
    linarith
  have hc : finite_spend (two_goods r 1) y=r+4+(a*z+w) := by
    rw [two_goods_spend]
    simp
    dsimp [a,z,w]
    ring
  have hcs : (a*z+w)^2≤d*(z^2+w^2) := by
    rw [hd']
    nlinarith only [sq_nonneg (a*w-z)]
  have hcs' : (a*z+w)^2≤(k*d)^2 := hcs.trans
    ((mul_le_mul_of_nonneg_left hnorm hd.le).trans_eq (by ring))
  have hdot : -(k*d)≤a*z+w := by
    have hkD : 0≤k*d := mul_nonneg hk hd.le
    nlinarith only [hcs',hkD]
  rw [giffen_H_candidate_spend,hc]
  change r+4-k*d≤r+4+(a*z+w) ∧ _
  refine ⟨by linarith,?_⟩
  intro hh
  have hdot' : a*z+w= -(k*d) := by linarith
  have hres : (z+k*a)^2+(w+k)^2≤0 := by
    have hIdent : (z+k*a)^2+(w+k)^2=(z^2+w^2)+2*k*(a*z+w)+k^2*d := by rw [hd']; ring
    rw [hIdent,hdot']
    nlinarith only [hnorm]
  have hz : z+k*a=0 := by
    have H : (z+k*a)^2=0 := by linarith only [hres,sq_nonneg (z+k*a),sq_nonneg (w+k)]
    exact sq_eq_zero_iff.mp H
  have hw : w+k=0 := by
    have H : (w+k)^2=0 := by linarith only [hres,sq_nonneg (z+k*a),sq_nonneg (w+k)]
    exact sq_eq_zero_iff.mp H
  apply two_goods_ext
  · simp [giffen_h_candidate]
    change y 0=1-k*(r-2)
    change y 0-1+k*(r-2)=0 at hz
    linarith
  · simp [giffen_h_candidate]
    change y 1=4-k*(5-2*r)
    change y 0-1+k*(r-2)=0 at hz
    change 2*(y 0-1)+(y 1-4)+k=0 at hw
    linarith

theorem giffen_stationary_H (r u : ℝ) (hu : u≤37/2) (hbox : giffen_h_candidate r u∈giffen_box) :
    giffen_expenditure (two_goods r 1) u=finite_spend (two_goods r 1) (giffen_h_candidate r u) ∧
    giffen_Hicks (two_goods r 1) u={giffen_h_candidate r u} := by
  let x := giffen_h_candidate r u
  let p := two_goods r 1
  have hx : x∈giffen_target u := ⟨hbox,(giffen_H_candidate_value r u hu).ge⟩
  have H : IsLeast (finite_spend p '' giffen_target u) (finite_spend p x) :=
    ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact (giffen_H_cost_bound r u hu y hy.2).1⟩
  have E : giffen_expenditure p u=finite_spend p x := H.csInf_eq
  refine ⟨E,?_⟩
  ext y
  constructor
  · intro hy
    exact mem_singleton_iff.mpr ((giffen_H_cost_bound r u hu y hy.1.2).2 (hy.2.trans E).symm)
  · intro hy
    rw [mem_singleton_iff] at hy
    subst y
    exact ⟨hx,E.symm⟩

theorem giffen_alpha_continuous : Continuous (fun z : ℝ×ℝ=>giffen_alpha z.1 z.2) := by
  unfold giffen_alpha
  apply Real.continuous_sqrt.comp
  apply Continuous.div
  · fun_prop
  · unfold giffen_denom; fun_prop
  · intro z; exact (giffen_denom_pos z.1).ne'

theorem giffen_H_candidate_continuous : Continuous (fun z : ℝ×ℝ=>giffen_h_candidate z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun z : ℝ×ℝ=>giffen_h_candidate z.1 z.2 0)
    simp only [giffen_h_candidate,two_goods_zero]
    exact continuous_const.sub (giffen_alpha_continuous.mul (continuous_fst.sub continuous_const))
  · change Continuous (fun z : ℝ×ℝ=>giffen_h_candidate z.1 z.2 1)
    simp only [giffen_h_candidate,two_goods_one]
    exact continuous_const.sub (giffen_alpha_continuous.mul (continuous_const.sub (continuous_const.mul continuous_fst)))

theorem giffen_local_H :
    ∀ᶠ z : ℝ×ℝ in 𝓝 ((1:ℝ),(35/2:ℝ)), 0<z.1 ∧ z.2<37/2 ∧
      0<giffen_h_candidate z.1 z.2 0 ∧ giffen_h_candidate z.1 z.2 0<21/10 ∧
      0<giffen_h_candidate z.1 z.2 1 ∧ giffen_h_candidate z.1 z.2 1<11/10 ∧
      giffen_expenditure (two_goods z.1 1) z.2=finite_spend (two_goods z.1 1) (giffen_h_candidate z.1 z.2) ∧
      giffen_Hicks (two_goods z.1 1) z.2={giffen_h_candidate z.1 z.2} := by
  have h₀ := ((continuous_apply (0:Fin 2)).comp giffen_H_candidate_continuous).continuousAt (x:=((1:ℝ),(35/2:ℝ)))
  have h₁ := ((continuous_apply (1:Fin 2)).comp giffen_H_candidate_continuous).continuousAt (x:=((1:ℝ),(35/2:ℝ)))
  have e₀ : giffen_h_candidate 1 (35/2) 0=2 := by rw [giffen_H_candidate_base]; simp
  have e₁ : giffen_h_candidate 1 (35/2) 1=1 := by rw [giffen_H_candidate_base]; simp
  have hr := (continuous_fst (X:=ℝ) (Y:=ℝ)).continuousAt (x:=((1:ℝ),(35/2:ℝ))).tendsto.eventually_const_lt (by norm_num : (0:ℝ)<1)
  have hu := (continuous_snd (X:=ℝ) (Y:=ℝ)).continuousAt (x:=((1:ℝ),(35/2:ℝ))).tendsto.eventually_lt_const (by norm_num : (35/2:ℝ)<37/2)
  have hpos₀ : ∀ᶠ z : ℝ×ℝ in 𝓝 ((1:ℝ),(35/2:ℝ)), 0<giffen_h_candidate z.1 z.2 0 :=
    h₀.tendsto.eventually_const_lt (by simp [e₀])
  have hlt₀ : ∀ᶠ z : ℝ×ℝ in 𝓝 ((1:ℝ),(35/2:ℝ)), giffen_h_candidate z.1 z.2 0<21/10 :=
    h₀.tendsto.eventually_lt_const (by norm_num [Function.comp_def,e₀])
  have hpos₁ : ∀ᶠ z : ℝ×ℝ in 𝓝 ((1:ℝ),(35/2:ℝ)), 0<giffen_h_candidate z.1 z.2 1 :=
    h₁.tendsto.eventually_const_lt (by simp [e₁])
  have hlt₁ : ∀ᶠ z : ℝ×ℝ in 𝓝 ((1:ℝ),(35/2:ℝ)), giffen_h_candidate z.1 z.2 1<11/10 :=
    h₁.tendsto.eventually_lt_const (by norm_num [Function.comp_def,e₁])
  filter_upwards [hr,hu,hpos₀,hlt₀,hpos₁,hlt₁] with z hr' hu' h0 h0' h1 h1'
  have hb : giffen_h_candidate z.1 z.2∈giffen_box := by
    refine ⟨?_,h0'.le,h1'.le⟩
    intro i
    fin_cases i
    · exact h0.le
    · exact h1.le
  exact ⟨hr',hu',h0,h0',h1,h1',giffen_stationary_H z.1 z.2 hu'.le hb⟩


theorem giffen_denom_derivative : HasDerivAt giffen_denom (-2) 1 := by
  have h := ((hasDerivAt_const (1:ℝ) (5:ℝ)).sub ((hasDerivAt_id (1:ℝ)).const_mul 4)).add ((hasDerivAt_id (1:ℝ)).pow 2)
  convert h using 1
  norm_num

theorem giffen_x1_r_derivative : HasDerivAt (fun r=>giffen_x1 r 3) (1/2) 1 := by
  have hN : HasDerivAt (fun r : ℝ=>13-6*r+(r-2)*3) (-3) 1 := by
    have H := ((hasDerivAt_const (1:ℝ) (13:ℝ)).sub ((hasDerivAt_id (1:ℝ)).const_mul 6)).add
      (((hasDerivAt_id (1:ℝ)).sub_const 2).mul_const 3)
    convert H using 1; norm_num
  have H := hN.div giffen_denom_derivative (giffen_denom_pos 1).ne'
  convert H using 1
  norm_num [giffen_denom]

theorem giffen_x1_m_derivative : HasDerivAt (giffen_x1 1) (-1/2) 3 := by
  have H := ((hasDerivAt_const (3:ℝ) (7:ℝ)).sub (hasDerivAt_id (3:ℝ))).div_const 2
  convert H using 1
  · funext m
    norm_num [giffen_x1,giffen_denom]
    ring
  · norm_num

theorem giffen_x1_base : giffen_x1 1 3=2 := by norm_num [giffen_x1,giffen_denom]

theorem giffen_x2_r_derivative :
    HasDerivAt (fun r=>giffen_candidate r 3 1) (-5/2) 1 := by
  have H := (hasDerivAt_const (1:ℝ) (3:ℝ)).sub ((hasDerivAt_id (1:ℝ)).mul giffen_x1_r_derivative)
  convert H using 1
  norm_num [giffen_candidate,giffen_x1,giffen_denom]

theorem giffen_x2_m_derivative :
    HasDerivAt (fun m=>giffen_candidate 1 m 1) (3/2) 3 := by
  have H := (hasDerivAt_id (3:ℝ)).sub (giffen_x1_m_derivative.const_mul 1)
  convert H using 1; simp; norm_num

theorem giffen_M_r_near :
    ∀ᶠ r : ℝ in 𝓝 1, giffen_M_choice (two_goods r 1) 3=giffen_candidate r 3 := by
  have C : Continuous (fun r : ℝ=>(r,(3:ℝ))) := continuous_id.prodMk continuous_const
  have T : Tendsto (fun r : ℝ=>(r,(3:ℝ))) (𝓝 1) (𝓝 ((1:ℝ),(3:ℝ))) := C.continuousAt.tendsto
  exact (T.eventually giffen_local_M).mono fun r h=>giffen_M_choice_eq _ _ _ h.2.2.2.2.2.2.2

theorem giffen_M_m_near :
    ∀ᶠ m : ℝ in 𝓝 3, giffen_M_choice (two_goods 1 1) m=giffen_candidate 1 m := by
  have C : Continuous (fun m : ℝ=>((1:ℝ),m)) := continuous_const.prodMk continuous_id
  have T : Tendsto (fun m : ℝ=>((1:ℝ),m)) (𝓝 3) (𝓝 ((1:ℝ),(3:ℝ))) := C.continuousAt.tendsto
  exact (T.eventually giffen_local_M).mono fun m h=>giffen_M_choice_eq _ _ _ h.2.2.2.2.2.2.2

theorem giffen_M_derivatives :
    HasDerivAt (fun r=>giffen_M_choice (two_goods r 1) 3 0) (1/2) 1 ∧
    HasDerivAt (fun m=>giffen_M_choice (two_goods 1 1) m 0) (-1/2) 3 ∧
    HasDerivAt (fun r=>giffen_M_choice (two_goods r 1) 3 1) (-5/2) 1 ∧
    HasDerivAt (fun m=>giffen_M_choice (two_goods 1 1) m 1) (3/2) 3 := by
  refine ⟨giffen_x1_r_derivative.congr_of_eventuallyEq ?_,giffen_x1_m_derivative.congr_of_eventuallyEq ?_,
    giffen_x2_r_derivative.congr_of_eventuallyEq ?_,giffen_x2_m_derivative.congr_of_eventuallyEq ?_⟩
  · exact giffen_M_r_near.mono fun r hr=>by dsimp only; rw [hr]; simp [giffen_candidate]
  · exact giffen_M_m_near.mono fun m hm=>by dsimp only; rw [hm]; simp [giffen_candidate]
  · exact giffen_M_r_near.mono fun r hr=>by dsimp only; rw [hr]
  · exact giffen_M_m_near.mono fun m hm=>by dsimp only; rw [hm]

theorem giffen_value_m_derivative :
    HasDerivAt (fun m=>giffen_value (two_goods 1 1) m) 1 3 := by
  have C : Continuous (fun m : ℝ=>((1:ℝ),m)) := continuous_const.prodMk continuous_id
  have T : Tendsto (fun m : ℝ=>((1:ℝ),m)) (𝓝 3) (𝓝 ((1:ℝ),(3:ℝ))) := C.continuousAt.tendsto
  have H : ∀ᶠ m : ℝ in 𝓝 3, giffen_value (two_goods 1 1) m=35/2+(m-3)-(m-3)^2/4 := by
    filter_upwards [T.eventually giffen_local_M] with m hm
    rw [hm.2.2.2.2.2.2.1]
    norm_num [giffen_utility,giffen_candidate,giffen_x1,giffen_denom]
    ring
  have Hd := ((hasDerivAt_const (3:ℝ) (35/2:ℝ)).add ((hasDerivAt_id (3:ℝ)).sub_const 3)).sub
    (((hasDerivAt_id (3:ℝ)).sub_const 3).pow 2 |>.div_const 4)
  have hd : HasDerivAt (fun m : ℝ=>35/2+(m-3)-(m-3)^2/4) 1 3 := by
    convert Hd using 1
    norm_num
  exact hd.congr_of_eventuallyEq H

theorem giffen_alpha_r_derivative : HasDerivAt (fun r=>giffen_alpha r (35/2)) (1/2) 1 := by
  have H := (hasDerivAt_const (1:ℝ) (2:ℝ)).div giffen_denom_derivative (giffen_denom_pos 1).ne'
  have hh := H.sqrt (by norm_num [giffen_denom])
  convert hh using 1
  · funext r; norm_num [giffen_alpha]
  · norm_num [giffen_denom]

theorem giffen_h1_r_derivative : HasDerivAt (fun r=>giffen_h_candidate r (35/2) 0) (-1/2) 1 := by
  have H := (hasDerivAt_const (1:ℝ) (1:ℝ)).sub (giffen_alpha_r_derivative.mul ((hasDerivAt_id (1:ℝ)).sub_const 2))
  convert H using 1
  norm_num [giffen_h_candidate,giffen_alpha,giffen_denom]

theorem giffen_h2_r_derivative : HasDerivAt (fun r=>giffen_h_candidate r (35/2) 1) (1/2) 1 := by
  have H := (hasDerivAt_const (1:ℝ) (4:ℝ)).sub
    (giffen_alpha_r_derivative.mul ((hasDerivAt_const (1:ℝ) (5:ℝ)).sub ((hasDerivAt_id (1:ℝ)).const_mul 2)))
  convert H using 1
  norm_num [giffen_h_candidate,giffen_alpha,giffen_denom]

theorem giffen_h_candidate_derivative :
    HasDerivAt (fun r=>giffen_h_candidate r (35/2)) (two_goods (-1/2) (1/2)) 1 := by
  apply hasDerivAt_iff_hasFDerivAt.mpr
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · change HasFDerivAt (fun r=>giffen_h_candidate r (35/2) 0) _ 1
    convert giffen_h1_r_derivative.hasFDerivAt using 1
  · change HasFDerivAt (fun r=>giffen_h_candidate r (35/2) 1) _ 1
    convert giffen_h2_r_derivative.hasFDerivAt using 1

theorem giffen_H_scaled (r u a : ℝ) (ha : 0<a) (hu : u≤37/2)
    (hbox : giffen_h_candidate r u∈giffen_box) :
    giffen_Hicks (a • two_goods r 1) u={giffen_h_candidate r u} := by
  let x := giffen_h_candidate r u
  let p := two_goods r 1
  have hx : x∈giffen_target u := ⟨hbox,(giffen_H_candidate_value r u hu).ge⟩
  have H : IsLeast (finite_spend (a • p) '' giffen_target u) (a*finite_spend p x) := by
    refine ⟨⟨x,hx,finite_spend_pscale p x a⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    rw [finite_spend_pscale]
    exact mul_le_mul_of_nonneg_left (giffen_H_cost_bound r u hu y hy.2).1 ha.le
  have E := H.csInf_eq
  ext y
  constructor
  · intro hy
    have J := hy.2.trans E
    rw [finite_spend_pscale] at J
    apply mem_singleton_iff.mpr
    exact (giffen_H_cost_bound r u hu y hy.1.2).2 ((mul_right_inj' ha.ne').mp J).symm
  · intro hy
    rw [mem_singleton_iff] at hy
    subst y
    exact ⟨hx,(finite_spend_pscale p x a).trans E.symm⟩

theorem giffen_normalized_ratio_derivative :
    HasFDerivAt (fun p : Goods 1=>p 0/p 1)
      ((ContinuousLinearMap.proj (0:Fin 2):Goods 1→L[ℝ] ℝ)- (ContinuousLinearMap.proj (1:Fin 2):Goods 1→L[ℝ] ℝ)) (two_goods 1 1) := by
  let p := two_goods 1 1
  let P : Goods 1→L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let Q : Goods 1→L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hP : HasFDerivAt (fun q : Goods 1=>q 0) P p := P.hasFDerivAt
  have hQ : HasFDerivAt (fun q : Goods 1=>q 1) Q p := Q.hasFDerivAt
  have hInv : HasDerivAt (fun r : ℝ=>1/r) (-1) 1 := by
    convert (hasDerivAt_const (1:ℝ) (1:ℝ)).div (hasDerivAt_id (1:ℝ)) (by norm_num) using 1
    norm_num
  have hInv' : HasDerivAt (fun r : ℝ=>1/r) (-1) ((fun q : Goods 1=>q 1) p) := by simpa [p] using hInv
  have H := hP.mul (hInv'.comp_hasFDerivAt p hQ)
  convert H using 1
  · funext q; simp [Function.comp_def,div_eq_mul_inv]
  · ext v
    simp [P,Q,p]; ring

theorem giffen_H_all_price_near :
    ∀ᶠ p : Goods 1 in 𝓝 (two_goods 1 1), giffen_H_choice p (35/2)=giffen_h_candidate (p 0/p 1) (35/2) := by
  have h := giffen_normalized_ratio_derivative.continuousAt.tendsto
  have T : Tendsto (fun p : Goods 1=>(p 0/p 1,(35/2:ℝ))) (𝓝 (two_goods 1 1)) (𝓝 ((1:ℝ),(35/2:ℝ))) := by
    simpa using h.prodMk_nhds tendsto_const_nhds
  have hp := positive_price_near (two_goods 1 1) (two_goods_positive 1 1 (by norm_num) (by norm_num))
  filter_upwards [T.eventually giffen_local_H,hp] with p hlocal hp'
  let r := p 0/p 1
  have hbox : giffen_h_candidate r (35/2)∈giffen_box := by
    change 0≤giffen_h_candidate r (35/2) ∧ _ 
    refine ⟨?_,hlocal.2.2.2.1.le,hlocal.2.2.2.2.2.1.le⟩
    intro i
    fin_cases i
    · exact hlocal.2.2.1.le
    · exact hlocal.2.2.2.2.1.le
  have hpEq : p=(p 1) • two_goods r 1 := by
    apply two_goods_ext
    · simp [r]; field_simp [(hp' 1).ne']
    · simp
  apply giffen_H_choice_eq
  calc
    giffen_Hicks p (35/2)=giffen_Hicks ((p 1) • two_goods r 1) (35/2) := congrArg (fun q=>giffen_Hicks q (35/2)) hpEq
    _={giffen_h_candidate r (35/2)} := giffen_H_scaled r (35/2) (p 1) (hp' 1) (by norm_num) hbox

noncomputable def giffen_compensated_map : Goods 1→L[ℝ] Goods 1 :=
  (ContinuousLinearMap.toSpanSingleton ℝ (two_goods (-1/2) (1/2):Goods 1)).comp
    ((ContinuousLinearMap.proj (0:Fin 2):Goods 1→L[ℝ] ℝ)- (ContinuousLinearMap.proj (1:Fin 2):Goods 1→L[ℝ] ℝ))

theorem giffen_H_derivative :
    HasFDerivAt (fun p=>giffen_H_choice p (35/2)) giffen_compensated_map (two_goods 1 1) := by
  have H := giffen_h_candidate_derivative.hasFDerivAt
  have H' : HasFDerivAt (fun r=>giffen_h_candidate r (35/2))
      (ContinuousLinearMap.toSpanSingleton ℝ (two_goods (-1/2) (1/2):Goods 1))
      ((two_goods 1 1) 0/(two_goods 1 1) 1) := by simpa using H
  have htemp := H'.comp (f:=fun p : Goods 1=>p 0/p 1) (two_goods 1 1) giffen_normalized_ratio_derivative
  have HD : HasFDerivAt (fun p=>giffen_h_candidate (p 0/p 1) (35/2)) giffen_compensated_map (two_goods 1 1) := htemp
  exact HD.congr_of_eventuallyEq giffen_H_all_price_near

theorem giffen_H_r_derivatives :
    HasDerivAt (fun r=>giffen_H_choice (two_goods r 1) (35/2) 0) (-1/2) 1 ∧
    HasDerivAt (fun r=>giffen_H_choice (two_goods r 1) (35/2) 1) (1/2) 1 := by
  have C : Continuous (fun r : ℝ=>(r,(35/2:ℝ))) := continuous_id.prodMk continuous_const
  have T : Tendsto (fun r : ℝ=>(r,(35/2:ℝ))) (𝓝 1) (𝓝 ((1:ℝ),(35/2:ℝ))) := C.continuousAt.tendsto
  have H : ∀ᶠ r : ℝ in 𝓝 1, giffen_H_choice (two_goods r 1) (35/2)=giffen_h_candidate r (35/2) :=
    (T.eventually giffen_local_H).mono fun r hr=>giffen_H_choice_eq _ _ _ hr.2.2.2.2.2.2.2
  exact ⟨giffen_h1_r_derivative.congr_of_eventuallyEq (H.mono fun r hr=>congrFun hr 0),
    giffen_h2_r_derivative.congr_of_eventuallyEq (H.mono fun r hr=>congrFun hr 1)⟩

theorem giffen_S_matrix :
    let p := two_goods 1 1
    let D := fderiv ℝ (fun p=>giffen_H_choice p (35/2)) p
    let S := slutsky_matrix D
    S 0 0 = -1/2 ∧ S 0 1=1/2 ∧ S 1 0=1/2 ∧ S 1 1 = -1/2 ∧
    S.IsSymm ∧ S.mulVec p=0 ∧ (∀ v : Goods 1, finite_spend v (S.mulVec v)= -(v 0-v 1)^2/2) := by
  dsimp only
  rw [giffen_H_derivative.fderiv]
  let S := slutsky_matrix giffen_compensated_map
  have e0 : S 0 0 = -1/2 := by norm_num [S,slutsky_matrix,giffen_compensated_map,ContinuousLinearMap.toSpanSingleton_apply]
  have e1 : S 0 1=1/2 := by norm_num [S,slutsky_matrix,giffen_compensated_map,ContinuousLinearMap.toSpanSingleton_apply]
  have e2 : S 1 0=1/2 := by norm_num [S,slutsky_matrix,giffen_compensated_map,ContinuousLinearMap.toSpanSingleton_apply]
  have e3 : S 1 1 = -1/2 := by norm_num [S,slutsky_matrix,giffen_compensated_map,ContinuousLinearMap.toSpanSingleton_apply]
  refine ⟨e0,e1,e2,e3,?_,?_,?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j
    all_goals try rfl
    · change S 1 0=S 0 1; rw [e1,e2]
    · change S 0 1=S 1 0; rw [e1,e2]
  · apply two_goods_ext
    · change S.mulVec (two_goods 1 1) 0=0
      rw [matrix2_mulVec,e0,e1]; norm_num
    · change S.mulVec (two_goods 1 1) 1=0
      rw [matrix2_mulVec,e2,e3]; norm_num
  · intro v
    change finite_spend v (S.mulVec v)=_
    rw [two_goods_spend,matrix2_mulVec,matrix2_mulVec,e0,e1,e2,e3]
    ring


/-- Math Workspace anchor: h-837bcc6f9d070df8 补偿下降，实际需求上升. -/
theorem giffen_actual_example :
    let p := two_goods 1 1
    let x := two_goods 2 1
    giffen_Marshall p 3={x} ∧ giffen_value p 3=35/2 ∧ giffen_Hicks p (35/2)={x} ∧
    giffen_gradient x=two_goods 1 1 ∧
    (∀ y∈giffen_box, 3/10≤giffen_gradient y 0 ∧ 7/10≤giffen_gradient y 1) ∧
    (∀ v w, (fderiv ℝ (fderiv ℝ giffen_utility) x v) w=finite_spend w (giffen_hess v)) ∧
    (∀ v : Goods 1, v≠0 → finite_spend v (giffen_hess v)<0) ∧
    (∀ᶠ z : ℝ×ℝ in 𝓝 ((1:ℝ),(3:ℝ)), 0<z.1 ∧ 0<z.2 ∧
      0<giffen_candidate z.1 z.2 0 ∧ giffen_candidate z.1 z.2 0<21/10 ∧
      0<giffen_candidate z.1 z.2 1 ∧ giffen_candidate z.1 z.2 1<11/10 ∧
      giffen_Marshall (two_goods z.1 1) z.2={giffen_candidate z.1 z.2}) ∧
    HasDerivAt (fun m=>giffen_M_choice p m 0) (-1/2) 3 ∧
    HasDerivAt (fun r=>giffen_M_choice (two_goods r 1) 3 0) (1/2) 1 ∧
    HasDerivAt (fun r=>giffen_H_choice (two_goods r 1) (35/2) 0) (-1/2) 1 ∧
    HasDerivAt (fun m=>giffen_value p m) 1 3 ∧
    (1/2:ℝ)+2*(-1/2) = -1/2 ∧ -(2:ℝ)*(-1/2)=1 ∧
    (1:ℝ)>1/2 := by
  dsimp only
  have hx : two_goods 2 1∈giffen_box :=
    ⟨two_goods_nonnegative 2 1 (by norm_num) (by norm_num),by norm_num,by norm_num⟩
  have hM := giffen_stationary_M 1 3 (by rw [giffen_candidate_base]; exact hx)
  have hH := giffen_stationary_H 1 (35/2) (by norm_num) (by rw [giffen_H_candidate_base]; exact hx)
  rw [giffen_candidate_base,giffen_utility_base] at hM
  rw [giffen_H_candidate_base] at hH
  have hhess := giffen_hessian (two_goods 2 1)
  exact ⟨hM.2,hM.1,hH.2,giffen_gradient_base,hhess.2.2,hhess.1,hhess.2.1,
    giffen_local_M.mono fun z ⟨h1,h2,h3,h4,h5,h6,_,hM'⟩=>⟨h1,h2,h3,h4,h5,h6,hM'⟩,
    giffen_M_derivatives.2.1,giffen_M_derivatives.1,giffen_H_r_derivatives.1,giffen_value_m_derivative,
    by norm_num,by norm_num,by norm_num⟩

/-- Math Workspace anchor: h-50f6b16b24713d3d 第二商品导数与实际补偿矩阵. -/
theorem giffen_second_good_exercise :
    let p := two_goods 1 1
    let D := fderiv ℝ (fun p=>giffen_H_choice p (35/2)) p
    let S := slutsky_matrix D
    HasDerivAt (fun m=>giffen_M_choice p m 1) (3/2) 3 ∧
    HasDerivAt (fun r=>giffen_M_choice (two_goods r 1) 3 1) (-5/2) 1 ∧
    HasDerivAt (fun r=>giffen_H_choice (two_goods r 1) (35/2) 1) (1/2) 1 ∧
    (-5/2:ℝ)+2*(3/2)=1/2 ∧
    S 0 0 = -1/2 ∧ S 0 1=1/2 ∧ S 1 0=1/2 ∧ S 1 1 = -1/2 ∧
    S.IsSymm ∧ S.mulVec p=0 ∧
    (∀ v : Goods 1, finite_spend v (S.mulVec v)= -(v 0-v 1)^2/2 ∧
      finite_spend v (S.mulVec v)≤0) ∧ (-5/2:ℝ)<0 ∧ 0<S 1 0 := by
  dsimp only
  obtain ⟨h₀,h₁,h₂,h₃,hs,hp,hq⟩ := giffen_S_matrix
  exact ⟨giffen_M_derivatives.2.2.2,giffen_M_derivatives.2.2.1,giffen_H_r_derivatives.2,
    by norm_num,h₀,h₁,h₂,h₃,hs,hp,fun v=>⟨hq v,by rw [hq]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)⟩,by norm_num,by rw [h₂]; norm_num⟩

theorem actual_roy_identity {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ)
    (hp : positive_prices p) (hm : 0<m) (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (hV : DifferentiableAt ℝ (fun z : Goods n×ℝ=>indirect_value U z.1 z.2) (p,m))
    (hE : DifferentiableAt ℝ (fun z : Goods n×ℝ=>expenditure_value U z.1 z.2) (p,indirect_value U p m))
    (hVm : 0<fderiv ℝ (fun z : Goods n×ℝ=>indirect_value U z.1 z.2) (p,m) (0,1)) :
    let V := fderiv ℝ (fun z : Goods n×ℝ=>indirect_value U z.1 z.2) (p,m)
    let E := fderiv ℝ (fun z : Goods n×ℝ=>expenditure_value U z.1 z.2) (p,indirect_value U p m)
    E (0,1)*V (0,1)=1 ∧
    (∀ j : Fin (n+1), E (Pi.single j 1,0)+E (0,1)*V (Pi.single j 1,0)=0) ∧
    (∀ x∈Marshall U p m, ∀ j : Fin (n+1), E (Pi.single j 1,0)=x j ∧ x j= -(V (Pi.single j 1,0))/V (0,1)) := by
  dsimp only
  let u := indirect_value U p m
  let V := fderiv ℝ (fun z : Goods n×ℝ=>indirect_value U z.1 z.2) (p,m)
  let E := fderiv ℝ (fun z : Goods n×ℝ=>expenditure_value U z.1 z.2) (p,u)
  have hpair : HasFDerivAt (fun z : Goods n×ℝ=>(z.1,indirect_value U z.1 z.2))
      ((ContinuousLinearMap.fst ℝ (Goods n) ℝ).prod V) (p,m) :=
    (hasFDerivAt_fst (p:=(p,m))).prodMk hV.hasFDerivAt
  have hE' : HasFDerivAt (fun z : Goods n×ℝ=>expenditure_value U z.1 z.2) E (p,u) := hE.hasFDerivAt
  have hcomp : HasFDerivAt (fun z : Goods n×ℝ=>expenditure_value U z.1 (indirect_value U z.1 z.2))
      (E.comp ((ContinuousLinearMap.fst ℝ (Goods n) ℝ).prod V)) (p,m) :=
    hE'.comp (g:=fun z : Goods n×ℝ=>expenditure_value U z.1 z.2) (p,m) hpair
  have hEq : (fun z : Goods n×ℝ=>z.2)=ᶠ[𝓝 (p,m)]
      (fun z=>expenditure_value U z.1 (indirect_value U z.1 z.2)) := by
    have hp' := continuous_fst.continuousAt (x:=(p,m)) |>.tendsto.eventually (positive_price_near p hp)
    have hm' := continuous_snd.continuousAt (x:=(p,m)) |>.tendsto.eventually_const_lt hm
    filter_upwards [hp',hm'] with z hz hzm
    exact ((consumer_dual_inverse U z.1 z.2 (U 0) hz hzm.le hU hmono le_rfl ⟨0,le_rfl,le_rfl⟩).1).symm
  have hD : E.comp ((ContinuousLinearMap.fst ℝ (Goods n) ℝ).prod V)=ContinuousLinearMap.snd ℝ (Goods n) ℝ :=
    (hcomp.congr_of_eventuallyEq hEq).unique (hasFDerivAt_snd (p:=(p,m)))
  have hDm : E (0,V (0,1))=1 := by
    have H := congrFun (congrArg DFunLike.coe hD) ((0:Goods n),(1:ℝ))
    simpa using H
  have hsplit (v : Goods n) (b : ℝ) : E (v,b)=E (v,0)+b*E (0,1) := by
    have H : (v,b)=(v,0)+b • ((0:Goods n),(1:ℝ)) := by simp
    conv_lhs=>rw [H]
    rw [E.map_add,E.map_smul]
    rfl
  have h1 : E (0,1)*V (0,1)=1 := by
    rw [hsplit] at hDm
    change E (0:Goods n×ℝ)+V (0,1)*E (0,1)=1 at hDm
    rw [map_zero,zero_add] at hDm
    linarith
  have h2 (j : Fin (n+1)) : E (Pi.single j 1,0)+E (0,1)*V (Pi.single j 1,0)=0 := by
    have H := congrFun (congrArg DFunLike.coe hD) ((Pi.single j (1:ℝ):Goods n),(0:ℝ))
    have J : E (Pi.single j 1,V (Pi.single j 1,0))=0 := by simpa using H
    rw [hsplit] at J
    linarith
  refine ⟨h1,h2,?_⟩
  intro x hx j
  have hxH : x∈Hicks U p u := by
    rw [←Marshall_eq_Hicks U p m hp hm.le hU hmono]
    exact hx
  have hu : (finite_target U u).Nonempty := ⟨x,hxH.1⟩
  have hpair' : HasFDerivAt (fun q : Goods n=>(q,u)) ((ContinuousLinearMap.id ℝ (Goods n)).prod 0) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const u p)
  have hslice : HasFDerivAt (fun q=>expenditure_value U q u)
      (E.comp ((ContinuousLinearMap.id ℝ (Goods n)).prod 0)) p :=
    hE'.comp (g:=fun z : Goods n×ℝ=>expenditure_value U z.1 z.2) p hpair'
  have hgrad := differentiable_expenditure_gradient U p u hp hU hu hslice.differentiableAt x hxH
  have hG := hslice.unique hgrad
  have hGj : E (Pi.single j 1,0)=x j := by
    have H := congrFun (congrArg DFunLike.coe hG) (Pi.single j (1:ℝ):Goods n)
    simpa [spend_linear_apply,basis_spend] using H
  refine ⟨hGj,?_⟩
  have hm' : 0<V (0,1) := hVm
  apply (eq_div_iff hm'.ne').mpr
  have H := h2 j
  rw [hGj] at H
  calc
    x j*V (0,1)=(-(E (0,1)*V (Pi.single j 1,0)))*V (0,1) := by rw [show x j= -(E (0,1)*V (Pi.single j 1,0)) by linarith]
    _= -(V (Pi.single j 1,0)) := by
      calc
        _=-(E (0,1)*V (0,1))*V (Pi.single j 1,0) := by ring
        _= _ := by rw [h1]; ring


theorem root_H_derivative (p : Goods 1) (hp : positive_prices p) :
    HasFDerivAt unit_H (spend_linear (fun i=> -1/(p i)^2)) p := by
  let P : Goods 1→L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let Q : Goods 1→L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hP : HasFDerivAt (fun q : Goods 1=>q 0) P p := P.hasFDerivAt
  have hQ : HasFDerivAt (fun q : Goods 1=>q 1) Q p := Q.hasFDerivAt
  have hInv (r : ℝ) (hr : 0<r) : HasDerivAt (fun t : ℝ=>1/t) (-1/r^2) r := by
    convert (hasDerivAt_const r (1:ℝ)).div (hasDerivAt_id r) hr.ne' using 1
    simp
  have H₀ := (hInv (p 0) (hp 0)).comp_hasFDerivAt p hP
  have H₁ := (hInv (p 1) (hp 1)).comp_hasFDerivAt p hQ
  have H := H₀.add H₁
  convert H using 1
  ext v
  simp [spend_linear_apply,two_goods_spend,P,Q]; ring

theorem root_value_near (p : Goods 1) (m : ℝ) (hp : positive_prices p) (hm : 0<m) :
    ∀ᶠ z : Goods 1×ℝ in 𝓝 (p,m), indirect_value unit_sqrt z.1 z.2=Real.sqrt (z.2*unit_H z.1) := by
  have hp' := continuous_fst.continuousAt (x:=(p,m)) |>.tendsto.eventually (positive_price_near p hp)
  have hm' := continuous_snd.continuousAt (x:=(p,m)) |>.tendsto.eventually_const_lt hm
  exact (hp'.and hm').mono fun z ⟨hz,hzm⟩=>(root_choices z.1 z.2 0 hz hzm.le le_rfl).1

theorem root_value_derivative (p : Goods 1) (m : ℝ) (hp : positive_prices p) (hm : 0<m) :
    HasFDerivAt (fun z : Goods 1×ℝ=>indirect_value unit_sqrt z.1 z.2)
      ((1/(2*Real.sqrt (m*unit_H p))) •
        (m • (spend_linear (fun i=> -1/(p i)^2)).comp (ContinuousLinearMap.fst ℝ (Goods 1) ℝ)+
          unit_H p • ContinuousLinearMap.snd ℝ (Goods 1) ℝ)) (p,m) := by
  have hfst : HasFDerivAt (fun z : Goods 1×ℝ=>z.1) (ContinuousLinearMap.fst ℝ (Goods 1) ℝ) (p,m) := hasFDerivAt_fst
  have hh := (root_H_derivative p hp).comp (p,m) hfst
  have hM : HasFDerivAt (fun z : Goods 1×ℝ=>z.2) (ContinuousLinearMap.snd ℝ (Goods 1) ℝ) (p,m) :=
    hasFDerivAt_snd
  have h := (hM.mul hh).sqrt (show m*unit_H p≠0 from (mul_pos hm (root_H_positive p hp)).ne')
  have H : HasFDerivAt (fun z : Goods 1×ℝ=>Real.sqrt (z.2*unit_H z.1))
      ((1/(2*Real.sqrt (m*unit_H p))) •
        (m • (spend_linear (fun i=> -1/(p i)^2)).comp (ContinuousLinearMap.fst ℝ (Goods 1) ℝ)+
          unit_H p • ContinuousLinearMap.snd ℝ (Goods 1) ℝ)) (p,m) := by
    convert h using 1
  exact H.congr_of_eventuallyEq (root_value_near p m hp hm)

/-- Math Workspace anchor: h-1216046f4f6ed6cc Roy 恒等式. -/
theorem roy_exercise :
    (∀ {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ),
      positive_prices p → 0<m → ContinuousOn U (Ici 0) →
      (∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y) →
      DifferentiableAt ℝ (fun z : Goods n×ℝ=>indirect_value U z.1 z.2) (p,m) →
      DifferentiableAt ℝ (fun z : Goods n×ℝ=>expenditure_value U z.1 z.2) (p,indirect_value U p m) →
      (0<fderiv ℝ (fun z : Goods n×ℝ=>indirect_value U z.1 z.2) (p,m) (0,1)) →
      let V := fderiv ℝ (fun z : Goods n×ℝ=>indirect_value U z.1 z.2) (p,m)
      let E := fderiv ℝ (fun z : Goods n×ℝ=>expenditure_value U z.1 z.2) (p,indirect_value U p m)
      E (0,1)*V (0,1)=1 ∧
      (∀ j : Fin (n+1), E (Pi.single j 1,0)+E (0,1)*V (Pi.single j 1,0)=0) ∧
      (∀ x∈Marshall U p m, ∀ j : Fin (n+1), E (Pi.single j 1,0)=x j ∧ x j= -(V (Pi.single j 1,0))/V (0,1))) ∧
    (∀ (p : Goods 1) (m : ℝ), positive_prices p → 0<m →
      let V := fderiv ℝ (fun z : Goods 1×ℝ=>indirect_value unit_sqrt z.1 z.2) (p,m)
      V (0,1)=unit_H p/(2*Real.sqrt (m*unit_H p)) ∧
      0<V (0,1) ∧
      ∀ j : Fin 2, V (Pi.single j 1,0)= -m/(2*(p j)^2*Real.sqrt (m*unit_H p)) ∧
        -(V (Pi.single j 1,0))/V (0,1)=m/((p j)^2*unit_H p) ∧
        -(V (Pi.single j 1,0))/V (0,1)=marshall_choice unit_sqrt p m j) := by
  refine ⟨fun U p m hp hm hU hmono hV hE hVm=>actual_roy_identity U p m hp hm hU hmono hV hE hVm,?_⟩
  intro p m hp hm
  dsimp only
  let V := fderiv ℝ (fun z : Goods 1×ℝ=>indirect_value unit_sqrt z.1 z.2) (p,m)
  let H := unit_H p
  let R := Real.sqrt (m*H)
  have hH : 0<H := root_H_positive p hp
  have hR : 0<R := Real.sqrt_pos.2 (mul_pos hm hH)
  have hV₁ : V (0,1)=H/(2*R) := by
    dsimp [V,H,R]
    rw [(root_value_derivative p m hp hm).fderiv]
    simp [spend_linear_apply,finite_spend,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hV₂ (j : Fin 2) : V (Pi.single j 1,0)= -m/(2*(p j)^2*R) := by
    dsimp [V,H,R]
    rw [(root_value_derivative p m hp hm).fderiv]
    simp [smul_eq_mul,basis_spend,spend_linear_apply]
    field_simp [(hp j).ne',hR.ne']
  change V (0,1)=H/(2*R) ∧ 0<V (0,1) ∧ _
  refine ⟨hV₁,by rw [hV₁]; positivity,?_⟩
  intro j
  have hRatio : -(V (Pi.single j 1,0))/V (0,1)=m/((p j)^2*H) := by
    rw [hV₁,hV₂]
    field_simp [(hp j).ne',hR.ne',hH.ne']
  refine ⟨hV₂ j,hRatio,?_⟩
  rw [hRatio,(root_choices p m 0 hp hm.le le_rfl).2.2.2.2.1]
  rfl


theorem giffen_stationary_pair (r m : ℝ) (hbox : giffen_candidate r m∈giffen_box) :
    giffen_expenditure (two_goods r 1) (giffen_value (two_goods r 1) m)=m ∧
    giffen_Hicks (two_goods r 1) (giffen_value (two_goods r 1) m)=giffen_Marshall (two_goods r 1) m := by
  let p := two_goods r 1
  let x := giffen_candidate r m
  let u := giffen_value p m
  obtain ⟨hV,hM⟩ := giffen_stationary_M r m hbox
  have hx : x∈giffen_target u := ⟨hbox,hV.le⟩
  have hxCost : finite_spend p x=m := giffen_candidate_spend r m
  have hc (y : Goods 1) (hy : y∈giffen_target u) (hcost : finite_spend p y≤m) : y=x := by
    have hyB : y∈giffen_budget p m := ⟨hy.1,hcost⟩
    -- Any such bundle reaching the old objective is a real maximizer.
    have hSup : IsGreatest (giffen_utility '' giffen_budget p m) u := by
      have hG := giffen_stationary_M r m hbox
      refine ⟨⟨x,⟨hbox,hxCost.le⟩,hV.symm⟩,?_⟩
      intro t ht
      have hb : BddAbove (giffen_utility '' giffen_budget p m) := by
        have hcompact : IsCompact (giffen_budget p m) := by
          have hb' : giffen_box=Icc (0:Goods 1) (two_goods (21/10) (11/10)) := by
            ext w
            constructor
            · intro hw
              refine ⟨hw.1,?_⟩
              intro i
              fin_cases i
              · exact hw.2.1
              · exact hw.2.2
            · intro hw
              exact ⟨hw.1,by simpa using hw.2 0,by simpa using hw.2 1⟩
          change IsCompact (giffen_box ∩ (finite_spend p) ⁻¹' Iic m)
          rw [hb']
          exact isCompact_Icc.inter_right (isClosed_Iic.preimage (finite_spend_continuous p))
        have hU : Continuous giffen_utility := by unfold giffen_utility; fun_prop
        exact (hcompact.image hU).bddAbove
      exact le_csSup hb ht
    have heq : giffen_utility y=u := le_antisymm (hSup.2 ⟨y,hyB,rfl⟩) hy.2
    have hY : y∈giffen_Marshall p m := ⟨hyB,heq⟩
    rw [hM,mem_singleton_iff] at hY
    exact hY
  have H : IsLeast (finite_spend p '' giffen_target u) m := by
    refine ⟨⟨x,hx,hxCost⟩,?_⟩
    rintro t ⟨y,hy,rfl⟩
    by_contra hh
    have h := hc y hy (le_of_lt (lt_of_not_ge hh))
    rw [h,hxCost] at hh
    exact hh le_rfl
  have E : giffen_expenditure p u=m := H.csInf_eq
  refine ⟨E,?_⟩
  rw [hM]
  ext y
  constructor
  · intro hy
    exact mem_singleton_iff.mpr (hc y hy.1 ((hy.2.trans E).le))
  · intro hy
    rw [mem_singleton_iff] at hy
    subst y
    exact ⟨hx,hxCost.trans E.symm⟩

theorem giffen_candidate_m_derivative (r m : ℝ) :
    HasDerivAt (giffen_candidate r)
      (two_goods ((r-2)/giffen_denom r) (1-r*((r-2)/giffen_denom r))) m := by
  let k := (r-2)/giffen_denom r
  have h₁ : HasDerivAt (giffen_x1 r) k m := by
    have H := ((hasDerivAt_const m (13-6*r)).add ((hasDerivAt_id m).const_mul (r-2))).div_const (giffen_denom r)
    convert H using 1
    simp [k]
  have h₂ : HasDerivAt (fun b=>b-r*giffen_x1 r b) (1-r*k) m :=
    (hasDerivAt_id m).sub (h₁.const_mul r)
  apply hasDerivAt_iff_hasFDerivAt.mpr
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · change HasFDerivAt (giffen_x1 r) _ m
    exact h₁.hasFDerivAt
  · change HasFDerivAt (fun b=>b-r*giffen_x1 r b) _ m
    exact h₂.hasFDerivAt

theorem giffen_value_m_local :
    ∀ᶠ z : ℝ×ℝ in 𝓝 ((1:ℝ),(3:ℝ)),
      let x := giffen_candidate z.1 z.2
      HasDerivAt (fun b=>giffen_value (two_goods z.1 1) b) (giffen_gradient x 1) z.2 ∧
      0<giffen_gradient x 1 ∧
      giffen_expenditure (two_goods z.1 1) (giffen_value (two_goods z.1 1) z.2)=z.2 ∧
      giffen_Hicks (two_goods z.1 1) (giffen_value (two_goods z.1 1) z.2)=giffen_Marshall (two_goods z.1 1) z.2 := by
  have hlocal2 := eventually_eventually_nhds.mpr giffen_local_M
  filter_upwards [giffen_local_M,hlocal2] with z hz hznear
  let r := z.1
  let m := z.2
  let x := giffen_candidate r m
  have hx : x∈giffen_box := by
    refine ⟨?_,hz.2.2.2.1.le,hz.2.2.2.2.2.1.le⟩
    intro i
    fin_cases i
    · exact hz.2.2.1.le
    · exact hz.2.2.2.2.1.le
  have hx₂ := (giffen_hessian x).2.2 x hx
  have hr : HasDerivAt (fun b=>giffen_utility (giffen_candidate r b)) (giffen_gradient x 1) m := by
    have hd := (giffen_gradient_formula x).comp_hasDerivAt m (giffen_candidate_m_derivative r m)
    convert hd using 1
    rw [spend_linear_apply,two_goods_spend]
    simp only [two_goods_zero,two_goods_one]
    have hStation := giffen_candidate_stationary r m
    change giffen_gradient x 0=r*giffen_gradient x 1 at hStation
    rw [hStation]; ring
  have C : Continuous (fun b : ℝ=>(r,b)) := continuous_const.prodMk continuous_id
  have T : Tendsto (fun b : ℝ=>(r,b)) (𝓝 m) (𝓝 (r,m)) := C.continuousAt.tendsto
  have hEq : ∀ᶠ b in 𝓝 m, giffen_value (two_goods r 1) b=giffen_utility (giffen_candidate r b) :=
    (T.eventually hznear).mono fun b hb=>hb.2.2.2.2.2.2.1
  exact ⟨hr.congr_of_eventuallyEq hEq,by linarith [hx₂.2],giffen_stationary_pair r m hx⟩

theorem giffen_expenditure_local_differentiable :
    DifferentiableAt ℝ (fun z : ℝ×ℝ=>giffen_expenditure (two_goods z.1 1) z.2) (1,35/2) := by
  let a : ℝ×ℝ→ℝ := fun z=>giffen_alpha z.1 z.2
  let d : ℝ×ℝ→ℝ := fun z=>giffen_denom z.1
  have hd : DifferentiableAt ℝ d (1,35/2) := by unfold d giffen_denom; fun_prop
  have hτ : DifferentiableAt ℝ (fun z : ℝ×ℝ=>37-2*z.2) (1,35/2) := by fun_prop
  have hi : DifferentiableAt ℝ (fun z : ℝ×ℝ=>(37-2*z.2)/d z) (1,35/2) := by
    have hh := hτ.mul (hd.inv (giffen_denom_pos 1).ne')
    simpa only [div_eq_mul_inv] using hh
  have ha : DifferentiableAt ℝ a (1,35/2) := by
    exact (hi.hasFDerivAt.sqrt (by norm_num [d,giffen_denom])).differentiableAt
  have h : DifferentiableAt ℝ (fun z : ℝ×ℝ=>z.1+4-a z*d z) (1,35/2) := by
    exact (differentiableAt_fst.add_const 4).sub (ha.mul hd)
  apply h.congr_of_eventuallyEq
  exact giffen_local_H.mono fun z hz=>hz.2.2.2.2.2.2.1.trans (giffen_H_candidate_spend z.1 z.2)


theorem giffen_actual_price_increase :
    ∀ᶠ r : ℝ in 𝓝[>] (1:ℝ), giffen_M_choice (two_goods 1 1) 3 0<
      giffen_M_choice (two_goods r 1) 3 0 := by
  let f : ℝ→ℝ := fun r=>giffen_M_choice (two_goods r 1) 3 0
  have h := giffen_M_derivatives.1
  have T := h.tendsto_slope.mono_left (nhdsWithin_mono _ (show Ioi (1:ℝ)⊆({1}:Set ℝ)ᶜ from fun r hr=>ne_of_gt hr))
  have H : ∀ᶠ r : ℝ in 𝓝[>] (1:ℝ), 0<slope f 1 r := T.eventually_const_lt (by norm_num : (0:ℝ)<1/2)
  have H' : ∀ᶠ r : ℝ in 𝓝[>] (1:ℝ), 1<r := self_mem_nhdsWithin
  filter_upwards [H,H'] with r hr hr'
  rw [slope_def_field] at hr
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hr')).mp hr)

end MathLibrary.MathematicalEconomics
