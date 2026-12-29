import MathLibrary.ApproximationTheory.SimplexDerivative
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators

namespace MathLibrary.ApproximationTheory.SimplexPositive
open SimplexBernstein Set Finset Filter
open scoped BigOperators Topology
noncomputable section

abbrev pV (d:ℕ):=Fin (d+1)→ℝ
abbrev pMulti (d:ℕ):=Fin (d+1)→ℕ
abbrev pP (d:ℕ):=MvPolynomial (Fin (d+1)) ℝ
def pK (d:ℕ):Set (pV d):={x | (∀ i,0≤x i) ∧ ∑ i,x i=1}
def pExp {d:ℕ}(a:pMulti d):Fin (d+1)→₀ℕ:=Finsupp.equivFunOnFinite.symm a
def pMono {d:ℕ}(a:pMulti d):pP d:=MvPolynomial.monomial (pExp a) 1
def pS (d:ℕ):pP d:=∑ i,MvPolynomial.X i
def pHom {d:ℕ}(r:ℕ)(c:pMulti d→ℝ):pP d:=∑ b∈sCounts d r,MvPolynomial.C (c b)*pMono b
def pBasis {d:ℕ}(a:pMulti d):pP d:=MvPolynomial.C (Nat.multinomial Finset.univ a:ℝ)*pMono a
def pRatio {d:ℕ}(n r:ℕ)(a b:pMulti d):ℝ:=
  (∏ i,((a i).descFactorial (b i):ℝ))/(n.descFactorial r:ℝ)
def pCoef {d:ℕ}(n r:ℕ)(c:pMulti d→ℝ)(a:pMulti d):ℝ:=∑ b∈sCounts d r,c b*pRatio n r a b
def pA {d:ℕ}(r:ℕ)(c:pMulti d→ℝ):ℝ:=∑ b∈sCounts d r,|c b|
def pNode {d:ℕ}(n:ℕ)(a:pMulti d):pV d:=fun i=>(a i:ℝ)/n

theorem p_exp_apply {d:ℕ}(a:pMulti d)(i:Fin (d+1)):pExp a i=a i:=rfl
theorem p_exp_injective {d:ℕ}:Function.Injective (pExp (d:=d)):=Finsupp.equivFunOnFinite.symm.injective
theorem p_exp_add {d:ℕ}(a b:pMulti d):pExp (a+b)=pExp a+pExp b:=by ext i;rfl
theorem p_mono_mul {d:ℕ}(a b:pMulti d):pMono a*pMono b=pMono (a+b):=by
  simp [pMono,MvPolynomial.monomial_mul,p_exp_add]
theorem p_mono_X {d:ℕ}(a:pMulti d):pMono a=∏ i,MvPolynomial.X i^a i:=by
  rw [pMono,MvPolynomial.monomial_eq, map_one,one_mul,Finsupp.prod]
  rw [←Finset.prod_subset (Finset.subset_univ (pExp a).support)]
  · simp only [p_exp_apply]
  · intro i hi hnot
    rw [←p_exp_apply a i,Finsupp.notMem_support_iff.mp hnot,pow_zero]
theorem p_mono_eval {d:ℕ}(a:pMulti d)(x:pV d):MvPolynomial.eval x (pMono a)=∏ i,x i^a i:=by
  simp [p_mono_X,map_prod,map_pow]
theorem p_hom_eval {d:ℕ}(r:ℕ)(c:pMulti d→ℝ)(x:pV d):
    MvPolynomial.eval x (pHom r c)=∑ b∈sCounts d r,c b*∏ i,x i^b i:=by
  simp [pHom,map_sum,map_mul,MvPolynomial.eval_C,p_mono_eval]
theorem p_basis_eval {d:ℕ}(a:pMulti d)(x:pV d):MvPolynomial.eval x (pBasis a)=sWeight x a:=by
  simp [pBasis,sWeight,map_mul,p_mono_eval]
theorem p_sum_power {d:ℕ}(m:ℕ):(pS d)^m=∑ g∈sCounts d m,pBasis g:=by
  rw [pS,Finset.sum_pow_eq_sum_piAntidiag]
  exact Finset.sum_congr rfl (fun g _=>by
    simp [pBasis,p_mono_X,map_natCast])
theorem p_hom_coeff {d:ℕ}(r:ℕ)(c:pMulti d→ℝ)(b:pMulti d)(hb:b∈sCounts d r):
    MvPolynomial.coeff (pExp b) (pHom r c)=c b:=by
  unfold pHom pMono
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial]
  simp only [p_exp_injective.eq_iff,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a ha hab;simp [hab]
  · exact fun h=>False.elim (h hb)

theorem p_sub_mem {d n r:ℕ}(ha:pMulti d)(hb:pMulti d)(hA:ha∈sCounts d n)(hB:hb∈sCounts d r)(h:∀ i,hb i≤ha i):
    ha-hb∈sCounts d (n-r):=by
  apply (s_counts_mem _).mpr
  have he:(∑ i, (ha-hb) i)+(∑ i,hb i)=∑ i,ha i:=by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>Nat.sub_add_cancel (h i))
  rw [(s_counts_mem _).mp hA,(s_counts_mem _).mp hB] at he
  omega

theorem p_coeff_mono_mul_sum {d n r:ℕ}(_hr:r≤n)(a b:pMulti d)(ha:a∈sCounts d n)(hb:b∈sCounts d r):
    MvPolynomial.coeff (pExp a) (pMono b*(pS d)^(n-r))=
      if ∀ i,b i≤a i then (Nat.multinomial Finset.univ (a-b):ℝ) else 0:=by
  classical
  rw [p_sum_power,Finset.mul_sum,MvPolynomial.coeff_sum]
  have hterm(g:pMulti d):MvPolynomial.coeff (pExp a) (pMono b*pBasis g)=
      if b+g=a then (Nat.multinomial Finset.univ g:ℝ) else 0:=by
    rw [pBasis,mul_left_comm,p_mono_mul,pMono,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial]
    simp only [p_exp_injective.eq_iff,mul_ite,mul_one,mul_zero]
  simp_rw [hterm]
  by_cases h:∀ i,b i≤a i
  · rw [if_pos h,Finset.sum_eq_single (a-b)]
    · rw [show b+(a-b)=a by ext i;exact Nat.add_sub_of_le (h i)]
      simp
    · intro g hg hne
      have hh:b+g≠a:=by
        intro he
        apply hne
        ext i
        have := congrFun he i
        change b i+g i=a i at this
        change g i=a i-b i
        omega
      simp [hh]
    · exact fun hnot=>False.elim (hnot (p_sub_mem a b ha hb h))
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro g hg
    have he:b+g≠a:=fun hEq=>h (fun i=>by
      have :=congrFun hEq i
      change b i+g i=a i at this
      omega)
    simp [he]

theorem p_desc_product {d:ℕ}(a b:pMulti d)(h:∀ i,b i≤a i):
    (∏ i,((a i).descFactorial (b i):ℝ))=
      (∏ i,((a i).factorial:ℝ))/(∏ i,((a i-b i).factorial:ℝ)):=by
  rw [←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h0:0<((a i-b i).factorial:ℝ):=by positivity
  apply (eq_div_iff h0.ne').mpr
  exact_mod_cast (by rw [mul_comm,Nat.factorial_mul_descFactorial (h i)])

/-- Math Workspace anchor: h-c514a0b1fe6f03db
精确单项式升阶：普通幂系数唯一索引α−β，下降阶乘零情形。 -/
theorem p_elevation_term {d n r:ℕ}(hr:r≤n)(a b:pMulti d)(ha:a∈sCounts d n)(hb:b∈sCounts d r):
    MvPolynomial.coeff (pExp a) (pMono b*(pS d)^(n-r))=
       (Nat.multinomial Finset.univ a:ℝ)*pRatio n r a b:=by
  classical
  rw [p_coeff_mono_mul_sum hr a b ha hb,pRatio]
  by_cases h:∀ i,b i≤a i
  · rw [if_pos h,s_coeff_factorial _ ha,s_coeff_factorial _ (p_sub_mem a b ha hb h),p_desc_product _ _ h]
    have h0:0<(n.descFactorial r:ℝ):=Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hr)
    have h1:0<(∏ i:Fin (d+1),((a i).factorial:ℝ)):=Finset.prod_pos (fun i _=>by positivity)
    have h2:0<(∏ i:Fin (d+1),((a i-b i).factorial:ℝ)):=Finset.prod_pos (fun i _=>by positivity)
    have h3:(n.descFactorial r:ℝ)*((n-r).factorial:ℝ)=n.factorial:=by
      exact_mod_cast (by rw [mul_comm,Nat.factorial_mul_descFactorial hr])
    simp only [Nat.cast_prod,Pi.sub_apply]
    rw [←h3]
    field_simp [h0.ne',h1.ne',h2.ne']
  · rw [if_neg h]
    push Not at h
    obtain ⟨i,hi⟩:=h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.descFactorial_of_lt hi]),zero_div,mul_zero]

theorem p_elevated_coeff {d n r:ℕ}(hr:r≤n)(c:pMulti d→ℝ)(a:pMulti d)(ha:a∈sCounts d n):
    MvPolynomial.coeff (pExp a) (pHom r c*(pS d)^(n-r))=
      (Nat.multinomial Finset.univ a:ℝ)*pCoef n r c a:=by
  unfold pHom pCoef
  rw [Finset.sum_mul,MvPolynomial.coeff_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [mul_assoc,MvPolynomial.coeff_C_mul,p_elevation_term hr a b ha hb]
  ring

theorem p_elevated_support {d n r:ℕ}(hr:r≤n)(c:pMulti d→ℝ)(a:pMulti d)(ha:a∉sCounts d n):
    MvPolynomial.coeff (pExp a) (pHom r c*(pS d)^(n-r))=0:=by
  unfold pHom
  rw [p_sum_power,Finset.sum_mul,MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro b hb
  rw [mul_assoc,MvPolynomial.coeff_C_mul,Finset.mul_sum,MvPolynomial.coeff_sum]
  suffices (∑ g∈sCounts d (n-r),MvPolynomial.coeff (pExp a) (pMono b*pBasis g))=0 by rw [this,mul_zero]
  apply Finset.sum_eq_zero
  intro g hg
  rw [pBasis,mul_left_comm,p_mono_mul,pMono,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial]
  have h:b+g≠a:=by
    intro he
    apply ha
    apply (s_counts_mem _).mpr
    rw [←he]
    simp only [Pi.add_apply,Finset.sum_add_distrib,(s_counts_mem _).mp hb,(s_counts_mem _).mp hg]
    omega
  simp [p_exp_injective.eq_iff,h]

/-- Math Workspace anchor: h-1a740dc98abd0c41
实际齐次多元多项式、精确升阶普通系数与 Bernstein 系数、实际多项式恒等式和单纯形评价。 -/
theorem p_elevation_identity {d n r:ℕ}(hr:r≤n)(c:pMulti d→ℝ):
    pHom r c*(pS d)^(n-r)=∑ a∈sCounts d n,MvPolynomial.C (pCoef n r c a)*pBasis a:=by
  classical
  ext m
  let a:pMulti d:=m
  have hm:pExp a=m:=Finsupp.equivFunOnFinite_symm_coe m
  rw [←hm,MvPolynomial.coeff_sum]
  have he(b:pMulti d):MvPolynomial.coeff (pExp a) (MvPolynomial.C (pCoef n r c b)*pBasis b)=
      if b=a then (Nat.multinomial Finset.univ b:ℝ)*pCoef n r c b else 0:=by
    unfold pBasis pMono
    simp only [MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial,p_exp_injective.eq_iff,mul_ite,mul_one,mul_zero]
    split <;> ring
  simp_rw [he]
  by_cases ha:a∈sCounts d n
  · rw [p_elevated_coeff hr c a ha,Finset.sum_eq_single a]
    · simp
    · intro b hb hne;simp [hne]
    · exact fun h=>False.elim (h ha)
  · rw [p_elevated_support hr c a ha]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    simp [show b≠a from fun he=>ha (he ▸ hb)]

theorem p_homogenize_eval {d:ℕ}(r:ℕ)(T:Finset (pMulti d))(c:pMulti d→ℝ)(x:pV d)(hx:x∈pK d):
    MvPolynomial.eval x (∑ b∈T,MvPolynomial.C (c b)*pMono b*(pS d)^(r-∑ i,b i))=
      MvPolynomial.eval x (∑ b∈T,MvPolynomial.C (c b)*pMono b):=by
  have hS:MvPolynomial.eval x (pS d)=1:=by simpa [pS,map_sum] using hx.2
  simp only [map_sum,map_mul,map_pow,hS,one_pow,mul_one]

theorem p_elevation_eval {d n r:ℕ}(hr:r≤n)(c:pMulti d→ℝ)(x:pV d)(hx:x∈pK d):
    MvPolynomial.eval x (pHom r c)=∑ a∈sCounts d n,pCoef n r c a*sWeight x a:=by
  have he:=congrArg (MvPolynomial.eval x) (p_elevation_identity hr c)
  simpa [pS,map_mul,map_pow,map_sum,MvPolynomial.eval_X,MvPolynomial.eval_C,p_basis_eval,hx.2] using he

-- Genuine finite coloured population and prescribed draw positions.
abbrev pPop {d:ℕ}(a:pMulti d):=Σ i:Fin (d+1),Fin (a i)
abbrev pPos {d:ℕ}(b:pMulti d):=Σ i:Fin (d+1),Fin (b i)
def pColor {d:ℕ}(a b:pMulti d)(q:pPos b→pPop a):Prop:=∀ j,(q j).1=j.1
noncomputable def pH {d:ℕ}(a b:pMulti d):Finset (pPos b→pPop a):=by classical exact Finset.univ.filter (pColor a b)
noncomputable def pD {d:ℕ}(a b:pMulti d):Finset (pPos b→pPop a):=by classical exact Finset.univ.filter Function.Injective

theorem p_pop_card {d n:ℕ}(a:pMulti d)(ha:a∈sCounts d n):Fintype.card (pPop a)=n:=by
  simpa using (s_counts_mem a).mp ha

def pLiftVal {d:ℕ}{a b:pMulti d}(q:pPos b→pPop a)(hq:pColor a b q)(i:Fin (d+1))(j:Fin (b i)):Fin (a i):=
  Fin.cast (congrArg a (hq ⟨i,j⟩)) (q ⟨i,j⟩).2

theorem p_liftval_spec {d:ℕ}{a b:pMulti d}(q:pPos b→pPop a)(hq:pColor a b q)(j:pPos b):
    (⟨j.1,pLiftVal q hq j.1 j.2⟩:pPop a)=q j:=by
  apply Sigma.ext (hq j).symm
  apply (Fin.heq_ext_iff (congrArg a (hq j).symm)).mpr
  rfl

def pColorEquiv {d:ℕ}(a b:pMulti d):{q:pPos b→pPop a // pColor a b q}≃(∀ i,Fin (b i)→Fin (a i)) where
  toFun q:=pLiftVal q.1 q.2
  invFun g:=⟨fun j=>⟨j.1,g j.1 j.2⟩,fun _=>rfl⟩
  left_inv q:=Subtype.ext (funext (p_liftval_spec q.1 q.2))
  right_inv g:=by funext i j;rfl

def pColorInjEquiv {d:ℕ}(a b:pMulti d):
    {q:pPos b→pPop a // pColor a b q ∧ Function.Injective q}≃(∀ i,Fin (b i)↪Fin (a i)) where
  toFun q i :=
    ⟨pLiftVal q.1 q.2.1 i,fun u v h=>by
      have hh:q.1 ⟨i,u⟩=q.1 ⟨i,v⟩:=by rw [←p_liftval_spec q.1 q.2.1 ⟨i,u⟩,←p_liftval_spec q.1 q.2.1 ⟨i,v⟩];congr
      exact Sigma.mk.inj_iff.mp (q.2.2 hh) |>.2 |> eq_of_heq⟩
  invFun g:=⟨fun j=>⟨j.1,g j.1 j.2⟩,fun _=>rfl,fun j k h=>by
      rcases j with ⟨i,u⟩;rcases k with ⟨j,v⟩
      have hj:=congrArg Sigma.fst h
      dsimp at hj
      subst j
      congr 1
      apply (g i).injective
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  left_inv q:=Subtype.ext (funext (p_liftval_spec q.1 q.2.1))
  right_inv g:=by funext i; ext j; rfl

theorem p_H_card {d:ℕ}(a b:pMulti d):(pH a b).card=∏ i,a i ^ b i:=by
  classical
  rw [←Fintype.card_coe]
  calc
    _=Fintype.card {q:pPos b→pPop a // pColor a b q}:=by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun q=>by change q∈Finset.univ.filter (pColor a b) ↔ _;simp)
    _=_:=by rw [Fintype.card_congr (pColorEquiv a b),Fintype.card_pi];simp

theorem p_D_card {d n r:ℕ}(a b:pMulti d)(ha:a∈sCounts d n)(hb:b∈sCounts d r):
    (pD a b).card=n.descFactorial r:=by
  classical
  rw [←Fintype.card_coe]
  let e:{q:pPos b→pPop a // q∈pD a b}≃(pPos b↪pPop a):=
    { toFun:=fun q=>⟨q.1,by
        have hq : q.1∈Finset.univ.filter Function.Injective:=q.2
        exact (Finset.mem_filter.mp hq).2⟩
      invFun:=fun q=>⟨q,by simp [pD,q.injective]⟩
      left_inv:=fun q=>rfl
      right_inv:=fun q=>rfl }
  rw [Fintype.card_congr e,Fintype.card_embedding_eq,p_pop_card a ha,p_pop_card b hb]

theorem p_HD_card {d:ℕ}(a b:pMulti d):((pH a b)∩(pD a b)).card=∏ i,(a i).descFactorial (b i):=by
  classical
  rw [←Fintype.card_coe]
  calc _=Fintype.card {q:pPos b→pPop a // pColor a b q ∧ Function.Injective q}:=by
        apply Fintype.card_congr
        exact Equiv.subtypeEquivRight (fun q=>by simp [pH,pD])
       _=_:=by rw [Fintype.card_congr (pColorInjEquiv a b),Fintype.card_pi];simp [Fintype.card_embedding_eq]

theorem p_all_card {d n r:ℕ}(a b:pMulti d)(ha:a∈sCounts d n)(hb:b∈sCounts d r):
    Fintype.card (pPos b→pPop a)=n^r:=by rw [Fintype.card_fun,p_pop_card a ha,p_pop_card b hb]

-- The exact collision event for two positions is a fibre of a one-coordinate restriction.
def pPairEquiv {ι X:Type*}[DecidableEq ι](i j:ι)(hij:i≠j):
    {q:ι→X // q i=q j}≃({k:ι // k≠j}→X) where
  toFun q k:=q.1 k
  invFun u:=⟨fun k=>if h:k=j then u ⟨i,hij⟩ else u ⟨k,h⟩,by simp [hij]⟩
  left_inv q:=by
    apply Subtype.ext
    funext k
    by_cases h:k=j
    · subst k;simpa using q.2
    · simp [h]
  right_inv u:=by funext k;simp [k.2]

theorem p_pair_card {ι X:Type*}[Fintype ι][Fintype X][DecidableEq ι][DecidableEq X](i j:ι)(hij:i≠j):
    (Finset.univ.filter (fun q:ι→X=>q i=q j)).card=(Fintype.card X)^(Fintype.card ι-1):=by
  rw [←Fintype.card_subtype,Fintype.card_congr (pPairEquiv i j hij),Fintype.card_fun,Fintype.card_subtype_compl,Fintype.card_subtype_eq]

theorem p_pair_probability {ι X:Type*}[Fintype ι][Fintype X][DecidableEq ι][DecidableEq X]
    (i j:ι)(hij:i≠j)(hX:0<Fintype.card X):
    ((Finset.univ.filter (fun q:ι→X=>q i=q j)).card:ℝ)/Fintype.card (ι→X)=1/(Fintype.card X:ℝ):=by
  rw [p_pair_card i j hij,Fintype.card_fun]
  have hι:0<Fintype.card ι:=Fintype.card_pos_iff.mpr ⟨i⟩
  push_cast
  rw [show (Fintype.card X:ℝ)^Fintype.card ι=(Fintype.card X:ℝ)^(Fintype.card ι-1)*(Fintype.card X:ℝ) by
    rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤Fintype.card ι)]]
  have h0:(Fintype.card X:ℝ)≠0:=Nat.cast_ne_zero.mpr hX.ne'
  field_simp [h0,pow_ne_zero _ h0]

abbrev pPairSet (r:ℕ):=Σ j:Fin r,Fin j.val

theorem p_pairset_card (r:ℕ):Fintype.card (pPairSet r)*2=r*(r-1):=by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h:(∑ i:Fin r,i.val)=∑ i∈Finset.range r,i:=Fin.sum_univ_eq_sum_range (fun i:ℕ=>i) r
  rw [h]
  exact Finset.sum_range_id_mul_two r

theorem p_collision_card {d n r:ℕ}(a b:pMulti d)(ha:a∈sCounts d n)(hb:b∈sCounts d r):
    ((pD a b)ᶜ).card≤Fintype.card (pPairSet r)*n^(r-1):=by
  classical
  let e:pPos b≃Fin r:=(Fintype.equivFin _).trans (finCongr (p_pop_card b hb))
  let E:pPairSet r→Finset (pPos b→pPop a):=fun ij=>
    Finset.univ.filter (fun q=>q (e.symm ⟨ij.2.val,ij.2.isLt.trans ij.1.isLt⟩)=q (e.symm ij.1))
  have he (ij:pPairSet r):(E ij).card=n^(r-1):=by
    unfold E
    rw [p_pair_card _ _ (fun h=>by
        have he:=e.symm.injective h
        exact (Nat.ne_of_lt ij.2.isLt) (congrArg Fin.val he)),p_pop_card a ha,p_pop_card b hb]
  have hc:(pD a b)ᶜ⊆Finset.univ.biUnion E:=by
    intro q hq
    have hn:¬Function.Injective q:=by simpa [pD] using hq
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,hij,hne⟩:=hn
    have hne':e i≠e j:=fun hh=>hne (e.injective hh)
    apply Finset.mem_biUnion.mpr
    rcases lt_or_gt_of_ne hne' with hlt|hlt
    · refine ⟨⟨e j,⟨(e i).val,hlt⟩⟩,Finset.mem_univ _,?_⟩
      simpa [E] using hij
    · refine ⟨⟨e i,⟨(e j).val,hlt⟩⟩,Finset.mem_univ _,?_⟩
      simpa [E] using hij.symm
  exact (Finset.card_le_card hc).trans (Finset.card_biUnion_le.trans (by simp [he]))

-- The actual probability difference is at most the probability of the complement.
theorem p_conditional_bound {X:Type*}[Fintype X][DecidableEq X](H D:Finset X)(hD:0<D.card):
    |(H.card:ℝ)/Fintype.card X-((H∩D).card:ℝ)/D.card|≤((Dᶜ).card:ℝ)/Fintype.card X:=by
  let N:ℝ:=Fintype.card X
  let d:ℝ:=D.card
  let i:ℝ:=(H∩D).card
  let j:ℝ:=(H\D).card
  let z:ℝ:=(Dᶜ).card
  have hd:0<d:=Nat.cast_pos.mpr hD
  have HN:d≤N:=by dsimp [d,N];exact_mod_cast Finset.card_le_univ D
  have hN:0<N:=hd.trans_le HN
  have hi:0≤ i ∧ i ≤ d:=⟨by positivity,by dsimp [i,d];exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₁:=H) (s₂:=D))⟩
  have hj:0≤ j ∧ j≤z:=⟨by positivity,by dsimp [j,z];exact_mod_cast Finset.card_le_card (show H\D⊆Dᶜ from fun x hx=>Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2)⟩
  have hH:(H.card:ℝ)=j+i:=by dsimp [j,i];exact_mod_cast (Finset.card_sdiff_add_card_inter H D).symm
  have hz:z+d=N:=by dsimp [z,d,N];exact_mod_cast Finset.card_compl_add_card D
  change |(H.card:ℝ)/N-i/d|≤z/N
  rw [hH,show (j+i)/N-i/d=j/N-(i/d)*(z/N) by field_simp [hd.ne',hN.ne'];rw [←hz];ring]
  apply abs_le.mpr
  have ha:0≤j/N ∧ j/N≤z/N:=⟨div_nonneg hj.1 hN.le,div_le_div_of_nonneg_right hj.2 hN.le⟩
  have hb:0≤(i/d)*(z/N) ∧ (i/d)*(z/N)≤z/N:=
    ⟨mul_nonneg (div_nonneg hi.1 hd.le) (div_nonneg (hj.1.trans hj.2) hN.le),
     mul_le_of_le_one_left (div_nonneg (hj.1.trans hj.2) hN.le) ((div_le_one hd).mpr hi.2)⟩
  exact ⟨by linarith only [ha.1,hb.2],by linarith only [ha.2,hb.1]⟩

theorem p_monomial_probability {d n r:ℕ}(_hn:0<n)(a b:pMulti d)(ha:a∈sCounts d n)(hb:b∈sCounts d r):
    ((pH a b).card:ℝ)/Fintype.card (pPos b→pPop a)=∏ i,pNode n a i^b i:=by
  rw [p_H_card,p_all_card a b ha hb]
  push_cast
  simp only [pNode,div_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,(s_counts_mem b).mp hb]

theorem p_conditional_probability {d n r:ℕ}(a b:pMulti d)(ha:a∈sCounts d n)(hb:b∈sCounts d r):
    ((pH a b∩pD a b).card:ℝ)/(pD a b).card=pRatio n r a b:=by
  rw [p_HD_card,p_D_card a b ha hb,pRatio,Nat.cast_prod]

/-- Math Workspace anchor: h-507fdc5105be72d0
真实带色有限总体和有放回样本，H/D/H∩D 实际基数；每对碰撞概率1/n、并集界和 r=0/1 精确零误差。 -/
theorem p_collision_prob {d n r:ℕ}(hn:0<n)(a b:pMulti d)(ha:a∈sCounts d n)(hb:b∈sCounts d r):
    (((pD a b)ᶜ).card:ℝ)/Fintype.card (pPos b→pPop a)≤(r:ℝ)*((r:ℝ)-1)/(2*n):=by
  have h:=p_collision_card a b ha hb
  rw [p_all_card a b ha hb]
  have hpc:((Fintype.card (pPairSet r):ℕ):ℝ)*2=(r:ℝ)*((r:ℝ)-1):=by
    by_cases hz:r=0
    · subst r; norm_num [pPairSet]
    · have hh:=congrArg (fun m:ℕ=>(m:ℝ)) (p_pairset_card r)
      simpa [Nat.cast_sub (by omega:1≤r)] using hh
  by_cases hzero:r=0
  · subst r
    have hz:Fintype.card (pPairSet 0)=0:=by simp [pPairSet]
    rw [hz,zero_mul] at h
    simp [Nat.eq_zero_of_le_zero h]
  · have he:r-1+1=r:=by omega
    have hnR:0<(n:ℝ):=Nat.cast_pos.mpr hn
    have h' : ((((pD a b)ᶜ).card:ℕ):ℝ)≤(Fintype.card (pPairSet r):ℝ)*(n:ℝ)^(r-1):=by exact_mod_cast h
    push_cast
    calc _≤((Fintype.card (pPairSet r):ℝ)*(n:ℝ)^(r-1))/(n:ℝ)^r:=div_le_div_of_nonneg_right h' (by positivity)
         _=_:=by
           rw [show (n:ℝ)^r=(n:ℝ)^(r-1)*(n:ℝ) by rw [←pow_succ,he]]
           rw [show (r:ℝ)*((r:ℝ)-1)=(Fintype.card (pPairSet r):ℝ)*2 from hpc.symm]
           field_simp [hnR.ne',pow_ne_zero _ hnR.ne']

theorem p_ratio_error {d n r:ℕ}(hn:0<n)(hr:r≤n)(a b:pMulti d)(ha:a∈sCounts d n)(hb:b∈sCounts d r):
    |pRatio n r a b-∏ i,pNode n a i^b i|≤(r:ℝ)*((r:ℝ)-1)/(2*n):=by
  classical
  have hD:0<(pD a b).card:=by rw [p_D_card a b ha hb];exact Nat.descFactorial_pos.mpr hr
  have h:=p_conditional_bound (pH a b) (pD a b) hD
  rw [p_monomial_probability hn a b ha hb,p_conditional_probability a b ha hb,abs_sub_comm] at h
  exact h.trans (p_collision_prob hn a b ha hb)

theorem p_zero_one_collision {d n r:ℕ}(hn:0<n)(hr:r≤1)(hN:r≤n)(a b:pMulti d)(ha:a∈sCounts d n)(hb:b∈sCounts d r):
    pRatio n r a b=∏ i,pNode n a i^b i:=by
  have h:=p_ratio_error hn hN a b ha hb
  interval_cases r <;> norm_num at h <;> exact sub_eq_zero.mp h

/-- Math Workspace anchor: h-bf5ccf8040cd9fdb
真实升阶 Bernstein 系数与齐次多项式网格值一致误差不超过 A r(r−1)/(2n)。 -/
theorem p_coef_error {d n r:ℕ}(hn:0<n)(hr:r≤n)(c:pMulti d→ℝ)(a:pMulti d)(ha:a∈sCounts d n):
    |pCoef n r c a-MvPolynomial.eval (pNode n a) (pHom r c)|≤pA r c*(r:ℝ)*((r:ℝ)-1)/(2*n):=by
  rw [pCoef,p_hom_eval,←Finset.sum_sub_distrib]
  calc _≤∑ b∈sCounts d r,|c b*pRatio n r a b-c b*(∏ i,pNode n a i^b i)|:=Finset.abs_sum_le_sum_abs _ _
       _≤∑ b∈sCounts d r,|c b| *((r:ℝ)*((r:ℝ)-1)/(2*n)):=by
          apply Finset.sum_le_sum
          intro b hb
          rw [←mul_sub,abs_mul]
          exact mul_le_mul_of_nonneg_left (p_ratio_error hn hr a b ha hb) (abs_nonneg _)
       _=_:=by rw [←Finset.sum_mul,pA];ring

-- Compact barycentric simplex and a genuine polynomial minimum.
theorem p_K_image (d:ℕ):pK d=(sProb (d:=d)) '' sK d:=by
  ext x
  constructor
  · intro hx
    let y:sV d:=fun i=>x i.succ
    have hsum:=hx.2
    rw [Fin.sum_univ_succ] at hsum
    have hy:y∈sK d:=⟨fun i=>hx.1 _,by dsimp [y];linarith [hx.1 0]⟩
    refine ⟨y,hy,?_⟩
    ext j
    cases j using Fin.cases with
    | zero=>simp [sProb,y];linarith
    | succ i=>rfl
  · rintro ⟨y,hy,rfl⟩
    exact ⟨s_prob_nonneg y hy,s_prob_sum y⟩
theorem p_K_compact (d:ℕ):IsCompact (pK d):=by
  rw [p_K_image]
  apply (s_K_compact d).image
  exact continuous_pi (fun i=>by
    cases i using Fin.cases with
    | zero=>exact continuous_const.sub (continuous_finset_sum _ (fun i _=>continuous_apply i))
    | succ i=>exact continuous_apply i)
theorem p_K_nonempty (d:ℕ):(pK d).Nonempty:=by
  rw [p_K_image]
  exact ⟨sProb 0,⟨0,s_K_zero d,rfl⟩⟩
theorem p_eval_cont {d:ℕ}(P:pP d):Continuous (fun x:pV d=>MvPolynomial.eval x P):=by
  induction P using MvPolynomial.induction_on with
  | C a=>simpa using (continuous_const : Continuous (fun _:pV d=>a))
  | add p q hp hq=>simpa only [map_add] using hp.add hq
  | mul_X p i hp=>simpa using hp.mul (continuous_apply i)
theorem p_positive_margin {d r:ℕ}(c:pMulti d→ℝ)(hp:∀ x∈pK d,0<MvPolynomial.eval x (pHom r c)):
    ∃ μ:ℝ,0<μ ∧ (∀ x∈pK d,μ≤MvPolynomial.eval x (pHom r c)) ∧ ∃ x∈pK d,MvPolynomial.eval x (pHom r c)=μ:=by
  obtain ⟨x,hx,hmin⟩:=(p_K_compact d).exists_isMinOn (p_K_nonempty d) (p_eval_cont (pHom r c)).continuousOn
  exact ⟨_,hp x hx,fun y hy=>hmin hy,⟨x,hx,rfl⟩⟩
theorem p_node_mem {d n:ℕ}(hn:0<n)(a:pMulti d)(ha:a∈sCounts d n):pNode n a∈pK d:=by
  constructor
  · intro i;unfold pNode;positivity
  · unfold pNode
    rw [←Finset.sum_div,←Nat.cast_sum,(s_counts_mem a).mp ha,div_self (Nat.cast_ne_zero.mpr hn.ne')]

theorem p_multinomial_pos {d n:ℕ}(a:pMulti d)(ha:a∈sCounts d n):0<(Nat.multinomial Finset.univ a:ℝ):=by
  rw [s_coeff_factorial _ ha]
  positivity

theorem p_explicit_positive {d n r:ℕ}(hn:0<n)(hr:r≤n)(c:pMulti d→ℝ)(μ:ℝ)(hμ:0<μ)
    (hm:∀ x∈pK d,μ≤MvPolynomial.eval x (pHom r c))
    (hN:pA r c*(r:ℝ)*((r:ℝ)-1)/(2*μ)<(n:ℝ)):
    ∀ a∈sCounts d n,0<pCoef n r c a ∧ 0<MvPolynomial.coeff (pExp a) (pHom r c*(pS d)^(n-r)):=by
  intro a ha
  have h:=p_coef_error hn hr c a ha
  have hlt:pA r c*(r:ℝ)*((r:ℝ)-1)/(2*n)<μ:=by
    apply (div_lt_iff₀ (by positivity:0<2*(n:ℝ))).mpr
    have hh:=(div_lt_iff₀ (by positivity:0<2*μ)).mp hN
    nlinarith only [hh]
  have hp:=hm _ (p_node_mem hn a ha)
  have hc:0<pCoef n r c a:=by linarith only [(abs_le.mp h).1,hlt,hp]
  exact ⟨hc,by rw [p_elevated_coeff hr c a ha];exact mul_pos (p_multinomial_pos a ha) hc⟩

theorem p_count_nonempty (d n:ℕ):(sCounts d n).Nonempty:=by
  refine ⟨Pi.single 0 n,(s_counts_mem _).mpr ?_⟩
  simp

theorem p_nonnegative_certificate {d n r:ℕ}(hr:r≤n)(c:pMulti d→ℝ)
    (hp:∀ a∈sCounts d n,0≤pCoef n r c a):
    ∀ x∈pK d,0≤MvPolynomial.eval x (pHom r c):=by
  intro x hx
  rw [p_elevation_eval hr c x hx]
  exact Finset.sum_nonneg (fun a ha=>mul_nonneg (hp a ha) (s_weight_nonneg _ hx.1 a))

theorem p_certificate_reverse {d n r:ℕ}(hr:r≤n)(c:pMulti d→ℝ)(hp:∀ a∈sCounts d n,0<pCoef n r c a):
    ∃ μ:ℝ,0<μ ∧ ∀ x∈pK d,μ≤MvPolynomial.eval x (pHom r c):=by
  obtain ⟨a,ha,hmin⟩:=(sCounts d n).exists_min_image (pCoef n r c) (p_count_nonempty d n)
  refine ⟨pCoef n r c a,hp a ha,?_⟩
  intro x hx
  rw [p_elevation_eval hr c x hx]
  calc _=(∑ b∈sCounts d n,sWeight x b)*pCoef n r c a:=by rw [s_weights_sum,hx.2,one_pow,one_mul]
       _≤_:=by rw [Finset.sum_mul];apply Finset.sum_le_sum;intro b hb
               exact mul_le_mul_of_nonneg_left (hmin b hb) (s_weight_nonneg _ hx.1 b) |>.trans_eq (mul_comm _ _)

theorem p_ordinary_certificate_reverse {d n r:ℕ}(hr:r≤n)(c:pMulti d→ℝ)
    (hp:∀ a∈sCounts d n,0<MvPolynomial.coeff (pExp a) (pHom r c*(pS d)^(n-r))):
    ∃ μ:ℝ,0<μ ∧ ∀ x∈pK d,μ≤MvPolynomial.eval x (pHom r c):=by
  apply p_certificate_reverse hr c
  intro a ha
  have H:=hp a ha
  rw [p_elevated_coeff hr c a ha] at H
  exact (mul_pos_iff_of_pos_left (p_multinomial_pos a ha)).mp H

/-- Math Workspace anchor: h-549e19b363d7491e
严格正性给实际紧单纯形正最小值，明确次数阈值，普通幂全系数严格正；正系数证书反方向。 -/
theorem p_polya {d r:ℕ}(c:pMulti d→ℝ)(hp:∀ x∈pK d,0<MvPolynomial.eval x (pHom r c)):
    ∃ n:ℕ,0<n ∧ r≤n ∧ ∀ a∈sCounts d n,0<MvPolynomial.coeff (pExp a) (pHom r c*(pS d)^(n-r)):=by
  obtain ⟨μ,hμ,hm,_⟩:=p_positive_margin c hp
  obtain ⟨m,hm'⟩:=exists_nat_gt (pA r c*(r:ℝ)*((r:ℝ)-1)/(2*μ))
  let n:=max (max r 1) m
  have hn:0<n:=by dsimp [n];omega
  have hr:r≤n:=by dsimp [n];omega
  have hN:pA r c*(r:ℝ)*((r:ℝ)-1)/(2*μ)<(n:ℝ):=
    hm'.trans_le (by exact_mod_cast (le_max_right (max r 1) m))
  exact ⟨n,hn,hr,fun a ha=>(p_explicit_positive hn hr c μ hμ hm hN a ha).2⟩

-- Exact binomial examples, first at the level of the genuine homogeneous coefficients.
theorem p_counts_two_dim_one:sCounts 1 2={![2,0],![1,1],![0,2]}:=by
  ext a
  rw [s_counts_mem,Fin.sum_univ_two]
  constructor
  · intro h
    have h0:a 0≤2:=by omega
    have h1:a 1≤2:=by omega
    have he (u v:ℕ)(h0:a 0=u)(h1:a 1=v):a=![u,v]:=by ext i;fin_cases i <;> simp [h0,h1]
    interval_cases ha:a 0 <;> interval_cases hb:a 1 <;>
      first | omega | (rw [he _ _ rfl rfl];simp)
  · intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h <;> rw [h] <;> decide

def pShiftedCoeff (ε:ℝ)(b:pMulti 1):ℝ:=
  if b=![1,1] then 2*ε-2 else if b=![2,0] ∨ b=![0,2] then 1+ε else 0

theorem p_shifted_eval (ε:ℝ)(x:pV 1):
    MvPolynomial.eval x (pHom 2 (pShiftedCoeff ε))=(x 0-x 1)^2+ε*(x 0+x 1)^2:=by
  rw [p_hom_eval,p_counts_two_dim_one]
  simp [pShiftedCoeff,Fin.prod_univ_two,Finset.sum_insert,Finset.sum_singleton]
  ring
theorem p_shifted_norm:pA 2 (pShiftedCoeff (1/4))=4:=by
  rw [pA,p_counts_two_dim_one]
  norm_num [pShiftedCoeff,Finset.sum_insert,Finset.sum_singleton]

theorem p_desc_two (k:ℕ):((k.descFactorial 2:ℕ):ℝ)=(k:ℝ)*((k:ℝ)-1):=by
  rw [Nat.descFactorial_succ,Nat.descFactorial_one]
  by_cases h:k=0
  · subst k;norm_num
  · rw [Nat.cast_mul,Nat.cast_sub (by omega:1≤k),Nat.cast_one];ring

theorem p_shifted_coef {n:ℕ}(hn:2≤n)(ε:ℝ)(a:pMulti 1)(ha:a∈sCounts 1 n):
    pCoef n 2 (pShiftedCoeff ε) a=ε+((2*(a 0:ℝ)-n)^2-n)/((n:ℝ)*((n:ℝ)-1)):=by
  rw [pCoef,p_counts_two_dim_one]
  simp [pShiftedCoeff,pRatio,Fin.prod_univ_two,Finset.sum_insert,Finset.sum_singleton]
  have hd(k:ℕ):((k-1:ℕ):ℝ)*(k:ℝ)=(k:ℝ)*((k:ℝ)-1):=by
    by_cases h:k=0
    · subst k;norm_num
    · rw [Nat.cast_sub (by omega:1≤k),Nat.cast_one];ring
  simp_rw [hd]
  have hsum:((a 0:ℕ):ℝ)+(a 1:ℝ)=n:=by
    have h: a 0+a 1=n:=by simpa [Fin.sum_univ_two] using (s_counts_mem a).mp ha
    exact_mod_cast h
  have hN:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hN1:0<(n:ℝ)-1:=sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  field_simp [hN.ne',hN1.ne']
  rw [show (a 1:ℝ)=(n:ℝ)-(a 0:ℝ) by linarith]
  ring

theorem p_shifted_min (ε:ℝ):
    (∀ x∈pK 1,ε≤MvPolynomial.eval x (pHom 2 (pShiftedCoeff ε))) ∧
    ∃ x∈pK 1,MvPolynomial.eval x (pHom 2 (pShiftedCoeff ε))=ε:=by
  constructor
  · intro x hx
    rw [p_shifted_eval]
    have h:x 0+x 1=1:=by simpa [Fin.sum_univ_two] using hx.2
    rw [h]
    nlinarith [sq_nonneg (x 0-x 1)]
  · refine ⟨![1/2,1/2],?_,?_⟩
    · constructor
      · intro i;fin_cases i <;> norm_num
      · change (∑ i:Fin 2, (![1/2,1/2]:Fin 2→ℝ) i)=1
        norm_num [Fin.sum_univ_two]
    · rw [p_shifted_eval]
      norm_num

theorem p_two_node_mem {n k:ℕ}(hk:k≤n):(![k,n-k]:pMulti 1)∈sCounts 1 n:=by
  apply (s_counts_mem _).mpr
  simp [Fin.sum_univ_two,Nat.add_sub_of_le hk]

/-- Math Workspace anchor: h-87b4cc0cce37a753
实际 (x−y)^2 在单纯形非负并取零，任意 n≥2 总有负 Bernstein 系数；加 ε 后精确平移。 -/
theorem p_square_negative {n:ℕ}(hn:2≤n):
    ∃ a∈sCounts 1 n,pCoef n 2 (pShiftedCoeff 0) a<0:=by
  let k:=n/2
  have hk:k≤n:=by dsimp [k];omega
  let a:pMulti 1:=![k,n-k]
  have ha:a∈sCounts 1 n:=p_two_node_mem hk
  refine ⟨a,ha,?_⟩
  rw [p_shifted_coef hn 0 a ha]
  have hN:1<(n:ℝ):=by exact_mod_cast (show 1<n by omega)
  have hpos:0<(n:ℝ)*((n:ℝ)-1):=mul_pos (by linarith) (sub_pos.mpr hN)
  have hk' : 2*k=n ∨ 2*k+1=n:=by dsimp [k];omega
  have hh:((2*(k:ℝ)-(n:ℝ))^2)≤1:=by
    rcases hk' with h|h
    · have he:2*(k:ℝ)=n:=by exact_mod_cast h
      rw [he,sub_self];norm_num
    · have he:2*(k:ℝ)+1=n:=by exact_mod_cast h
      rw [←he];norm_num
  rw [zero_add]
  apply div_neg_of_neg_of_pos _ hpos
  change (2*(k:ℝ)-(n:ℝ))^2-(n:ℝ)<0
  linarith

/-- Math Workspace anchor: h-2aa47838baf52cb4
任意 n≥2 的中心负系数奇偶精确公式 −1/(n−1) 或 −1/n。 -/
theorem p_square_even_odd {n:ℕ}(hn:2≤n):
    let k:=n/2
    let a:pMulti 1:=![k,n-k]
    pCoef n 2 (pShiftedCoeff 0) a=(if n%2=0 then -1/((n:ℝ)-1) else -1/(n:ℝ)):=by
  dsimp only
  rw [p_shifted_coef hn 0 _ (p_two_node_mem (by omega))]
  have hN:1<(n:ℝ):=by exact_mod_cast (show 1<n by omega)
  have h0:0<(n:ℝ):=by linarith
  have h1:0<(n:ℝ)-1:=by linarith
  by_cases h:n%2=0
  · have he:2*((n/2:ℕ):ℝ)=n:=by exact_mod_cast (show 2*(n/2)=n by omega)
    simp only [h,if_true,Matrix.cons_val_zero,zero_add]
    rw [he,sub_self,zero_pow (by decide:2≠0),zero_sub]
    field_simp [h0.ne',h1.ne']
  · have he:2*((n/2:ℕ):ℝ)+1=n:=by exact_mod_cast (show 2*(n/2)+1=n by omega)
    simp only [h,if_false,Matrix.cons_val_zero,zero_add]
    rw [show 2*((n/2:ℕ):ℝ)-(n:ℝ)= -1 by linarith]
    field_simp [h0.ne',h1.ne']
    ring

/-- Math Workspace anchor: h-ba92bf58c2eb3ca3
ε=1/4 时真实 A=4、μ=1/4、17充分；4次中心系数−1/12达最小，5次最小1/20>0。 -/
theorem p_quarter_certificate:
    (∀ a∈sCounts 1 17,0<pCoef 17 2 (pShiftedCoeff (1/4)) a) ∧
    pCoef 4 2 (pShiftedCoeff (1/4)) (![2,2]:pMulti 1)= -1/12 ∧
    (∀ a∈sCounts 1 5,1/20≤pCoef 5 2 (pShiftedCoeff (1/4)) a) ∧
    pCoef 5 2 (pShiftedCoeff (1/4)) (![2,3]:pMulti 1)=1/20:=by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    exact (p_explicit_positive (by decide:0<17) (by decide:2≤17) (pShiftedCoeff (1/4)) (1/4) (by norm_num)
      (p_shifted_min (1/4)).1 (by rw [p_shifted_norm];norm_num) a ha).1
  · rw [p_shifted_coef (by decide:2≤4) _ _ ((s_counts_mem _).mpr (by decide))]
    norm_num
  · intro a ha
    rw [p_shifted_coef (by decide:2≤5) _ _ ha]
    have h:a 0+a 1=5:=by simpa [Fin.sum_univ_two] using (s_counts_mem a).mp ha
    have h0:a 0≤5:=by omega
    interval_cases ha0:a 0 <;> norm_num
  · rw [p_shifted_coef (by decide:2≤5) _ _ ((s_counts_mem _).mpr (by decide))]
    norm_num

theorem p_quarter_degree_four_min (a:pMulti 1)(ha:a∈sCounts 1 4):
    -1/12≤pCoef 4 2 (pShiftedCoeff (1/4)) a:=by
  rw [p_shifted_coef (by decide:2≤4) _ _ ha]
  norm_num
  linarith [sq_nonneg (2*(a 0:ℝ)-4)]

-- Three-coordinate homogeneous sum-of-squares certificate.
def pThreeSquareCoeff (b:pMulti 2):ℝ:=
  if b=![2,0,0] ∨ b=![0,2,0] ∨ b=![0,0,2] then 1 else 0

theorem p_three_square_eval (x:pV 2):
    MvPolynomial.eval x (pHom 2 pThreeSquareCoeff)=∑ i,(x i)^2:=by
  rw [p_hom_eval,SimplexDerivative.d_counts_two,Fin.sum_univ_three]
  simp [pThreeSquareCoeff,Fin.prod_univ_three,Finset.sum_insert,Finset.sum_singleton]
  ring
theorem p_three_square_A:pA 2 pThreeSquareCoeff=3:=by
  rw [pA,SimplexDerivative.d_counts_two]
  norm_num [pThreeSquareCoeff,Finset.sum_insert,Finset.sum_singleton]

theorem p_three_square_min:
    (∀ x∈pK 2,1/3≤MvPolynomial.eval x (pHom 2 pThreeSquareCoeff)) ∧
    ∃ x∈pK 2,MvPolynomial.eval x (pHom 2 pThreeSquareCoeff)=1/3:=by
  constructor
  · intro x hx
    rw [p_three_square_eval,Fin.sum_univ_three]
    have h:x 0+x 1+x 2=1:=by simpa [Fin.sum_univ_three] using hx.2
    have hsq: (x 0+x 1+x 2)^2=1:=by rw [h];norm_num
    nlinarith only [hsq,sq_nonneg (x 0-x 1),sq_nonneg (x 1-x 2),sq_nonneg (x 0-x 2)]
  · refine ⟨fun _=>1/3,?_,?_⟩
    · constructor
      · intro i;norm_num
      · norm_num [Fin.sum_univ_three]
    · rw [p_three_square_eval,Fin.sum_univ_three]
      norm_num

theorem p_three_square_coef {n:ℕ}(a:pMulti 2):
    pCoef n 2 pThreeSquareCoeff a=(∑ i,((a i).descFactorial 2:ℝ))/(n.descFactorial 2:ℝ):=by
  rw [pCoef,SimplexDerivative.d_counts_two,Fin.sum_univ_three]
  simp [pThreeSquareCoeff,pRatio,Fin.prod_univ_three,Finset.sum_insert,Finset.sum_singleton,←add_div]
  ring

theorem p_three_square_explicit {n:ℕ}(a:pMulti 2):
    pCoef n 2 pThreeSquareCoeff a=(∑ i,(a i:ℝ)*((a i:ℝ)-1))/((n:ℝ)*((n:ℝ)-1)):=by
  rw [p_three_square_coef]
  simp_rw [p_desc_two]

/-- Math Workspace anchor: h-b7e8a9261a17abfb
三变量平方和 A=3、真实最小值1/3、10充分；二、三次零系数，四次全部严格正。 -/
theorem p_three_square_certificate:
    (∀ a∈sCounts 2 10,0<pCoef 10 2 pThreeSquareCoeff a) ∧
    pCoef 2 2 pThreeSquareCoeff (![1,1,0]:pMulti 2)=0 ∧
    pCoef 3 2 pThreeSquareCoeff (![1,1,1]:pMulti 2)=0 ∧
    (∀ a∈sCounts 2 4,0<pCoef 4 2 pThreeSquareCoeff a):=by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    exact (p_explicit_positive (by decide:0<10) (by decide:2≤10) pThreeSquareCoeff (1/3) (by norm_num)
      p_three_square_min.1 (by rw [p_three_square_A];norm_num) a ha).1
  · rw [p_three_square_coef,Fin.sum_univ_three];norm_num [Nat.descFactorial]
  · rw [p_three_square_coef,Fin.sum_univ_three];norm_num [Nat.descFactorial]
  · intro a ha
    rw [p_three_square_coef]
    apply div_pos _ (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by decide)))
    have hs:a 0+a 1+a 2=4:=by simpa [Fin.sum_univ_three] using (s_counts_mem a).mp ha
    have he:∃ i:Fin 3,2≤a i:=by
      by_contra h
      push Not at h
      have h0:=h 0
      have h1:=h 1
      have h2:=h 2
      omega
    obtain ⟨i,hi⟩:=he
    exact Finset.sum_pos' (fun j _=>Nat.cast_nonneg _) ⟨i,Finset.mem_univ _,Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hi)⟩

end
end MathLibrary.ApproximationTheory.SimplexPositive
