import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.SimplexBernstein
open Set Filter Finset
open scoped BigOperators Topology Polynomial unitInterval
noncomputable section

abbrev sV (d:ℕ):=Fin d→ℝ
def sK (d:ℕ):Set (sV d):={x | (∀ i,0≤x i) ∧ ∑ i,x i≤1}
def sProb {d:ℕ}(x:sV d):Fin (d+1)→ℝ:=Fin.cons (1-∑ i,x i) x
def sGrid {d:ℕ}(n:ℕ)(k:Fin (d+1)→ℕ):sV d:=fun i=>(k i.succ:ℝ)/n
def sCounts (d n:ℕ):Finset (Fin (d+1)→ℕ):=Finset.piAntidiag Finset.univ n
def sWeight {d:ℕ}(p:Fin (d+1)→ℝ)(k:Fin (d+1)→ℕ):ℝ:=
  (Nat.multinomial Finset.univ k:ℝ)*∏ i,p i ^ k i
def sB {d:ℕ}(n:ℕ)(f:sV d→ℝ)(x:sV d):ℝ:=
  ∑ k∈sCounts d n,sWeight (sProb x) k*f (sGrid n k)

theorem s_prob_sum {d:ℕ}(x:sV d):(∑ i,sProb x i)=1:=by
  rw [Fin.sum_univ_succ]
  simp [sProb]
theorem s_prob_nonneg {d:ℕ}(x:sV d)(hx:x∈sK d)(i:Fin (d+1)):0≤sProb x i:=by
  cases i using Fin.cases with
  | zero=>simpa [sProb] using sub_nonneg.mpr hx.2
  | succ i=>exact hx.1 i
theorem s_coord_le_one {d:ℕ}(x:sV d)(hx:x∈sK d)(i:Fin d):x i≤1:=
  (Finset.single_le_sum (fun j _=>hx.1 j) (Finset.mem_univ i)).trans hx.2
theorem s_counts_mem {d n:ℕ}(k:Fin (d+1)→ℕ):k∈sCounts d n↔∑ i,k i=n:=by simp [sCounts]
theorem s_grid_mem {d n:ℕ}(hn:0<n)(k:Fin (d+1)→ℕ)(hk:k∈sCounts d n):sGrid n k∈sK d:=by
  have h:=s_counts_mem k |>.mp hk
  rw [Fin.sum_univ_succ] at h
  constructor
  · intro i;unfold sGrid;positivity
  · have hs:(∑ i:Fin d,k i.succ)≤n:=by omega
    unfold sGrid
    rw [←Finset.sum_div,←Nat.cast_sum]
    exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hs)

theorem s_coeff_factorial {d n:ℕ}(k:Fin (d+1)→ℕ)(hk:k∈sCounts d n):
    (Nat.multinomial Finset.univ k:ℝ)=(n.factorial:ℝ)/∏ i,(k i).factorial:=by
  have h:=Nat.multinomial_spec Finset.univ k
  rw [(s_counts_mem k).mp hk] at h
  have hc: (∏ i,(k i).factorial:ℕ) * Nat.multinomial Finset.univ k=n.factorial:=h
  have hpos:0<(∏ i:Fin (d+1),((k i).factorial:ℝ)):=Finset.prod_pos (fun i _=>Nat.cast_pos.mpr (Nat.factorial_pos _))
  push_cast
  apply (eq_div_iff hpos.ne').mpr
  exact_mod_cast (show Nat.multinomial Finset.univ k*(∏ i,(k i).factorial)=n.factorial from (mul_comm _ _).trans hc)

theorem s_weight_nonneg {d:ℕ}(p:Fin (d+1)→ℝ)(hp:∀ i,0≤p i)(k:Fin (d+1)→ℕ):0≤sWeight p k:=
  mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun i _=>pow_nonneg (hp i) _))
theorem s_weights_sum {d:ℕ}(p:Fin (d+1)→ℝ)(n:ℕ):
    (∑ k∈sCounts d n,sWeight p k)=(∑ i,p i)^n:=by
  symm
  exact Finset.sum_pow_eq_sum_piAntidiag Finset.univ p n
/-- Math Workspace anchor: h-0b549d3440e99830
真实多项权非负、和1、节点非负且总和≤1，常数保持及收缩。 -/
theorem s_weights_one {d:ℕ}(x:sV d)(n:ℕ):
    (∑ k∈sCounts d n,sWeight (sProb x) k)=1:=by rw [s_weights_sum,s_prob_sum,one_pow]

theorem s_B_const {d:ℕ}(n:ℕ)(a:ℝ)(x:sV d):sB n (fun _=>a) x=a:=by
  rw [sB,←Finset.sum_mul,s_weights_one,one_mul]
theorem s_B_add {d:ℕ}(n:ℕ)(f g:sV d→ℝ)(x:sV d):
    sB n (fun y=>f y+g y) x=sB n f x+sB n g x:=by simp [sB,mul_add,Finset.sum_add_distrib]
theorem s_B_smul {d:ℕ}(n:ℕ)(a:ℝ)(f:sV d→ℝ)(x:sV d):
    sB n (fun y=>a*f y) x=a*sB n f x:=by
  unfold sB
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk;ring
theorem s_B_positive {d n:ℕ}(hn:0<n)(x:sV d)(hx:x∈sK d)(f:sV d→ℝ)(hf:∀ y∈sK d,0≤f y):
    0≤sB n f x:=by
  apply Finset.sum_nonneg
  intro k hk
  exact mul_nonneg (s_weight_nonneg _ (s_prob_nonneg x hx) _) (hf _ (s_grid_mem hn k hk))
theorem s_B_bound {d n:ℕ}(hn:0<n)(x:sV d)(hx:x∈sK d)(f:sV d→ℝ)(M:ℝ)
    (hf:∀ y∈sK d,|f y|≤M):|sB n f x|≤M:=by
  unfold sB
  calc _≤∑ k∈sCounts d n,|sWeight (sProb x) k*f (sGrid n k)|:=Finset.abs_sum_le_sum_abs _ _
       _≤∑ k∈sCounts d n,sWeight (sProb x) k*M:=by
         apply Finset.sum_le_sum
         intro k hk
         rw [abs_mul,abs_of_nonneg (s_weight_nonneg _ (s_prob_nonneg x hx) _)]
         exact mul_le_mul_of_nonneg_left (hf _ (s_grid_mem hn k hk)) (s_weight_nonneg _ (s_prob_nonneg x hx) _)
       _=_:=by rw [←Finset.sum_mul,s_weights_one,one_mul]

-- Explicit ordinary multivariable polynomial, including the affine barycentric coordinate.
def sPolyProb (d:ℕ):Fin (d+1)→MvPolynomial (Fin d) ℝ:=
  Fin.cons (1-∑ i:Fin d,MvPolynomial.X i) (fun i=>MvPolynomial.X i)
def sPoly {d:ℕ}(n:ℕ)(f:sV d→ℝ):MvPolynomial (Fin d) ℝ:=
  ∑ k∈sCounts d n,MvPolynomial.C ((Nat.multinomial Finset.univ k:ℝ)*f (sGrid n k)) *
    ∏ i,sPolyProb d i ^ k i

theorem s_poly_prob_degree (d:ℕ)(i:Fin (d+1)):(sPolyProb d i).totalDegree≤1:=by
  cases i using Fin.cases with
  | zero=>
    change (1-∑ i:Fin d,MvPolynomial.X i: MvPolynomial (Fin d) ℝ).totalDegree≤1
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simp
    · exact MvPolynomial.totalDegree_finsetSum_le (fun i _=>by simp)
  | succ i=>simp [sPolyProb,MvPolynomial.totalDegree_X]
/-- Math Workspace anchor: h-1c887d06d462f9fa
实际单纯形多项权 Bernstein 正线性收缩、常量、真实总次数≤n及d=1还原。 -/
theorem s_poly_degree {d:ℕ}(n:ℕ)(f:sV d→ℝ):(sPoly n f).totalDegree≤n:=by
  unfold sPoly
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C,zero_add]
  refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
  rw [←(s_counts_mem k).mp hk]
  apply Finset.sum_le_sum
  intro i hi
  exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (k i) (s_poly_prob_degree d i))

theorem s_poly_prob_eval {d:ℕ}(x:sV d)(i:Fin (d+1)):
    MvPolynomial.eval x (sPolyProb d i)=sProb x i:=by
  cases i using Fin.cases <;> simp [sPolyProb,sProb]
theorem s_poly_eval {d:ℕ}(n:ℕ)(f:sV d→ℝ)(x:sV d):
    MvPolynomial.eval x (sPoly n f)=sB n f x:=by
  simp only [sPoly,sB,map_sum,map_mul,MvPolynomial.eval_C,map_prod,map_pow,s_poly_prob_eval,sWeight]
  apply Finset.sum_congr rfl
  intro k hk;ring

-- Ordered independent outcomes, with exact multinomial distribution proved by coefficients.
abbrev sΩ (d n:ℕ):=Fin n→Fin (d+1)
def sDrawWeight {d n:ℕ}(p:Fin (d+1)→ℝ)(a:sΩ d n):ℝ:=∏ r,p (a r)
def sHist {d n:ℕ}(a:sΩ d n):Fin (d+1)→₀ ℕ:=∑ r,Finsupp.single (a r) 1
def sH {d n:ℕ}(a:sΩ d n):Fin (d+1)→ℕ:=sHist a
def sExp {d n:ℕ}(p:Fin (d+1)→ℝ)(g:sΩ d n→ℝ):ℝ:=∑ a,sDrawWeight p a*g a
def sW {d n:ℕ}(a:sΩ d n):sV d:=sGrid n (sH a)

theorem s_hist_apply {d n:ℕ}(a:sΩ d n)(i:Fin (d+1)):
    sH a i=∑ r:Fin n,if a r=i then 1 else 0:=by
  simp [sH,sHist,Finsupp.single_apply,eq_comm]
theorem s_hist_total {d n:ℕ}(a:sΩ d n):∑ i,sH a i=n:=by
  simp_rw [s_hist_apply]
  rw [Finset.sum_comm]
  simp
theorem s_hist_mem {d n:ℕ}(a:sΩ d n):sH a∈sCounts d n:=(s_counts_mem _).mpr (s_hist_total a)
theorem s_W_mem {d n:ℕ}(hn:0<n)(a:sΩ d n):sW a∈sK d:=s_grid_mem hn _ (s_hist_mem a)
theorem s_draw_weight_nonneg {d n:ℕ}(p:Fin (d+1)→ℝ)(hp:∀ i,0≤p i)(a:sΩ d n):0≤sDrawWeight p a:=
  Finset.prod_nonneg (fun _ _=>hp _)
theorem s_draw_weight_sum {d:ℕ}(n:ℕ)(p:Fin (d+1)→ℝ):
    (∑ a:sΩ d n,sDrawWeight p a)=(∑ i,p i)^n:=by
  symm
  simpa only [Fintype.piFinset_univ,sDrawWeight] using Finset.sum_pow' (Finset.univ:Finset (Fin (d+1))) p n

theorem s_monomial_product {d n:ℕ}(p:Fin (d+1)→ℝ)(a:sΩ d n):
    (∏ r:Fin n,MvPolynomial.C (p (a r))*MvPolynomial.X (a r))=
    MvPolynomial.monomial (sHist a) (sDrawWeight p a):=by
  have h (t:Finset (Fin n)):
      (∏ r∈t,MvPolynomial.C (p (a r))*MvPolynomial.X (a r))=
      MvPolynomial.monomial (∑ r∈t,Finsupp.single (a r) 1) (∏ r∈t,p (a r)):=by
    induction t using Finset.induction_on with
    | empty=>simp
    | insert r t hr ih=>
      rw [Finset.prod_insert hr,ih,Finset.sum_insert hr,Finset.prod_insert hr]
      rw [MvPolynomial.X,MvPolynomial.C_mul_monomial,mul_one,MvPolynomial.monomial_mul]
  exact h Finset.univ

theorem s_coeff_expansion {d:ℕ}(n:ℕ)(p:Fin (d+1)→ℝ):
    (∑ i,MvPolynomial.C (p i)*MvPolynomial.X i: MvPolynomial (Fin (d+1)) ℝ)^n=
    ∑ a:sΩ d n,MvPolynomial.monomial (sHist a) (sDrawWeight p a):=by
  rw [Finset.sum_pow']
  rw [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro a _
  exact s_monomial_product p a

theorem s_distribution {d n:ℕ}(p:Fin (d+1)→ℝ)(k:Fin (d+1)→ℕ)(hk:k∈sCounts d n):
    (∑ a:sΩ d n,if sH a=k then sDrawWeight p a else 0)=sWeight p k:=by
  let K:Fin (d+1)→₀ ℕ:=Finsupp.equivFunOnFinite.symm k
  have hK:∀ i,K i=k i:=fun i=>congrFun (Finsupp.equivFunOnFinite.apply_symm_apply k) i
  have hsum:K.sum (fun _ m=>m)=n:=by
    rw [Finsupp.sum_fintype]
    simp_rw [hK]
    exact (s_counts_mem k).mp hk
    simp
  have h:=congrArg (MvPolynomial.coeff K) (s_coeff_expansion n p)
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial] at h
  have hL:MvPolynomial.coeff K ((∑ i,MvPolynomial.C (p i)*MvPolynomial.X i: MvPolynomial (Fin (d+1)) ℝ)^n)=sWeight p k:=by
    simp only [←MvPolynomial.smul_eq_C_mul,MvPolynomial.coeff_linearCombination_X_pow_of_fintype,if_pos hsum]
    unfold sWeight
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _),Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
    simp_rw [hK]
    rw [Nat.multinomial_congr (fun i _=>hK i)]
  rw [hL] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro a _
  have he:sHist a=K↔sH a=k:=by
    constructor
    · intro h;ext i;rw [sH,h,hK]
    · intro h;ext i;rw [hK,←h];rfl
  by_cases hh:sHist a=K
  · rw [if_pos (he.mp hh),if_pos hh]
  · rw [if_neg (fun h=>hh (he.mpr h)),if_neg hh]

/-- Math Workspace anchor: h-18f7d6787aeedd1b
真实独立分类序列、其有限乘积概率和多项分布、实际期望及仿射再现。 -/
theorem s_B_expectation {d:ℕ}(n:ℕ)(f:sV d→ℝ)(x:sV d):
    sB n f x=sExp (n:=n) (sProb x) (fun a=>f (sW a)):=by
  unfold sB sExp
  -- Replacing conditional weights under a restricted sum is explicit.
  calc (∑ k∈sCounts d n,sWeight (sProb x) k*f (sGrid n k))
      =∑ k∈sCounts d n,∑ a:sΩ d n,(if sH a=k then sDrawWeight (sProb x) a else 0)*f (sGrid n k):=by
        apply Finset.sum_congr rfl
        intro k hk
        rw [←s_distribution _ _ hk,Finset.sum_mul]
      _=∑ a:sΩ d n,∑ k∈sCounts d n,(if sH a=k then sDrawWeight (sProb x) a else 0)*f (sGrid n k):=Finset.sum_comm
      _=_:=by
        apply Finset.sum_congr rfl
        intro a _
        simp_rw [ite_mul,zero_mul]
        rw [Finset.sum_eq_single (sH a)]
        · simp [sW]
        · intro k hk hne
          simp [Ne.symm hne]
        · exact fun h=>False.elim (h (s_hist_mem a))

-- Independence through first-coordinate/product factorization.
theorem s_exp_cons {d n:ℕ}(p:Fin (d+1)→ℝ)(g:sΩ d (n+1)→ℝ):
    sExp p g=∑ j,p j*sExp p (fun a:sΩ d n=>g (Fin.cons j a)):=by
  unfold sExp
  calc _=∑ q:Fin (d+1)×sΩ d n,sDrawWeight p (Fin.cons q.1 q.2)*g (Fin.cons q.1 q.2):=
          (Fintype.sum_equiv (Fin.consEquiv (fun _:Fin (n+1)=>Fin (d+1))) _ _ (fun _=>rfl)).symm
       _=_:=by
         rw [Fintype.sum_prod_type]
         apply Finset.sum_congr rfl
         intro j _
         rw [Finset.mul_sum]
         apply Finset.sum_congr rfl
         intro a _
         simp [sDrawWeight,Fin.prod_univ_succ,mul_assoc]

theorem s_exp_one {d:ℕ}(n:ℕ)(p:Fin (d+1)→ℝ)(hp:∑ i,p i=1):sExp (n:=n) p (fun _=>1)=1:=by
  simp [sExp,s_draw_weight_sum,hp]
theorem s_exp_const {d:ℕ}(n:ℕ)(p:Fin (d+1)→ℝ)(hp:∑ i,p i=1)(c:ℝ):
    sExp (n:=n) p (fun _=>c)=c:=by rw [sExp,←Finset.sum_mul,s_draw_weight_sum,hp,one_pow,one_mul]
theorem s_exp_add {d n:ℕ}(p:Fin (d+1)→ℝ)(f g:sΩ d n→ℝ):
    sExp p (fun a=>f a+g a)=sExp p f+sExp p g:=by simp [sExp,mul_add,Finset.sum_add_distrib]
theorem s_exp_sub {d n:ℕ}(p:Fin (d+1)→ℝ)(f g:sΩ d n→ℝ):
    sExp p (fun a=>f a-g a)=sExp p f-sExp p g:=by simp [sExp,mul_sub,Finset.sum_sub_distrib]
theorem s_exp_mul {d n:ℕ}(p:Fin (d+1)→ℝ)(f:sΩ d n→ℝ)(c:ℝ):
    sExp p (fun a=>c*f a)=c*sExp p f:=by
  unfold sExp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _;ring
theorem s_exp_mono {d n:ℕ}(p:Fin (d+1)→ℝ)(hp:∀ i,0≤p i)(f g:sΩ d n→ℝ)(h:∀ a,f a≤g a):
    sExp p f≤sExp p g:=Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (h a) (s_draw_weight_nonneg _ hp _))
theorem s_exp_abs {d n:ℕ}(p:Fin (d+1)→ℝ)(hp:∀ i,0≤p i)(f:sΩ d n→ℝ):
    |sExp p f|≤sExp p (fun a=>|f a|):=by
  unfold sExp
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro a _
  rw [abs_mul,abs_of_nonneg (s_draw_weight_nonneg _ hp _)]
theorem s_exp_sum {d n:ℕ}{ι:Type*}[Fintype ι](p:Fin (d+1)→ℝ)(f:ι→sΩ d n→ℝ):
    sExp p (fun a=>∑ i,f i a)=∑ i,sExp p (f i):=by
  simp only [sExp,Finset.mul_sum]
  exact Finset.sum_comm

-- Moments of independent centered random variables via exact recurrences.
def sCenterSum {d n:ℕ}(v:Fin (d+1)→ℝ)(a:sΩ d n):ℝ:=∑ r,v (a r)
def sOneMom {d:ℕ}(p v:Fin (d+1)→ℝ)(j:ℕ):ℝ:=∑ i,p i*v i^j
def sRawMom {d:ℕ}(p v:Fin (d+1)→ℝ)(n j:ℕ):ℝ:=sExp (n:=n) p (fun a=>sCenterSum v a^j)
theorem s_center_cons {d n:ℕ}(v:Fin (d+1)→ℝ)(j:Fin (d+1))(a:sΩ d n):
    sCenterSum v (Fin.cons j a)=v j+sCenterSum v a:=by simp [sCenterSum,Fin.sum_univ_succ]
theorem s_raw_zero {d:ℕ}(p v:Fin (d+1)→ℝ)(n:ℕ)(hp:∑ i,p i=1):sRawMom p v n 0=1:=by simp [sRawMom,s_exp_one,hp]
theorem s_raw_origin {d:ℕ}(p v:Fin (d+1)→ℝ)(j:ℕ)(hj:0<j):sRawMom p v 0 j=0:=by simp [sRawMom,sCenterSum,sExp,zero_pow hj.ne']
theorem s_exp_finset_sum {d n:ℕ}{ι:Type*}(p:Fin (d+1)→ℝ)(t:Finset ι)(f:ι→sΩ d n→ℝ):
    sExp p (fun a=>∑ i∈t,f i a)=∑ i∈t,sExp p (f i):=by
  simp only [sExp,Finset.mul_sum]
  exact Finset.sum_comm

theorem s_raw_rec {d:ℕ}(p v:Fin (d+1)→ℝ)(n j:ℕ):
    sRawMom p v (n+1) j=∑ k∈Finset.range (j+1),(j.choose k:ℝ)*sOneMom p v (j-k)*sRawMom p v n k:=by
  unfold sRawMom
  rw [s_exp_cons]
  calc _= ∑ i,p i*∑ k∈Finset.range (j+1),((j.choose k:ℝ)*v i^(j-k))*sExp (n:=n) p (fun a=>sCenterSum v a^k):=by
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        have he:∀ a:sΩ d n,sCenterSum v (Fin.cons i a)^j=
            ∑ k∈Finset.range (j+1),((j.choose k:ℝ)*v i^(j-k))*sCenterSum v a^k:=by
          intro a
          rw [s_center_cons,add_comm,add_pow]
          apply Finset.sum_congr rfl
          intro k _
          ring
        simp_rw [he,s_exp_finset_sum,s_exp_mul]
      _=_:=by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        unfold sOneMom
        rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring

theorem s_raw_first {d:ℕ}(p v:Fin (d+1)→ℝ)(n:ℕ)(hp:∑ i,p i=1)(hv:sOneMom p v 1=0):
    sRawMom p v n 1=0:=by
  induction n with
  | zero=>exact s_raw_origin _ _ _ (by norm_num)
  | succ n ih=>
    rw [s_raw_rec]
    have h0:sOneMom p v 0=1:=by simp [sOneMom,hp]
    simp [Finset.sum_range_succ,hv,h0,ih,s_raw_zero _ _ _ hp]

theorem s_raw_second {d:ℕ}(p v:Fin (d+1)→ℝ)(n:ℕ)(hp:∑ i,p i=1)(hv:sOneMom p v 1=0):
    sRawMom p v n 2=(n:ℝ)*sOneMom p v 2:=by
  induction n with
  | zero=>simp [s_raw_origin _ _ _ (by norm_num:0<2)]
  | succ n ih=>
    rw [s_raw_rec]
    have h0:sOneMom p v 0=1:=by simp [sOneMom,hp]
    simp [Finset.sum_range_succ,hv,h0,ih,s_raw_zero _ _ _ hp,s_raw_first _ _ _ hp hv]
    ring

theorem s_raw_fourth {d:ℕ}(p v:Fin (d+1)→ℝ)(n:ℕ)(hp:∑ i,p i=1)(hv:sOneMom p v 1=0):
    sRawMom p v n 4=(n:ℝ)*sOneMom p v 4+3*(n:ℝ)*((n:ℝ)-1)*(sOneMom p v 2)^2:=by
  induction n with
  | zero=>simp [s_raw_origin _ _ _ (by norm_num:0<4)]
  | succ n ih=>
    rw [s_raw_rec]
    have h0:sOneMom p v 0=1:=by simp [sOneMom,hp]
    norm_num [Finset.sum_range_succ,hv,h0,ih,s_raw_zero _ _ _ hp,s_raw_first _ _ _ hp hv,s_raw_second _ _ _ hp hv,show Nat.choose 4 2=6 by decide]
    ring

theorem s_raw_cross {d:ℕ}(p v w:Fin (d+1)→ℝ)(n:ℕ)(hp:∑ i,p i=1)
    (hv:sOneMom p v 1=0)(hw:sOneMom p w 1=0):
    sExp (n:=n) p (fun a=>sCenterSum v a*sCenterSum w a)=(n:ℝ)*(∑ i,p i*v i*w i):=by
  have hsum:sOneMom p (v+w) 1=0:=by
    simp only [sOneMom,pow_one,Pi.add_apply,mul_add,Finset.sum_add_distrib] at *
    linarith
  have h1:=s_raw_second p (v+w) n hp hsum
  have h2:=s_raw_second p v n hp hv
  have h3:=s_raw_second p w n hp hw
  have hL:∀ a:sΩ d n,sCenterSum (v+w) a^2=
      sCenterSum v a^2+sCenterSum w a^2+2*(sCenterSum v a*sCenterSum w a):=by
    intro a
    simp [sCenterSum,Finset.sum_add_distrib]
    ring
  have hR:sOneMom p (v+w) 2=sOneMom p v 2+sOneMom p w 2+2*(∑ i,p i*v i*w i):=by
    unfold sOneMom
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp;ring
  unfold sRawMom at h1 h2 h3
  simp_rw [hL,s_exp_add,s_exp_mul,hR] at h1
  nlinarith

def sIndicator {d:ℕ}(i:Fin d)(j:Fin (d+1)):ℝ:=if j=i.succ then 1 else 0
def sVCenter {d:ℕ}(x:sV d)(i:Fin d)(j:Fin (d+1)):ℝ:=sIndicator i j-x i
def sD2 {d:ℕ}(x y:sV d):ℝ:=∑ i,(y i-x i)^2
def sDist {d:ℕ}(x y:sV d):ℝ:=Real.sqrt (sD2 x y)
def sCov {d:ℕ}(x:sV d)(i j:Fin d):ℝ:=(if i=j then x i else 0)-x i*x j

theorem s_ind_mean {d:ℕ}(x:sV d)(i:Fin d):∑ j,sProb x j*sIndicator i j=x i:=by
  simp [sIndicator,sProb,mul_ite]
theorem s_ind_prod {d:ℕ}(x:sV d)(i j:Fin d):
    (∑ k,sProb x k*sIndicator i k*sIndicator j k)=(if i=j then x i else 0):=by
  by_cases h:i=j
  · subst j
    calc _=∑ k,sProb x k*sIndicator i k:=by
          apply Finset.sum_congr rfl
          intro k _
          unfold sIndicator;split <;> ring
         _=_:=by simp [s_ind_mean]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    unfold sIndicator
    by_cases hi:k=i.succ
    · have hj:k≠j.succ:=by intro he;exact h (Fin.succ_inj.mp (hi.symm.trans he))
      simp [hi,h]
    · simp [hi]

theorem s_vcenter_mean {d:ℕ}(x:sV d)(i:Fin d):
    sOneMom (sProb x) (sVCenter x i) 1=0:=by
  simp [sOneMom,sVCenter,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,s_prob_sum,s_ind_mean]
theorem s_vcenter_cross {d:ℕ}(x:sV d)(i j:Fin d):
    (∑ k,sProb x k*sVCenter x i k*sVCenter x j k)=sCov x i j:=by
  calc _= (∑ k,sProb x k*sIndicator i k*sIndicator j k) -
        (∑ k,sProb x k*sIndicator i k)*x j -
        (∑ k,sProb x k*sIndicator j k)*x i +
        (∑ k,sProb x k)*(x i*x j):=by
          rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _;unfold sVCenter;ring
       _=_:=by rw [s_ind_prod,s_ind_mean,s_ind_mean,s_prob_sum,sCov];ring
theorem s_vcenter_sq {d:ℕ}(x:sV d)(i:Fin d):
    sOneMom (sProb x) (sVCenter x i) 2=x i*(1-x i):=by
  have h:=s_vcenter_cross x i i
  unfold sCov at h
  simp at h
  unfold sOneMom
  simp only [pow_two,←mul_assoc]
  linarith
theorem s_vcenter_abs {d:ℕ}(x:sV d)(hx:x∈sK d)(i:Fin d)(j:Fin (d+1)):
    |sVCenter x i j|≤1:=by
  have hl:=hx.1 i
  have hu:=s_coord_le_one x hx i
  unfold sVCenter sIndicator
  split <;> apply abs_le.mpr <;> constructor <;> linarith

theorem s_vcenter_even_le {d:ℕ}(x:sV d)(hx:x∈sK d)(i:Fin d)(m:ℕ):
    0≤sOneMom (sProb x) (sVCenter x i) (2*m) ∧ sOneMom (sProb x) (sVCenter x i) (2*m)≤1:=by
  unfold sOneMom
  constructor
  · apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (s_prob_nonneg x hx j) (by rw [pow_mul];positivity)
  · calc _≤∑ j,sProb x j*1:=by
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul_of_nonneg_left _ (s_prob_nonneg x hx j)
          have hpow:|sVCenter x i j|^(2*m)≤1:=pow_le_one₀ (abs_nonneg _) (s_vcenter_abs x hx i j)
          rw [(Even.mul_right even_two _).pow_abs] at hpow
          exact hpow
         _=_:=by simp [s_prob_sum]

theorem s_W_center {d n:ℕ}(hn:0<n)(x:sV d)(a:sΩ d n)(i:Fin d):
    sW a i-x i=sCenterSum (sVCenter x i) a/(n:ℝ):=by
  unfold sW sGrid sCenterSum sVCenter
  rw [s_hist_apply,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  simp only [sIndicator]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

theorem s_W_mean {d n:ℕ}(hn:0<n)(x:sV d)(i:Fin d):
    sExp (n:=n) (sProb x) (fun a=>sW a i)=x i:=by
  have he:∀ a:sΩ d n,sW a i=x i+(1/(n:ℝ))*sCenterSum (sVCenter x i) a:=by
    intro a
    have h:=s_W_center hn x a i
    linarith [show (1/(n:ℝ))*sCenterSum (sVCenter x i) a=sCenterSum (sVCenter x i) a/(n:ℝ) by ring]
  simp_rw [he,s_exp_add,s_exp_mul,s_exp_const _ _ (s_prob_sum x)]
  have h:=s_raw_first (sProb x) (sVCenter x i) n (s_prob_sum x) (s_vcenter_mean x i)
  unfold sRawMom at h
  simp only [pow_one] at h
  rw [h,mul_zero,add_zero]

/-- Math Workspace anchor: h-5737d41925ac30da
实际均值、任意坐标协方差、非对角负相关及欧氏平方迹≤1/n。 -/
theorem s_W_cov {d n:ℕ}(hn:0<n)(x:sV d)(i j:Fin d):
    sExp (n:=n) (sProb x) (fun a=>(sW a i-x i)*(sW a j-x j))=sCov x i j/n:=by
  simp_rw [s_W_center hn x]
  have he:∀ a:sΩ d n,sCenterSum (sVCenter x i) a/(n:ℝ)*(sCenterSum (sVCenter x j) a/(n:ℝ))=(1/(n:ℝ)^2)*(sCenterSum (sVCenter x i) a*sCenterSum (sVCenter x j) a):=by intro a;ring
  simp_rw [he,s_exp_mul]
  rw [s_raw_cross _ _ _ _ (s_prob_sum x) (s_vcenter_mean x i) (s_vcenter_mean x j),s_vcenter_cross]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

theorem s_W_affine {d n:ℕ}(hn:0<n)(x:sV d)(b:ℝ)(v:sV d):
    sB n (fun y=>b+∑ i,v i*y i) x=b+∑ i,v i*x i:=by
  rw [s_B_expectation,s_exp_add,s_exp_const _ _ (s_prob_sum x),s_exp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [s_exp_mul,s_W_mean hn]

theorem s_D2_nonneg {d:ℕ}(x y:sV d):0≤sD2 x y:=Finset.sum_nonneg (fun i _=>sq_nonneg (y i-x i))
theorem s_dist_sq {d:ℕ}(x y:sV d):(sDist x y)^2=sD2 x y:=Real.sq_sqrt (s_D2_nonneg x y)
theorem s_W_trace {d n:ℕ}(hn:0<n)(x:sV d):
    sExp (n:=n) (sProb x) (fun a=>sD2 x (sW a))=((∑ i,x i)-(∑ i,(x i)^2))/n:=by
  unfold sD2
  rw [s_exp_sum]
  simp [pow_two,s_W_cov hn,sCov,←Finset.sum_div,Finset.sum_sub_distrib]
theorem s_W_trace_le {d n:ℕ}(hn:0<n)(x:sV d)(hx:x∈sK d):
    sExp (n:=n) (sProb x) (fun a=>sD2 x (sW a))≤1/(n:ℝ):=by
  rw [s_W_trace hn]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  linarith [hx.2,Finset.sum_nonneg (fun i (_:i∈(Finset.univ:Finset (Fin d)))=>sq_nonneg (x i))]
theorem s_W_offdiag {d n:ℕ}(hn:0<n)(x:sV d)(i j:Fin d)(hij:i≠j):
    sExp (n:=n) (sProb x) (fun a=>(sW a i-x i)*(sW a j-x j))= -(x i*x j)/n:=by
  rw [s_W_cov hn,sCov,if_neg hij,zero_sub]

theorem s_W_product {d n:ℕ}(hn:0<n)(x:sV d)(i j:Fin d):
    sB n (fun y=>y i*y j) x=x i*x j+sCov x i j/n:=by
  rw [s_B_expectation]
  have he:∀ a:sΩ d n,sW a i*sW a j=(sW a i-x i)*(sW a j-x j)+x i*sW a j+x j*sW a i-x i*x j:=by intro a;ring
  simp_rw [he,s_exp_sub,s_exp_add,s_exp_mul,s_exp_const _ _ (s_prob_sum x),s_W_mean hn,s_W_cov hn]
  ring
/-- Math Workspace anchor: h-fd9ac9549400b8ee
二维 x1² 与 x1x2 的精确 Bernstein 偏差及符号。 -/
theorem s_two_squares (n:ℕ)(hn:0<n)(x:sV 2)(hx:x∈sK 2):
    sB n (fun y=>y 0^2) x=x 0^2+x 0*(1-x 0)/n ∧
    sB n (fun y=>y 0*y 1) x=x 0*x 1-x 0*x 1/n ∧
    0≤(n:ℝ)*(sB n (fun y=>y 0^2) x-x 0^2) ∧
    (n:ℝ)*(sB n (fun y=>y 0*y 1) x-x 0*x 1)≤0:=by
  have h1:=s_W_product hn x (0:Fin 2) 0
  have h2:=s_W_product hn x (0:Fin 2) 1
  rw [sCov,if_pos rfl] at h1
  rw [sCov,if_neg (by decide:(0:Fin 2)≠1),zero_sub,neg_div] at h2
  have h1':sB n (fun y=>y 0^2) x=x 0^2+x 0*(1-x 0)/n:=by
    simp_rw [pow_two];rw [h1];ring
  have h2':sB n (fun y=>y 0*y 1) x=x 0*x 1-x 0*x 1/n:=by
    rw [h2];ring
  refine ⟨h1',h2',?_,?_⟩
  · rw [h1'];simp only [add_sub_cancel_left]
    exact mul_nonneg (Nat.cast_nonneg n) (div_nonneg (mul_nonneg (hx.1 0) (sub_nonneg.mpr (s_coord_le_one x hx 0))) (Nat.cast_nonneg n))
  · rw [h2'];have h:=mul_nonneg (hx.1 (0:Fin 2)) (hx.1 1)
    have hn':0<(n:ℝ):=Nat.cast_pos.mpr hn
    have he:(x 0*x 1-x 0*x 1/(n:ℝ)-x 0*x 1)= -(x 0*x 1/(n:ℝ)):=by ring
    rw [he];exact mul_nonpos_of_nonneg_of_nonpos hn'.le (neg_nonpos.mpr (div_nonneg h hn'.le))

theorem s_W_coordinate_fourth {d n:ℕ}(hn:0<n)(x:sV d)(hx:x∈sK d)(i:Fin d):
    sExp (n:=n) (sProb x) (fun a=>(sW a i-x i)^4)≤3/(n:ℝ)^2:=by
  simp_rw [s_W_center hn x,div_pow,div_eq_mul_inv,mul_comm _ (((n:ℝ)^4)⁻¹)]
  rw [s_exp_mul]
  change ((n:ℝ)^4)⁻¹*sRawMom (sProb x) (sVCenter x i) n 4≤_
  rw [s_raw_fourth _ _ _ (s_prob_sum x) (s_vcenter_mean x i)]
  have h2:=s_vcenter_even_le x hx i 1
  have h4:=s_vcenter_even_le x hx i 2
  norm_num at h2 h4
  have hn':1≤(n:ℝ):=by exact_mod_cast hn
  have hsq:(sOneMom (sProb x) (sVCenter x i) 2)^2≤1:=by nlinarith [h2.1,h2.2]
  rw [←div_eq_inv_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have H:3*(n:ℝ)*((n:ℝ)-1)*(sOneMom (sProb x) (sVCenter x i) 2)^2≤3*(n:ℝ)*((n:ℝ)-1):=by
    simpa using mul_le_mul_of_nonneg_left hsq (show 0≤3*(n:ℝ)*((n:ℝ)-1) by exact mul_nonneg (by positivity) (sub_nonneg.mpr hn'))
  have H':(n:ℝ)*sOneMom (sProb x) (sVCenter x i) 4≤n:=by simpa using mul_le_mul_of_nonneg_left h4.2 (Nat.cast_nonneg n)
  have hsum:(n:ℝ)*sOneMom (sProb x) (sVCenter x i) 4+3*(n:ℝ)*((n:ℝ)-1)*(sOneMom (sProb x) (sVCenter x i) 2)^2≤3*(n:ℝ)^2:=by nlinarith
  have hmul:=mul_le_mul_of_nonneg_right hsum (sq_nonneg (n:ℝ))
  nlinarith

theorem s_D2_sq_bound {d:ℕ}(x y:sV d):sD2 x y^2≤(d:ℝ)*∑ i,(y i-x i)^4:=by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset (Fin d)) (fun i=> (1:ℝ)) (fun i=>(y i-x i)^2)
  simpa [sD2,one_mul,one_pow,Finset.card_univ,Fintype.card_fin,←pow_mul] using h
/-- Math Workspace anchor: h-f203bc2814f756de
实际独立中心样本四阶精确组合、各坐标≤3/n²、欧氏四次≤3d²/n²及平方尾界。 -/
theorem s_W_fourth {d n:ℕ}(hn:0<n)(x:sV d)(hx:x∈sK d):
    sExp (n:=n) (sProb x) (fun a=>sD2 x (sW a)^2)≤3*(d:ℝ)^2/(n:ℝ)^2:=by
  have H:=s_exp_mono (sProb x) (s_prob_nonneg x hx) (fun a:sΩ d n=>sD2 x (sW a)^2)
    (fun a=>(d:ℝ)*∑ i,(sW a i-x i)^4) (fun a=>s_D2_sq_bound x (sW a))
  rw [s_exp_mul,s_exp_sum] at H
  refine H.trans ?_
  have h: (∑ i:Fin d,sExp (n:=n) (sProb x) (fun a=>(sW a i-x i)^4))≤∑ _i:Fin d,3/(n:ℝ)^2:=
    Finset.sum_le_sum (fun i _=>s_W_coordinate_fourth hn x hx i)
  have hm:=mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)
  simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul] at hm
  convert hm using 1;ring

-- Quantitative tail error and uniform modulus, in the actual Euclidean coordinate metric.
def sTail {d n:ℕ}(x:sV d)(δ:ℝ)(a:sΩ d n):ℝ:=if δ<sDist x (sW a) then 1 else 0
theorem s_tail_bound {d n:ℕ}(hn:0<n)(x:sV d)(hx:x∈sK d)(δ:ℝ)(hδ:0<δ):
    sExp (n:=n) (sProb x) (sTail x δ)≤1/((n:ℝ)*δ^2):=by
  have h:=s_exp_mono (sProb x) (s_prob_nonneg x hx) (sTail (n:=n) x δ)
      (fun a=> (1/δ^2)*sD2 x (sW a)) (fun a=>by
      unfold sTail
      dsimp only
      split
      · rename_i hd
        have hsq:=s_dist_sq x (sW a)
        have hp:0<δ^2:=sq_pos_of_pos hδ
        rw [one_div_mul_eq_div]
        apply (le_div_iff₀ hp).mpr
        nlinarith [Real.sqrt_nonneg (sD2 x (sW a))]
      · positivity [s_D2_nonneg x (sW a)])
  rw [s_exp_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (s_W_trace_le hn x hx) (by positivity)).trans_eq (by ring))

theorem s_uniform_quantitative {d n:ℕ}(hn:0<n)(x:sV d)(hx:x∈sK d)(f:sV d→ℝ)(δ M ω:ℝ)
    (hδ:0<δ)(hM:0≤M)(hω:0≤ω)
    (hbound:∀ y∈sK d,|f y|≤M)
    (hmod:∀ y∈sK d,∀ z∈sK d,sDist y z≤δ→|f z-f y|≤ω):
    |sB n f x-f x|≤ω+2*M/((n:ℝ)*δ^2):=by
  rw [s_B_expectation,←s_exp_const n (sProb x) (s_prob_sum x) (f x),←s_exp_sub]
  refine (s_exp_abs _ (s_prob_nonneg x hx) _).trans ?_
  have h:=s_exp_mono (sProb x) (s_prob_nonneg x hx) (fun a:sΩ d n=>|f (sW a)-f x|)
      (fun a=>ω+2*M*sTail x δ a) (fun a=>by
        unfold sTail
        dsimp only
        split
        · have h:=abs_sub_le (f (sW a)) (0:ℝ) (f x)
          simp only [sub_zero,zero_sub,abs_neg] at h
          linarith [hbound _ (s_W_mem hn a),hbound x hx]
        · rename_i H
          simp only [mul_zero,add_zero]
          exact hmod x hx _ (s_W_mem hn a) (le_of_not_gt H))
  rw [s_exp_add,s_exp_mul,s_exp_const _ _ (s_prob_sum x)] at h
  refine h.trans ?_
  have htail:=mul_le_mul_of_nonneg_left (s_tail_bound hn x hx δ hδ) (show 0≤2*M by positivity)
  calc _≤ω+2*M*(1/((n:ℝ)*δ^2)):=add_le_add le_rfl htail
       _=_:=by ring

/-- Math Workspace anchor: h-fdfc73f820e69273
真实 Hölder α∈(0,1] 误差 L n^{-α/2}，不依赖外加维系数。 -/
theorem s_holder_bound {d n:ℕ}(hn:0<n)(x:sV d)(hx:x∈sK d)(f:sV d→ℝ)(L α:ℝ)
    (hL:0≤L)(hα:0<α)(hα1:α≤1)
    (hH:∀ y∈sK d,∀ z∈sK d,|f z-f y|≤L*(sDist y z)^α):
    |sB n f x-f x|≤L*(n:ℝ)^(-α/2):=by
  have hp:=s_prob_nonneg x hx
  have hpow:∀ a:sΩ d n,(sDist x (sW a))^α=(sD2 x (sW a))^(α/2):=by
    intro a
    unfold sDist
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul (s_D2_nonneg x (sW a))]
    congr 1;ring
  rw [s_B_expectation,←s_exp_const n (sProb x) (s_prob_sum x) (f x),←s_exp_sub]
  refine (s_exp_abs _ hp _).trans ?_
  have hi:=s_exp_mono (sProb x) hp (fun a:sΩ d n=>|f (sW a)-f x|)
     (fun a=>L*(sD2 x (sW a))^(α/2)) (fun a=>by dsimp only;rw [←hpow];exact hH x hx _ (s_W_mem hn a))
  rw [s_exp_mul] at hi
  have hc:=Real.concaveOn_rpow (show 0≤α/2 by linarith) (show α/2≤1 by linarith)
  have hj:=hc.le_map_sum (t:=Finset.univ) (w:=sDrawWeight (n:=n) (sProb x)) (p:=fun a:sΩ d n=>sD2 x (sW a))
      (fun a _=>s_draw_weight_nonneg _ hp a) (by rw [s_draw_weight_sum,s_prob_sum,one_pow])
      (fun a _=>s_D2_nonneg x (sW a))
  simp only [smul_eq_mul] at hj
  change sExp (sProb x) (fun a:sΩ d n=>sD2 x (sW a)^(α/2))≤(sExp (sProb x) (fun a:sΩ d n=>sD2 x (sW a)))^(α/2) at hj
  have ht:=Real.rpow_le_rpow (show 0≤sExp (sProb x) (fun a:sΩ d n=>sD2 x (sW a)) from Finset.sum_nonneg (fun a _=>mul_nonneg (s_draw_weight_nonneg _ hp _) (s_D2_nonneg _ _))) (s_W_trace_le hn x hx) (by linarith:0≤α/2)
  refine hi.trans (mul_le_mul_of_nonneg_left (hj.trans ht) hL |>.trans_eq ?_)
  rw [one_div,Real.inv_rpow (Nat.cast_nonneg n),show -α/2= -(α/2) by ring,Real.rpow_neg (Nat.cast_nonneg n)]

theorem s_lipschitz_bound {d n:ℕ}(hn:0<n)(x:sV d)(hx:x∈sK d)(f:sV d→ℝ)(L:ℝ)(hL:0≤L)
    (hH:∀ y∈sK d,∀ z∈sK d,|f z-f y|≤L*sDist y z):
    |sB n f x-f x|≤L/Real.sqrt n:=by
  have h:=s_holder_bound hn x hx f L 1 hL (by norm_num) (by norm_num) (fun y hy z hz=>by simpa using hH y hy z hz)
  rw [show (-(1:ℝ)/2)= -(1/2) by ring,Real.rpow_neg (Nat.cast_nonneg n),←Real.sqrt_eq_rpow,←div_eq_mul_inv] at h
  exact h

theorem s_K_zero (d:ℕ):(0:sV d)∈sK d:=by simp [sK]
theorem s_K_compact (d:ℕ):IsCompact (sK d):=by
  have hclosed:IsClosed (sK d):=by
    have he:sK d=(⋂ i:Fin d,{x:sV d|0≤x i})∩{x:sV d|∑ i,x i≤1}:=by ext x;simp [sK]
    rw [he]
    exact (isClosed_iInter (fun i=>isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_le (continuous_finset_sum _ (fun i _=>continuous_apply i)) continuous_const)
  refine IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Icc (0:sV d) (fun _=>1))) hclosed ?_
  intro x hx
  exact ⟨hx.1,s_coord_le_one x hx⟩

theorem s_norm_le_dist {d:ℕ}(x y:sV d):‖y-x‖≤sDist x y:=by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  change |y i-x i|≤Real.sqrt (sD2 x y)
  have h:(y i-x i)^2≤sD2 x y:=Finset.single_le_sum (fun j _=>sq_nonneg (y j-x j)) (Finset.mem_univ i)
  exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt h)

def sNorm {d:ℕ}(f:sV d→ℝ):ℝ:=sSup ((fun x=>|f x|) '' sK d)
def sModSet {d:ℕ}(f:sV d→ℝ)(δ:ℝ):Set ℝ:={r|∃ x∈sK d,∃ y∈sK d,sDist x y≤δ ∧ r=|f y-f x|}
def sMod {d:ℕ}(f:sV d→ℝ)(δ:ℝ):ℝ:=sSup (sModSet f δ)

theorem s_norm_bdd {d:ℕ}(f:sV d→ℝ)(hf:ContinuousOn f (sK d)):
    BddAbove ((fun x=>|f x|) '' sK d):=((s_K_compact d).image_of_continuousOn hf.abs).bddAbove
theorem s_norm_le {d:ℕ}(f:sV d→ℝ)(hf:ContinuousOn f (sK d))(x:sV d)(hx:x∈sK d):
    |f x|≤sNorm f:=le_csSup (s_norm_bdd f hf) ⟨x,hx,rfl⟩
theorem s_norm_nonneg {d:ℕ}(f:sV d→ℝ)(hf:ContinuousOn f (sK d)):0≤sNorm f:=
  (abs_nonneg _).trans (s_norm_le f hf 0 (s_K_zero d))
theorem s_mod_bdd {d:ℕ}(f:sV d→ℝ)(hf:ContinuousOn f (sK d))(δ:ℝ):BddAbove (sModSet f δ):=by
  refine ⟨2*sNorm f,?_⟩
  rintro _ ⟨x,hx,y,hy,_,rfl⟩
  have h:=abs_sub_le (f y) 0 (f x)
  simp at h
  linarith [s_norm_le f hf x hx,s_norm_le f hf y hy]
theorem s_mod_le {d:ℕ}(f:sV d→ℝ)(hf:ContinuousOn f (sK d))(δ:ℝ)(x y:sV d)
    (hx:x∈sK d)(hy:y∈sK d)(hxy:sDist x y≤δ):|f y-f x|≤sMod f δ:=
  le_csSup (s_mod_bdd f hf δ) ⟨x,hx,y,hy,hxy,rfl⟩
theorem s_mod_nonempty {d:ℕ}(f:sV d→ℝ)(δ:ℝ)(hδ:0≤δ):(sModSet f δ).Nonempty:=by
  refine ⟨0,0,s_K_zero d,0,s_K_zero d,?_,by simp⟩
  simpa [sDist,sD2] using hδ
theorem s_mod_nonneg {d:ℕ}(f:sV d→ℝ)(hf:ContinuousOn f (sK d))(δ:ℝ)(hδ:0≤δ):0≤sMod f δ:=by
  have he:0∈sModSet f δ:=by exact ⟨0,s_K_zero d,0,s_K_zero d,by simpa [sDist,sD2] using hδ,by simp⟩
  exact le_csSup (s_mod_bdd f hf δ) he
theorem s_mod_small {d:ℕ}(f:sV d→ℝ)(hf:ContinuousOn f (sK d))(ε:ℝ)(hε:0<ε):
    ∃ δ>0,sMod f δ≤ε:=by
  obtain ⟨δ,hδ,h⟩:=Metric.uniformContinuousOn_iff.mp ((s_K_compact d).uniformContinuousOn_of_continuous hf) ε hε
  refine ⟨δ/2,by positivity,?_⟩
  apply csSup_le (s_mod_nonempty f _ (by positivity))
  rintro _ ⟨x,hx,y,hy,hxy,rfl⟩
  have hd:dist y x<δ:=by rw [dist_eq_norm];exact (s_norm_le_dist x y).trans_lt (hxy.trans_lt (by linarith))
  have h':dist (f y) (f x)<ε:=h y hy x hx hd
  exact (by simpa [Real.dist_eq] using h'.le)
theorem s_actual_uniform_bound {d n:ℕ}(hn:0<n)(x:sV d)(hx:x∈sK d)(f:sV d→ℝ)(hf:ContinuousOn f (sK d))(δ:ℝ)(hδ:0<δ):
    |sB n f x-f x|≤sMod f δ+2*sNorm f/((n:ℝ)*δ^2):=
  s_uniform_quantitative hn x hx f δ (sNorm f) (sMod f δ) hδ (s_norm_nonneg f hf) (s_mod_nonneg f hf δ hδ.le)
    (s_norm_le f hf) (fun y hy z hz h=>s_mod_le f hf δ y z hy hz h)
/-- Math Workspace anchor: h-5cfb5b3801e92b54
紧单纯形、实际欧氏距离与一致模量及上确界范数、尾界、统一收敛与 Lipschitz L/√n。 -/
theorem s_uniform_convergence {d:ℕ}(f:sV d→ℝ)(hf:ContinuousOn f (sK d)):
    ∀ ε>0,∀ᶠ n:ℕ in atTop,∀ x∈sK d,|sB n f x-f x|<ε:=by
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩:=s_mod_small f hf (ε/2) (by positivity)
  have hlim:Tendsto (fun n:ℕ=> (2*sNorm f/δ^2)/(n:ℝ)) atTop (𝓝 0):=tendsto_const_div_atTop_nhds_zero_nat _
  have htail:∀ᶠ n:ℕ in atTop, (2*sNorm f/δ^2)/(n:ℝ)<ε/2:=hlim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [htail,eventually_ge_atTop (1:ℕ)] with n hn hn1
  intro x hx
  have h:=s_actual_uniform_bound (show 0<n by omega) x hx f hf δ hδ
  have he:2*sNorm f/((n:ℝ)*δ^2)=(2*sNorm f/δ^2)/(n:ℝ):=by ring
  rw [he] at h
  linarith

-- One-dimensional reduction to the existing ordinary Bernstein formula.
theorem s_one_dim_weight (n k:ℕ)(hk:k≤n)(x:I):
    sWeight (sProb (fun _ : Fin 1=>(x:ℝ))) ![n-k,k]=bernstein n k x:=by
  unfold sWeight
  rw [Fin.prod_univ_two,Finset.univ_fin2,Nat.binomial_eq_choose Fin.zero_ne_one]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [Nat.sub_add_cancel hk]
  rw [Nat.choose_symm hk,bernstein_apply]
  simp [sProb]
  ring
theorem s_one_dim_reduction (n:ℕ)(_hn:0<n)(f:sV 1→ℝ)(x:I):
    sB n f (fun _=>(x:ℝ))=∑ k:Fin (n+1),bernstein n k x*f (fun _=>(k:ℝ)/n):=by
  unfold sB
  symm
  refine Finset.sum_bij (fun (k:Fin (n+1)) _=>![n-k.val,k.val]) ?_ ?_ ?_ ?_
  · intro k _
    apply (s_counts_mem _).mpr
    rw [Fin.sum_univ_two]
    simp
    omega
  · intro i _ j _ h
    apply Fin.ext
    simpa using congrFun h (1:Fin 2)
  · intro k hk
    have h: k 0+k 1=n:=by simpa [Fin.sum_univ_two] using (s_counts_mem k).mp hk
    refine ⟨⟨k 1,by omega⟩,Finset.mem_univ _,?_⟩
    ext i
    fin_cases i
    · simp;omega
    · simp
  · intro k _
    rw [s_one_dim_weight n k.val (by omega) x]
    congr
    ext i
    fin_cases i
    simp [sGrid]

-- Actual second-order expectation and uniform remainder control.
abbrev sCLM (d:ℕ):=sV d→L[ℝ] ℝ
abbrev sHessType (d:ℕ):=sV d→L[ℝ] sCLM d
def sBasis {d:ℕ}(i:Fin d):sV d:=fun j=>if j=i then 1 else 0
def sHessian {d:ℕ}(f:sV d→ℝ)(x:sV d):sHessType d:=fderiv ℝ (fderiv ℝ f) x
def sLead {d:ℕ}(H:sV d→sHessType d)(x:sV d):ℝ:=
  (1/2:ℝ)*∑ i:Fin d,∑ j:Fin d,H x (sBasis i) (sBasis j)*sCov x i j
def sRem {d:ℕ}(f:sV d→ℝ)(D:sV d→sCLM d)(H:sV d→sHessType d)(x y:sV d):ℝ:=
  f y-f x-D x (y-x)-(1/2:ℝ)*H x (y-x) (y-x)

theorem s_basis_expansion {d:ℕ}(v:sV d):v=∑ i:Fin d,v i • sBasis i:=by
  ext j
  simp [sBasis,Pi.smul_apply,smul_eq_mul,mul_ite]
theorem s_bilin_expand {d:ℕ}(H:sHessType d)(v:sV d):
    H v v=∑ i:Fin d,∑ j:Fin d,H (sBasis i) (sBasis j)*v i*v j:=by
  have he: H v v=H (∑ i:Fin d,v i • sBasis i) (∑ j:Fin d,v j • sBasis j):=by
    rw [←s_basis_expansion v]
  rw [he]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem s_linear_center_zero {d n:ℕ}(hn:0<n)(x:sV d)(D:sCLM d):
    sExp (n:=n) (sProb x) (fun a=>D (sW a-x))=0:=by
  have he:∀ a:sΩ d n,D (sW a-x)=∑ i,(D (sBasis i))*(sW a i-x i):=by
    intro a
    nth_rw 1 [s_basis_expansion (sW a-x)]
    simp [map_sum,map_smul,smul_eq_mul,mul_comm]
  simp_rw [he,s_exp_sum,s_exp_mul,s_exp_sub,s_exp_const _ _ (s_prob_sum x),s_W_mean hn,sub_self,mul_zero,Finset.sum_const_zero]

theorem s_quadratic_center {d n:ℕ}(hn:0<n)(x:sV d)(H:sHessType d):
    sExp (n:=n) (sProb x) (fun a=>H (sW a-x) (sW a-x))=
       (∑ i:Fin d,∑ j:Fin d,H (sBasis i) (sBasis j)*sCov x i j)/n:=by
  simp_rw [s_bilin_expand,s_exp_sum]
  calc _=∑ i:Fin d,∑ j:Fin d,H (sBasis i) (sBasis j)*sExp (n:=n) (sProb x) (fun a=>(sW a i-x i)*(sW a j-x j)):=by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [←s_exp_mul]
          congr 1;ext a;simp only [Pi.sub_apply];ring
       _=_:=by simp_rw [s_W_cov hn,←mul_div_assoc,←Finset.sum_div]

theorem s_bias_identity {d n:ℕ}(hn:0<n)(x:sV d)(f:sV d→ℝ)(D:sV d→sCLM d)(H:sV d→sHessType d):
    (n:ℝ)*(sB n f x-f x)-sLead H x=(n:ℝ)*sExp (sProb x) (fun a:sΩ d n=>sRem f D H x (sW a)):=by
  rw [s_B_expectation]
  unfold sRem sLead
  simp_rw [s_exp_sub,s_exp_mul,s_exp_const _ _ (s_prob_sum x),s_linear_center_zero hn,s_quadratic_center hn]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']
  ring

-- Fourth-moment tail is a true bound, not an assumed moment hypothesis.
theorem s_tail_second_piece {d n:ℕ}(hn:0<n)(x:sV d)(hx:x∈sK d)(δ:ℝ)(hδ:0<δ):
    (n:ℝ)*sExp (n:=n) (sProb x) (fun a=>sD2 x (sW a)*sTail x δ a)≤3*(d:ℝ)^2/((n:ℝ)*δ^2):=by
  have H:=s_exp_mono (sProb x) (s_prob_nonneg x hx) (fun a:sΩ d n=>sD2 x (sW a)*sTail x δ a)
     (fun a=>(1/δ^2)*sD2 x (sW a)^2) (fun a=>by
       unfold sTail
       dsimp only
       split
       · rename_i h
         rw [mul_one,one_div_mul_eq_div]
         apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
         have hs:=s_dist_sq x (sW a)
         have hm:δ^2≤sD2 x (sW a):=by nlinarith [Real.sqrt_nonneg (sD2 x (sW a))]
         nlinarith [mul_le_mul_of_nonneg_left hm (s_D2_nonneg x (sW a))]
       · rw [mul_zero];positivity)
  rw [s_exp_mul] at H
  have hh: (n:ℝ)*sExp (sProb x) (fun a:sΩ d n=>sD2 x (sW a)*sTail x δ a)≤
      (n:ℝ)*(1/δ^2)*(3*(d:ℝ)^2/(n:ℝ)^2):=by
    refine (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg n)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s_W_fourth hn x hx) (show 0≤1/δ^2 by positivity)) (Nat.cast_nonneg n)
  refine hh.trans_eq ?_
  field_simp [Nat.cast_ne_zero.mpr hn.ne',hδ.ne']

theorem s_rem_bound {d n:ℕ}(hn:0<n)(x:sV d)(hx:x∈sK d)
    (f:sV d→ℝ)(D:sV d→sCLM d)(H:sV d→sHessType d)(δ ω M:ℝ)(hδ:0<δ)(hω:0≤ω)(hM:0≤M)
    (hsmall:∀ y∈sK d,sDist x y≤δ→|sRem f D H x y|≤ω/2*sD2 x y)
    (hall:∀ y∈sK d,|sRem f D H x y|≤M*sD2 x y):
    |(n:ℝ)*(sB n f x-f x)-sLead H x|≤ω/2+M*(3*(d:ℝ)^2/((n:ℝ)*δ^2)):=by
  rw [s_bias_identity hn,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  have h1:=s_exp_abs (sProb x) (s_prob_nonneg x hx) (fun a:sΩ d n=>sRem f D H x (sW a))
  have h2:=s_exp_mono (sProb x) (s_prob_nonneg x hx) (fun a:sΩ d n=>|sRem f D H x (sW a)|)
    (fun a=>ω/2*sD2 x (sW a)+M*(sD2 x (sW a)*sTail x δ a)) (fun a=>by
       unfold sTail
       dsimp only
       split
       · rw [mul_one]
         exact (hall _ (s_W_mem hn a)).trans (le_add_of_nonneg_left (by positivity [s_D2_nonneg x (sW a)]))
       · rename_i h
         simp only [mul_zero,add_zero]
         exact hsmall _ (s_W_mem hn a) (le_of_not_gt h))
  rw [s_exp_add,s_exp_mul,s_exp_mul] at h2
  refine (mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg n)).trans ?_
  have h3:=mul_le_mul_of_nonneg_left (s_W_trace_le hn x hx) (show 0≤ω/2 by positivity)
  have h3':(n:ℝ)*(ω/2*sExp (sProb x) (fun a:sΩ d n=>sD2 x (sW a)))≤ω/2:=by
    refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)).trans_eq ?_
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have h4:=mul_le_mul_of_nonneg_left (s_tail_second_piece hn x hx δ hδ) hM
  nlinarith

theorem s_voronovskaya_from_taylor {d:ℕ}(f:sV d→ℝ)(D:sV d→sCLM d)(H:sV d→sHessType d)
    (M:ℝ)(hM:0≤M)(hall:∀ x∈sK d,∀ y∈sK d,|sRem f D H x y|≤M*sD2 x y)
    (hsmall:∀ ω>0,∃ δ>0,∀ x∈sK d,∀ y∈sK d,sDist x y≤δ→|sRem f D H x y|≤ω/2*sD2 x y):
    ∀ ε>0,∀ᶠ n:ℕ in atTop,∀ x∈sK d,|(n:ℝ)*(sB n f x-f x)-sLead H x|<ε:=by
  intro ε hε
  obtain ⟨δ,hδ,hS⟩:=hsmall ε hε
  have hl:Tendsto (fun n:ℕ=>(M*(3*(d:ℝ)^2)/δ^2)/(n:ℝ)) atTop (𝓝 0):=tendsto_const_div_atTop_nhds_zero_nat _
  have ht:∀ᶠ n:ℕ in atTop,(M*(3*(d:ℝ)^2)/δ^2)/(n:ℝ)<ε/2:=hl.eventually (gt_mem_nhds (by positivity))
  filter_upwards [ht,eventually_ge_atTop (1:ℕ)] with n h hn
  intro x hx
  have hb:=s_rem_bound (show 0<n by omega) x hx f D H δ ε M hδ hε.le hM (hS x hx) (hall x hx)
  have eq:M*(3*(d:ℝ)^2/((n:ℝ)*δ^2))=(M*(3*(d:ℝ)^2)/δ^2)/(n:ℝ):=by ring
  rw [eq] at hb
  linarith

theorem s_quadratic_exact {d n:ℕ}(hn:0<n)(x:sV d)(b:ℝ)(D:sCLM d)(H:sHessType d):
    (n:ℝ)*(sB n (fun y=>b+D y+(1/2:ℝ)*H y y) x-(b+D x+(1/2:ℝ)*H x x))=
          sLead (fun _=>H) x:=by
  rw [s_B_expectation]
  have he:∀ a:sΩ d n,b+D (sW a)+(1/2:ℝ)*H (sW a) (sW a)=
      b+D x+(1/2:ℝ)*H x x+D (sW a-x)+(1/2:ℝ)*(H x (sW a-x)+H (sW a-x) x)+(1/2:ℝ)*H (sW a-x) (sW a-x):=by
    intro a
    simp [map_sub,ContinuousLinearMap.sub_apply]
    ring
  simp_rw [he,s_exp_add,s_exp_mul,s_exp_const _ _ (s_prob_sum x),s_linear_center_zero hn,s_quadratic_center hn]
  have hlin1: sExp (sProb x) (fun a:sΩ d n=>H x (sW a-x))=0:=s_linear_center_zero hn x (H x)
  have hlin2: sExp (sProb x) (fun a:sΩ d n=>H (sW a-x) x)=0:=by
    let D':sCLM d:=(ContinuousLinearMap.apply ℝ ℝ x).comp H
    exact s_linear_center_zero hn x D'
  rw [s_exp_add,hlin1,hlin2]
  unfold sLead
  field_simp [Nat.cast_ne_zero.mpr hn.ne']
  ring

-- C² on an open neighborhood yields the requisite remainder uniformly on the closed simplex.
def sLine {d:ℕ}(x y:sV d)(t:ℝ):sV d:=x+t • (y-x)
theorem s_line_mem {d:ℕ}(x y:sV d)(hx:x∈sK d)(hy:y∈sK d)(t:ℝ)(ht:t∈Set.Icc (0:ℝ) 1):
    sLine x y t∈sK d:=by
  have he:sLine x y t=(1-t) • x+t • y:=by ext i;simp [sLine,Pi.smul_apply,smul_eq_mul];ring
  rw [he]
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hx.1 i)) (mul_nonneg ht.1 (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum]
    have h1:=mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2)
    have h2:=mul_le_mul_of_nonneg_left hy.2 ht.1
    linarith
theorem s_line_deriv {d:ℕ}(x y:sV d)(t:ℝ):HasDerivAt (sLine x y) (y-x) t:=by
  unfold sLine
  simpa using (((hasDerivAt_id t).smul_const (y-x)).const_add x)
theorem s_line_cont {d:ℕ}(x y:sV d):Continuous (sLine x y):=by unfold sLine;fun_prop
theorem s_line_norm {d:ℕ}(x y:sV d)(t:ℝ)(ht:t∈Set.Icc (0:ℝ) 1):
    ‖sLine x y t-x‖≤sDist x y:=by
  rw [sLine,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (s_norm_le_dist x y)

theorem s_taylor_point {d:ℕ}(f:sV d→ℝ)(U:Set (sV d))(hU:IsOpen U)(hK:sK d⊆U)(hf:ContDiffOn ℝ 2 f U)
    (x y:sV d)(hx:x∈sK d)(hy:y∈sK d):
    ∃ t∈Icc (0:ℝ) 1,f y-f x-fderiv ℝ f x (y-x)=(1/2:ℝ)*sHessian f (sLine x y t) (y-x) (y-x):=by
  let g:ℝ→ℝ:=f∘sLine x y
  let l:=sLine x y
  let h:=y-x
  have hmaps:MapsTo l (Icc (0:ℝ) 1) U:=fun t ht=>hK (s_line_mem x y hx hy t ht)
  have hderiv (t:ℝ)(ht:l t∈U):HasDerivAt g (fderiv ℝ f (l t) h) t:=by
    have H:ContDiffAt ℝ 2 f (l t):=hf.contDiffAt (hU.mem_nhds ht)
    exact (H.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (s_line_deriv x y t)
  have hfd:ContDiffOn ℝ 1 (fderiv ℝ f) U:=hf.fderiv_of_isOpen hU (by norm_num)
  have hsecond (t:ℝ)(ht:l t∈U):HasDerivAt (deriv g) (sHessian f (l t) h h) t:=by
    have H:ContDiffAt ℝ 1 (fderiv ℝ f) (l t):=hfd.contDiffAt (hU.mem_nhds ht)
    have a:= (H.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (s_line_deriv x y t)
    have b:=a.clm_apply (hasDerivAt_const t h)
    have ee:deriv g =ᶠ[𝓝 t] (fun u=>fderiv ℝ f (l u) h):=by
      have hn:l ⁻¹' U∈𝓝 t:=(hU.preimage (s_line_cont x y)).mem_nhds ht
      filter_upwards [hn] with u hu
      exact (hderiv u hu).deriv
    exact (by simpa [sHessian,h,map_sub,ContinuousLinearMap.sub_apply] using b.congr_of_eventuallyEq ee)
  have hcont:ContDiff ℝ 2 l:=contDiff_const.add (contDiff_id.smul_const h)
  have hg:ContDiffOn ℝ 2 g (Icc 0 1):=hf.comp hcont.contDiffOn hmaps
  obtain ⟨t,ht,he⟩:=taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) (by norm_num:(0:ℝ)<1) hg
  have ht':t∈Icc (0:ℝ) 1:=⟨ht.1.le,ht.2.le⟩
  have hi:iteratedDeriv 2 g t=sHessian f (l t) h h:=by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
    exact (hsecond t (hmaps ht')).deriv
  have hd0:derivWithin g (Icc 0 1) 0=fderiv ℝ f x h:=by
    have hd:=(hderiv 0 (hmaps (by norm_num))).hasDerivWithinAt (s:=Set.Icc (0:ℝ) 1)
    have he:=hd.derivWithin (uniqueDiffOn_Icc (by norm_num: (0:ℝ)<1) _ (by norm_num))
    simpa [l,sLine] using he
  rw [hi] at he
  have hpoly:taylorWithinEval g 1 (Icc 0 1) 0 1=f x+fderiv ℝ f x h:=by
    rw [show (1:ℕ)=0+1 by rfl,taylorWithinEval_succ,taylor_within_zero_eval,iteratedDerivWithin_one,hd0]
    simp [g,sLine]
  rw [hpoly] at he
  have h1:g 1=f y:=by simp [g,sLine,add_sub_cancel]
  rw [h1] at he
  refine ⟨t,ht',?_⟩
  norm_num at he
  change _= (1/2:ℝ)*sHessian f (l t) h h
  linarith

theorem s_hessian_bound {d:ℕ}(H:sHessType d)(v:sV d):|H v v|≤‖H‖*‖v‖^2:=by
  have h1:‖H v v‖≤‖H v‖*‖v‖:=(H v).le_opNorm v
  have h2:‖H v‖≤‖H‖*‖v‖:=H.le_opNorm v
  rw [←Real.norm_eq_abs]
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq (by ring))
theorem s_hessian_rem_point {d:ℕ}(f:sV d→ℝ)(U:Set (sV d))(hU:IsOpen U)(hK:sK d⊆U)(hf:ContDiffOn ℝ 2 f U)
    (x y:sV d)(hx:x∈sK d)(hy:y∈sK d):
    ∃ t∈Icc (0:ℝ) 1,
    |sRem f (fderiv ℝ f) (sHessian f) x y|≤(1/2:ℝ)*‖sHessian f (sLine x y t)-sHessian f x‖*sD2 x y:=by
  obtain ⟨t,ht,h⟩:=s_taylor_point f U hU hK hf x y hx hy
  refine ⟨t,ht,?_⟩
  unfold sRem
  rw [h]
  have he:(1/2:ℝ)*sHessian f (sLine x y t) (y-x) (y-x)-(1/2:ℝ)*sHessian f x (y-x) (y-x)=
    (1/2:ℝ)*(sHessian f (sLine x y t)-sHessian f x) (y-x) (y-x):=by simp [ContinuousLinearMap.sub_apply];ring
  rw [he,abs_mul,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]
  have hb:=s_hessian_bound (sHessian f (sLine x y t)-sHessian f x) (y-x)
  have hn:‖y-x‖^2≤sD2 x y:=by rw [←s_dist_sq];nlinarith [s_norm_le_dist x y,norm_nonneg (y-x),Real.sqrt_nonneg (sD2 x y)]
  have hc:=mul_le_mul_of_nonneg_left hn (norm_nonneg (sHessian f (sLine x y t)-sHessian f x))
  exact (mul_le_mul_of_nonneg_left (hb.trans hc) (by norm_num:0≤(1/2:ℝ))).trans_eq (by ring)

theorem s_hessian_cont {d:ℕ}(f:sV d→ℝ)(U:Set (sV d))(hU:IsOpen U)(hf:ContDiffOn ℝ 2 f U):
    ContinuousOn (sHessian f) U:=by
  unfold sHessian
  have h:ContDiffOn ℝ 1 (fderiv ℝ f) U:=hf.fderiv_of_isOpen hU (by norm_num)
  exact h.continuousOn_fderiv_of_isOpen hU (by norm_num)

theorem s_actual_taylor_conditions {d:ℕ}(f:sV d→ℝ)(U:Set (sV d))(hU:IsOpen U)(hK:sK d⊆U)(hf:ContDiffOn ℝ 2 f U):
    (∃ M≥0,∀ x∈sK d,∀ y∈sK d,|sRem f (fderiv ℝ f) (sHessian f) x y|≤M*sD2 x y) ∧
    (∀ ω>0,∃ δ>0,∀ x∈sK d,∀ y∈sK d,sDist x y≤δ→|sRem f (fderiv ℝ f) (sHessian f) x y|≤ω/2*sD2 x y):=by
  have hcont:ContinuousOn (sHessian f) (sK d):=(s_hessian_cont f U hU hf).mono hK
  have hnorm_cont:Continuous (fun H:sHessType d=>‖H‖):=continuous_norm (E:=sHessType d)
  have hnorm:ContinuousOn (fun x:sV d=>‖sHessian f x‖) (sK d):=hnorm_cont.comp_continuousOn' hcont
  obtain ⟨M,hM⟩:=((s_K_compact d).image_of_continuousOn hnorm).bddAbove
  have hMn:0≤M:=(norm_nonneg (sHessian f (0:sV d))).trans (hM ⟨0,s_K_zero d,rfl⟩)
  constructor
  · refine ⟨M,hMn,?_⟩
    intro x hx y hy
    obtain ⟨t,ht,hr⟩:=s_hessian_rem_point f U hU hK hf x y hx hy
    have hMx:‖sHessian f x‖≤M:=hM ⟨x,hx,rfl⟩
    have hMl:‖sHessian f (sLine x y t)‖≤M:=hM ⟨sLine x y t,s_line_mem x y hx hy t ht,rfl⟩
    have hnorm:‖sHessian f (sLine x y t)-sHessian f x‖≤2*M:=
      (norm_sub_le (sHessian f (sLine x y t)) (sHessian f x)).trans (by linarith)
    exact hr.trans (mul_le_mul_of_nonneg_right (by linarith) (s_D2_nonneg x y))
  · intro ω hω
    have hUcont:UniformContinuousOn (sHessian f) (sK d):=(s_K_compact d).uniformContinuousOn_of_continuous (f:=sHessian f) hcont
    obtain ⟨δ,hδ,hUC⟩:=(Metric.uniformContinuousOn_iff (f:=sHessian f) (s:=sK d)).mp hUcont ω hω
    refine ⟨δ/2,by positivity,?_⟩
    intro x hx y hy hxy
    obtain ⟨t,ht,hr⟩:=s_hessian_rem_point f U hU hK hf x y hx hy
    have hn:dist (sLine x y t) x<δ:=by rw [dist_eq_norm];exact (s_line_norm x y t ht).trans_lt (hxy.trans_lt (by linarith))
    have hc:‖sHessian f (sLine x y t)-sHessian f x‖≤ω:=by
      have hh:= (hUC _ (s_line_mem x y hx hy t ht) _ hx hn).le
      rw [dist_eq_norm (sHessian f (sLine x y t)) (sHessian f x)] at hh
      exact hh
    exact hr.trans (mul_le_mul_of_nonneg_right (by linarith) (s_D2_nonneg x y))

/-- Math Workspace anchor: h-d800bad907993751
开邻域 C² 真实 Hessian Taylor 首项，混合协方差、统一 Voronovskaya 根尺度及二次多项式精确。 -/
theorem s_voronovskaya {d:ℕ}(f:sV d→ℝ)(U:Set (sV d))(hU:IsOpen U)(hK:sK d⊆U)(hf:ContDiffOn ℝ 2 f U):
    ∀ ε>0,∀ᶠ n:ℕ in atTop,∀ x∈sK d,|(n:ℝ)*(sB n f x-f x)-sLead (sHessian f) x|<ε:=by
  obtain ⟨⟨M,hM,hall⟩,hsmall⟩:=s_actual_taylor_conditions f U hU hK hf
  exact s_voronovskaya_from_taylor f (fderiv ℝ f) (sHessian f) M hM hall hsmall

end
end MathLibrary.ApproximationTheory.SimplexBernstein
