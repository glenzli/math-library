import MathLibrary.ApproximationTheory.SimplexBernstein
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Factorial.BigOperators

namespace MathLibrary.ApproximationTheory.SimplexDerivative
open SimplexBernstein Set Filter MeasureTheory
open scoped Polynomial BigOperators Topology ENNReal
noncomputable section

abbrev dP (d:ℕ):=MvPolynomial (Fin d) ℝ
def dPlus {d:ℕ}(k:Fin (d+1)→ℕ)(j:Fin (d+1)):Fin (d+1)→ℕ:=fun i=>k i+if i=j then 1 else 0
def dPred {d:ℕ}(k:Fin (d+1)→ℕ)(j:Fin (d+1)):Fin (d+1)→ℕ:=fun i=>k i-if i=j then 1 else 0
def dPower {d:ℕ}(k:Fin (d+1)→ℕ):dP d:=∏ i,sPolyProb d i^k i
def dWeightP {d:ℕ}(k:Fin (d+1)→ℕ):dP d:=MvPolynomial.C (Nat.multinomial Finset.univ k:ℝ)*dPower k
def dPoly {d:ℕ}(n m:ℕ)(f:sV d→ℝ):dP d:=∑ k∈sCounts d m,MvPolynomial.C (f (sGrid n k))*dWeightP k
def dStep {d:ℕ}(n:ℕ)(i:Fin d):sV d:=(1/(n:ℝ)) • sBasis i
def dDelta {d:ℕ}(n:ℕ)(i:Fin d)(f:sV d→ℝ)(z:sV d):ℝ:=f (z+dStep n i)-f z

theorem d_plus_mem {d m:ℕ}(k:Fin (d+1)→ℕ)(hk:k∈sCounts d m)(j:Fin (d+1)):
    dPlus k j∈sCounts d (m+1):=by
  apply (s_counts_mem _).mpr
  unfold dPlus
  rw [Finset.sum_add_distrib,(s_counts_mem k).mp hk]
  simp

theorem d_plus_pos {d:ℕ}(k:Fin (d+1)→ℕ)(j:Fin (d+1)):0<dPlus k j j:=by simp [dPlus]
theorem d_pred_plus {d:ℕ}(k:Fin (d+1)→ℕ)(j:Fin (d+1)):dPred (dPlus k j) j=k:=by
  ext i;by_cases h:i=j <;> simp [dPlus,dPred,h]
theorem d_plus_pred {d:ℕ}(k:Fin (d+1)→ℕ)(j:Fin (d+1))(hj:0<k j):dPlus (dPred k j) j=k:=by
  ext i;by_cases h:i=j
  · subst i;simp [dPlus,dPred];omega
  · simp [dPlus,dPred,h]
theorem d_pred_mem {d m:ℕ}(k:Fin (d+1)→ℕ)(hk:k∈sCounts d (m+1))(j:Fin (d+1))(hj:0<k j):
    dPred k j∈sCounts d m:=by
  have he:=d_plus_pred k j hj
  have hs:(∑ i,dPlus (dPred k j) j i)=m+1:=by rw [he];exact (s_counts_mem k).mp hk
  unfold dPlus at hs
  rw [Finset.sum_add_distrib] at hs
  simp at hs
  exact (s_counts_mem _).mpr (by omega)

theorem d_grid_plus_zero {d:ℕ}(n:ℕ)(k:Fin (d+1)→ℕ):sGrid n (dPlus k 0)=sGrid n k:=by
  ext i;simp [sGrid,dPlus]
theorem d_grid_plus_succ {d:ℕ}(n:ℕ)(k:Fin (d+1)→ℕ)(i:Fin d):
    sGrid n (dPlus k i.succ)=sGrid n k+dStep n i:=by
  ext j
  by_cases h:j=i
  · subst j;simp [sGrid,dPlus,dStep,sBasis,Pi.smul_apply,smul_eq_mul,Nat.cast_add,add_div]
  · simp [sGrid,dPlus,dStep,sBasis,h]

theorem d_multinomial_shift {d m:ℕ}(k:Fin (d+1)→ℕ)(hk:k∈sCounts d m)(j:Fin (d+1)):
    ((dPlus k j j:ℕ):ℝ)*(Nat.multinomial Finset.univ (dPlus k j):ℝ)=(m+1:ℕ)*(Nat.multinomial Finset.univ k:ℝ):=by
  have hp:=d_plus_mem k hk j
  rw [s_coeff_factorial _ hp,s_coeff_factorial _ hk]
  have hprod:(∏ i:Fin (d+1),((dPlus k j i).factorial:ℝ))=
      ((k j:ℝ)+1)*(∏ i:Fin (d+1),((k i).factorial:ℝ)):=by
    rw [←Finset.prod_erase_mul Finset.univ (fun i=>((dPlus k j i).factorial:ℝ)) (Finset.mem_univ j),
      ←Finset.prod_erase_mul Finset.univ (fun i=>((k i).factorial:ℝ)) (Finset.mem_univ j)]
    have he:(∏ i∈Finset.univ.erase j,((dPlus k j i).factorial:ℝ))=∏ i∈Finset.univ.erase j,((k i).factorial:ℝ):=by
      apply Finset.prod_congr rfl
      intro i hi
      simp [dPlus,(Finset.mem_erase.mp hi).1]
    rw [he]
    simp [dPlus,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add]
    ring
  push_cast
  rw [hprod]
  simp [dPlus,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add]
  have hpos:0<(∏ i:Fin (d+1),((k i).factorial:ℝ)):=Finset.prod_pos (fun i _=>by positivity)
  field_simp

-- Explicit product differentiation, no division by barycentric variables.
theorem d_pderiv_prod {d:ℕ}{ι:Type*}[DecidableEq ι](i:Fin d)(t:Finset ι)(g:ι→dP d):
    MvPolynomial.pderiv i (∏ j∈t,g j)=∑ j∈t,MvPolynomial.pderiv i (g j)*∏ k∈t.erase j,g k:=by
  induction t using Finset.induction_on with
  | empty=>simp
  | insert j t hj ih=>
    rw [Finset.prod_insert hj,MvPolynomial.pderiv_mul,ih,Finset.sum_insert hj,Finset.erase_insert hj]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hne:k≠j:=ne_of_mem_of_not_mem hk hj
    rw [Finset.erase_insert_of_ne hne.symm,Finset.prod_insert (by simp [hj])]
    ring

theorem d_polyprob_deriv {d:ℕ}(i:Fin d)(j:Fin (d+1)):
    MvPolynomial.pderiv i (sPolyProb d j)=
      (if j=i.succ then 1 else 0)-(if j=0 then 1 else 0):=by
  cases j using Fin.cases with
  | zero=>
    simp [sPolyProb,map_sub,map_sum,MvPolynomial.pderiv_X,show (0:Fin (d+1))≠i.succ from Fin.succ_ne_zero i |>.symm]
  | succ j=>
    by_cases h:j=i <;> simp [sPolyProb,MvPolynomial.pderiv_X,h,Ne.symm]

theorem d_power_pred {d:ℕ}(k:Fin (d+1)→ℕ)(j:Fin (d+1)):
    dPower (dPred k j)=(sPolyProb d j)^(k j-1)*∏ i∈Finset.univ.erase j,(sPolyProb d i)^(k i):=by
  unfold dPower
  rw [←Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j),mul_comm]
  congr 1
  · simp [dPred]
  · apply Finset.prod_congr rfl
    intro i hi
    simp [dPred,(Finset.mem_erase.mp hi).1]

theorem d_power_deriv {d:ℕ}(i:Fin d)(k:Fin (d+1)→ℕ):
    MvPolynomial.pderiv i (dPower k)= (k i.succ:dP d)*dPower (dPred k i.succ)-(k 0:dP d)*dPower (dPred k 0):=by
  change MvPolynomial.pderiv i (∏ j,sPolyProb d j^k j)=_
  rw [d_pderiv_prod]
  simp_rw [MvPolynomial.pderiv_pow,d_polyprob_deriv]
  have he (j:Fin (d+1)):
      (k j:dP d)*sPolyProb d j^(k j-1)*((if j=i.succ then 1 else 0)-(if j=0 then 1 else 0))*
       ∏ k'∈Finset.univ.erase j,sPolyProb d k'^k k'=
      (if j=i.succ then (k j:dP d)*dPower (dPred k j) else 0)-
      (if j=0 then (k j:dP d)*dPower (dPred k j) else 0):=by
    rw [d_power_pred]
    by_cases h:j=i.succ <;> by_cases h0:j=0 <;> simp [h,h0,show (0:Fin (d+1))≠i.succ from (Fin.succ_ne_zero i).symm] <;> ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_ite_eq']
  simp

theorem d_weight_deriv {d:ℕ}(i:Fin d)(k:Fin (d+1)→ℕ):
    MvPolynomial.pderiv i (dWeightP k)=
      MvPolynomial.C ((k i.succ:ℝ)*(Nat.multinomial Finset.univ k:ℝ))*dPower (dPred k i.succ)-
      MvPolynomial.C ((k 0:ℝ)*(Nat.multinomial Finset.univ k:ℝ))*dPower (dPred k 0):=by
  unfold dWeightP
  rw [MvPolynomial.pderiv_C_mul,d_power_deriv]
  simp only [map_mul,←map_natCast (MvPolynomial.C : ℝ →+* dP d)]
  ring

-- Finite reindexing with a coordinate increased by 1, including zero-weight terms.
theorem d_reindex {d m:ℕ}(j:Fin (d+1))(g:(Fin (d+1)→ℕ)→dP d):
    (∑ k∈sCounts d (m+1),MvPolynomial.C ((k j:ℝ)*(Nat.multinomial Finset.univ k:ℝ))*g k)=
      ∑ l∈sCounts d m,MvPolynomial.C ((m+1:ℕ)*(Nat.multinomial Finset.univ l:ℝ))*g (dPlus l j):=by
  calc _=∑ k∈(sCounts d (m+1)).filter (fun k=>0<k j),MvPolynomial.C ((k j:ℝ)*(Nat.multinomial Finset.univ k:ℝ))*g k:=by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases h:0<k j
        · simp [h]
        · have hz:k j=0:=by omega
          simp [hz]
       _=_:=by
         symm
         refine Finset.sum_bij (fun l _=>dPlus l j) ?_ ?_ ?_ ?_
         · intro l hl
           exact Finset.mem_filter.mpr ⟨d_plus_mem l hl j,d_plus_pos l j⟩
         · intro l _ l' _ he
           have h:=congrArg (fun k=>dPred k j) he
           simpa only [d_pred_plus] using h
         · intro k hk
           obtain ⟨hk,hpos⟩:=Finset.mem_filter.mp hk
           exact ⟨dPred k j,d_pred_mem k hk j hpos,d_plus_pred k j hpos⟩
         · intro l hl
           rw [d_multinomial_shift l hl j]

theorem dPoly_eq {d:ℕ}(n:ℕ)(f:sV d→ℝ):dPoly n n f=sPoly n f:=by
  unfold dPoly dWeightP dPower sPoly
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul]
  ring

theorem d_poly_eval {d:ℕ}(n m:ℕ)(f:sV d→ℝ)(x:sV d):
    MvPolynomial.eval x (dPoly n m f)=∑ k∈sCounts d m,sWeight (sProb x) k*f (sGrid n k):=by
  simp [dPoly,dWeightP,dPower,map_sum,map_mul,map_prod,map_pow,s_poly_prob_eval,MvPolynomial.eval_C,sWeight,mul_comm,mul_left_comm]

/-- Math Workspace anchor: h-80a1ab9011a0ca9d
重心指数多项式求导、增减索引双射，精确多项系数乘法恒等与边界合法。 -/
theorem d_pderiv_poly {d:ℕ}(n m:ℕ)(f:sV d→ℝ)(i:Fin d):
    MvPolynomial.pderiv i (dPoly n (m+1) f)=(m+1:dP d)*dPoly n m (dDelta n i f):=by
  unfold dPoly
  simp only [map_sum,MvPolynomial.pderiv_C_mul,d_weight_deriv,mul_sub,Finset.sum_sub_distrib]
  have h (j:Fin (d+1)):
      (∑ k∈sCounts d (m+1),MvPolynomial.C (f (sGrid n k))*(MvPolynomial.C ((k j:ℝ)*(Nat.multinomial Finset.univ k:ℝ))*dPower (dPred k j)))=
      ∑ l∈sCounts d m,MvPolynomial.C ((m+1:ℕ)*(Nat.multinomial Finset.univ l:ℝ))*
        (MvPolynomial.C (f (sGrid n (dPlus l j)))*dPower l):=by
    calc _=∑ k∈sCounts d (m+1),MvPolynomial.C ((k j:ℝ)*(Nat.multinomial Finset.univ k:ℝ))*(MvPolynomial.C (f (sGrid n k))*dPower (dPred k j)):=by
            apply Finset.sum_congr rfl
            intro k _;ring
         _=_:=by rw [d_reindex];simp_rw [d_pred_plus]
  rw [h i.succ,h 0,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [d_grid_plus_succ,d_grid_plus_zero]
  unfold dDelta dWeightP
  simp only [map_sub,map_mul,map_natCast,Nat.cast_add,Nat.cast_one,map_add,map_one]
  ring

theorem d_first_formula {d n:ℕ}(hn:0<n)(f:sV d→ℝ)(i:Fin d)(x:sV d):
    MvPolynomial.eval x (MvPolynomial.pderiv i (sPoly n f))=(n:ℝ)*∑ l∈sCounts d (n-1),
      sWeight (sProb x) l*(f (sGrid n l+dStep n i)-f (sGrid n l)):=by
  have h:=d_pderiv_poly n (n-1) f i
  rw [Nat.sub_add_cancel (by omega:1≤n)] at h
  rw [←dPoly_eq,h,map_mul,map_add,map_natCast,map_one,d_poly_eval]
  rw [←Nat.cast_succ,show (n-1).succ=n by omega]
  rfl

-- Actual analytic coordinate derivative agrees with the polynomial pderiv, including boundary.
def dCoord {d:ℕ}(i:Fin d)(f:sV d→ℝ)(x:sV d):ℝ:=fderiv ℝ f x (sBasis i)

theorem d_eval_contdiff {d:ℕ}(p:dP d)(r:ℕ):ContDiff ℝ r (fun x:sV d=>MvPolynomial.eval x p):=by
  induction p using MvPolynomial.induction_on with
  | C a=>simpa using (contDiff_const : ContDiff ℝ r (fun _:sV d=>a))
  | add p q hp hq=>simpa only [map_add] using hp.add hq
  | mul_X p i hp=>simpa using hp.mul (contDiff_apply ℝ ℝ i)
theorem d_poly_line_deriv {d:ℕ}(p:dP d)(i:Fin d)(x:sV d):
    HasDerivAt (fun t:ℝ=>MvPolynomial.eval (x+t • sBasis i) p)
      (MvPolynomial.eval x (MvPolynomial.pderiv i p)) 0:=by
  induction p using MvPolynomial.induction_on with
  | C a=>simpa using (hasDerivAt_const (0:ℝ) a)
  | add p q hp hq=>simpa only [map_add] using hp.add hq
  | mul_X p j hp=>
    have hj:HasDerivAt (fun t:ℝ=>(x+t • sBasis i) j) (sBasis i j) 0:=by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (sBasis i j)).const_add (x j)
    have h:=hp.mul hj
    by_cases he:i=j
    · subst j
      simpa [MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,sBasis,add_comm,mul_comm] using h
    · simpa [MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,sBasis,he,Ne.symm he,add_comm,mul_comm] using h

theorem d_coord_poly {d:ℕ}(p:dP d)(i:Fin d)(x:sV d):
    dCoord i (fun y=>MvPolynomial.eval y p) x=MvPolynomial.eval x (MvPolynomial.pderiv i p):=by
  let f:sV d→ℝ:=fun y=>MvPolynomial.eval y p
  have hF:HasFDerivAt f (fderiv ℝ f x) x:=((d_eval_contdiff p 1).differentiable (by norm_num) x).hasFDerivAt
  have hl:HasDerivAt (fun t:ℝ=>x+t • sBasis i) (sBasis i) 0:=by simpa using ((hasDerivAt_id (0:ℝ)).smul_const (sBasis i)).const_add x
  have hF' : HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ) • sBasis i):=by simpa using hF
  have h:=hF'.comp_hasDerivAt 0 hl
  exact h.unique (d_poly_line_deriv p i x)

/-- Math Workspace anchor: h-6830593992428784
真实一阶坐标导数的重标有限差分公式、边界无除坐标，坐标保单调。 -/
theorem d_first_actual {d n:ℕ}(hn:0<n)(f:sV d→ℝ)(i:Fin d)(x:sV d):
    dCoord i (sB n f) x=(n:ℝ)*∑ l∈sCounts d (n-1),sWeight (sProb x) l*dDelta n i f (sGrid n l):=by
  have he:sB n f=(fun x=>MvPolynomial.eval x (sPoly n f)):=funext (fun x=>(s_poly_eval n f x).symm)
  rw [he,d_coord_poly]
  exact d_first_formula hn f i x

-- Boundary nodes and coordinate monotonicity are genuine geometric statements.
theorem d_grid_node_shift {d n m:ℕ}(hn:0<n)(hm:m+1≤n)(k:Fin (d+1)→ℕ)(hk:k∈sCounts d m)(i:Fin d):
    sGrid n k∈sK d ∧ sGrid n k+dStep n i∈sK d:=by
  have hb:∀ l:Fin (d+1)→ℕ,(∑ j,l j)≤n→sGrid n l∈sK d:=by
    intro l hl
    rw [Fin.sum_univ_succ] at hl
    constructor
    · intro j;unfold sGrid;positivity
    · unfold sGrid
      rw [←Finset.sum_div,←Nat.cast_sum]
      exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast (show (∑ j:Fin d,l j.succ)≤n by omega))
  refine ⟨hb k (by rw [(s_counts_mem k).mp hk];omega),?_⟩
  rw [←d_grid_plus_succ]
  exact hb _ (by rw [(s_counts_mem _).mp (d_plus_mem k hk i.succ)];exact hm)
theorem d_monotone_coord {d n:ℕ}(hn:0<n)(f:sV d→ℝ)(i:Fin d)(x:sV d)(hx:x∈sK d)
    (hf:∀ z∈sK d,∀ t:ℝ,0≤t→z+t • sBasis i∈sK d→f z≤f (z+t • sBasis i)):
    0≤dCoord i (sB n f) x:=by
  rw [d_first_actual hn]
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro l hl
  obtain ⟨h1,h2⟩:=d_grid_node_shift hn (by omega : n-1+1≤n) l hl i
  exact mul_nonneg (s_weight_nonneg _ (s_prob_nonneg x hx) _) (sub_nonneg.mpr (hf _ h1 _ (by positivity) h2))

def dPD {d:ℕ}(dirs:List (Fin d))(p:dP d):dP d:=
  match dirs with
  | []=>p
  | i::is=>MvPolynomial.pderiv i (dPD is p)
def dFD {d:ℕ}(n:ℕ)(dirs:List (Fin d))(f:sV d→ℝ):sV d→ℝ:=
  match dirs with
  | []=>f
  | i::is=>dDelta n i (dFD n is f)
def dCD {d:ℕ}(dirs:List (Fin d))(f:sV d→ℝ):sV d→ℝ:=
  match dirs with
  | []=>f
  | i::is=>dCoord i (dCD is f)
def dShift {d:ℕ}(n:ℕ)(dirs:List (Fin d))(t:Fin dirs.length→ℝ):sV d:=
  ∑ j:Fin dirs.length,(t j/(n:ℝ)) • sBasis (dirs.get j)

theorem d_iter_poly {d:ℕ}(n m:ℕ)(dirs:List (Fin d))(hm:dirs.length≤m)(f:sV d→ℝ):
    dPD dirs (dPoly n m f)=(m.descFactorial dirs.length:dP d)*dPoly n (m-dirs.length) (dFD n dirs f):=by
  induction dirs with
  | nil=>simp [dPD,dFD]
  | cons i is ih=>
    have hlen:is.length≤m:=by simpa using (show is.length≤m by simp at hm;omega)
    simp only [dPD,dFD,List.length_cons]
    rw [ih hlen]
    have he:m-is.length=(m-(is.length+1))+1:=by simp at hm;omega
    rw [←map_natCast (MvPolynomial.C : ℝ →+* dP d),MvPolynomial.pderiv_C_mul,he,d_pderiv_poly]
    simp only [map_natCast,Nat.descFactorial_succ,Nat.cast_mul]
    have hcast:((m-(is.length+1):ℕ):dP d)+1=(m-is.length:ℕ):=by
      exact_mod_cast (show m-(is.length+1)+1=m-is.length by omega)
    rw [hcast]
    ring

theorem d_iter_coord_poly {d:ℕ}(dirs:List (Fin d))(p:dP d):
    dCD dirs (fun x=>MvPolynomial.eval x p)=fun x=>MvPolynomial.eval x (dPD dirs p):=by
  induction dirs with
  | nil=>rfl
  | cons i is ih=>
    simp only [dCD,dPD,ih]
    ext x
    exact d_coord_poly _ _ _

/-- Math Workspace anchor: h-63c783930925fce5
任意方向列表（对应多指标）的真实高阶导数、固定步长下降阶乘、全部节点与坐标纯二阶符号。 -/
theorem d_high_formula {d n:ℕ}(dirs:List (Fin d))(hn:dirs.length≤n)(f:sV d→ℝ)(x:sV d):
    dCD dirs (sB n f) x=(n.descFactorial dirs.length:ℝ)*∑ l∈sCounts d (n-dirs.length),
      sWeight (sProb x) l*dFD n dirs f (sGrid n l):=by
  have he:sB n f=(fun x=>MvPolynomial.eval x (sPoly n f)):=funext (fun x=>(s_poly_eval n f x).symm)
  rw [he,d_iter_coord_poly,←dPoly_eq,d_iter_poly n n dirs hn]
  simp only [map_mul,map_natCast,d_poly_eval]
theorem d_second_diff {d:ℕ}(n:ℕ)(i j:Fin d)(f:sV d→ℝ)(z:sV d):
    dFD n [i,j] f z=f (z+dStep n i+dStep n j)-f (z+dStep n i)-f (z+dStep n j)+f z:=by
  simp [dFD,dDelta]
  ring
/-- Math Workspace anchor: h-a6c2ad55d5db6f2c
二阶混合差分精确式（方向可重合）和四个节点真实在单纯形。 -/
theorem d_second_formula {d n:ℕ}(hn:2≤n)(f:sV d→ℝ)(i j:Fin d)(x:sV d):
    dCoord i (dCoord j (sB n f)) x=(n:ℝ)*((n:ℝ)-1)*
      ∑ l∈sCounts d (n-2),sWeight (sProb x) l*
      (f (sGrid n l+dStep n i+dStep n j)-f (sGrid n l+dStep n i)-f (sGrid n l+dStep n j)+f (sGrid n l)):=by
  have h:=d_high_formula (n:=n) [i,j] (by simpa) f x
  simp only [dCD,List.length_cons,List.length_nil,zero_add] at h
  simp_rw [d_second_diff] at h
  rw [Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,Nat.cast_sub (by omega:1≤n),Nat.cast_one] at h
  convert h using 1; ring

theorem d_basis_nonneg {d:ℕ}(i j:Fin d):0≤sBasis i j:=by unfold sBasis;split <;> norm_num
theorem d_basis_sum {d:ℕ}(i:Fin d):∑ j,sBasis i j=1:=by simp [sBasis]

theorem d_shift_cons {d:ℕ}(n:ℕ)(i:Fin d)(is:List (Fin d))(t:ℝ)(u:Fin is.length→ℝ):
    dShift n (i::is) (Fin.cons t u)=(t/(n:ℝ)) • sBasis i+dShift n is u:=by
  unfold dShift
  change (∑ j:Fin (is.length+1),((Fin.cons t u : Fin (is.length+1)→ℝ) j/(n:ℝ)) • sBasis ((i::is).get j))=_
  rw [Fin.sum_univ_succ]
  simp
theorem d_shift_nonneg {d:ℕ}(n:ℕ)(dirs:List (Fin d))(t:Fin dirs.length→ℝ)
    (ht:∀ j,0≤t j)(i:Fin d):0≤dShift n dirs t i:=by
  simp only [dShift,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_nonneg (fun j _=>mul_nonneg (div_nonneg (ht j) (Nat.cast_nonneg _)) (d_basis_nonneg _ _))
theorem d_shift_sum {d:ℕ}(n:ℕ)(dirs:List (Fin d))(t:Fin dirs.length→ℝ):
    (∑ i,dShift n dirs t i)=∑ j,t j/(n:ℝ):=by
  simp only [dShift,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.mul_sum,d_basis_sum,mul_one]
theorem d_grid_shift_mem {d n r:ℕ}(hn:0<n)(hr:r≤n)(k:Fin (d+1)→ℕ)(hk:k∈sCounts d (n-r))
    (dirs:List (Fin d))(hd:dirs.length≤r)(t:Fin dirs.length→ℝ)(ht:∀ j,t j∈Set.Icc (0:ℝ) 1):
    sGrid n k+dShift n dirs t∈sK d:=by
  have hcount:∑ i:Fin d,k i.succ≤n-r:=by
    have h:∑ i,k i=n-r:=(s_counts_mem k).mp hk
    rw [Fin.sum_univ_succ] at h
    omega
  constructor
  · intro i
    exact add_nonneg (by unfold sGrid;positivity) (d_shift_nonneg n dirs t (fun j=>(ht j).1) i)
  · simp only [Pi.add_apply,Finset.sum_add_distrib,d_shift_sum,sGrid,←Finset.sum_div]
    rw [←Nat.cast_sum]
    have ht' : (∑ j,t j)≤r:=by
      calc _≤∑ _j:Fin dirs.length,(1:ℝ):=Finset.sum_le_sum (fun j _=>(ht j).2)
           _≤(r:ℝ):=by simpa using (show (dirs.length:ℝ)≤r by exact_mod_cast hd)
    rw [←add_div]
    apply (div_le_one (Nat.cast_pos.mpr hn)).mpr
    have hc:((∑ i:Fin d,k i.succ):ℝ)≤((n-r:ℕ):ℝ):=by exact_mod_cast hcount
    rw [Nat.cast_sub hr] at hc
    push_cast
    linarith only [hc,ht']

theorem d_second_nodes {d n:ℕ}(hn:2≤n)(k:Fin (d+1)→ℕ)(hk:k∈sCounts d (n-2))(i j:Fin d):
    sGrid n k∈sK d ∧ sGrid n k+dStep n i∈sK d ∧
    sGrid n k+dStep n j∈sK d ∧ sGrid n k+dStep n i+dStep n j∈sK d:=by
  have H:=d_grid_shift_mem (show 0<n by omega) hn k hk [i,j] (by simp)
  have h (a b:ℝ)(ha:a∈Set.Icc (0:ℝ) 1)(hb:b∈Set.Icc (0:ℝ) 1):
      sGrid n k+a • dStep n i+b • dStep n j∈sK d:=by
    convert H ![a,b] (fun q=>by fin_cases q <;> simpa) using 1
    have hh:=d_shift_cons n i [j] a (Fin.cons b (fun q:Fin 0=>q.elim0))
    have hh2:=d_shift_cons n j [] b (fun q:Fin 0=>q.elim0)
    change sGrid n k+a • dStep n i+b • dStep n j=sGrid n k+dShift n (i::[j]) (Fin.cons a (Fin.cons b (fun q:Fin 0=>q.elim0)))
    rw [hh,hh2]
    simp [dShift,dStep,smul_smul,div_eq_mul_inv,add_assoc]
  exact ⟨by simpa using h 0 0 (by norm_num) (by norm_num),
    by simpa using h 1 0 (by norm_num) (by norm_num),
    by simpa using h 0 1 (by norm_num) (by norm_num),
    by simpa using h 1 1 (by norm_num) (by norm_num)⟩
theorem d_coord_second_nonneg {d n:ℕ}(hn:2≤n)(f:sV d→ℝ)(i:Fin d)(x:sV d)(hx:x∈sK d)
    (hf:∀ z∈sK d,z+dStep n i∈sK d→z+dStep n i+dStep n i∈sK d→
       0≤f (z+dStep n i+dStep n i)-2*f (z+dStep n i)+f z):
    0≤dCoord i (dCoord i (sB n f)) x:=by
  rw [d_second_formula hn]
  have hN:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  apply mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hN))
  apply Finset.sum_nonneg
  intro k hk
  obtain ⟨h1,h2,h3,h4⟩:=d_second_nodes hn k hk i i
  apply mul_nonneg (s_weight_nonneg _ (s_prob_nonneg x hx) _)
  linarith [hf _ h1 h2 h4]

-- Shape counterexample based on the actual weighted sample formula.
def dAbsDiff (x:sV 2):ℝ:=|x 0-x 1|
theorem d_source_convex:ConvexOn ℝ (sK 2) dAbsDiff:=by
  constructor
  · intro x hx y hy a b ha hb hab
    constructor
    · intro i;exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]
  · intro x hx y hy a b ha hb hab
    unfold dAbsDiff
    change |a*x 0+b*y 0-(a*x 1+b*y 1)|≤a*|x 0-x 1|+b*|y 0-y 1|
    rw [show a*x 0+b*y 0-(a*x 1+b*y 1)=a*(x 0-x 1)+b*(y 0-y 1) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb])

theorem d_counts_two :
    sCounts 2 2 = {![2,0,0],![1,1,0],![1,0,1],![0,2,0],![0,1,1],![0,0,2]}:=by
  ext k
  rw [s_counts_mem,Fin.sum_univ_three]
  constructor
  · intro h
    have h1:k 0≤2:=by omega
    have h2:k 1≤2:=by omega
    have h3:k 2≤2:=by omega
    have he (a b c:ℕ)(h0:k 0=a)(h1:k 1=b)(h2:k 2=c):k=![a,b,c]:=by
      ext i
      fin_cases i <;> simp [h0,h1,h2]
    interval_cases h0:k 0 <;> interval_cases h1:k 1 <;> interval_cases h2:k 2 <;>
      first | omega | (rw [he _ _ _ rfl rfl rfl];simp)
  · intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h|h|h|h <;> rw [h] <;> decide

theorem d_absdiff_eval (x:sV 2):sB 2 dAbsDiff x=x 0+x 1-2*x 0*x 1:=by
  rw [sB,d_counts_two]
  have hn:∀ a b c:ℕ,Nat.multinomial Finset.univ (![a,b,c]:Fin 3→ℕ)=(a+b+c).factorial/(a.factorial*b.factorial*c.factorial):=Nat.multinomial_univ_three
  simp [sWeight,sProb,sGrid,dAbsDiff,Fin.prod_univ_three,Fin.sum_univ_two,hn,Finset.sum_insert,Finset.sum_singleton]
  have h2 : (Fin.cons (1-(x 0+x 1)) x : Fin 3→ℝ) (2:Fin 3)=x 1:=rfl
  rw [h2]
  ring
theorem d_counter_hessian (x:sV 2)(i j:Fin 2):
    dCoord i (dCoord j (sB 2 dAbsDiff)) x=(if i=j then 0 else -2):=by
  let p:dP 2:=MvPolynomial.X 0+MvPolynomial.X 1-2*MvPolynomial.X 0*MvPolynomial.X 1
  have he:sB 2 dAbsDiff=(fun x=>MvPolynomial.eval x p):=by
    ext x
    rw [d_absdiff_eval]
    simp [p]
  rw [he]
  have h:(dCoord j (fun x:sV 2=>MvPolynomial.eval x p))=fun x=>MvPolynomial.eval x (MvPolynomial.pderiv j p):=funext (d_coord_poly p j)
  rw [h,d_coord_poly]
  have hc (i:Fin 2):MvPolynomial.pderiv i (2:dP 2)=0:=by
    rw [show (2:dP 2)=MvPolynomial.C (2:ℝ) by rw [map_ofNat]]; exact MvPolynomial.pderiv_C
  fin_cases i <;> fin_cases j <;> simp [p,MvPolynomial.pderiv_X,eq_comm,hc]

/-- Math Workspace anchor: h-08061c0bcf24b8bb
实际六节点精确多项式 x+y−2xy，端点与中点 3/8>1/4。 -/
theorem d_counter_midpoint:
    let a:sV 2:=0
    let b:sV 2:=fun _=>1/2
    a∈sK 2 ∧ b∈sK 2 ∧
      sB 2 dAbsDiff ((1/2:ℝ) • a+(1/2:ℝ) • b)=3/8 ∧
      (1/2:ℝ)*sB 2 dAbsDiff a+(1/2:ℝ)*sB 2 dAbsDiff b=1/4:=by
  refine ⟨s_K_zero _,?_,?_,?_⟩
  · norm_num [sK,Fin.sum_univ_two]
  · rw [d_absdiff_eval]
    norm_num [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  · rw [d_absdiff_eval,d_absdiff_eval]
    norm_num
/-- Math Workspace anchor: h-c86fb76e9792901e
真实联合凸绝对线性函数的二次 Bernstein 多项式不联合凸，Hessian 对角零和混合负。 -/
theorem d_not_joint_convex:¬ConvexOn ℝ (sK 2) (sB 2 dAbsDiff):=by
  intro h
  obtain ⟨ha,hb,hm,he⟩:=d_counter_midpoint
  have H:=h.2 (x:=(0:sV 2)) (y:=(fun _=>1/2)) ha hb (by norm_num:0≤(1/2:ℝ)) (by norm_num:0≤(1/2:ℝ)) (by norm_num)
  change sB 2 dAbsDiff ((1/2:ℝ) • (0:sV 2)+(1/2:ℝ) • (fun _:Fin 2=>(1/2:ℝ)))≤_ at H
  rw [hm] at H
  change (3/8:ℝ)≤(1/2:ℝ)*sB 2 dAbsDiff 0+(1/2:ℝ)*sB 2 dAbsDiff (fun _=>1/2) at H
  rw [he] at H
  norm_num at H

-- Quadratic forms remain jointly convex for symmetric positive semidefinite A.
def dQuad {d:ℕ}(A:Matrix (Fin d) (Fin d) ℝ)(b:sV d)(c:ℝ)(x:sV d):ℝ:=
  (∑ i:Fin d,∑ j:Fin d,A i j*x i*x j)+(∑ i,b i*x i)+c
def dPSD {d:ℕ}(A:Matrix (Fin d) (Fin d) ℝ):Prop:=
  (∀ i j,A i j=A j i) ∧ ∀ v:sV d,0≤∑ i:Fin d,∑ j:Fin d,A i j*v i*v j
theorem d_quad_eval {d n:ℕ}(hn:0<n)(A:Matrix (Fin d) (Fin d) ℝ)(b:sV d)(c:ℝ)(x:sV d):
    sB n (dQuad A b c) x=
     (1-1/(n:ℝ))*(∑ i:Fin d,∑ j:Fin d,A i j*x i*x j)+
      (∑ i,(b i+A i i/(n:ℝ))*x i)+c:=by
  rw [s_B_expectation]
  unfold dQuad
  simp_rw [s_exp_add,s_exp_sum,mul_assoc,s_exp_mul,s_exp_const _ _ (s_prob_sum x),s_W_mean hn]
  have h (i j:Fin d):sExp (n:=n) (sProb x) (fun a=>sW a i*sW a j)=x i*x j+sCov x i j/n:=by
    simpa only [s_B_expectation] using s_W_product hn x i j
  simp_rw [h,sCov]
  have he (i j:Fin d):A i j*(x i*x j+((if i=j then x i else 0)-x i*x j)/↑n)=
      (1-1/(n:ℝ))*(A i j*x i*x j)+(if i=j then A i i*x i/↑n else 0):=by
    by_cases hij:i=j
    · subst j; simp;ring
    · simp [hij];ring
  simp only [he,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq,Finset.mem_univ,if_true,mul_assoc]
  congr 1
  rw [add_assoc,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem d_quadratic_convex {d:ℕ}(A:Matrix (Fin d) (Fin d) ℝ)(b:sV d)(c:ℝ)(hA:dPSD A):
    ConvexOn ℝ (Set.univ:Set (sV d)) (dQuad A b c):=by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b' ha hb hab
  have hquad:=hA.2 (x-y)
  have he (i j:Fin d):a*(A i j*x i*x j)+b'*(A i j*y i*y j)-
      A i j*(a*x i+b'*y i)*(a*x j+b'*y j)=a*b'*(A i j*(x i-y i)*(x j-y j)):=by
    rw [show b'=1-a by linarith]
    ring
  have hq:(a*(∑ i:Fin d,∑ j:Fin d,A i j*x i*x j)+b'*(∑ i:Fin d,∑ j:Fin d,A i j*y i*y j))-
      (∑ i:Fin d,∑ j:Fin d,A i j*(a*x i+b'*y i)*(a*x j+b'*y j))=
      a*b'*(∑ i:Fin d,∑ j:Fin d,A i j*(x i-y i)*(x j-y j)):=by
    simp_rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,he]
  have hl:a*(∑ i,b i*x i)+b'*(∑ i,b i*y i)=(∑ i,b i*(a*x i+b'*y i)):=by
    simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hn:=mul_nonneg (mul_nonneg ha hb) hquad
  change dQuad A b c (a • x+b' • y)≤a*dQuad A b c x+b'*dQuad A b c y
  unfold dQuad
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [Pi.sub_apply] at hn
  linarith only [hq,hl,hn,show a*c+b'*c=c by rw [←add_mul,hab,one_mul]]
/-- Math Workspace anchor: h-f6e92f101f5070aa
任意真实对称PSD矩阵二次函数的 Bernstein 仍联合凸，二次系数缩放1−1/n。 -/
theorem d_quadratic_preserved {d n:ℕ}(hn:0<n)(A:Matrix (Fin d) (Fin d) ℝ)(b:sV d)(c:ℝ)(hA:dPSD A):
    ConvexOn ℝ (Set.univ:Set (sV d)) (sB n (dQuad A b c)):=by
  let lam:ℝ:=1-1/(n:ℝ)
  let A':Matrix (Fin d) (Fin d) ℝ:=lam • A
  let b':sV d:=fun i=>b i+A i i/n
  have hlam:0≤lam:=by unfold lam;exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hn))
  have hA':dPSD A':=by
    refine ⟨fun i j=>by simp [A',hA.1 i j],?_⟩
    intro v
    have h:=mul_nonneg hlam (hA.2 v)
    simp only [A',Matrix.smul_apply,smul_eq_mul]
    simp_rw [mul_assoc,←Finset.mul_sum]
    simpa only [mul_assoc] using h
  have he:sB n (dQuad A b c)=dQuad A' b' c:=by
    ext x
    rw [d_quad_eval hn]
    unfold dQuad
    simp [A',b',lam,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [he]
  exact d_quadratic_convex _ _ _ hA'

-- Actual Lebesgue cube averages, with the safe segment conditions stated explicitly.
def dCube (r:ℕ):Set (Fin r→ℝ):=Set.Icc 0 (fun _=>1)
def dMu (r:ℕ):Measure (Fin r→ℝ):=volume.restrict (dCube r)
def dSafe {d:ℕ}(n:ℕ)(dirs:List (Fin d))(z:sV d)(U:Set (sV d)):Prop:=
  ∀ t∈dCube dirs.length,z+dShift n dirs t∈U
def dAvg {d:ℕ}(n:ℕ)(dirs:List (Fin d))(F:sV d→ℝ)(z:sV d):ℝ:=
  ∫ t:Fin dirs.length→ℝ,F (z+dShift n dirs t) ∂dMu dirs.length

theorem d_cube_mem {r:ℕ}(t:Fin r→ℝ):t∈dCube r↔∀ i,t i∈Set.Icc (0:ℝ) 1:=by
  constructor
  · intro h i;exact ⟨h.1 i,h.2 i⟩
  · intro h;exact ⟨fun i=>(h i).1,fun i=>(h i).2⟩
theorem d_cube_compact (r:ℕ):IsCompact (dCube r):=isCompact_Icc
theorem d_cube_measurable (r:ℕ):MeasurableSet (dCube r):=measurableSet_Icc
theorem d_cube_volume (r:ℕ):dMu r Set.univ=1:=by
  rw [dMu,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,dCube,Real.volume_Icc_pi]
  simp
theorem d_mu_pi (r:ℕ):dMu r=Measure.pi (fun _ :Fin r=>(volume:Measure ℝ).restrict (Set.Icc 0 1)):=by
  have he:dCube r=Set.pi Set.univ (fun _ :Fin r=>Set.Icc (0:ℝ) 1):=by
    ext t
    rw [d_cube_mem]
    exact ⟨fun h i _=>h i,fun h i=>h i (Set.mem_univ i)⟩
  rw [dMu,he]
  exact Measure.restrict_pi_pi (fun _ :Fin r=>(volume:Measure ℝ)) _
theorem d_cube_ae (r:ℕ):∀ᵐ t ∂dMu r,t∈dCube r:=ae_restrict_mem (d_cube_measurable r)
theorem d_cube_cons {r:ℕ}(t:ℝ)(u:Fin r→ℝ)(ht:t∈Set.Icc (0:ℝ) 1)(hu:u∈dCube r):
    Fin.cons t u∈dCube (r+1):=by
  apply (d_cube_mem _).mpr
  intro j
  cases j using Fin.cases with
  | zero=>exact ht
  | succ j=>exact (d_cube_mem u).mp hu j

theorem d_shift_cont {d:ℕ}(n:ℕ)(dirs:List (Fin d)):Continuous (dShift n dirs):=by
  unfold dShift
  exact continuous_finset_sum _ (fun j _=>((continuous_apply j).div_const _).smul continuous_const)
theorem d_avg_int {d:ℕ}(n:ℕ)(dirs:List (Fin d))(F:sV d→ℝ)(z:sV d)(U:Set (sV d))
    (hf:ContinuousOn F U)(hs:dSafe n dirs z U):
    Integrable (fun t:Fin dirs.length→ℝ=>F (z+dShift n dirs t)) (dMu dirs.length):=by
  have hc:Continuous (fun t:Fin dirs.length→ℝ=>z+dShift n dirs t):=continuous_const.add (d_shift_cont n dirs)
  exact (hf.comp hc.continuousOn hs).integrableOn_compact (d_cube_compact dirs.length)
theorem d_avg_nil {d:ℕ}(n:ℕ)(F:sV d→ℝ)(z:sV d):dAvg n [] F z=F z:=by
  unfold dAvg
  have he:(fun t:Fin ([]:List (Fin d)).length→ℝ=>F (z+dShift n [] t))=(fun _=>F z):=by ext t;simp [dShift]
  rw [he,integral_const,measureReal_def,d_cube_volume]
  simp

theorem d_safe_tail {d:ℕ}(n:ℕ)(i:Fin d)(is:List (Fin d))(z:sV d)(U:Set (sV d))
    (hs:dSafe n (i::is) z U):
    dSafe n is z U ∧ dSafe n is (z+dStep n i) U:=by
  constructor
  · intro u hu
    have h:=hs (Fin.cons 0 u) (d_cube_cons 0 u (by norm_num) hu)
    rw [d_shift_cons] at h
    simpa using h
  · intro u hu
    have h:=hs (Fin.cons 1 u) (d_cube_cons 1 u (by norm_num) hu)
    rw [d_shift_cons] at h
    simpa [dStep,add_assoc] using h

theorem d_avg_cons_integral {d:ℕ}(n:ℕ)(i:Fin d)(is:List (Fin d))(F:sV d→ℝ)(z:sV d)
    (U:Set (sV d))(hf:ContinuousOn F U)(hs:dSafe n (i::is) z U):
    dAvg n (i::is) F z=∫ u:Fin is.length→ℝ,∫ t:ℝ in Set.Icc (0:ℝ) 1,
      F (z+dShift n is u+(t/(n:ℝ)) • sBasis i) ∂volume ∂dMu is.length:=by
  let μ:Measure ℝ:=volume.restrict (Set.Icc 0 1)
  let ν:Measure (Fin is.length→ℝ):=dMu is.length
  letI:IsFiniteMeasure ν:=⟨by dsimp [ν];rw [d_cube_volume];simp⟩
  letI:IsFiniteMeasure μ:=inferInstanceAs (IsFiniteMeasure ((volume:Measure ℝ).restrict (Icc 0 1)))
  have heq: dMu (is.length+1)=Measure.pi (fun _ : Fin (is.length+1)=>μ):=d_mu_pi _
  have hν:ν=Measure.pi (fun _ :Fin is.length=>μ):=d_mu_pi _
  let e:= (MeasurableEquiv.piFinSuccAbove (fun _ :Fin (is.length+1)=>ℝ) 0).symm
  have hmp:MeasurePreserving e (μ.prod ν) (dMu (is.length+1)):=by
    rw [heq,hν]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (is.length+1)=>μ) 0).symm
  have hEq (q:ℝ×(Fin is.length→ℝ)):
      F (z+dShift n (i::is) (e q))=F (z+dShift n is q.2+(q.1/(n:ℝ)) • sBasis i):=by
    have he:e q=Fin.cons q.1 q.2:=by
      simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
    rw [he]
    have hh:=d_shift_cons n i is q.1 q.2
    erw [hh]
    congr 1
    abel
  have hi:Integrable (fun q:ℝ×(Fin is.length→ℝ)=>F (z+dShift n is q.2+(q.1/(n:ℝ)) • sBasis i)) (μ.prod ν):=by
    have h:Integrable (fun t:Fin (is.length+1)→ℝ=>F (z+dShift n (i::is) t)) (dMu (is.length+1)):=d_avg_int n (i::is) F z U hf hs
    have h' := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h
    convert h' using 1
    ext q
    exact (hEq q).symm
  unfold dAvg
  change (∫ t:Fin (is.length+1)→ℝ,F (z+dShift n (i::is) t) ∂dMu (is.length+1))=_
  rw [←hmp.integral_comp']
  have heF:(fun q:ℝ×(Fin is.length→ℝ)=>F (z+dShift n (i::is) (e q)))=
      (fun q=>F (z+dShift n is q.2+(q.1/(n:ℝ)) • sBasis i)):=funext hEq
  rw [heF,integral_prod_symm _ hi]

theorem d_coord_contdiff {d:ℕ}(f:sV d→ℝ)(U:Set (sV d))(hU:IsOpen U)(i:Fin d)(r:ℕ)
    (hf:ContDiffOn ℝ (r+1:ℕ) f U):ContDiffOn ℝ r (dCoord i f) U:=by
  have hF:ContDiffOn ℝ r (fderiv ℝ f) U:=hf.fderiv_of_isOpen hU (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ (sBasis i)).contDiff).comp_contDiffOn hF
theorem d_iter_contdiff {d:ℕ}(f:sV d→ℝ)(U:Set (sV d))(hU:IsOpen U)(dirs:List (Fin d))(r:ℕ)
    (hf:ContDiffOn ℝ (r+dirs.length:ℕ) f U):ContDiffOn ℝ r (dCD dirs f) U:=by
  induction dirs generalizing r with
  | nil=>simpa [dCD] using hf
  | cons i is ih=>
    change ContDiffOn ℝ r (dCoord i (dCD is f)) U
    apply d_coord_contdiff _ U hU i r
    apply ih (r+1)
    convert hf using 1
    simp [Nat.add_comm,Nat.add_left_comm]

-- One-dimensional FTC along an actual coordinate segment.
theorem d_FTC {d n:ℕ}(hn:0<n)(F:sV d→ℝ)(U:Set (sV d))(hU:IsOpen U)(hF:ContDiffOn ℝ 1 F U)
    (z:sV d)(i:Fin d)(hs:∀ t∈Set.Icc (0:ℝ) 1,z+(t/(n:ℝ)) • sBasis i∈U):
    (∫ t in Set.Icc (0:ℝ) 1,dCoord i F (z+(t/(n:ℝ)) • sBasis i))=(n:ℝ)*dDelta n i F z:=by
  let l:ℝ→sV d:=fun t=>z+(t/(n:ℝ)) • sBasis i
  let g:ℝ→ℝ:=F∘l
  have hl:Continuous l:=by dsimp [l];fun_prop
  have hder (t:ℝ)(ht:t∈Set.Icc (0:ℝ) 1):
      HasDerivAt g ((1/(n:ℝ))*dCoord i F (l t)) t:=by
    have hD:ContDiffAt ℝ 1 F (l t):=hF.contDiffAt (hU.mem_nhds (hs t ht))
    have ht':HasDerivAt l ((1/(n:ℝ)) • sBasis i) t:=by
      simpa [l] using (((hasDerivAt_id t).div_const (n:ℝ)).smul_const (sBasis i)).const_add z
    simpa [dCoord,map_smul,smul_eq_mul] using (hD.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t ht'
  have hc:ContinuousOn (dCoord i F) U:= (d_coord_contdiff F U hU i 0 (by simpa using hF)).continuousOn
  have hcont:ContinuousOn (fun t=> (1/(n:ℝ))*dCoord i F (l t)) (Set.Icc (0:ℝ) 1):=
    continuousOn_const.mul (hc.comp hl.continuousOn hs)
  have hI:IntervalIntegrable (fun t=>(1/(n:ℝ))*dCoord i F (l t)) volume 0 1:=by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le (by norm_num:(0:ℝ)≤1)] using hcont
  have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
     (fun t ht=>hder t (by simpa [uIcc_of_le (by norm_num:(0:ℝ)≤1)] using ht)) hI
  rw [intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1),←integral_Icc_eq_integral_Ioc,integral_const_mul] at he
  simp only [g,l,Function.comp_apply,zero_div,zero_smul,add_zero,dDelta,dStep] at he ⊢
  have hN:0<(n:ℝ):=Nat.cast_pos.mpr hn
  field_simp [hN.ne'] at he
  linarith

-- Exact cube-integral mixed difference identity; all evaluation points must lie in U.
theorem d_mixed_integral {d n:ℕ}(hn:0<n)(f:sV d→ℝ)(U:Set (sV d))(hU:IsOpen U)
    (dirs:List (Fin d))(hf:ContDiffOn ℝ (dirs.length:ℕ) f U)(z:sV d)(hs:dSafe n dirs z U):
    (n:ℝ)^dirs.length*dFD n dirs f z=dAvg n dirs (dCD dirs f) z:=by
  induction dirs generalizing z with
  | nil=>simp [dFD,dCD,d_avg_nil]
  | cons i is ih=>
    have hs' := d_safe_tail n i is z U hs
    have hf':ContDiffOn ℝ (is.length:ℕ) f U:=hf.of_le (by simp)
    have hCD:ContDiffOn ℝ 1 (dCD is f) U:=d_iter_contdiff f U hU is 1 (by simpa [Nat.add_comm] using hf)
    have hDCont:ContinuousOn (dCD (i::is) f) U:= (d_coord_contdiff _ U hU i 0 (by simpa using hCD)).continuousOn
    rw [d_avg_cons_integral n i is _ z U hDCont hs]
    simp only [dFD,dCD,List.length_cons,pow_succ]
    have ih0:=ih hf' z hs'.1
    have ih1:=ih hf' (z+dStep n i) hs'.2
    have hL:(n:ℝ)^is.length*(n:ℝ)*dDelta n i (dFD n is f) z=(n:ℝ)*(dAvg n is (dCD is f) (z+dStep n i)-dAvg n is (dCD is f) z):=by
      unfold dDelta
      linear_combination ((n:ℝ)*ih1-(n:ℝ)*ih0)
    rw [hL]
    unfold dAvg
    rw [←integral_sub (d_avg_int n is _ _ U hCD.continuousOn hs'.2) (d_avg_int n is _ _ U hCD.continuousOn hs'.1),←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [d_cube_ae is.length] with u hu
    have hsafe:∀ t∈Set.Icc (0:ℝ) 1,z+dShift n is u+(t/(n:ℝ)) • sBasis i∈U:=by
      intro t ht
      have hh:=hs (Fin.cons t u) (d_cube_cons t u ht hu)
      rw [d_shift_cons] at hh
      simpa [add_assoc,add_comm,add_left_comm] using hh
    have H:=d_FTC hn (dCD is f) U hU hCD (z+dShift n is u) i hsafe
    rw [H]
    unfold dDelta
    congr 1
    rw [add_assoc,add_comm (dStep n i) (dShift n is u),←add_assoc]

-- Exact Euclidean norm on the coordinate vector space (the ambient Pi topology is equivalent).
def dNorm {d:ℕ}(v:sV d):ℝ:=‖(WithLp.toLp 2 v:EuclideanSpace ℝ (Fin d))‖
theorem d_norm_sq {d:ℕ}(v:sV d):dNorm v^2=∑ i,(v i)^2:=EuclideanSpace.real_norm_sq_eq _
theorem d_norm_nonneg {d:ℕ}(v:sV d):0≤dNorm v:=norm_nonneg _
theorem d_norm_eq_dist {d:ℕ}(x y:sV d):dNorm (y-x)=sDist x y:=by
  apply (sq_eq_sq₀ (d_norm_nonneg _) (Real.sqrt_nonneg _)).mp
  change dNorm (y-x)^2=(sDist x y)^2
  rw [d_norm_sq,s_dist_sq]
  rfl
theorem d_norm_add {d:ℕ}(u v:sV d):dNorm (u+v)≤dNorm u+dNorm v:=by
  unfold dNorm
  rw [WithLp.toLp_add]
  exact norm_add_le _ _
theorem d_norm_smul {d:ℕ}(a:ℝ)(v:sV d):dNorm (a • v)=|a| *dNorm v:=by
  unfold dNorm
  rw [WithLp.toLp_smul,norm_smul,Real.norm_eq_abs]
theorem d_norm_sum {d:ℕ}{ι:Type*}[DecidableEq ι](t:Finset ι)(f:ι→sV d):dNorm (∑ j∈t,f j)≤∑ j∈t,dNorm (f j):=by
  induction t using Finset.induction_on with
  | empty=>simp [dNorm]
  | insert j t hj ih=>rw [Finset.sum_insert hj,Finset.sum_insert hj];exact (d_norm_add _ _).trans (add_le_add le_rfl ih)
theorem d_norm_basis {d:ℕ}(i:Fin d):dNorm (sBasis i)=1:=by
  apply (sq_eq_sq₀ (d_norm_nonneg _) zero_le_one).mp
  rw [d_norm_sq]
  simp [sBasis]
theorem d_norm_simplex {d:ℕ}(x:sV d)(hx:x∈sK d):dNorm x≤1:=by
  have h:dNorm x^2≤1:=by
    rw [d_norm_sq]
    refine (Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin d)))=>?_)).trans hx.2
    nlinarith [mul_le_mul_of_nonneg_left (s_coord_le_one x hx i) (hx.1 i)]
  nlinarith [d_norm_nonneg x]
theorem d_shift_norm {d:ℕ}(n:ℕ)(dirs:List (Fin d))(t:Fin dirs.length→ℝ)(ht:t∈dCube dirs.length):
    dNorm (dShift n dirs t)≤(dirs.length:ℝ)/n:=by
  unfold dShift
  refine (d_norm_sum _ _).trans ?_
  calc _=∑ j,t j/(n:ℝ):=by
          apply Finset.sum_congr rfl
          intro j _
          rw [d_norm_smul,abs_of_nonneg (div_nonneg ((d_cube_mem t).mp ht j).1 (Nat.cast_nonneg _)),d_norm_basis,mul_one]
       _≤∑ _j:Fin dirs.length,1/(n:ℝ):=Finset.sum_le_sum (fun j _=>div_le_div_of_nonneg_right ((d_cube_mem t).mp ht j).2 (Nat.cast_nonneg _))
       _=_:=by simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv]

def dCenter {d n m:ℕ}(x:sV d)(a:sΩ d m):sV d:=sGrid n (sH a)-(m/(n:ℝ)) • x
theorem d_center_coord {d n m:ℕ}(_hn:0<n)(x:sV d)(a:sΩ d m)(i:Fin d):
    dCenter (n:=n) x a i=sCenterSum (sVCenter x i) a/(n:ℝ):=by
  simp only [dCenter,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sGrid,s_hist_apply,sCenterSum,sVCenter,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  simp only [sIndicator]
  ring
theorem d_center_variance {d n m:ℕ}(hn:0<n)(x:sV d):
    sExp (n:=m) (sProb x) (fun a=>dNorm (dCenter (n:=n) x a)^2)=
        (m:ℝ)/(n:ℝ)^2*((∑ i,x i)-(∑ i,(x i)^2)):=by
  simp_rw [d_norm_sq,d_center_coord hn x,div_pow,div_eq_mul_inv,mul_comm _ (((n:ℝ)^2)⁻¹),s_exp_sum,s_exp_mul]
  have he (i:Fin d):sExp (n:=m) (sProb x) (fun a=>sCenterSum (sVCenter x i) a^2)=(m:ℝ)*x i*(1-x i):=by
    change sRawMom _ _ m 2=_
    rw [s_raw_second _ _ _ (s_prob_sum x) (s_vcenter_mean x i),s_vcenter_sq]
    ring
  simp_rw [he,mul_assoc,←Finset.mul_sum,mul_sub,mul_one,Finset.sum_sub_distrib]
  ring
theorem d_center_variance_le {d n m:ℕ}(hn:0<n)(hm:m≤n)(x:sV d)(hx:x∈sK d):
    sExp (n:=m) (sProb x) (fun a=>dNorm (dCenter (n:=n) x a)^2)≤1/(n:ℝ):=by
  rw [d_center_variance hn]
  have hTrace:(∑ i,x i)-(∑ i,(x i)^2)≤1:=by
    linarith [hx.2,Finset.sum_nonneg (fun i (_:i∈(Finset.univ:Finset (Fin d)))=>sq_nonneg (x i))]
  calc _≤ (m:ℝ)/(n:ℝ)^2*1:=mul_le_mul_of_nonneg_left hTrace (by positivity)
       _≤ (n:ℝ)/(n:ℝ)^2*1:=by gcongr
       _=_:=by field_simp [Nat.cast_ne_zero.mpr hn.ne']
theorem d_center_mean_norm {d n m:ℕ}(hn:0<n)(hm:m≤n)(x:sV d)(hx:x∈sK d):
    sExp (n:=m) (sProb x) (fun a=>dNorm (dCenter (n:=n) x a))≤1/Real.sqrt n:=by
  let f:=fun a:sΩ d m=>dNorm (dCenter (n:=n) x a)^2
  have hf:∀ a:sΩ d m,Real.sqrt (f a)=dNorm (dCenter (n:=n) x a):=fun a=>Real.sqrt_sq (d_norm_nonneg _)
  have hc:=Real.concaveOn_rpow (p:=1/2) (by norm_num) (by norm_num)
  have H:=hc.le_map_sum (t:=Finset.univ) (w:=sDrawWeight (n:=m) (sProb x)) (p:=f)
    (fun a _=>s_draw_weight_nonneg _ (s_prob_nonneg x hx) a)
    (by rw [s_draw_weight_sum,s_prob_sum,one_pow]) (fun a _=> (show 0≤f a from sq_nonneg _))
  simp only [smul_eq_mul,←Real.sqrt_eq_rpow,hf] at H
  change sExp (sProb x) (fun a:sΩ d m=>dNorm (dCenter (n:=n) x a))≤Real.sqrt (sExp (sProb x) f) at H
  refine H.trans ((Real.sqrt_le_sqrt (d_center_variance_le hn hm x hx)).trans_eq ?_)
  rw [Real.sqrt_div (by norm_num:0≤(1:ℝ)),Real.sqrt_one]

def dZ {d n:ℕ}(dirs:List (Fin d))(a:sΩ d (n-dirs.length))(t:Fin dirs.length→ℝ):sV d:=
  sGrid n (sH a)+dShift n dirs t
theorem d_Z_mem {d n:ℕ}(hn:0<n)(dirs:List (Fin d))(hr:dirs.length≤n)(a:sΩ d (n-dirs.length))(t:Fin dirs.length→ℝ)(ht:t∈dCube dirs.length):
    dZ dirs a t∈sK d:=d_grid_shift_mem hn hr _ (s_hist_mem a) dirs le_rfl t ((d_cube_mem t).mp ht)
theorem d_Z_decomp {d n:ℕ}(hn:0<n)(dirs:List (Fin d))(hr:dirs.length≤n)(x:sV d)(a:sΩ d (n-dirs.length))(t:Fin dirs.length→ℝ):
    dZ dirs a t-x=dCenter (n:=n) x a-(dirs.length/(n:ℝ)) • x+dShift n dirs t:=by
  ext i
  simp only [dZ,dCenter,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_sub hr]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']
  ring
/-- Math Workspace anchor: h-2b4dd6017fb0c7c2
实际 Z-x 三项分解、Euclidean 期望范数 n^{-1/2}+2r/n 及阈值均值误差。 -/
theorem d_Z_distance_bound {d n:ℕ}(hn:0<n)(dirs:List (Fin d))(hr:dirs.length≤n)(x:sV d)(hx:x∈sK d)
    (t:Fin dirs.length→ℝ)(ht:t∈dCube dirs.length):
    sExp (n:=n-dirs.length) (sProb x) (fun a=>sDist x (dZ dirs a t))≤1/Real.sqrt n+2*(dirs.length:ℝ)/(n:ℝ):=by
  have h (a:sΩ d (n-dirs.length)):sDist x (dZ dirs a t)≤dNorm (dCenter (n:=n) x a)+(dirs.length:ℝ)/n+(dirs.length:ℝ)/n:=by
    rw [←d_norm_eq_dist,d_Z_decomp hn dirs hr]
    have he:dCenter (n:=n) x a-(dirs.length/(n:ℝ)) • x=
       dCenter (n:=n) x a+(-(dirs.length/(n:ℝ))) • x:=by rw [sub_eq_add_neg,neg_smul]
    rw [he]
    have h1:=d_norm_add (dCenter (n:=n) x a+(-(dirs.length/(n:ℝ))) • x) (dShift n dirs t)
    have h2:=d_norm_add (dCenter (n:=n) x a) ((-(dirs.length/(n:ℝ))) • x)
    rw [d_norm_smul,abs_neg,abs_of_nonneg (by positivity:0≤(dirs.length:ℝ)/n)] at h2
    exact h1.trans (add_le_add (h2.trans (add_le_add_right (mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (d_norm_simplex x hx)) _)) (d_shift_norm n dirs t ht))
  have H:=s_exp_mono (sProb x) (s_prob_nonneg x hx) _ _ h
  simp_rw [s_exp_add,s_exp_const _ _ (s_prob_sum x)] at H
  have hm:=d_center_mean_norm (m:=n-dirs.length) hn (Nat.sub_le _ _) x hx
  exact H.trans (by
    calc _≤1/Real.sqrt n+(dirs.length:ℝ)/n+(dirs.length:ℝ)/n:=add_le_add (add_le_add hm le_rfl) le_rfl
         _=_:=by ring)

-- Weighted cube readouts and concentration of the actual sampling distribution.
def dRead {d:ℕ}(n:ℕ)(dirs:List (Fin d))(D:sV d→ℝ)(x:sV d):ℝ:=
  ∫ t:Fin dirs.length→ℝ,sExp (n:=n-dirs.length) (sProb x) (fun a=>D (dZ dirs a t)) ∂dMu dirs.length

theorem d_expect_counts {d m:ℕ}(p:Fin (d+1)→ℝ)(g:(Fin (d+1)→ℕ)→ℝ):
    (∑ k∈sCounts d m,sWeight p k*g k)=sExp (n:=m) p (fun a=>g (sH a)):=by
  unfold sExp
  calc _=∑ k∈sCounts d m,∑ a:sΩ d m,(if sH a=k then sDrawWeight p a else 0)*g k:=by
          apply Finset.sum_congr rfl
          intro k hk;rw [←s_distribution p k hk,Finset.sum_mul]
       _=∑ a:sΩ d m,∑ k∈sCounts d m,(if sH a=k then sDrawWeight p a else 0)*g k:=Finset.sum_comm
       _=_:=by
         apply Finset.sum_congr rfl
         intro a _
         simp_rw [ite_mul,zero_mul]
         rw [Finset.sum_eq_single (sH a)]
         · simp
         · intro k hk hne;simp [Ne.symm hne]
         · intro h;exact False.elim (h (s_hist_mem a))

theorem d_read_integrable {d n:ℕ}(hn:0<n)(dirs:List (Fin d))(hr:dirs.length≤n)(D:sV d→ℝ)(hD:ContinuousOn D (sK d))(x:sV d):
    Integrable (fun t:Fin dirs.length→ℝ=>sExp (n:=n-dirs.length) (sProb x) (fun a=>D (dZ dirs a t))) (dMu dirs.length):=by
  unfold sExp
  apply integrable_finset_sum
  intro a _
  have hi:=d_avg_int n dirs D (sGrid n (sH a)) (sK d) hD
    (fun u hu=>d_Z_mem hn dirs hr a u hu)
  exact hi.const_mul _
theorem d_read_as_sum {d n:ℕ}(hn:0<n)(dirs:List (Fin d))(hr:dirs.length≤n)(D:sV d→ℝ)(hD:ContinuousOn D (sK d))(x:sV d):
    dRead n dirs D x=∑ k∈sCounts d (n-dirs.length),sWeight (sProb x) k*dAvg n dirs D (sGrid n k):=by
  rw [d_expect_counts]
  unfold dRead sExp
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [integral_const_mul]
    rfl
  · intro a _
    exact (d_avg_int n dirs D (sGrid n (sH a)) (sK d) hD
      (fun u hu=>d_Z_mem hn dirs hr a u hu)).const_mul _

theorem d_read_tail {d n:ℕ}(hn:0<n)(dirs:List (Fin d))(hr:dirs.length≤n)(x:sV d)(hx:x∈sK d)
    (t:Fin dirs.length→ℝ)(ht:t∈dCube dirs.length)(δ:ℝ)(hδ:0<δ):
    sExp (n:=n-dirs.length) (sProb x) (fun a=>if δ<sDist x (dZ dirs a t) then 1 else 0)≤
       (1/Real.sqrt n+2*(dirs.length:ℝ)/n)/δ:=by
  have H:=s_exp_mono (sProb x) (s_prob_nonneg x hx)
      (fun a:sΩ d (n-dirs.length)=>if δ<sDist x (dZ dirs a t) then 1 else 0)
      (fun a=>(1/δ)*sDist x (dZ dirs a t)) (fun a=>by
        dsimp only
        split
        · rename_i ha
          rw [one_div_mul_eq_div]
          exact (le_div_iff₀ hδ).mpr (by simpa using ha.le)
        · exact mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  rw [s_exp_mul] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (d_Z_distance_bound hn dirs hr x hx t ht) (by positivity)).trans_eq (by ring))

theorem d_read_point_error {d n:ℕ}(hn:0<n)(dirs:List (Fin d))(hr:dirs.length≤n)(D:sV d→ℝ)(hD:ContinuousOn D (sK d))
    (x:sV d)(hx:x∈sK d)(t:Fin dirs.length→ℝ)(ht:t∈dCube dirs.length)(δ:ℝ)(hδ:0<δ):
    |sExp (n:=n-dirs.length) (sProb x) (fun a=>D (dZ dirs a t))-D x|≤
      sMod D δ+2*sNorm D/δ*(1/Real.sqrt n+2*(dirs.length:ℝ)/n):=by
  have hM:=s_norm_nonneg D hD
  have hω:=s_mod_nonneg D hD δ hδ.le
  rw [←s_exp_const (n-dirs.length) (sProb x) (s_prob_sum x) (D x),←s_exp_sub]
  refine (s_exp_abs _ (s_prob_nonneg x hx) _).trans ?_
  have H:=s_exp_mono (sProb x) (s_prob_nonneg x hx)
    (fun a:sΩ d (n-dirs.length)=>|D (dZ dirs a t)-D x|)
    (fun a=>sMod D δ+2*sNorm D*(if δ<sDist x (dZ dirs a t) then 1 else 0)) (fun a=>by
      dsimp only
      split
      · have h:=abs_sub_le (D (dZ dirs a t)) 0 (D x)
        simp at h
        linarith [s_norm_le D hD _ (d_Z_mem hn dirs hr a t ht),s_norm_le D hD x hx]
      · rename_i h
        rw [mul_zero,add_zero]
        exact s_mod_le D hD δ x _ hx (d_Z_mem hn dirs hr a t ht) (le_of_not_gt h))
  rw [s_exp_add,s_exp_mul,s_exp_const _ _ (s_prob_sum x)] at H
  refine H.trans ?_
  have hb:=mul_le_mul_of_nonneg_left (d_read_tail hn dirs hr x hx t ht δ hδ) (show 0≤2*sNorm D by positivity)
  exact (add_le_add le_rfl hb).trans_eq (by ring)

theorem d_read_error {d n:ℕ}(hn:0<n)(dirs:List (Fin d))(hr:dirs.length≤n)(D:sV d→ℝ)(hD:ContinuousOn D (sK d))
    (x:sV d)(hx:x∈sK d)(δ:ℝ)(hδ:0<δ):
    |dRead n dirs D x-D x|≤
      sMod D δ+2*sNorm D/δ*(1/Real.sqrt n+2*(dirs.length:ℝ)/n):=by
  let μ:=dMu dirs.length
  haveI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [d_cube_volume];simp⟩
  have hI:=d_read_integrable hn dirs hr D hD x
  have hC:(∫ _t:Fin dirs.length→ℝ,D x ∂μ)=D x:=by rw [integral_const,measureReal_def,d_cube_volume];simp
  unfold dRead
  rw [←hC,←integral_sub hI (integrable_const _),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hbd:=d_read_point_error hn dirs hr D hD x hx
  have H:(∫ t:Fin dirs.length→ℝ,‖sExp (n:=n-dirs.length) (sProb x) (fun a=>D (dZ dirs a t))-D x‖ ∂μ)≤
       ∫ _t:Fin dirs.length→ℝ,sMod D δ+2*sNorm D/δ*(1/Real.sqrt n+2*(dirs.length:ℝ)/n) ∂μ:=by
    apply integral_mono_ae ((hI.sub (integrable_const _)).norm) (integrable_const _)
    filter_upwards [d_cube_ae dirs.length] with t ht
    rw [Real.norm_eq_abs]
    exact hbd t ht δ hδ
  refine H.trans_eq ?_
  rw [integral_const,measureReal_def,d_cube_volume]
  simp

-- The actual falling factorial multiplies the derivative average.
theorem d_high_integral_formula {d n:ℕ}(hn:0<n)(dirs:List (Fin d))(hr:dirs.length≤n)(f:sV d→ℝ)(U:Set (sV d))
    (hU:IsOpen U)(hK:sK d⊆U)(hf:ContDiffOn ℝ (dirs.length:ℕ) f U)(x:sV d):
    dCD dirs (sB n f) x=((n.descFactorial dirs.length:ℝ)/(n:ℝ)^dirs.length)*dRead n dirs (dCD dirs f) x:=by
  have hD:ContinuousOn (dCD dirs f) (sK d):=((d_iter_contdiff f U hU dirs 0 (by simpa using hf)).continuousOn).mono hK
  rw [d_high_formula dirs hr,d_read_as_sum hn dirs hr _ hD,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hs:dSafe n dirs (sGrid n k) U:=fun t ht=>hK (d_grid_shift_mem hn hr k hk dirs le_rfl t ((d_cube_mem t).mp ht))
  rw [←d_mixed_integral hn f U hU dirs hf (sGrid n k) hs]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']
theorem d_ratio_nonneg_le (n r:ℕ)(hn:0<n):
    0≤(n.descFactorial r:ℝ)/(n:ℝ)^r ∧ (n.descFactorial r:ℝ)/(n:ℝ)^r≤1:=by
  constructor
  · positivity
  · apply (div_le_one (pow_pos (Nat.cast_pos.mpr hn) _)).mpr
    exact_mod_cast Nat.descFactorial_le_pow n r
theorem d_ratio_limit (r:ℕ):
    Tendsto (fun n:ℕ=>(n.descFactorial r:ℝ)/(n:ℝ)^r) atTop (𝓝 1):=by
  have hterm(j:ℕ):Tendsto (fun n:ℕ=>(1:ℝ)-(j:ℝ)/n) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (j:ℝ)))
  have H:=tendsto_finset_prod (Finset.range r) (fun j _=>hterm j)
  simp only [Finset.prod_const_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop (1:ℕ)] with n hn hn1
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  have he(j:ℕ)(hj:j∈Finset.range r):1-(j:ℝ)/n=((n-j:ℕ):ℝ)/n:=by
    rw [Nat.cast_sub (by have:=Finset.mem_range.mp hj;omega)]
    field_simp [Nat.cast_ne_zero.mpr (by omega:n≠0)]
  rw [Finset.prod_congr rfl he,Finset.prod_div_distrib]
  simp
theorem d_read_uniform {d:ℕ}(dirs:List (Fin d))(D:sV d→ℝ)(hD:ContinuousOn D (sK d)):
    ∀ ε>0,∀ᶠ n:ℕ in atTop,∀ x∈sK d,|dRead n dirs D x-D x|<ε:=by
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩:=s_mod_small D hD (ε/2) (by positivity)
  have h1:Tendsto (fun n:ℕ=>1/Real.sqrt n) atTop (𝓝 0):=by
    simpa only [one_div] using (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h2:Tendsto (fun n:ℕ=>2*(dirs.length:ℝ)/(n:ℝ)) atTop (𝓝 0):=tendsto_const_div_atTop_nhds_zero_nat _
  have H:Tendsto (fun n:ℕ=>2*sNorm D/δ*(1/Real.sqrt n+2*(dirs.length:ℝ)/n)) atTop (𝓝 0):=by simpa using (h1.add h2).const_mul (2*sNorm D/δ)
  have hb:=H.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
  filter_upwards [hb,eventually_ge_atTop dirs.length,eventually_ge_atTop (1:ℕ)] with n h hr hN
  intro x hx
  have he:=d_read_error (show 0<n by omega) dirs hr D hD x hx δ hδ
  linarith
/-- Math Workspace anchor: h-d3a82574882ac54c
开邻域 C^r 的真实混合导数多重积分恒等式，下降阶乘比率→1，一致导数逼近。 -/
theorem d_derivative_uniform {d:ℕ}(dirs:List (Fin d))(f:sV d→ℝ)(U:Set (sV d))(hU:IsOpen U)(hK:sK d⊆U)
    (hf:ContDiffOn ℝ (dirs.length:ℕ) f U):
    ∀ ε>0,∀ᶠ n:ℕ in atTop,∀ x∈sK d,|dCD dirs (sB n f) x-dCD dirs f x|<ε:=by
  let D:=dCD dirs f
  have hD:ContinuousOn D (sK d):=((d_iter_contdiff f U hU dirs 0 (by simpa using hf)).continuousOn).mono hK
  intro ε hε
  have hR:=d_read_uniform dirs D hD (ε/2) (by positivity)
  have hT:Tendsto (fun n:ℕ=> |(n.descFactorial dirs.length:ℝ)/(n:ℝ)^dirs.length-1| *sNorm D) atTop (𝓝 0):=by
    have h: Tendsto (fun n:ℕ=> (n.descFactorial dirs.length:ℝ)/(n:ℝ)^dirs.length-1) atTop (𝓝 0):=by simpa using (d_ratio_limit dirs.length).sub_const (1:ℝ)
    simpa using (h.abs.mul_const (sNorm D))
  have hE:=hT.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
  filter_upwards [hR,hE,eventually_ge_atTop dirs.length,eventually_ge_atTop (1:ℕ)] with n hR' hE' hr hn'
  intro x hx
  have hn:0<n:=by omega
  let a:ℝ:=(n.descFactorial dirs.length:ℝ)/(n:ℝ)^dirs.length
  have ha:=d_ratio_nonneg_le n dirs.length hn
  rw [d_high_integral_formula hn dirs hr f U hU hK hf]
  change |a*dRead n dirs D x-D x|<ε
  rw [show a*dRead n dirs D x-D x=a*(dRead n dirs D x-D x)+(a-1)*D x by ring]
  calc _≤ |a*(dRead n dirs D x-D x)|+|(a-1)*D x|:=abs_add_le _ _
       _=a*|dRead n dirs D x-D x|+|a-1| *|D x|:=by rw [abs_mul,abs_mul,abs_of_nonneg ha.1]
       _≤|dRead n dirs D x-D x|+|a-1| *sNorm D:=add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha.2) (mul_le_mul_of_nonneg_left (s_norm_le D hD x hx) (abs_nonneg _))
       _<ε:=by linarith [hR' x hx,hE']

end
end MathLibrary.ApproximationTheory.SimplexDerivative
