import MathLibrary.ApproximationTheory.SimplexPositive
import Mathlib.Data.Fin.Tuple.Sort

namespace MathLibrary.ApproximationTheory.SimplexBlossom
open SimplexBernstein SimplexDerivative SimplexPositive Set Filter
open scoped BigOperators Topology
noncomputable section

abbrev bVert (d:ℕ):=Fin (d+1)→pV d
abbrev bCoeff (d:ℕ):=pMulti d→ℝ
def bE {d:ℕ}(i:Fin (d+1)):pV d:=Pi.single i 1
def bP {d:ℕ}(n:ℕ)(b:bCoeff d)(x:pV d):ℝ:=∑ a∈sCounts d n,b a*sWeight x a
def bBlossom {d n:ℕ}(b:bCoeff d)(v:Fin n→pV d):ℝ:=
  ∑ a:sΩ d n,b (sH a)*∏ j:Fin n,v j (a j)
def bMix {d:ℕ}(w:bVert d)(y:pV d):pV d:=∑ i,y i • w i
def bHull {d:ℕ}(w:bVert d):Set (pV d):=bMix w '' pK d
def bNorm {d:ℕ}(x:pV d):ℝ:=∑ i,|x i|
def bDist {d:ℕ}(x y:pV d):ℝ:=bNorm (x-y)

theorem b_basis_mem {d:ℕ}(i:Fin (d+1)):bE i∈pK d:=by
  constructor
  · intro j;by_cases h:j=i
    · subst j;simp [bE]
    · simp [bE,h]
  · simp [bE]
theorem b_hist_perm {d n:ℕ}(a:sΩ d n)(σ:Equiv.Perm (Fin n)):sH (a∘σ)=sH a:=by
  ext i
  rw [s_hist_apply,s_hist_apply]
  exact Equiv.sum_comp σ (fun j=>if a j=i then (1:ℕ) else 0)

def bPermDraw {d n:ℕ}(σ:Equiv.Perm (Fin n)):sΩ d n≃sΩ d n where
  toFun a:=a∘σ
  invFun a:=a∘σ.symm
  left_inv a:=by funext j;simp
  right_inv a:=by funext j;simp

/-- Math Workspace anchor: h-b662bdfbb8503145
真实有限序列定义的对称多线性 blossom、对角线等于原 Bernstein 多项式及实际非负凸组合范围。 -/
theorem b_symmetry {d n:ℕ}(b:bCoeff d)(v:Fin n→pV d)(σ:Equiv.Perm (Fin n)):
    bBlossom b (v∘σ)=bBlossom b v:=by
  unfold bBlossom
  apply Fintype.sum_equiv (bPermDraw (d:=d) σ.symm)
  intro a
  simp only [bPermDraw,Equiv.coe_fn_mk,b_hist_perm,Function.comp_apply]
  congr 1
  simpa only [Equiv.symm_apply_apply] using (Equiv.prod_comp σ (fun j=>v j (a (σ.symm j))))

theorem b_same_hist_perm {d n:ℕ}(a c:sΩ d n)(h:sH a=sH c):
    ∃ σ:Equiv.Perm (Fin n),c∘σ=a:=by
  classical
  have he(i:Fin (d+1)):Fintype.card {j:Fin n // a j=i}=Fintype.card {j:Fin n // c j=i}:=by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have hh:=congrFun h i
    rw [s_hist_apply,s_hist_apply,Finset.sum_boole,Finset.sum_boole] at hh
    exact hh
  let e(i:Fin (d+1)):{j:Fin n // a j=i}≃{j:Fin n // c j=i}:=Fintype.equivOfCardEq (he i)
  exact ⟨Equiv.ofFiberEquiv e,funext (Equiv.ofFiberEquiv_map e)⟩

theorem b_hist_exists {d n:ℕ}(a:pMulti d)(ha:a∈sCounts d n):∃ k:sΩ d n,sH k=a:=by
  classical
  by_contra h
  push Not at h
  have he:=s_distribution (fun _:Fin (d+1)=>(1:ℝ)) a ha
  simp_rw [if_neg (h _)] at he
  have hp:=p_multinomial_pos a ha
  simp [sWeight] at he
  linarith

def bSeq {d n:ℕ}(a:pMulti d):sΩ d n:=if ha:a∈sCounts d n then Classical.choose (b_hist_exists a ha) else fun _=>0
theorem b_seq_hist {d n:ℕ}(a:pMulti d)(ha:a∈sCounts d n):sH (bSeq (n:=n) a)=a:=by
  unfold bSeq
  rw [dif_pos ha]
  exact Classical.choose_spec (b_hist_exists a ha)

def bLocal {d:ℕ}(n:ℕ)(b:bCoeff d)(w:bVert d):bCoeff d:=fun a=>bBlossom b (w∘bSeq (n:=n) a)
theorem b_local_seq {d n:ℕ}(b:bCoeff d)(w:bVert d)(a:sΩ d n):
    bLocal n b w (sH a)=bBlossom b (w∘a):=by
  unfold bLocal
  obtain ⟨σ,hσ⟩:=b_same_hist_perm (bSeq (n:=n) (sH a)) a (b_seq_hist _ (s_hist_mem a))
  rw [←hσ]
  exact b_symmetry b (w∘a) σ

theorem b_weights_sum_general {d n:ℕ}(v:Fin n→pV d):
    (∑ a:sΩ d n,∏ j:Fin n,v j (a j))=∏ j:Fin n,∑ i,v j i:=by
  symm
  exact Fintype.prod_sum _

theorem b_weights_one {d n:ℕ}(v:Fin n→pV d)(hv:∀ j,v j∈pK d):
    (∑ a:sΩ d n,∏ j:Fin n,v j (a j))=1:=by
  rw [b_weights_sum_general]
  simp [fun j=>(hv j).2]
theorem b_weights_nonneg {d n:ℕ}(v:Fin n→pV d)(hv:∀ j,v j∈pK d)(a:sΩ d n):
    0≤∏ j,v j (a j):=Finset.prod_nonneg (fun j _=>(hv j).1 _)

theorem b_diagonal {d n:ℕ}(b:bCoeff d)(x:pV d):bBlossom (n:=n) b (fun _=>x)=bP n b x:=by
  rw [bP]
  have h:=d_expect_counts x b (m:=n)
  unfold bBlossom sExp sDrawWeight at *
  simpa only [mul_comm] using h.symm

theorem b_interval {d n:ℕ}(b:bCoeff d)(v:Fin n→pV d)(hv:∀ j,v j∈pK d)(l u:ℝ)
    (hb:∀ a∈sCounts d n,b a∈Set.Icc l u):
    bBlossom b v∈Set.Icc l u:=by
  constructor
  · calc l=(∑ a:sΩ d n,∏ j:Fin n,v j (a j))*l:=by rw [b_weights_one v hv,one_mul]
         _≤bBlossom b v:=by
           rw [Finset.sum_mul,bBlossom]
           apply Finset.sum_le_sum
           intro a _
           exact (mul_le_mul_of_nonneg_left (hb _ (s_hist_mem a)).1 (b_weights_nonneg v hv a)).trans_eq (mul_comm _ _)
  · calc bBlossom b v≤(∑ a:sΩ d n,∏ j:Fin n,v j (a j))*u:=by
           rw [Finset.sum_mul,bBlossom]
           apply Finset.sum_le_sum
           intro a _
           exact mul_le_mul_of_nonneg_right (hb _ (s_hist_mem a)).2 (b_weights_nonneg v hv a) |>.trans_eq (mul_comm _ _)
         _=u:=by rw [b_weights_one v hv,one_mul]

theorem b_abs_bound {d n:ℕ}(b:bCoeff d)(v:Fin n→pV d)(hv:∀ j,v j∈pK d)(B:ℝ)
    (hb:∀ a∈sCounts d n,|b a|≤B):|bBlossom b v|≤B:=
  abs_le.mpr (b_interval b v hv (-B) B (fun a ha=>abs_le.mp (hb a ha)))

-- Actual (multi)linearity of every input, with the other inputs held fixed.
theorem b_update_formula {d n:ℕ}(b:bCoeff d)(v:Fin n→pV d)(j:Fin n)(z:pV d):
    bBlossom b (Function.update v j z)=
      ∑ a:sΩ d n,b (sH a)*(∏ k∈Finset.univ.erase j,v k (a k))*z (a j):=by
  unfold bBlossom
  apply Finset.sum_congr rfl
  intro a _
  rw [←Finset.prod_erase_mul Finset.univ (fun k=>Function.update v j z k (a k)) (Finset.mem_univ j),mul_assoc]
  congr 2
  · apply Finset.prod_congr rfl
    intro k hk;simp [(Finset.mem_erase.mp hk).1]
  · simp

theorem b_slot_linear {d n:ℕ}(b:bCoeff d)(v:Fin n→pV d)(j:Fin n)(x y:pV d)(a c:ℝ):
    bBlossom b (Function.update v j (a • x+c • y))=
      a*bBlossom b (Function.update v j x)+c*bBlossom b (Function.update v j y):=by
  simp only [b_update_formula,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem b_mix_mem {d:ℕ}(w:bVert d)(hw:∀ i,w i∈pK d)(y:pV d)(hy:y∈pK d):bMix w y∈pK d:=by
  constructor
  · intro j
    unfold bMix
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (hy.1 i) ((hw i).1 j))
  · simp only [bMix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,fun i=>(hw i).2,mul_one]
    exact hy.2

theorem b_mix_basis {d:ℕ}(w:bVert d)(i:Fin (d+1)):bMix w (bE i)=w i:=by
  unfold bMix bE
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne;simp [hne]
  · simp

theorem b_hull_subset {d:ℕ}(w:bVert d)(hw:∀ i,w i∈pK d):bHull w⊆pK d:=by
  rintro x ⟨y,hy,rfl⟩
  exact b_mix_mem w hw y hy
theorem b_vertex_mem {d:ℕ}(w:bVert d)(i:Fin (d+1)):w i∈bHull w:=⟨bE i,b_basis_mem i,b_mix_basis w i⟩
theorem b_hull_nonempty {d:ℕ}(w:bVert d):(bHull w).Nonempty:=⟨w 0,b_vertex_mem w 0⟩
theorem b_mix_eval {d:ℕ}(w:bVert d)(y:pV d)(i:Fin (d+1)):bMix w y i=∑ j,y j*w j i:=by
  simp [bMix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem b_sub_blossom {d n:ℕ}(b:bCoeff d)(w:bVert d)(v:Fin n→pV d):
    bBlossom b (fun j=>bMix w (v j))=bBlossom (bLocal n b w) v:=by
  unfold bBlossom
  simp_rw [b_mix_eval,Fintype.prod_sum]
  calc _=∑ a:sΩ d n,∑ c:sΩ d n,b (sH a)*∏ j,v j (c j)*w (c j) (a j):=by simp_rw [Finset.mul_sum]
       _=∑ c:sΩ d n,∑ a:sΩ d n,b (sH a)*∏ j,v j (c j)*w (c j) (a j):=Finset.sum_comm
       _=_:=by
         apply Finset.sum_congr rfl
         intro c _
         rw [b_local_seq, bBlossom,Finset.sum_mul]
         apply Finset.sum_congr rfl
         intro a _
         rw [Finset.prod_mul_distrib]
         simp only [Function.comp_apply]
         ring

/-- Math Workspace anchor: h-4e42d34df19aaffa
真实任意子单纯形顶点重复次数 blossom 系数，局部与全域多项式精确相等，系数范围经凸组合保留。 -/
theorem b_sub_eval {d:ℕ}(n:ℕ)(b:bCoeff d)(w:bVert d)(y:pV d):
    bP n b (bMix w y)=bP n (bLocal n b w) y:=by
  rw [←b_diagonal,←b_diagonal,b_sub_blossom]

theorem b_sub_interval {d n:ℕ}(b:bCoeff d)(w:bVert d)(hw:∀ i,w i∈pK d)(l u:ℝ)
    (hb:∀ a∈sCounts d n,b a∈Set.Icc l u):
    ∀ a∈sCounts d n,bLocal n b w a∈Set.Icc l u:=by
  intro a ha
  exact b_interval b _ (fun j=>hw _) l u hb

theorem b_sub_comp {d:ℕ}(n:ℕ)(b:bCoeff d)(w u:bVert d):
    bLocal n b (fun i=>bMix w (u i))=bLocal n (bLocal n b w) u:=by
  funext a
  unfold bLocal
  exact b_sub_blossom b w (u∘bSeq (n:=n) a)

-- L1 geometry.
theorem b_norm_nonneg {d:ℕ}(x:pV d):0≤bNorm x:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
theorem b_dist_nonneg {d:ℕ}(x y:pV d):0≤bDist x y:=b_norm_nonneg _
theorem b_norm_zero (d:ℕ):bNorm (0:pV d)=0:=by simp [bNorm]
theorem b_norm_smul {d:ℕ}(a:ℝ)(x:pV d):bNorm (a • x)=|a| *bNorm x:=by
  simp [bNorm,Pi.smul_apply,smul_eq_mul,abs_mul,Finset.mul_sum]
theorem b_norm_add {d:ℕ}(x y:pV d):bNorm (x+y)≤bNorm x+bNorm y:=by
  unfold bNorm
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=>abs_add_le _ _)
theorem b_norm_sum {d:ℕ}{ι:Type*}[DecidableEq ι](t:Finset ι)(f:ι→pV d):
    bNorm (∑ i∈t,f i)≤∑ i∈t,bNorm (f i):=by
  induction t using Finset.induction_on with
  | empty=>simp [b_norm_zero]
  | insert i t hi ih=>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (b_norm_add _ _).trans (add_le_add le_rfl ih)
theorem b_dist_symm {d:ℕ}(x y:pV d):bDist x y=bDist y x:=by
  simp only [bDist,bNorm,Pi.sub_apply,abs_sub_comm]
theorem b_dist_self {d:ℕ}(x:pV d):bDist x x=0:=by simp [bDist,b_norm_zero]
theorem b_dist_le_two {d:ℕ}(x y:pV d)(hx:x∈pK d)(hy:y∈pK d):bDist x y≤2:=by
  unfold bDist bNorm
  calc _≤(∑ i:Fin (d+1),(x i+y i)):=Finset.sum_le_sum (fun i _=>by
        change |x i-y i|≤x i+y i
        simpa [abs_of_nonneg (hx.1 i),abs_of_nonneg (hy.1 i)] using abs_sub_le (x i) 0 (y i))
       _=_:=by rw [Finset.sum_add_distrib,hx.2,hy.2];norm_num

theorem b_hull_dist_bound {d:ℕ}(w:bVert d)(D:ℝ)
    (hD:∀ i j,bDist (w i) (w j)≤D)(x y:pV d)(hx:x∈bHull w)(hy:y∈bHull w):bDist x y≤D:=by
  obtain ⟨u,hu,rfl⟩:=hx
  obtain ⟨v,hv,rfl⟩:=hy
  have he:bMix w u-bMix w v=∑ i,∑ j,(u i*v j) • (w i-w j):=by
    ext k
    simp only [b_mix_eval,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f:=fun i j=>u i*v j*w j k)]
    simp_rw [show ∀ i j,u i*v j*w i k=(u i*w i k)*v j from fun i j=>by ring,
      show ∀ i j,u i*v j*w j k=(v j*w j k)*u i from fun i j=>by ring,←Finset.mul_sum,hu.2,hv.2,mul_one]
  rw [bDist,he]
  calc _≤∑ i, bNorm (∑ j,(u i*v j) • (w i-w j)):=b_norm_sum _ _
       _≤∑ i,∑ j,bNorm ((u i*v j) • (w i-w j)):=Finset.sum_le_sum (fun _ _=>b_norm_sum _ _)
       _≤∑ i,∑ j,(u i*v j)*D:=by
         apply Finset.sum_le_sum
         intro i _
         apply Finset.sum_le_sum
         intro j _
         rw [b_norm_smul,abs_of_nonneg (mul_nonneg (hu.1 i) (hv.1 j))]
         exact mul_le_mul_of_nonneg_left (hD i j) (mul_nonneg (hu.1 i) (hv.1 j))
       _=_:=by
         simp_rw [mul_assoc,←Finset.mul_sum,←Finset.sum_mul,hv.2,one_mul,hu.2]
         simp

def bDiam {d:ℕ}(S:Set (pV d)):ℝ:=sSup {r | ∃ x∈S,∃ y∈S,bDist x y=r}
theorem b_diam_bound {d:ℕ}(S:Set (pV d))(hS:S.Nonempty)(hK:S⊆pK d):
    0≤bDiam S ∧ bDiam S≤2:=by
  have hN:({r:ℝ | ∃ x∈S,∃ y∈S,bDist x y=r}).Nonempty:=by
    obtain ⟨x,hx⟩:=hS
    exact ⟨0,x,hx,x,hx,b_dist_self x⟩
  have hB:BddAbove {r:ℝ | ∃ x∈S,∃ y∈S,bDist x y=r}:=⟨2,by rintro r ⟨x,hx,y,hy,rfl⟩;exact b_dist_le_two x y (hK hx) (hK hy)⟩
  have hz:0∈{r:ℝ | ∃ x∈S,∃ y∈S,bDist x y=r}:=by
    obtain ⟨x,hx⟩:=hS
    exact ⟨x,hx,x,hx,b_dist_self x⟩
  exact ⟨le_csSup hB hz,csSup_le hN (by rintro r ⟨x,hx,y,hy,rfl⟩;exact b_dist_le_two x y (hK hx) (hK hy))⟩
theorem b_dist_le_diam {d:ℕ}(S:Set (pV d))(hK:S⊆pK d)(x y:pV d)(hx:x∈S)(hy:y∈S):
    bDist x y≤bDiam S:=by
  unfold bDiam
  apply le_csSup _ (show bDist x y∈{r:ℝ | ∃ u∈S,∃ v∈S,bDist u v=r} from ⟨x,hx,y,hy,rfl⟩)
  exact ⟨2,by rintro r ⟨u,hu,v,hv,rfl⟩;exact b_dist_le_two u v (hK hu) (hK hv)⟩
theorem b_diam_le {d:ℕ}(S:Set (pV d))(hS:S.Nonempty)(D:ℝ)
    (hD:∀ x∈S,∀ y∈S,bDist x y≤D):bDiam S≤D:=by
  apply csSup_le
  · obtain ⟨x,hx⟩:=hS
    exact ⟨_,x,hx,x,hx,rfl⟩
  · rintro r ⟨x,hx,y,hy,rfl⟩
    exact hD x hx y hy

-- Repeatedly changing one input gives the stated nBD estimate, without a differentiability assumption.
theorem b_hist_cons {d n:ℕ}(i:Fin (d+1))(a:sΩ d n):sH (Fin.cons i a)=dPlus (sH a) i:=by
  ext j
  rw [s_hist_apply,dPlus,s_hist_apply,Fin.sum_univ_succ]
  simp [add_comm,eq_comm]

theorem b_cons {d n:ℕ}(b:bCoeff d)(v:pV d)(u:Fin n→pV d):
    bBlossom b (Fin.cons v u)=∑ i,v i*bBlossom (fun a=>b (dPlus a i)) u:=by
  unfold bBlossom
  calc _=∑ q:Fin (d+1)×sΩ d n,b (sH (Fin.cons q.1 q.2))*∏ j:Fin (n+1),(Fin.cons v u : Fin (n+1)→pV d) j ((Fin.cons q.1 q.2:sΩ d (n+1)) j):=
      (Fintype.sum_equiv (Fin.consEquiv (fun _:Fin (n+1)=>Fin (d+1))) _ _ (fun _=>rfl)).symm
       _=_:=by
         rw [Fintype.sum_prod_type]
         apply Finset.sum_congr rfl
         intro i _
         rw [Finset.mul_sum]
         apply Finset.sum_congr rfl
         intro a _
         rw [b_hist_cons,Fin.prod_univ_succ]
         simp [mul_left_comm]

theorem b_head_difference {d n:ℕ}(b:bCoeff d)(v w:pV d)(u:Fin n→pV d)(hu:∀ i,u i∈pK d)
    (B:ℝ)(hb:∀ a∈sCounts d (n+1),|b a|≤B):
    |bBlossom b (Fin.cons v u)-bBlossom b (Fin.cons w u)|≤B*bDist v w:=by
  rw [b_cons,b_cons,←Finset.sum_sub_distrib]
  calc _≤∑ i,|v i*bBlossom (fun a=>b (dPlus a i)) u-w i*bBlossom (fun a=>b (dPlus a i)) u|:=Finset.abs_sum_le_sum_abs _ _
       _≤∑ i,B*|v i-w i|:=by
         apply Finset.sum_le_sum
         intro i _
         rw [←sub_mul,abs_mul,mul_comm B]
         exact mul_le_mul_of_nonneg_left (b_abs_bound _ u hu B (fun a ha=>hb _ (d_plus_mem a ha i))) (abs_nonneg _)
       _=_:=by simp [bDist,bNorm,Pi.sub_apply,Finset.mul_sum]

/-- Math Workspace anchor: h-c51075e445909a3e
实际每次单输入误差≤B L1 距离，逐个替换 n 输入，覆盖上真实局部评价/全域区间。 -/
theorem b_multislot_bound {d n:ℕ}(b:bCoeff d)(v w:Fin n→pV d)(hv:∀ j,v j∈pK d)(hw:∀ j,w j∈pK d)
    (B:ℝ)(hb:∀ a∈sCounts d n,|b a|≤B):
    |bBlossom b v-bBlossom b w|≤B*∑ j,bDist (v j) (w j):=by
  induction n generalizing b B with
  | zero=>simp [bBlossom]
  | succ n ih=>
    let vt:Fin n→pV d:=fun j=>v j.succ
    let wt:Fin n→pV d:=fun j=>w j.succ
    have hv':v=Fin.cons (v 0) vt:=by funext j;cases j using Fin.cases <;> rfl
    have hw':w=Fin.cons (w 0) wt:=by funext j;cases j using Fin.cases <;> rfl
    have h1:=b_head_difference b (v 0) (w 0) vt (fun j=>hv _) B hb
    have h2:|bBlossom b (Fin.cons (w 0) vt)-bBlossom b (Fin.cons (w 0) wt)|≤B*∑ j,bDist (vt j) (wt j):=by
      rw [b_cons,b_cons,←Finset.sum_sub_distrib]
      calc _≤∑ i,|w 0 i*bBlossom (fun a=>b (dPlus a i)) vt-w 0 i*bBlossom (fun a=>b (dPlus a i)) wt|:=Finset.abs_sum_le_sum_abs _ _
           _≤∑ i,w 0 i*(B*∑ j,bDist (vt j) (wt j)):=by
             apply Finset.sum_le_sum
             intro i _
             rw [←mul_sub,abs_mul,abs_of_nonneg ((hw 0).1 i)]
             exact mul_le_mul_of_nonneg_left
                (ih (fun a=>b (dPlus a i)) vt wt (fun j=>hv _) (fun j=>hw _) B
                   (fun a ha=>hb _ (d_plus_mem a ha i))) ((hw 0).1 i)
           _=_:=by rw [←Finset.sum_mul,(hw 0).2,one_mul]
    rw [hv',hw']
    calc _≤|bBlossom b (Fin.cons (v 0) vt)-bBlossom b (Fin.cons (w 0) vt)|+
        |bBlossom b (Fin.cons (w 0) vt)-bBlossom b (Fin.cons (w 0) wt)|:=abs_sub_le _ _ _
         _≤_:= (add_le_add h1 h2).trans_eq (by simp [Fin.sum_univ_succ,vt,wt,mul_add])

theorem b_single_slot_bound {d n:ℕ}(b:bCoeff d)(v:Fin n→pV d)(j:Fin n)(x y:pV d)
    (hv:∀ i,v i∈pK d)(hx:x∈pK d)(hy:y∈pK d)(B:ℝ)(hb:∀ a∈sCounts d n,|b a|≤B):
    |bBlossom b (Function.update v j x)-bBlossom b (Function.update v j y)|≤B*bDist x y:=by
  have h:=b_multislot_bound b (Function.update v j x) (Function.update v j y)
    (fun k=>by
      by_cases h:k=j
      · subst k;simpa using hx
      · simpa [h] using hv k) (fun k=>by
      by_cases h:k=j
      · subst k;simpa using hy
      · simpa [h] using hv k) B hb
  have he:(∑ i,bDist (Function.update v j x i) (Function.update v j y i))=bDist x y:=by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne;simp [hne,b_dist_self]
    · simp
  simpa only [he] using h

theorem b_local_error {d n:ℕ}(b:bCoeff d)(w:bVert d)(hw:∀ i,w i∈pK d)(B:ℝ)(hB:0≤ B)
    (hb:∀ a∈sCounts d n,|b a|≤B)(x:pV d)(hx:x∈bHull w)(a:pMulti d):
    |bLocal n b w a-bP n b x|≤(n:ℝ)*B*bDiam (bHull w):=by
  rw [bLocal,←b_diagonal]
  refine (b_multislot_bound b (w∘bSeq (n:=n) a) (fun _=>x) (fun i=>hw _) (fun _=>b_hull_subset w hw hx) B hb).trans ?_
  have he:(∑ i:Fin n,bDist (w (bSeq (n:=n) a i)) x)≤(n:ℝ)*bDiam (bHull w):=by
    calc _≤∑ _i:Fin n,bDiam (bHull w):=Finset.sum_le_sum (fun i _=>b_dist_le_diam _ (b_hull_subset w hw) _ _ (b_vertex_mem _ _) hx)
         _=_:=by simp
  exact (mul_le_mul_of_nonneg_left he hB).trans_eq (by ring)

def bCoefficientValues {d:ℕ}(n:ℕ)(b:bCoeff d)(T:Finset (bVert d)):Finset ℝ:=
  (T×ˢsCounts d n).image (fun q=>bLocal n b q.1 q.2)
theorem b_coeff_values_nonempty {d:ℕ}(n:ℕ)(b:bCoeff d)(T:Finset (bVert d))(hT:T.Nonempty):
    (bCoefficientValues n b T).Nonempty:=(hT.product (p_count_nonempty d n)).image _
def bLow {d:ℕ}(n:ℕ)(b:bCoeff d)(T:Finset (bVert d))(hT:T.Nonempty):ℝ:=
  (bCoefficientValues n b T).min' (b_coeff_values_nonempty n b T hT)
def bHigh {d:ℕ}(n:ℕ)(b:bCoeff d)(T:Finset (bVert d))(hT:T.Nonempty):ℝ:=
  (bCoefficientValues n b T).max' (b_coeff_values_nonempty n b T hT)
def bDMax {d:ℕ}(T:Finset (bVert d))(hT:T.Nonempty):ℝ:=
  (T.image (fun w=>bDiam (bHull w))).max' (hT.image _)
def bAbsMax {d:ℕ}(n:ℕ)(b:bCoeff d):ℝ:=
  ((sCounts d n).image (fun a=>|b a|)).max' ((p_count_nonempty d n).image _)

theorem b_abs_max_bound {d:ℕ}(n:ℕ)(b:bCoeff d)(a:pMulti d)(ha:a∈sCounts d n):|b a|≤bAbsMax n b:=
  Finset.le_max' ((sCounts d n).image (fun a=>|b a|)) (|b a|) (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
theorem b_abs_max_nonneg {d:ℕ}(n:ℕ)(b:bCoeff d):0≤bAbsMax n b:=by
  obtain ⟨a,ha⟩:=p_count_nonempty d n
  exact (abs_nonneg _).trans (b_abs_max_bound n b a ha)

theorem b_low_high_bound {d:ℕ}(n:ℕ)(b:bCoeff d)(T:Finset (bVert d))(hT:T.Nonempty)(w:bVert d)(hw:w∈T)
    (a:pMulti d)(ha:a∈sCounts d n):
    bLocal n b w a∈Set.Icc (bLow n b T hT) (bHigh n b T hT):=by
  have h:bLocal n b w a∈bCoefficientValues n b T:=Finset.mem_image.mpr ⟨(w,a),Finset.mem_product.mpr ⟨hw,ha⟩,rfl⟩
  exact ⟨Finset.min'_le _ _ h,Finset.le_max' _ _ h⟩

theorem b_D_max_bound {d:ℕ}(T:Finset (bVert d))(hT:T.Nonempty)(w:bVert d)(hw:w∈T):
    bDiam (bHull w)≤bDMax T hT:=Finset.le_max' (T.image (fun w=>bDiam (bHull w))) (bDiam (bHull w)) (Finset.mem_image_of_mem _ hw)

theorem b_eval_interval {d n:ℕ}(b:bCoeff d)(w:bVert d)(l u:ℝ)
    (hb:∀ a∈sCounts d n,bLocal n b w a∈Set.Icc l u)(x:pV d)(hx:x∈bHull w):bP n b x∈Set.Icc l u:=by
  obtain ⟨y,hy,rfl⟩:=hx
  rw [b_sub_eval,←b_diagonal]
  exact b_interval _ _ (fun _=>hy) l u hb

theorem b_global_interval {d n:ℕ}(b:bCoeff d)(T:Finset (bVert d))(hT:T.Nonempty)(hcov:∀ x∈pK d,∃ w∈T,x∈bHull w):
    ∀ x∈pK d,bP n b x∈Set.Icc (bLow n b T hT) (bHigh n b T hT):=by
  intro x hx
  obtain ⟨w,hw,hx'⟩:=hcov x hx
  exact b_eval_interval b w _ _ (fun a ha=>b_low_high_bound n b T hT w hw a ha) x hx'

theorem b_P_cont {d:ℕ}(n:ℕ)(b:bCoeff d):Continuous (bP n b):=by
  have h:(bP n b)=(fun x=>MvPolynomial.eval x (pHom n (fun a=>(Nat.multinomial Finset.univ a:ℝ)*b a))) :=by
    funext x
    rw [bP,p_hom_eval]
    apply Finset.sum_congr rfl
    intro a _
    unfold sWeight
    ring
  rw [h]
  exact p_eval_cont _

theorem b_global_extrema {d:ℕ}(n:ℕ)(b:bCoeff d):
    ∃ l u:ℝ,(∃ x∈pK d,bP n b x=l) ∧ (∃ x∈pK d,bP n b x=u) ∧ ∀ x∈pK d,bP n b x∈Set.Icc l u:=by
  obtain ⟨x,hx,hmin⟩:=(p_K_compact d).exists_isMinOn (p_K_nonempty d) (b_P_cont n b).continuousOn
  obtain ⟨y,hy,hmax⟩:=(p_K_compact d).exists_isMaxOn (p_K_nonempty d) (b_P_cont n b).continuousOn
  exact ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,fun z hz=>⟨hmin hz,hmax hz⟩⟩

/-- Math Workspace anchor: h-7c558e2241e23b4b
真实 L1 单元直径，任意局部系数误差≤n B D(S)，实际全域最小/最大局部系数给双向误差，任意网格直径趋零则外区间收敛。 -/
theorem b_global_error {d n:ℕ}(b:bCoeff d)(T:Finset (bVert d))(hT:T.Nonempty)
    (hK:∀ w∈T,∀ i,w i∈pK d)(hcov:∀ x∈pK d,∃ w∈T,x∈bHull w)
    (l u:ℝ)(hl:∃ x∈pK d,bP n b x=l)(hu:∃ x∈pK d,bP n b x=u)
    (hR:∀ x∈pK d,bP n b x∈Set.Icc l u)(B:ℝ)(hB:0≤ B)(hb:∀ a∈sCounts d n,|b a|≤B):
    bLow n b T hT≤l ∧ l≤u ∧ u≤bHigh n b T hT ∧
    l-(n:ℝ)*B*bDMax T hT≤bLow n b T hT ∧
    bHigh n b T hT≤u+(n:ℝ)*B*bDMax T hT:=by
  obtain ⟨x,hx,hxl⟩:=hl
  obtain ⟨y,hy,hyu⟩:=hu
  have h1:=b_global_interval (n:=n) b T hT hcov x hx
  have h2:=b_global_interval (n:=n) b T hT hcov y hy
  rw [hxl] at h1;rw [hyu] at h2
  have hlu:(l:ℝ)≤u:=by rw [←hxl];exact (hR x hx).2
  have H:∀ c∈bCoefficientValues n b T,c∈Set.Icc (l-(n:ℝ)*B*bDMax T hT) (u+(n:ℝ)*B*bDMax T hT):=by
    intro c hc
    obtain ⟨⟨w,a⟩,hmem,rfl⟩:=Finset.mem_image.mp hc
    obtain ⟨hw,ha⟩:=Finset.mem_product.mp hmem
    have hx':w 0∈bHull w:=b_vertex_mem w 0
    have h:=b_local_error b w (hK w hw) B hB hb (w 0) hx' a
    have hle: (n:ℝ)*B*bDiam (bHull w)≤(n:ℝ)*B*bDMax T hT:=mul_le_mul_of_nonneg_left (b_D_max_bound T hT w hw) (by positivity)
    have hR':=hR (w 0) (hK w hw 0)
    have hh:=abs_le.mp (h.trans hle)
    exact ⟨by linarith only [hR'.1,hh.1],by linarith only [hR'.2,hh.2]⟩
  exact ⟨h1.1,hlu,h2.2,(H _ (Finset.min'_mem _ _)).1,(H _ (Finset.max'_mem _ _)).2⟩

theorem b_global_converges {d n:ℕ}(b:bCoeff d)(T:ℕ→Finset (bVert d))(hT:∀ j,(T j).Nonempty)
    (hK:∀ j,∀ w∈T j,∀ i,w i∈pK d)(hcov:∀ j,∀ x∈pK d,∃ w∈T j,x∈bHull w)
    (l u B:ℝ)(hB:0≤ B)(hb:∀ a∈sCounts d n,|b a|≤B)
    (hl:∃ x∈pK d,bP n b x=l)(hu:∃ x∈pK d,bP n b x=u)(hR:∀ x∈pK d,bP n b x∈Set.Icc l u)
    (hD:Tendsto (fun j=>bDMax (T j) (hT j)) atTop (𝓝 0)):
    Tendsto (fun j=>bLow n b (T j) (hT j)) atTop (𝓝 l) ∧
    Tendsto (fun j=>bHigh n b (T j) (hT j)) atTop (𝓝 u):=by
  have hE:Tendsto (fun j=>(n:ℝ)*B*bDMax (T j) (hT j)) atTop (𝓝 0):=by simpa using hD.const_mul ((n:ℝ)*B)
  have h(j:ℕ):=b_global_error b (T j) (hT j) (hK j) (hcov j) l u hl hu hR B hB hb
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub hE) tendsto_const_nhds (fun j=>(h j).2.2.2.1) (fun j=>(h j).1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using tendsto_const_nhds.add hE) (fun j=>(h j).2.2.1) (fun j=>(h j).2.2.2.2)⟩

/-- Math Workspace anchor: h-07ede217c31a0b2e
实际有限覆盖局部系数的全域最小值和最大值；若每个子单元为原单元进一步细分，则精确最小下界非减、最大上界非增。 -/
theorem b_nested_monotone {d n:ℕ}(b:bCoeff d)(T T':Finset (bVert d))(hT:T.Nonempty)(hT':T'.Nonempty)
    (hsub:∀ w'∈T',∃ w∈T,∃ u:bVert d,(∀ i,u i∈pK d) ∧ w'=(fun i=>bMix w (u i))):
    bLow n b T hT≤bLow n b T' hT' ∧ bHigh n b T' hT'≤bHigh n b T hT:=by
  have H:∀ c∈bCoefficientValues n b T',c∈Set.Icc (bLow n b T hT) (bHigh n b T hT):=by
    intro c hc
    obtain ⟨⟨w',a⟩,hm,rfl⟩:=Finset.mem_image.mp hc
    obtain ⟨hw',ha⟩:=Finset.mem_product.mp hm
    obtain ⟨w,hw,u,hu,rfl⟩:=hsub w' hw'
    rw [b_sub_comp]
    exact b_sub_interval (bLocal n b w) u hu _ _ (fun x hx=>b_low_high_bound n b T hT w hw x hx) a ha
  exact ⟨(H _ (Finset.min'_mem _ _)).1,(H _ (Finset.max'_mem _ _)).2⟩

-- Actual barycentres of nonempty faces and the chain subdivision.
def bFace {d:ℕ}(w:bVert d)(F:Finset (Fin (d+1))):pV d:=
  (1/(F.card:ℝ)) • ∑ i∈F,w i
def bFaceWeight {d:ℕ}(F:Finset (Fin (d+1))):pV d:=fun i=>if i∈F then 1/(F.card:ℝ) else 0

theorem b_face_weight_mem {d:ℕ}(F:Finset (Fin (d+1)))(hF:F.Nonempty):bFaceWeight F∈pK d:=by
  constructor
  · intro i;unfold bFaceWeight;split <;> positivity
  · unfold bFaceWeight
    rw [←Finset.sum_filter]
    simp [Finset.sum_const,nsmul_eq_mul,Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hF).ne']
theorem b_face_mix {d:ℕ}(w:bVert d)(F:Finset (Fin (d+1))):bFace w F=bMix w (bFaceWeight F):=by
  unfold bFace bMix bFaceWeight
  rw [Finset.smul_sum]
  simp_rw [ite_smul,zero_smul]
  rw [←Finset.sum_filter]
  simp
theorem b_face_mem {d:ℕ}(w:bVert d)(F:Finset (Fin (d+1)))(hF:F.Nonempty):bFace w F∈bHull w:=
  ⟨bFaceWeight F,b_face_weight_mem F hF,(b_face_mix w F).symm⟩
theorem b_basis_mix {d:ℕ}(y:pV d):bMix (bE (d:=d)) y=y:=by
  ext j
  rw [b_mix_eval,Finset.sum_eq_single j]
  · simp [bE]
  · intro i hi hne;simp [bE,hne]
  · simp
theorem b_standard_hull (d:ℕ):bHull (bE (d:=d))=pK d:=by
  ext x
  constructor
  · intro hx;exact b_hull_subset (bE (d:=d)) b_basis_mem hx
  · intro hx;exact ⟨x,hx,b_basis_mix x⟩

def bPrefix {d:ℕ}(σ:Equiv.Perm (Fin (d+1)))(j:Fin (d+1)):Finset (Fin (d+1)):=
  (Finset.univ.filter (fun i:Fin (d+1)=>i.val<j.val+1)).map σ.toEmbedding
def bSub {d:ℕ}(w:bVert d)(σ:Equiv.Perm (Fin (d+1))):bVert d:=fun j=>bFace w (bPrefix σ j)
theorem b_prefix_mem {d:ℕ}(σ:Equiv.Perm (Fin (d+1)))(i j:Fin (d+1)):
    i∈bPrefix σ j↔(σ.symm i).val≤j.val:=by
  unfold bPrefix
  constructor
  · intro h
    obtain ⟨k,hk,hki⟩:=Finset.mem_map.mp h
    have h:σ k=i:=hki
    have hk':k.val<j.val+1:=(Finset.mem_filter.mp hk).2
    rw [←h,σ.symm_apply_apply]
    omega
  · intro h
    exact Finset.mem_map.mpr ⟨σ.symm i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,σ.apply_symm_apply i⟩
theorem b_prefix_card {d:ℕ}(σ:Equiv.Perm (Fin (d+1)))(j:Fin (d+1)):
    (bPrefix σ j).card=j.val+1:=by
  rw [bPrefix,Finset.card_map,Fin.card_filter_val_lt,Nat.min_eq_right (by omega)]
theorem b_prefix_nonempty {d:ℕ}(σ:Equiv.Perm (Fin (d+1)))(j:Fin (d+1)):(bPrefix σ j).Nonempty:=by
  rw [←Finset.card_pos,b_prefix_card]
  omega
theorem b_prefix_nested {d:ℕ}(σ:Equiv.Perm (Fin (d+1)))(i j:Fin (d+1))(h:i≤j):
    bPrefix σ i⊆bPrefix σ j:=by
  intro k hk
  exact (b_prefix_mem σ k j).mpr ((b_prefix_mem σ k i).mp hk |>.trans h)
theorem b_sub_vertices {d:ℕ}(w:bVert d)(σ:Equiv.Perm (Fin (d+1)))(j:Fin (d+1)):
    bSub w σ j∈bHull w:=b_face_mem w _ (b_prefix_nonempty σ j)
theorem b_sub_is_mix {d:ℕ}(w:bVert d)(σ:Equiv.Perm (Fin (d+1))):
    bSub w σ=fun j=>bMix w (bSub (bE (d:=d)) σ j):=by
  funext j
  rw [bSub,bSub,b_face_mix w _,b_face_mix (bE (d:=d)) _,b_basis_mix]

theorem b_mix_coord_sum {d:ℕ}(w:bVert d)(y:pV d)(hw:∀ i,∑ j,w i j=1):
    ∑ j,bMix w y j=∑ i,y i:=by
  simp_rw [b_mix_eval]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,hw,mul_one]

-- A decreasing permutation of coordinates, padded by a real zero.
def bSorted {d:ℕ}(σ:Equiv.Perm (Fin (d+1)))(y:pV d)(k:ℕ):ℝ:=
  if h:k<d+1 then y (σ ⟨k,h⟩) else 0
def bOmega {d:ℕ}(σ:Equiv.Perm (Fin (d+1)))(y:pV d):pV d:=
  fun j=>((j.val:ℝ)+1)*(bSorted σ y j.val-bSorted σ y (j.val+1))

theorem b_sorted_apply {d:ℕ}(σ:Equiv.Perm (Fin (d+1)))(y:pV d)(j:Fin (d+1)):
    bSorted σ y j.val=y (σ j):=by simp [bSorted,j.isLt]
theorem b_sorted_last {d:ℕ}(σ:Equiv.Perm (Fin (d+1)))(y:pV d):bSorted σ y (d+1)=0:=by simp [bSorted]
theorem b_omega_nonneg {d:ℕ}(σ:Equiv.Perm (Fin (d+1)))(y:pV d)(hy:y∈pK d)(hs:Antitone (y∘σ))(j:Fin (d+1)):
    0≤bOmega σ y j:=by
  unfold bOmega
  rw [b_sorted_apply]
  apply mul_nonneg (by positivity)
  unfold bSorted
  split
  · rename_i h
    exact sub_nonneg.mpr (hs (show j≤(⟨j.val+1,h⟩:Fin (d+1)) from Nat.le_succ _))
  · exact sub_nonneg.mpr (hy.1 _)

theorem b_tail_telescope (v:ℕ→ℝ)(n i:ℕ)(hi:i≤n):
    (∑ k∈Finset.range n,if i≤k then v k-v (k+1) else 0)=v i-v n:=by
  induction n with
  | zero=>have he:i=0:=by omega
          subst i;simp
  | succ n ih=>
    rw [Finset.sum_range_succ]
    by_cases h:i≤n
    · rw [if_pos h,ih h];ring
    · have he:i=n+1:=by omega
      subst i
      have hz:(∑ k∈Finset.range n,if n+1≤k then v k-v (k+1) else 0)=0:=by
        apply Finset.sum_eq_zero
        intro k hk
        rw [if_neg (by have:=Finset.mem_range.mp hk;omega)]
      rw [hz,if_neg (by omega),zero_add,sub_self]

theorem b_omega_coeff {d:ℕ}(σ:Equiv.Perm (Fin (d+1)))(y:pV d)(i:Fin (d+1)):
    (∑ j:Fin (d+1),if i∈bPrefix σ j then bOmega σ y j/((bPrefix σ j).card:ℝ) else 0)=y i:=by
  simp only [b_prefix_mem,b_prefix_card,bOmega,Nat.cast_add,Nat.cast_one]
  have hh (j:Fin (d+1)):(((j.val:ℝ)+1)*(bSorted σ y j.val-bSorted σ y (j.val+1)))/((j.val:ℝ)+1)=
    bSorted σ y j.val-bSorted σ y (j.val+1):=by field_simp
  simp_rw [hh]
  rw [Fin.sum_univ_eq_sum_range (fun k=>if (σ.symm i).val≤k then bSorted σ y k-bSorted σ y (k+1) else 0) (d+1)]
  rw [b_tail_telescope _ _ _ (by omega),b_sorted_last,sub_zero,b_sorted_apply,σ.apply_symm_apply]

theorem b_chain_reconstruct {d:ℕ}(w:bVert d)(σ:Equiv.Perm (Fin (d+1)))(y:pV d):
    bMix (bSub w σ) (bOmega σ y)=bMix w y:=by
  ext k
  rw [b_mix_eval,b_mix_eval]
  have hterm(j:Fin (d+1)):bOmega σ y j*bSub w σ j k=
      ∑ i:Fin (d+1),(if i∈bPrefix σ j then bOmega σ y j/((bPrefix σ j).card:ℝ) else 0)*w i k:=by
    unfold bSub bFace
    simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    simp_rw [ite_mul,zero_mul]
    rw [←Finset.sum_filter]
    have he:(Finset.univ.filter (fun i=>i∈bPrefix σ j))=bPrefix σ j:=by ext i;simp
    rw [he,←Finset.mul_sum]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,b_omega_coeff]

theorem b_omega_mem {d:ℕ}(σ:Equiv.Perm (Fin (d+1)))(y:pV d)(hy:y∈pK d)(hs:Antitone (y∘σ)):
    bOmega σ y∈pK d:=by
  refine ⟨b_omega_nonneg σ y hy hs,?_⟩
  have h:=congrArg (fun z:pV d=>∑ i,z i) (b_chain_reconstruct (bE (d:=d)) σ y)
  have hw:∀ i,∑ j,bSub (bE (d:=d)) σ i j=1:=fun i=>
    (b_hull_subset (bE (d:=d)) b_basis_mem (b_sub_vertices _ _ i)).2
  change (∑ i,bMix (bSub (bE (d:=d)) σ) (bOmega σ y) i)=∑ i,bMix (bE (d:=d)) y i at h
  rw [b_mix_coord_sum _ _ hw,b_basis_mix,hy.2] at h
  exact h

/-- Math Workspace anchor: h-39dd1cd726f78613
真实重心链细分、排序 ω 望远镜严格覆盖、相邻面重心分解及每轮 d/(d+1) 直径缩减，迭代真实覆盖和正系数终止。 -/
theorem b_sub_cover {d:ℕ}(w:bVert d)(x:pV d)(hx:x∈bHull w):
    ∃ σ:Equiv.Perm (Fin (d+1)),x∈bHull (bSub w σ):=by
  obtain ⟨y,hy,rfl⟩:=hx
  let σ:=Tuple.sort (fun i=> -y i)
  have h:=Tuple.monotone_sort (fun i=> -y i)
  have hσ:Antitone (y∘σ):=by
    intro i j hij
    have H:=h hij
    exact neg_le_neg_iff.mp H
  exact ⟨σ,bOmega σ y,b_omega_mem σ y hy hσ,b_chain_reconstruct w σ y⟩

theorem b_sub_hull_subset {d:ℕ}(w:bVert d)(σ:Equiv.Perm (Fin (d+1))):
    bHull (bSub w σ)⊆bHull w:=by
  intro x hx
  obtain ⟨y,hy,rfl⟩:=hx
  rw [b_sub_is_mix]
  refine ⟨bMix (bSub (bE (d:=d)) σ) y,
    b_mix_mem _ (fun i=>b_hull_subset _ b_basis_mem (b_sub_vertices _ _ i)) y hy,?_⟩
  ext k
  simp only [b_mix_eval,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem b_face_decomp {d:ℕ}(w:bVert d)(F G:Finset (Fin (d+1)))(hFG:F⊆G)(hF:F.Nonempty)(hG:F.card<G.card):
    bFace w G=((F.card:ℝ)/G.card) • bFace w F+(((G.card:ℝ)-(F.card:ℝ))/G.card) • bFace w (G\F):=by
  have hGF:0<(G\F).card:=Finset.card_pos.mpr (Finset.sdiff_nonempty_of_card_lt_card hG)
  have hf:0<(F.card:ℝ):=Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  have hg:0<(G.card:ℝ):=Nat.cast_pos.mpr (by omega)
  have hgf:0<((G\F).card:ℝ):=Nat.cast_pos.mpr hGF
  have he:(G.card:ℝ)-(F.card:ℝ)=((G\F).card:ℝ):=by
    rw [Finset.card_sdiff_of_subset hFG,Nat.cast_sub (Finset.card_le_card hFG)]
  have hsum:(∑ i∈G,w i)=(∑ i∈F,w i)+(∑ i∈G\F,w i):=by
    exact ((Finset.sum_sdiff hFG).symm).trans (add_comm _ _)
  ext j
  simp only [bFace,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Finset.sum_apply]
  rw [he]
  have hh:=congrFun hsum j
  simp only [Finset.sum_apply,Pi.add_apply] at hh
  rw [hh]
  field_simp [hf.ne',hg.ne',hgf.ne']

def bFactor (d:ℕ):ℝ:=(d:ℝ)/(d+1:ℕ)
theorem b_factor_bounds (d:ℕ):0≤bFactor d ∧ bFactor d<1:=by
  constructor
  · unfold bFactor;positivity
  · unfold bFactor
    exact (div_lt_one (by positivity)).mpr (by push_cast;linarith)

theorem b_face_dist {d:ℕ}(w:bVert d)(hw:∀ i,w i∈pK d)(F G:Finset (Fin (d+1)))
    (hFG:F⊆G)(hF:F.Nonempty)(hG:G.Nonempty):
    bDist (bFace w F) (bFace w G)≤bFactor d*bDiam (bHull w):=by
  have hD:= (b_diam_bound (bHull w) (b_hull_nonempty w) (b_hull_subset w hw)).1
  have hnn:=mul_nonneg (b_factor_bounds d).1 hD
  by_cases h:F=G
  · subst G;simpa [b_dist_self] using hnn
  · have hlt:F.card<G.card:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hFG,h⟩)
    have hg:0<(G.card:ℝ):=Nat.cast_pos.mpr (Finset.card_pos.mpr hG)
    have hdiff:(G\F).Nonempty:=Finset.sdiff_nonempty_of_card_lt_card hlt
    have h1:0≤((G.card:ℝ)-F.card)/G.card:=div_nonneg (sub_nonneg.mpr (by exact_mod_cast hlt.le)) hg.le
    have hfac:((G.card:ℝ)-F.card)/G.card≤bFactor d:=by
      have hF1:1≤(F.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hF
      have hGd:(G.card:ℝ)≤((d+1:ℕ):ℝ):=by exact_mod_cast (show G.card≤d+1 by simpa using Finset.card_le_univ G)
      unfold bFactor
      apply (div_le_div_iff₀ hg (by positivity)).mpr
      push_cast at *
      nlinarith [mul_le_mul_of_nonneg_right hF1 (show 0≤(d:ℝ)+1 by positivity)]
    have he:bFace w F-bFace w G=(((G.card:ℝ)-(F.card:ℝ))/G.card) • (bFace w F-bFace w (G\F)):=by
      rw [b_face_decomp w F G hFG hF hlt]
      ext j
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      field_simp [hg.ne']
      ring
    rw [bDist,he,b_norm_smul,abs_of_nonneg h1]
    exact (mul_le_mul_of_nonneg_left (b_dist_le_diam _ (b_hull_subset w hw) _ _ (b_face_mem w F hF) (b_face_mem w _ hdiff)) h1).trans
      (mul_le_mul_of_nonneg_right hfac hD)

theorem b_sub_diam_contract {d:ℕ}(w:bVert d)(hw:∀ i,w i∈pK d)(σ:Equiv.Perm (Fin (d+1))):
    bDiam (bHull (bSub w σ))≤bFactor d*bDiam (bHull w):=by
  apply b_diam_le _ (b_hull_nonempty _) _
  intro x hx y hy
  refine b_hull_dist_bound _ _ ?_ x y hx hy
  intro i j
  rcases le_total i j with h|h
  · exact b_face_dist w hw _ _ (b_prefix_nested σ i j h) (b_prefix_nonempty σ i) (b_prefix_nonempty σ j)
  · rw [b_dist_symm]
    exact b_face_dist w hw _ _ (b_prefix_nested σ j i h) (b_prefix_nonempty σ j) (b_prefix_nonempty σ i)

def bRefine {d:ℕ}(T:Finset (bVert d)):Finset (bVert d):=
  T.biUnion (fun w=>Finset.univ.image (bSub w))
def bCells {d:ℕ}(w:bVert d):ℕ→Finset (bVert d)
  | 0=>{w}
  | j+1=>bRefine (bCells w j)

theorem b_cells_nonempty {d:ℕ}(w:bVert d)(j:ℕ):(bCells w j).Nonempty:=by
  induction j with
  | zero=>simp [bCells]
  | succ j ih=>
    obtain ⟨u,hu⟩:=ih
    exact ⟨bSub u (Equiv.refl _),Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr ⟨Equiv.refl _,Finset.mem_univ _,rfl⟩⟩⟩

theorem b_cells_children {d:ℕ}(w:bVert d)(j:ℕ)(u:bVert d)(hu:u∈bCells w (j+1)):
    ∃ v∈bCells w j,∃ σ:Equiv.Perm (Fin (d+1)),u=bSub v σ:=by
  obtain ⟨v,hv,hu'⟩:=Finset.mem_biUnion.mp hu
  obtain ⟨σ,hσ,he⟩:=Finset.mem_image.mp hu'
  exact ⟨v,hv,σ,he.symm⟩

theorem b_cells_cover {d:ℕ}(w:bVert d)(j:ℕ)(x:pV d)(hx:x∈bHull w):
    ∃ v∈bCells w j,x∈bHull v:=by
  induction j with
  | zero=>exact ⟨w,by simp [bCells],hx⟩
  | succ j ih=>
    obtain ⟨v,hv,hx'⟩:=ih
    obtain ⟨σ,hσ⟩:=b_sub_cover v x hx'
    exact ⟨bSub v σ,Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,rfl⟩⟩,hσ⟩

theorem b_cells_subset {d:ℕ}(w:bVert d)(j:ℕ)(v:bVert d)(hv:v∈bCells w j):bHull v⊆bHull w:=by
  induction j generalizing v with
  | zero=>have h:v=w:=by simpa [bCells] using hv
          subst v;exact fun _ h=>h
  | succ j ih=>
    obtain ⟨u,hu,σ,rfl⟩:=b_cells_children w j v hv
    exact (b_sub_hull_subset u σ).trans (ih u hu)

theorem b_cells_K {d:ℕ}(w:bVert d)(hw:∀ i,w i∈pK d)(j:ℕ)(v:bVert d)(hv:v∈bCells w j):
    ∀ i,v i∈pK d:=fun i=>b_hull_subset w hw (b_cells_subset w j v hv (b_vertex_mem v i))

theorem b_cells_diam {d:ℕ}(w:bVert d)(hw:∀ i,w i∈pK d)(j:ℕ)(v:bVert d)(hv:v∈bCells w j):
    bDiam (bHull v)≤2*(bFactor d)^j:=by
  induction j generalizing v with
  | zero=>
    rw [pow_zero,mul_one]
    have he:v=w:=by simpa [bCells] using hv
    subst v
    exact (b_diam_bound _ (b_hull_nonempty w) (b_hull_subset w hw)).2
  | succ j ih=>
    obtain ⟨u,hu,σ,rfl⟩:=b_cells_children w j v hv
    exact (b_sub_diam_contract u (b_cells_K w hw j u hu) σ).trans
      ((mul_le_mul_of_nonneg_left (ih u hu) (b_factor_bounds d).1).trans_eq (by rw [pow_succ];ring))

theorem b_cells_DMax {d:ℕ}(w:bVert d)(hw:∀ i,w i∈pK d)(j:ℕ):
    bDMax (bCells w j) (b_cells_nonempty w j)≤2*(bFactor d)^j:=by
  unfold bDMax
  apply Finset.max'_le
  intro x hx
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hx
  exact b_cells_diam w hw j v hv

theorem b_standard_diam {d:ℕ}(hd:0<d):bDiam (pK d)=2:=by
  have h:=b_diam_bound (pK d) (p_K_nonempty d) (fun _ hx=>hx)
  apply le_antisymm h.2
  have h0:(0:Fin (d+1))≠(1:Fin (d+1)):=by
    intro h
    have :=congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 1<d+1 by omega)] at this
  have hdist:bDist (bE (0:Fin (d+1))) (bE 1)=2:=by
    unfold bDist bNorm bE
    simp only [Pi.sub_apply]
    have he(i:Fin (d+1)):|(Pi.single 0 (1:ℝ):pV d) i-(Pi.single 1 (1:ℝ):pV d) i|=
        (if i=0 then 1 else 0)+(if i=1 then 1 else 0):=by
      by_cases h:i=0 <;> by_cases h':i=1
      · exact False.elim (h0 (h.symm.trans h'))
      · simp [Pi.single_apply,h,show d≠0 by omega]
      · simp [Pi.single_apply,h',show d≠0 by omega]
      · simp [h,h']
    simp_rw [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    norm_num
  rw [←hdist]
  exact b_dist_le_diam _ (fun _ hx=>hx) _ _ (b_basis_mem _) (b_basis_mem _)

def bCover {d:ℕ}(j:ℕ):Finset (bVert d):=bCells bE j
theorem b_cover_nonempty (d j:ℕ):(bCover (d:=d) j).Nonempty:=b_cells_nonempty _ _
theorem b_cover_covers {d j:ℕ}(x:pV d)(hx:x∈pK d):∃ w∈bCover j,x∈bHull w:=by
  rw [←b_standard_hull] at hx
  exact b_cells_cover _ _ x hx
theorem b_cover_K {d:ℕ}(j:ℕ)(w:bVert d)(hw:w∈bCover j):∀ i,w i∈pK d:=
  b_cells_K bE b_basis_mem j w hw
theorem b_cover_DMax (d j:ℕ):bDMax (bCover (d:=d) j) (b_cover_nonempty d j)≤2*bFactor d^j:=
  b_cells_DMax bE b_basis_mem j

theorem b_cover_monotone {d n:ℕ}(b:bCoeff d)(j:ℕ):
    bLow n b (bCover j) (b_cover_nonempty d j)≤bLow n b (bCover (j+1)) (b_cover_nonempty d (j+1)) ∧
    bHigh n b (bCover (j+1)) (b_cover_nonempty d (j+1))≤bHigh n b (bCover j) (b_cover_nonempty d j):=by
  apply b_nested_monotone
  intro w hw
  obtain ⟨u,hu,σ,rfl⟩:=b_cells_children (bE (d:=d)) j w hw
  exact ⟨u,hu,bSub bE σ,fun i=>b_hull_subset _ b_basis_mem (b_sub_vertices _ _ i),b_sub_is_mix u σ⟩

theorem b_cover_error {d n:ℕ}(b:bCoeff d)(j:ℕ)(l u B:ℝ)(hB:0≤ B)(hb:∀ a∈sCounts d n,|b a|≤B)
    (hl:∃ x∈pK d,bP n b x=l)(hu:∃ x∈pK d,bP n b x=u)(hR:∀ x∈pK d,bP n b x∈Set.Icc l u):
    l-2*(n:ℝ)*B*bFactor d^j≤bLow n b (bCover j) (b_cover_nonempty d j) ∧
    bLow n b (bCover j) (b_cover_nonempty d j)≤l ∧
    u≤bHigh n b (bCover j) (b_cover_nonempty d j) ∧
    bHigh n b (bCover j) (b_cover_nonempty d j)≤u+2*(n:ℝ)*B*bFactor d^j:=by
  have h:=b_global_error b (bCover j) (b_cover_nonempty d j)
    (b_cover_K j) (fun x hx=>b_cover_covers x hx) l u hl hu hR B hB hb
  have hh:=mul_le_mul_of_nonneg_left (b_cover_DMax d j) (show 0≤(n:ℝ)*B by positivity)
  exact ⟨by linarith only [h.2.2.2.1,hh],h.1,h.2.2.1,by linarith only [h.2.2.2.2,hh]⟩

theorem b_cover_converges {d n:ℕ}(b:bCoeff d)(l u B:ℝ)(hB:0≤ B)(hb:∀ a∈sCounts d n,|b a|≤B)
    (hl:∃ x∈pK d,bP n b x=l)(hu:∃ x∈pK d,bP n b x=u)(hR:∀ x∈pK d,bP n b x∈Set.Icc l u):
    Tendsto (fun j=>bLow n b (bCover j) (b_cover_nonempty d j)) atTop (𝓝 l) ∧
    Tendsto (fun j=>bHigh n b (bCover j) (b_cover_nonempty d j)) atTop (𝓝 u):=by
  have ht:Tendsto (fun j:ℕ=>2*(n:ℝ)*B*bFactor d^j) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (b_factor_bounds d).1 (b_factor_bounds d).2).const_mul (2*(n:ℝ)*B)
  have h(j:ℕ):=b_cover_error b j l u B hB hb hl hu hR
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub ht) tendsto_const_nhds (fun j=>(h j).1) (fun j=>(h j).2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using tendsto_const_nhds.add ht) (fun j=>(h j).2.2.1) (fun j=>(h j).2.2.2)⟩

theorem b_cover_positive {d n:ℕ}(b:bCoeff d)(μ B:ℝ)(_hμ:0<μ)(hB:0≤ B)(hb:∀ a∈sCounts d n,|b a|≤B)
    (hP:∀ x∈pK d,μ≤bP n b x)(j:ℕ)(hj:2*(n:ℝ)*B*bFactor d^j<μ):
    ∀ w∈bCover j,∀ a∈sCounts d n,0<bLocal n b w a:=by
  intro w hw a ha
  have hK:=b_cover_K j w hw
  have h:=b_local_error b w hK B hB hb (w 0) (b_vertex_mem w 0) a
  have hd:=mul_le_mul_of_nonneg_left (b_cells_diam (bE (d:=d)) b_basis_mem j w hw) (show 0≤(n:ℝ)*B by positivity)
  exact by linarith only [(abs_le.mp h).1,hd,hj,hP (w 0) (hK 0)]
theorem b_cover_terminates {d n:ℕ}(b:bCoeff d)(hP:∀ x∈pK d,0<bP n b x):
    ∃ j:ℕ,∀ w∈bCover j,∀ a∈sCounts d n,0<bLocal n b w a:=by
  obtain ⟨l,u,hl,hu,hR⟩:=b_global_extrema n b
  obtain ⟨x,hx,he⟩:=hl
  have hμ:0<l:=by rw [←he];exact hP x hx
  let B:=bAbsMax n b
  have ht:Tendsto (fun j:ℕ=>2*(n:ℝ)*B*bFactor d^j) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (b_factor_bounds d).1 (b_factor_bounds d).2).const_mul (2*(n:ℝ)*B)
  obtain ⟨j,hj⟩:=(ht.eventually (gt_mem_nhds hμ)).exists
  exact ⟨j,b_cover_positive b l B hμ (b_abs_max_nonneg n b) (b_abs_max_bound n b) (fun x hx=>(hR x hx).1) j hj⟩

-- Explicit quadratic blossom, including repeated vertices.
theorem b_quad_hist {d:ℕ}(i j:Fin (d+1)):
    sH (![i,j]:sΩ d 2)=(Pi.single i 1: pMulti d)+Pi.single j 1:=by
  ext k
  rw [s_hist_apply,Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Pi.add_apply,Pi.single_apply]
  by_cases hi:k=i <;> by_cases hj:k=j <;> simp [hi,hj,eq_comm,Ne.symm]
/-- Math Workspace anchor: h-13ec31b555773162
实际 n=2 的双重颜色求和式、交换对称、固定另一输入线性及对角线实际值。 -/
theorem b_quad_formula {d:ℕ}(b:bCoeff d)(v w:pV d):
    bBlossom b (![v,w]:Fin 2→pV d)=∑ i,∑ j,b (Pi.single i 1+Pi.single j 1)*v i*w j:=by
  unfold bBlossom
  let e:Fin (d+1)×Fin (d+1)≃sΩ d 2:=
    { toFun:=fun q=>![q.1,q.2], invFun:=fun a=>(a 0,a 1)
      left_inv:=fun q=>rfl, right_inv:=fun a=>by funext i;fin_cases i <;> rfl }
  rw [←Fintype.sum_equiv e _ _ (fun _=>rfl),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [e,b_quad_hist,Fin.prod_univ_two,mul_assoc]
theorem b_quad_symmetric {d:ℕ}(b:bCoeff d)(v w:pV d):
    bBlossom b (![v,w]:Fin 2→pV d)=bBlossom b (![w,v]:Fin 2→pV d):=by
  rw [b_quad_formula,b_quad_formula,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (Pi.single j 1+Pi.single i 1:pMulti d)=Pi.single i 1+Pi.single j 1 from add_comm _ _]
  ring
theorem b_quad_diagonal {d:ℕ}(b:bCoeff d)(x:pV d):
    bBlossom b (![x,x]:Fin 2→pV d)=bP 2 b x:=by
  rw [show (![x,x]:Fin 2→pV d)=(fun _=>x) by funext i;fin_cases i <;> rfl,b_diagonal]
theorem b_quad_multiaffine {d:ℕ}(b:bCoeff d)(v w z:pV d)(a c:ℝ):
    bBlossom b (![a • v+c • w,z]:Fin 2→pV d)=a*bBlossom b (![v,z]:Fin 2→pV d)+c*bBlossom b (![w,z]:Fin 2→pV d):=by
  simp only [b_quad_formula,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def bSquareCoeff (a:pMulti 1):ℝ:=if a=![1,1] then -1 else 1
def bMid:pV 1:=fun _=>1/2
def bLeft:bVert 1:=![bE 0,bMid]
def bRight:bVert 1:=![bMid,bE 1]
theorem b_mid_mem:bMid∈pK 1:=by
  constructor
  · intro i;norm_num [bMid]
  · change (∑ i:Fin 2,(1/2:ℝ))=1
    norm_num
theorem b_square_blossom (v w:pV 1):
    bBlossom bSquareCoeff (![v,w]:Fin 2→pV 1)=v 0*w 0-(v 0*w 1+v 1*w 0)+v 1*w 1:=by
  rw [b_quad_formula,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  have h00:(Pi.single 0 1+Pi.single 0 1:pMulti 1)=![2,0]:=by decide
  have h01:(Pi.single 0 1+Pi.single 1 1:pMulti 1)=![1,1]:=by decide
  have h10:(Pi.single 1 1+Pi.single 0 1:pMulti 1)=![1,1]:=by decide
  have h11:(Pi.single 1 1+Pi.single 1 1:pMulti 1)=![0,2]:=by decide
  rw [h00,h01,h10,h11]
  norm_num [bSquareCoeff]
  ring
theorem b_square_eval (x:pV 1):bP 2 bSquareCoeff x=(x 0-x 1)^2:=by
  rw [←b_quad_diagonal,b_square_blossom]
  ring
/-- Math Workspace anchor: h-37f0299c1c5b1e94
真实二次双变量 blossom 计算两个半区的三系数(1,0,0)和(0,0,1)，中点恰为零。 -/
theorem b_square_half_coeffs:
    bLocal 2 bSquareCoeff bLeft ![2,0]=1 ∧
    bLocal 2 bSquareCoeff bLeft ![1,1]=0 ∧
    bLocal 2 bSquareCoeff bLeft ![0,2]=0 ∧
    bLocal 2 bSquareCoeff bRight ![2,0]=0 ∧
    bLocal 2 bSquareCoeff bRight ![1,1]=0 ∧
    bLocal 2 bSquareCoeff bRight ![0,2]=1:=by
  have h00:sH (![0,0]:sΩ 1 2)=![2,0]:=by rw [b_quad_hist];decide
  have h01:sH (![0,1]:sΩ 1 2)=![1,1]:=by rw [b_quad_hist];decide
  have h11:sH (![1,1]:sΩ 1 2)=![0,2]:=by rw [b_quad_hist];decide
  rw [←h00,←h01,←h11]
  simp only [b_local_seq]
  have he(w:bVert 1)(i j:Fin 2):(w∘(![i,j]:Fin 2→Fin 2))=![w i,w j]:=by
    funext k;fin_cases k <;> rfl
  simp_rw [he,b_square_blossom]
  norm_num [bLeft,bRight,bMid,bE,Pi.single_apply]

theorem b_square_halves_nonneg:
    (∀ a∈sCounts 1 2,0≤bLocal 2 bSquareCoeff bLeft a) ∧
    (∀ a∈sCounts 1 2,0≤bLocal 2 bSquareCoeff bRight a) ∧
    bP 2 bSquareCoeff bMid=0 :=by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=b_square_half_coeffs
  refine ⟨?_,?_,by rw [b_square_eval];norm_num [bMid]⟩
  · intro a ha
    rw [p_counts_two_dim_one] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with he|he|he <;> rw [he] <;> linarith
  · intro a ha
    rw [p_counts_two_dim_one] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with he|he|he <;> rw [he] <;> linarith

theorem b_square_halves_eval (y:pV 1)(_hy:y∈pK 1):
    bP 2 bSquareCoeff (bMix bLeft y)=(y 0)^2 ∧ bP 2 bSquareCoeff (bMix bRight y)=(y 1)^2:=by
  rw [b_sub_eval,b_sub_eval,bP,bP,p_counts_two_dim_one]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=b_square_half_coeffs
  simp [Finset.sum_insert,Finset.sum_singleton,h1,h2,h3,h4,h5,h6,sWeight,Fin.prod_univ_two,Nat.multinomial_univ_two]
/-- Math Workspace anchor: h-72bab9958b414fe5
真实 (x₀−x₁)^2 原 Bernstein 系数(1,−1,1)，两个半区重心细分给非负真实全域证书，实际零点和任意有限升阶负系数。 -/
theorem b_square_half_cover (x:pV 1)(hx:x∈pK 1):x∈bHull bLeft ∨ x∈bHull bRight:=by
  have hsum:x 0+x 1=1:=by simpa [Fin.sum_univ_two] using hx.2
  by_cases h:x 1≤1/2
  · left
    let y:pV 1:=![1-2*x 1,2*x 1]
    refine ⟨y,?_,?_⟩
    · constructor
      · intro i;fin_cases i <;> dsimp [y] <;> linarith [hx.1 1]
      · change (∑ i:Fin 2,y i)=1
        rw [Fin.sum_univ_two]
        dsimp [y];ring
    · ext i;fin_cases i <;> simp [b_mix_eval,bLeft,bMid,bE,y,Fin.sum_univ_two] <;> linarith
  · right
    let y:pV 1:=![2-2*x 1,2*x 1-1]
    refine ⟨y,?_,?_⟩
    · constructor
      · intro i;fin_cases i <;> dsimp [y] <;> linarith [hx.1 0]
      · change (∑ i:Fin 2,y i)=1
        rw [Fin.sum_univ_two]
        dsimp [y];ring
    · ext i;fin_cases i <;> simp [b_mix_eval,bRight,bMid,bE,y,Fin.sum_univ_two] <;> linarith

theorem b_square_half_certificate:
    (∀ x∈pK 1,0≤bP 2 bSquareCoeff x) ∧ ∃ x∈pK 1,bP 2 bSquareCoeff x=0:=by
  refine ⟨?_,⟨bMid,b_mid_mem,b_square_halves_nonneg.2.2⟩⟩
  intro x hx
  rcases b_square_half_cover x hx with hl|hr
  · obtain ⟨y,hy,rfl⟩:=hl
    rw [b_sub_eval,bP]
    exact Finset.sum_nonneg (fun a ha=>mul_nonneg (b_square_halves_nonneg.1 a ha) (s_weight_nonneg _ hy.1 a))
  · obtain ⟨y,hy,rfl⟩:=hr
    rw [b_sub_eval,bP]
    exact Finset.sum_nonneg (fun a ha=>mul_nonneg (b_square_halves_nonneg.2.1 a ha) (s_weight_nonneg _ hy.1 a))

theorem b_square_polynomial_eq (x:pV 1):bP 2 bSquareCoeff x=MvPolynomial.eval x (pHom 2 (pShiftedCoeff 0)):=by
  rw [b_square_eval,p_shifted_eval]
  ring

theorem b_square_no_elevation {n:ℕ}(hn:2≤n):
    ∃ a∈sCounts 1 n,pCoef n 2 (pShiftedCoeff 0) a<0:=p_square_negative hn

/-- Math Workspace anchor: h-579f246d8ccb7e42
d=2,n=3,B=2,μ≥1/4，实际第10轮全部局部系数严格正；由此特定充分界第9轮及以前不足。 -/
theorem b_dimension_two_ten (b:bCoeff 2)(hb:∀ a∈sCounts 2 3,|b a|≤2)
    (hp:∀ x∈pK 2,1/4≤bP 3 b x):
    (∀ w∈bCover 10,∀ a∈sCounts 2 3,0<bLocal 3 b w a) ∧
    (12:ℝ)*bFactor 2^10<1/4 ∧
    (∀ j≤9,1/4≤(12:ℝ)*bFactor 2^j):=by
  refine ⟨b_cover_positive b (1/4) 2 (by norm_num) (by norm_num) hb hp 10 (by norm_num [bFactor]),
    by norm_num [bFactor],?_⟩
  intro j hj
  have hf:0≤bFactor 2 ∧ bFactor 2≤1:=⟨(b_factor_bounds 2).1,(b_factor_bounds 2).2.le⟩
  have h:=pow_le_pow_of_le_one hf.1 hf.2 hj
  exact (show (1/4:ℝ)≤12*bFactor 2^9 by norm_num [bFactor]).trans (mul_le_mul_of_nonneg_left h (by norm_num))

end
end MathLibrary.ApproximationTheory.SimplexBlossom
