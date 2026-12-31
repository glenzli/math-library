-- Static Ch74.1 general positive REAL weights, not merely previous w_i≥1.
import MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
import MathLibrary.ApproximationTheory.SparseCombination

namespace MathLibrary.ApproximationTheory.WeightedSparseCombination
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SparseCombination
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open Set Function
open scoped BigOperators Classical
noncomputable section

def uBound {d:ℕ}(w:Fin d→ℝ)(L:ℝ):ℕ:=∑ i,⌊L/w i⌋₊
def uIndex {d:ℕ}(w:Fin d→ℝ)(L:ℝ):Finset (Fin d→ℕ):=
  (nRect d (uBound w L)).filter (fun l=>jCost w l≤L)
def uRule {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(f:(Fin d→ℝ)→ℂ):ℂ:=∑ l∈uIndex w L,mD l f
def uWeight {d:ℕ}(w:Fin d→ℝ)(S:Finset (Fin d)):ℝ:=∑ i∈S,w i
def uTake {d:ℕ}(w:Fin d→ℝ)(T:ℝ):Finset (Finset (Fin d)):=
  (Finset.univ:Finset (Fin d)).powerset.filter (fun S=>uWeight w S≤T)
def uCoeff {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(j:Fin d→ℕ):ℤ:=
  ∑ S∈uTake w (L-jCost w j),(-1:ℤ)^S.card

theorem u_coordinate_le {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (l:Fin d→ℕ)(hl:jCost w l≤L)(i:Fin d):l i≤⌊L/w i⌋₊:=by
  have hsingle:w i*(l i:ℝ)≤jCost w l:=by
    unfold jCost
    exact Finset.single_le_sum (fun j _=>mul_nonneg (hw j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)
  have hi:(l i:ℝ)≤L/w i:=(le_div_iff₀ (hw i)).mpr (by rw [mul_comm];exact hsingle.trans hl)
  exact (Nat.le_floor_iff (div_nonneg hL (hw i).le)).mpr hi

theorem u_index_mem {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)(l:Fin d→ℕ):
    l∈uIndex w L↔jCost w l≤L:=by
  simp only [uIndex,Finset.mem_filter,n_rect_mem]
  constructor
  · exact And.right
  · intro hl
    refine ⟨fun i=>(u_coordinate_le hw hL l hl i).trans ?_,hl⟩
    unfold uBound
    exact Finset.single_le_sum (f:=fun j:Fin d=>⌊L/w j⌋₊) (fun j _=>Nat.zero_le _) (Finset.mem_univ i)

theorem u_index_coordinate {d:ℕ}{w:Fin d→ℝ}{L:ℝ}{l:Fin d→ℕ}(hl:l∈uIndex w L)(i:Fin d):
    l i≤uBound w L:=(n_rect_mem l).mp (Finset.mem_filter.mp hl).1 i

theorem u_index_downward {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    {a b:Fin d→ℕ}(hb:b∈uIndex w L)(hab:∀ i,a i≤b i):a∈uIndex w L:=by
  apply (u_index_mem hw hL a).mpr
  have h:jCost w a≤jCost w b:=by
    unfold jCost
    exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (by exact_mod_cast hab i) (hw i).le)
  exact h.trans ((u_index_mem hw hL b).mp hb)

theorem u_index_bridge {d L:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i):uIndex w (L:ℝ)=jIndex w L:=by
  ext j
  rw [u_index_mem (fun i=>(zero_lt_one.trans_le (hw i))) (Nat.cast_nonneg _),j_index_mem hw]

theorem u_rule_bridge {d L:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i)(f:(Fin d→ℝ)→ℂ):
    uRule w (L:ℝ) f=jRule w L f:=by rw [uRule,jRule,u_index_bridge hw]

theorem u_weight_nonneg {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,0<w i)(S:Finset (Fin d)):0≤uWeight w S:=
  Finset.sum_nonneg (fun i _=>(hw i).le)

theorem u_weight_le_total {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,0<w i)(S:Finset (Fin d)):
    uWeight w S≤uWeight w Finset.univ:=by
  unfold uWeight
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _=>(hw i).le)

theorem u_take_mem {d:ℕ}(w:Fin d→ℝ)(T:ℝ)(S:Finset (Fin d)):
    S∈uTake w T↔uWeight w S≤T:=by simp [uTake]

theorem u_cost_plus {d:ℕ}(w:Fin d→ℝ)(j:Fin d→ℕ)(S:Finset (Fin d)):
    jCost w (yPlus j S)=jCost w j+uWeight w S:=by
  unfold jCost yPlus uWeight
  simp only [Nat.cast_add,mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  calc
    _=∑ i,if i∈S then w i else 0:=Finset.sum_congr rfl (fun i _=>by by_cases hi:i∈S <;> simp [hi])
    _=_:=by rw [←Finset.sum_filter];simp

theorem u_cost_minus {d:ℕ}(w:Fin d→ℝ)(l:Fin d→ℕ)(S:Finset (Fin d))(h:S∈yAllowed l):
    jCost w l=jCost w (yMinus l S)+uWeight w S:=by
  rw [←u_cost_plus,y_minus_plus l S h]

def uLeft {d:ℕ}(w:Fin d→ℝ)(L:ℝ):Finset (Σ _ : Fin d→ℕ,Finset (Fin d)):=(uIndex w L).sigma yAllowed
def uRight {d:ℕ}(w:Fin d→ℝ)(L:ℝ):Finset (Σ _ : Fin d→ℕ,Finset (Fin d)):=
  (uIndex w L).sigma (fun j=>uTake w (L-jCost w j))

theorem u_left_mem {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (p:Σ _ : Fin d→ℕ,Finset (Fin d)):
    p∈uLeft w L↔jCost w p.1≤L ∧ p.2∈yAllowed p.1:=by
  simp only [uLeft,Finset.mem_sigma,u_index_mem hw hL]

theorem u_right_mem {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (p:Σ _ : Fin d→ℕ,Finset (Fin d)):
    p∈uRight w L↔jCost w p.1+uWeight w p.2≤L:=by
  simp only [uRight,Finset.mem_sigma,u_index_mem hw hL,u_take_mem]
  have hn:=u_weight_nonneg hw p.2
  constructor <;> intro H
  · linarith [H.1,H.2]
  · exact ⟨by linarith,by linarith⟩

theorem u_pair_forward {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (p:Σ _ : Fin d→ℕ,Finset (Fin d))(hp:p∈uLeft w L):yPairMinus p∈uRight w L:=by
  obtain ⟨hl,hA⟩:=(u_left_mem hw hL p).mp hp
  apply (u_right_mem hw hL _).mpr
  change jCost w (yMinus p.1 p.2)+uWeight w p.2≤L
  rw [←u_cost_minus w p.1 p.2 hA]
  exact hl

theorem u_pair_backward {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (p:Σ _ : Fin d→ℕ,Finset (Fin d))(hp:p∈uRight w L):yPairPlus p∈uLeft w L:=by
  have H: jCost w p.1+uWeight w p.2≤L:=(u_right_mem hw hL p).mp hp
  apply (u_left_mem hw hL _).mpr
  refine ⟨?_,y_plus_allowed _ _⟩
  change jCost w (yPlus p.1 p.2)≤L
  rw [u_cost_plus]
  exact H

theorem u_pair_inverse_left {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (p:Σ _ : Fin d→ℕ,Finset (Fin d))(hp:p∈uLeft w L):yPairPlus (yPairMinus p)=p:=by
  obtain ⟨l,S⟩:=p
  have h:S∈yAllowed l:=((u_left_mem hw hL ⟨l,S⟩).mp hp).2
  simp only [yPairPlus,yPairMinus,y_minus_plus l S h]

theorem u_pair_reindex {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)(f:(Fin d→ℝ)→ℂ):
    (∑ p∈uLeft w L,(-1:ℂ)^p.2.card*yQ (yMinus p.1 p.2) f)=
      ∑ p∈uRight w L,(-1:ℂ)^p.2.card*yQ p.1 f:=by
  exact Finset.sum_bij' (fun p _=>yPairMinus p) (fun p _=>yPairPlus p)
    (u_pair_forward hw hL) (u_pair_backward hw hL)
    (fun p hp=>u_pair_inverse_left hw hL p hp) (fun p _=>y_pair_inverse_right p) (fun p _=>rfl)

theorem u_coeff_cast {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(j:Fin d→ℕ):
    (uCoeff w L j:ℂ)=∑ S∈uTake w (L-jCost w j),(-1:ℂ)^S.card:=by
  unfold uCoeff
  push_cast
  rfl

theorem u_coeff_indicator {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(j:Fin d→ℕ):
    uCoeff w L j=∑ S∈(Finset.univ:Finset (Fin d)).powerset,
      if uWeight w S≤L-jCost w j then (-1:ℤ)^S.card else 0:=by
  unfold uCoeff uTake
  rw [Finset.sum_filter]

theorem u_subset_count (d:ℕ):((Finset.univ:Finset (Fin d)).powerset).card=2^d:=by
  rw [Finset.card_powerset,Finset.card_univ,Fintype.card_fin]

theorem u_regroup {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)(f:(Fin d→ℝ)→ℂ):
    uRule w L f=∑ j∈uIndex w L,(uCoeff w L j:ℂ)*yQ j f:=by
  calc
    _=(∑ l∈uIndex w L,∑ S∈yAllowed l,(-1:ℂ)^S.card*yQ (yMinus l S) f):=
      Finset.sum_congr rfl (fun l hl=>y_D_expansion (R:=uBound w L) l (u_index_coordinate hl) f)
    _=(∑ p∈uLeft w L,(-1:ℂ)^p.2.card*yQ (yMinus p.1 p.2) f):=Finset.sum_sigma' _ _ _
    _=(∑ p∈uRight w L,(-1:ℂ)^p.2.card*yQ p.1 f):=u_pair_reindex hw hL f
    _=(∑ j∈uIndex w L,∑ S∈uTake w (L-jCost w j),(-1:ℂ)^S.card*yQ j f):=Finset.sum_sigma _ _ _
    _=_:=Finset.sum_congr rfl (fun j _=>by rw [←Finset.sum_mul,u_coeff_cast])

theorem u_cost_const {d:ℕ}(a:ℝ)(j:Fin d→ℕ):jCost (fun _=>a) j=a*(mLevel j:ℝ):=by
  unfold jCost mLevel
  rw [Nat.cast_sum,Finset.mul_sum]

theorem u_weight_const {d:ℕ}(a:ℝ)(S:Finset (Fin d)):uWeight (fun _=>a) S=a*(S.card:ℝ):=by
  unfold uWeight
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

theorem u_index_const {d:ℕ}{a L:ℝ}(ha:0<a)(hL:0≤L):
    uIndex (fun _:Fin d=>a) L=oSparse d ⌊L/a⌋₊:=by
  ext j
  rw [u_index_mem (fun _=>ha) hL,u_cost_const,o_sparse_mem,Nat.le_floor_iff (div_nonneg hL ha.le),le_div_iff₀ ha,mul_comm a]

theorem u_rule_const {d:ℕ}{a L:ℝ}(ha:0<a)(hL:0≤L)(f:(Fin d→ℝ)→ℂ):
    uRule (fun _=>a) L f=oA ⌊L/a⌋₊ f:=by rw [uRule,u_index_const ha hL,oA]

theorem u_take_const {d:ℕ}{a L:ℝ}(ha:0<a)(hL:0≤L)(j:Fin d→ℕ)
    (hj:j∈uIndex (fun _=>a) L):
    uTake (fun _=>a) (L-jCost (fun _=>a) j)=yTake d (⌊L/a⌋₊-mLevel j):=by
  have hmem:j∈oSparse d ⌊L/a⌋₊:=by rw [←u_index_const ha hL];exact hj
  have hj':mLevel j≤⌊L/a⌋₊:=(o_sparse_mem j).mp hmem
  ext S
  rw [u_take_mem,u_weight_const,u_cost_const,y_take_mem]
  have haux:a*(S.card:ℝ)≤L-a*(mLevel j:ℝ)↔(mLevel j+S.card:ℕ)≤⌊L/a⌋₊:=by
    rw [Nat.le_floor_iff (div_nonneg hL ha.le),le_div_iff₀ ha,Nat.cast_add]
    constructor <;> intro h <;> nlinarith only [h]
  rw [haux]
  omega

theorem u_coeff_const {d:ℕ}{a L:ℝ}(ha:0<a)(hL:0≤L)(j:Fin d→ℕ)(hj:j∈uIndex (fun _=>a) L):
    (uCoeff (fun _=>a) L j:ℂ)=yCoeff d (⌊L/a⌋₊-mLevel j):=by
  rw [u_coeff_cast,u_take_const ha hL j hj,yCoeff]

-- First exact independent source object 7–19; all positive weights, not restricted to ≥1.
/-- Math Workspace anchor: h-b4b77d8a57ae0f1a
任意正实权重（包括小于1的权重）及非负实预算，真实加权差值索引的有限枚举与成员等价，实际差值张量展开、合法子集双射、真实整数交错组合系数与有限2^d指示式、相等正权重退化为截断二项式。 -/
theorem u_combination_complete {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L):
    (∀ l,l∈uIndex w L↔jCost w l≤L) ∧
    (∀ l (f:(Fin d→ℝ)→ℂ),mD l f=∑ S∈yAllowed l,(-1:ℂ)^S.card*yQ (yMinus l S) f) ∧
    (∀ j (S:Finset (Fin d)),jCost w (yPlus j S)=jCost w j+uWeight w S) ∧
    (∀ f:(Fin d→ℝ)→ℂ,uRule w L f=∑ j∈uIndex w L,(uCoeff w L j:ℂ)*yQ j f) ∧
    (∀ j,uCoeff w L j=∑ S∈(Finset.univ:Finset (Fin d)).powerset,
      if uWeight w S≤L-jCost w j then (-1:ℤ)^S.card else 0) ∧
    ((Finset.univ:Finset (Fin d)).powerset).card=2^d ∧
    (∀ a>0,∀ j∈uIndex (fun _:Fin d=>a) L,
      (uCoeff (fun _=>a) L j:ℂ)=if ⌊L/a⌋₊-mLevel j<d then
        (-1:ℂ)^(⌊L/a⌋₊-mLevel j)*((d-1).choose (⌊L/a⌋₊-mLevel j):ℂ) else 0):=by
  exact ⟨u_index_mem hw hL,fun l f=>y_D_expansion (R:=mLevel l) l (o_level_coordinate l) f,
    u_cost_plus w,u_regroup hw hL,u_coeff_indicator w L,u_subset_count d,fun a ha j hj=>
      (u_coeff_const ha hL j hj).trans (y_coeff_closed hd _)⟩

-- Independent outside/inside vanishing, and true outer band.
def uBoundary {d:ℕ}(w:Fin d→ℝ)(L:ℝ):Finset (Fin d→ℕ):=
  (uIndex w L).filter (fun j=>L-uWeight w Finset.univ<jCost w j)

theorem u_coeff_outside {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(j:Fin d→ℕ)(hj:L<jCost w j):
    uCoeff w L j=0:=by
  have ht:uTake w (L-jCost w j)=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    have H: uWeight w S≤L-jCost w j:=(u_take_mem _ _ _).mp hS
    linarith [u_weight_nonneg hw S]
  rw [uCoeff,ht,Finset.sum_empty]

theorem u_take_all {d:ℕ}{w:Fin d→ℝ}{T:ℝ}(hw:∀ i,0<w i)(hT:uWeight w Finset.univ≤T):
    uTake w T=(Finset.univ:Finset (Fin d)).powerset:=by
  ext S
  simp only [u_take_mem,Finset.mem_powerset,Finset.subset_univ,iff_true]
  exact (u_weight_le_total hw S).trans hT

theorem u_coeff_inside {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(j:Fin d→ℕ)
    (hj:jCost w j≤L-uWeight w Finset.univ):uCoeff w L j=0:=by
  have hT:uWeight w Finset.univ≤L-jCost w j:=by linarith
  have ht:=u_take_all hw hT
  have hY:yTake d d=(Finset.univ:Finset (Fin d)).powerset:=by
    ext S
    simp only [y_take_mem,Finset.mem_powerset,Finset.subset_univ,iff_true]
    simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hc:(uCoeff w L j:ℂ)=yCoeff d d:=by rw [u_coeff_cast,ht,yCoeff,hY]
  rw [y_coeff_closed hd,if_neg (lt_irrefl d)] at hc
  exact_mod_cast hc

theorem u_boundary_mem {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)(j:Fin d→ℕ):
    j∈uBoundary w L↔L-uWeight w Finset.univ<jCost w j ∧ jCost w j≤L:=by
  simp only [uBoundary,Finset.mem_filter,u_index_mem hw hL,and_comm]

theorem u_coeff_band {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)(j:Fin d→ℕ)
    (hj:uCoeff w L j≠0):j∈uBoundary w L:=by
  apply (u_boundary_mem hw hL j).mpr
  exact ⟨lt_of_not_ge (fun h=>hj (u_coeff_inside hd hw j h)),le_of_not_gt (fun h=>hj (u_coeff_outside hw j h))⟩

theorem u_band_formula {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)(f:(Fin d→ℝ)→ℂ):
    uRule w L f=∑ j∈uBoundary w L,(uCoeff w L j:ℂ)*yQ j f:=by
  rw [u_regroup hw hL]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j hj hnot
  have hz:uCoeff w L j=0:=by by_contra hn;exact hnot (u_coeff_band hd hw hL j hn)
  simp [hz]

/-- Math Workspace anchor: h-a734c8b4b3b129ba
实际非零组合系数仅在固定宽外带 L−W<jCost≤L 内；预算外无子集、深内全部子集交错和零。真实规则可仅对外带求和。 -/
theorem u_boundary_complete {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L):
    (∀ j,jCost w j≤L-uWeight w Finset.univ→uCoeff w L j=0) ∧
    (∀ j,j∈uBoundary w L↔L-uWeight w Finset.univ<jCost w j ∧ jCost w j≤L) ∧
    (∀ j,uCoeff w L j≠0→j∈uBoundary w L) ∧
    (∀ f:(Fin d→ℝ)→ℂ,uRule w L f=∑ j∈uBoundary w L,(uCoeff w L j:ℂ)*yQ j f):=
  ⟨u_coeff_inside hd hw,u_boundary_mem hw hL,u_coeff_band hd hw hL,u_band_formula hd hw hL⟩

-- Full paired Exercise1, exact statement includes actual subset origin and both zero cases.
/-- Math Workspace anchor: h-1c460ef09a6cfd59
完整配答1：真实张量差值逐维展开、合法子集产生和反推层级、预算等价、真实整数系数指示式、外部与深内消失及非零边带。 -/
theorem u_ex1 {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L):
    (∀ l (f:(Fin d→ℝ)→ℂ),mD l f=∑ S∈yAllowed l,(-1:ℂ)^S.card*yQ (yMinus l S) f) ∧
    (∀ l (S:Finset (Fin d)),S∈yAllowed l→yPlus (yMinus l S) S=l) ∧
    (∀ j (S:Finset (Fin d)),yMinus (yPlus j S) S=j ∧ S∈yAllowed (yPlus j S) ∧
      (yPlus j S∈uIndex w L↔uWeight w S≤L-jCost w j)) ∧
    (∀ f:(Fin d→ℝ)→ℂ,uRule w L f=∑ j∈uIndex w L,(uCoeff w L j:ℂ)*yQ j f) ∧
    (∀ j,uCoeff w L j=∑ S∈(Finset.univ:Finset (Fin d)).powerset,
      if uWeight w S≤L-jCost w j then (-1:ℤ)^S.card else 0) ∧
    (∀ j,L<jCost w j→uCoeff w L j=0) ∧
    (∀ j,jCost w j≤L-uWeight w Finset.univ→uCoeff w L j=0) ∧
    (∀ j,uCoeff w L j≠0→L-uWeight w Finset.univ<jCost w j ∧ jCost w j≤L):=by
  refine ⟨fun l f=>y_D_expansion (R:=mLevel l) l (o_level_coordinate l) f,y_minus_plus,
    ?_,u_regroup hw hL,u_coeff_indicator w L,u_coeff_outside hw,u_coeff_inside hd hw,?_⟩
  · intro j S
    refine ⟨y_plus_minus j S,y_plus_allowed j S,?_⟩
    rw [u_index_mem hw hL,u_cost_plus]
    constructor <;> intro h <;> linarith
  · intro j hj
    exact (u_boundary_mem hw hL j).mp (u_coeff_band hd hw hL j hj)

end
end MathLibrary.ApproximationTheory.WeightedSparseCombination
