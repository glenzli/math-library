-- Static Ch74.2 32–47 and complete Exercise2: actual positive-real weighted outer-band cardinality.
import MathLibrary.ApproximationTheory.WeightedSparseParity
import Mathlib.Data.Int.Interval

namespace MathLibrary.ApproximationTheory.WeightedSparseBandCount
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.WeightedSparseCombination
open MathLibrary.ApproximationTheory.WeightedSparseParity
open Set Function
open scoped BigOperators Classical
noncomputable section

def bPrefix {n:ℕ}(i:Fin (n+1))(j:Fin (n+1)→ℕ):Fin n→ℕ:=fun k=>j (i.succAbove k)
def bA {n:ℕ}(w:Fin (n+1)→ℝ)(i:Fin (n+1))(v:Fin n→ℕ):ℝ:=∑ k,w (i.succAbove k)*(v k:ℝ)
def bLower {n:ℕ}(w:Fin (n+1)→ℝ)(L:ℝ)(i:Fin (n+1))(v:Fin n→ℕ):ℝ:=
  (L-uWeight w Finset.univ-bA w i v)/w i
def bUpper {n:ℕ}(w:Fin (n+1)→ℝ)(L:ℝ)(i:Fin (n+1))(v:Fin n→ℕ):ℝ:=
  (L-bA w i v)/w i
def bLen {n:ℕ}(w:Fin (n+1)→ℝ)(i:Fin (n+1)):ℝ:=uWeight w Finset.univ/w i
def bPrefixGrid {n:ℕ}(w:Fin (n+1)→ℝ)(L:ℝ)(i:Fin (n+1)):Finset (Fin n→ℕ):=
  Fintype.piFinset (fun k=>Finset.range (⌊L/w (i.succAbove k)⌋₊+1))
def bRank {n:ℕ}(w:Fin (n+1)→ℝ)(L:ℝ)(i:Fin (n+1))(j:Fin (n+1)→ℕ):ℕ:=
  ((j i:ℤ)-⌊bLower w L i (bPrefix i j)⌋-1).toNat
def bCode {n:ℕ}(w:Fin (n+1)→ℝ)(L:ℝ)(i:Fin (n+1))(j:Fin (n+1)→ℕ):(Fin n→ℕ)×ℕ:=
  (bPrefix i j,bRank w L i j)
def bTarget {n:ℕ}(w:Fin (n+1)→ℝ)(L:ℝ)(i:Fin (n+1)):Finset ((Fin n→ℕ)×ℕ):=
  (bPrefixGrid w L i).product (Finset.range ⌈bLen w i⌉₊)

theorem b_cost_split {n:ℕ}(w:Fin (n+1)→ℝ)(i:Fin (n+1))(j:Fin (n+1)→ℕ):
    jCost w j=w i*(j i:ℝ)+bA w i (bPrefix i j):=by
  unfold jCost bA bPrefix
  exact Fin.sum_univ_succAbove (fun k=>w k*(j k:ℝ)) i

theorem b_length {n:ℕ}(w:Fin (n+1)→ℝ)(L:ℝ)(i:Fin (n+1))(v:Fin n→ℕ):
    bUpper w L i v=bLower w L i v+bLen w i:=by
  unfold bUpper bLower bLen
  ring

theorem b_len_ge_one {n:ℕ}{w:Fin (n+1)→ℝ}(hw:∀ i,0<w i)(i:Fin (n+1)):1≤bLen w i:=by
  unfold bLen
  apply (le_div_iff₀ (hw i)).mpr
  rw [one_mul]
  unfold uWeight
  exact Finset.single_le_sum (f:=w) (fun j _=>(hw j).le) (Finset.mem_univ i)

theorem b_ceil_pos {n:ℕ}{w:Fin (n+1)→ℝ}(hw:∀ i,0<w i)(i:Fin (n+1)):0<⌈bLen w i⌉₊:=by
  have h:(1:ℝ)≤(⌈bLen w i⌉₊:ℝ):=(b_len_ge_one hw i).trans (Nat.le_ceil _)
  exact_mod_cast (show (0:ℝ)<(⌈bLen w i⌉₊:ℝ) by linarith)

theorem b_interval_iff {n:ℕ}{w:Fin (n+1)→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (i:Fin (n+1))(j:Fin (n+1)→ℕ):
    j∈uBoundary w L↔bLower w L i (bPrefix i j)<(j i:ℝ) ∧ (j i:ℝ)≤bUpper w L i (bPrefix i j):=by
  rw [u_boundary_mem hw hL,b_cost_split w i j,bLower,bUpper,div_lt_iff₀ (hw i),le_div_iff₀ (hw i)]
  constructor <;> intro H <;> constructor <;> linarith only [H.1,H.2,mul_comm (w i) (j i:ℝ)]

theorem b_floor_gap (a c:ℝ):⌊a+c⌋≤⌊a⌋+(⌈c⌉₊:ℤ):=by
  have h:a+c≤a+(⌈c⌉₊:ℝ):=by linarith [Nat.le_ceil c]
  have H:=Int.floor_mono h
  rwa [Int.floor_add_natCast] at H

theorem b_integer_interval_mem (a b:ℝ)(z:ℤ):
    z∈Finset.Ioc ⌊a⌋ ⌊b⌋↔a<(z:ℝ) ∧ (z:ℝ)≤b:=by
  rw [Finset.mem_Ioc,Int.floor_lt,Int.le_floor]

theorem b_integer_interval_count (a c:ℝ)(hc:0≤c):
    (Finset.Ioc ⌊a⌋ ⌊a+c⌋).card≤⌈c⌉₊:=by
  rw [Int.card_Ioc]
  have H:=b_floor_gap a c
  have hnon:0≤⌊a+c⌋-⌊a⌋:=sub_nonneg.mpr (Int.floor_mono (by linarith))
  exact_mod_cast (show (((⌊a+c⌋-⌊a⌋).toNat:ℕ):ℤ)≤(⌈c⌉₊:ℤ) by
    rw [Int.toNat_of_nonneg hnon];omega)

theorem b_prefix_member {n:ℕ}{w:Fin (n+1)→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (i:Fin (n+1)){j:Fin (n+1)→ℕ}(hj:j∈uBoundary w L):bPrefix i j∈bPrefixGrid w L i:=by
  have hJ:=((u_boundary_mem hw hL j).mp hj).2
  apply Fintype.mem_piFinset.mpr
  intro k
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (u_coordinate_le hw hL j hJ (i.succAbove k)))

theorem b_rank_int {n:ℕ}{w:Fin (n+1)→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (i:Fin (n+1)){j:Fin (n+1)→ℕ}(hj:j∈uBoundary w L):
    (bRank w L i j:ℤ)=(j i:ℤ)-⌊bLower w L i (bPrefix i j)⌋-1:=by
  have H:=((b_interval_iff hw hL i j).mp hj).1
  have hF:⌊bLower w L i (bPrefix i j)⌋<(j i:ℤ):=(Int.floor_lt).mpr (by exact_mod_cast H)
  unfold bRank
  rw [Int.toNat_of_nonneg (by omega)]

theorem b_rank_lt {n:ℕ}{w:Fin (n+1)→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (i:Fin (n+1)){j:Fin (n+1)→ℕ}(hj:j∈uBoundary w L):
    bRank w L i j<⌈bLen w i⌉₊:=by
  have H:=((b_interval_iff hw hL i j).mp hj).2
  have hjF:(j i:ℤ)≤⌊bUpper w L i (bPrefix i j)⌋:=(Int.le_floor).mpr (by exact_mod_cast H)
  rw [b_length] at hjF
  have hp:=b_floor_gap (bLower w L i (bPrefix i j)) (bLen w i)
  have hr:=b_rank_int hw hL i hj
  exact_mod_cast (show (bRank w L i j:ℤ)<(⌈bLen w i⌉₊:ℤ) by omega)

theorem b_code_mem {n:ℕ}{w:Fin (n+1)→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (i:Fin (n+1)){j:Fin (n+1)→ℕ}(hj:j∈uBoundary w L):bCode w L i j∈bTarget w L i:=by
  exact Finset.mem_product.mpr ⟨b_prefix_member hw hL i hj,Finset.mem_range.mpr (b_rank_lt hw hL i hj)⟩

theorem b_code_injective {n:ℕ}{w:Fin (n+1)→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (i:Fin (n+1)):Set.InjOn (bCode w L i) (↑(uBoundary w L):Set (Fin (n+1)→ℕ)):=by
  intro j hj k hk h
  have hp:bPrefix i j=bPrefix i k:=congrArg Prod.fst h
  have hr:bRank w L i j=bRank w L i k:=congrArg Prod.snd h
  have hjR:=b_rank_int hw hL i hj
  have hkR:=b_rank_int hw hL i hk
  rw [hp,hr] at hjR
  have he:j i=k i:=by omega
  funext l
  by_cases hl:l=i
  · subst l
    exact he
  · obtain ⟨m,rfl⟩:=Fin.exists_succAbove_eq hl
    exact congrFun hp m

theorem b_prefix_card {n:ℕ}(w:Fin (n+1)→ℝ)(L:ℝ)(i:Fin (n+1)):
    (bPrefixGrid w L i).card=∏ k:Fin n,(⌊L/w (i.succAbove k)⌋₊+1):=by
  unfold bPrefixGrid
  rw [Fintype.card_piFinset]
  simp only [Finset.card_range]

theorem b_card_bound {n:ℕ}{w:Fin (n+1)→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)(i:Fin (n+1)):
    (uBoundary w L).card≤⌈bLen w i⌉₊*∏ k:Fin n,(⌊L/w (i.succAbove k)⌋₊+1):=by
  have H:=Finset.card_le_card_of_injOn (bCode w L i)
      (fun j hj=>b_code_mem hw hL i hj) (b_code_injective hw hL i)
  change (uBoundary w L).card≤((bPrefixGrid w L i) ×ˢ (Finset.range ⌈bLen w i⌉₊)).card at H
  rw [Finset.card_product,b_prefix_card,Finset.card_range] at H
  simpa only [Nat.mul_comm] using H

def bPolyConstant {n:ℕ}(w:Fin (n+1)→ℝ)(i:Fin (n+1)):ℝ:=
  (⌈bLen w i⌉₊:ℝ)*∏ k:Fin n,(1+(w (i.succAbove k))⁻¹)

theorem b_constant_pos {n:ℕ}{w:Fin (n+1)→ℝ}(hw:∀ i,0<w i)(i:Fin (n+1)):0<bPolyConstant w i:=by
  unfold bPolyConstant
  refine mul_pos (by exact_mod_cast b_ceil_pos hw i) (Finset.prod_pos fun k _=>?_ )
  have h:=inv_pos.mpr (hw (i.succAbove k))
  linarith

theorem b_single_poly {a L:ℝ}(ha:0<a)(hL:0≤L):
    (⌊L/a⌋₊:ℝ)+1≤(1+a⁻¹)*(1+L):=by
  have hf:=Nat.floor_le (div_nonneg hL ha.le)
  rw [div_eq_mul_inv] at hf ⊢
  have h1:0≤a⁻¹:=(inv_pos.mpr ha).le
  nlinarith [hf,h1]

theorem b_card_poly {n:ℕ}{w:Fin (n+1)→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)(i:Fin (n+1)):
    ((uBoundary w L).card:ℝ)≤bPolyConstant w i*(1+L)^n:=by
  have H:((uBoundary w L).card:ℝ)≤(⌈bLen w i⌉₊:ℝ)*∏ k:Fin n,((⌊L/w (i.succAbove k)⌋₊:ℝ)+1):=by
    exact_mod_cast b_card_bound hw hL i
  calc
    _≤_:=H
    _≤(⌈bLen w i⌉₊:ℝ)*∏ k:Fin n,(1+(w (i.succAbove k))⁻¹)*(1+L):=
      mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun _ _=>by positivity) (fun k _=>b_single_poly (hw (i.succAbove k)) hL))
        (Nat.cast_nonneg _)
    _=_:=by unfold bPolyConstant;rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin];ring

theorem b_one_dimension {w:Fin 1→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)(i:Fin 1):
    (uBoundary w L).card≤⌈bLen w i⌉₊:=by
  simpa using b_card_bound (n:=0) hw hL i

-- Complete source32–47: any chosen pivot coordinate, including dimension one.
/-- Math Workspace anchor: h-cc9b077483393c78
实际任意正实权重和任意选定pivot坐标，将真实外带按其余d−1坐标分解；真实半开区间长度W/w_i，整数点数至多ceil(W/w_i)，真实有限前缀盒和纤维整数秩注入；实际外带点数至多ceil(W/w_i)∏(floor(L/w_j)+1)，继而固定正常数(1+L)^(d−1)，d=1空乘积一。 -/
theorem b_band_count_complete {n:ℕ}{w:Fin (n+1)→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L):
    (∀ i j,j∈uBoundary w L↔bLower w L i (bPrefix i j)<(j i:ℝ) ∧ (j i:ℝ)≤bUpper w L i (bPrefix i j)) ∧
    (∀ i v,bUpper w L i v=bLower w L i v+bLen w i) ∧
    (∀ i v,(Finset.Ioc ⌊bLower w L i v⌋ ⌊bUpper w L i v⌋).card≤⌈bLen w i⌉₊) ∧
    (∀ i j,j∈uBoundary w L→bPrefix i j∈bPrefixGrid w L i) ∧
    (∀ i,(uBoundary w L).card≤⌈bLen w i⌉₊*∏ k:Fin n,(⌊L/w (i.succAbove k)⌋₊+1)) ∧
    (∀ i,0<bPolyConstant w i ∧ ((uBoundary w L).card:ℝ)≤bPolyConstant w i*(1+L)^n):=by
  refine ⟨b_interval_iff hw hL,b_length w L,?_,fun i j hj=>b_prefix_member hw hL i hj,b_card_bound hw hL,?_⟩
  · intro i v
    rw [b_length]
    exact b_integer_interval_count _ _ ((by norm_num: (0:ℝ)≤1).trans (b_len_ge_one hw i))
  · intro i
    exact ⟨b_constant_pos hw i,b_card_poly hw hL i⟩

-- Complete Exercise2, with actual parity and exact pivot fiber count and asymptotic bound.
/-- Math Workspace anchor: h-b336c973af301da9
完整配答2：奇偶各2^(d−1)，真实整数系数为允许子集计数差且绝对值≤2^(d−1)；实际外带固定其余坐标所得整数半开区间和逐轴候选盒，精确ceil乘积及固定参数多项式上界，d=1包含。 -/
theorem b_ex2 {n:ℕ}{w:Fin (n+1)→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L):
    (vEven (n+1)).card=2^n ∧ (vOdd (n+1)).card=2^n ∧
    (∀ j,uCoeff w L j=((vEvenIn w (L-jCost w j)).card:ℤ)-((vOddIn w (L-jCost w j)).card:ℤ)) ∧
    (∀ j,|uCoeff w L j|≤(2:ℤ)^n) ∧
    (∀ i j,j∈uBoundary w L↔bLower w L i (bPrefix i j)<(j i:ℝ) ∧ (j i:ℝ)≤bUpper w L i (bPrefix i j)) ∧
    (∀ i v,(Finset.Ioc ⌊bLower w L i v⌋ ⌊bUpper w L i v⌋).card≤⌈bLen w i⌉₊) ∧
    (∀ i j,j∈uBoundary w L→bPrefix i j∈bPrefixGrid w L i) ∧
    (∀ i,(uBoundary w L).card≤⌈bLen w i⌉₊*∏ k:Fin n,(⌊L/w (i.succAbove k)⌋₊+1)) ∧
    (∀ i,0<bPolyConstant w i ∧ ((uBoundary w L).card:ℝ)≤bPolyConstant w i*(1+L)^n):=by
  have hpos:0<n+1:=Nat.succ_pos n
  obtain ⟨he,ho⟩:=v_parity_card hpos
  obtain ⟨h1,_,h2,h3,h4,h5⟩:=b_band_count_complete hw hL
  refine ⟨by simpa only [Nat.add_sub_cancel] using he,by simpa only [Nat.add_sub_cancel] using ho,
    v_coeff_difference w L,?_,h1,h2,h3,h4,h5⟩
  intro j
  simpa only [Nat.add_sub_cancel] using v_coeff_bound hpos w L j

end
end MathLibrary.ApproximationTheory.WeightedSparseBandCount
