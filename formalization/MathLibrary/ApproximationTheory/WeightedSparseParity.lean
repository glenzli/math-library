-- Static independent source Ch74.1 line28: parity coefficient bound and constants.
import MathLibrary.ApproximationTheory.WeightedSparseCombination
import MathLibrary.ApproximationTheory.SparseCombinationExample

namespace MathLibrary.ApproximationTheory.WeightedSparseParity
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SparseCombination
open MathLibrary.ApproximationTheory.SparseCombinationExample
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.WeightedSparseCombination
open Set Function
open scoped BigOperators Classical
noncomputable section

def vEven (d:ℕ):Finset (Finset (Fin d)):=
  (Finset.univ:Finset (Fin d)).powerset.filter (fun S=>Even S.card)
def vOdd (d:ℕ):Finset (Finset (Fin d)):=
  (Finset.univ:Finset (Fin d)).powerset.filter (fun S=>Odd S.card)
def vToggle {d:ℕ}(i:Fin d)(S:Finset (Fin d)):Finset (Fin d):=
  if i∈S then S.erase i else insert i S

theorem v_even_mem {d:ℕ}(S:Finset (Fin d)):S∈vEven d↔Even S.card:=by simp [vEven]
theorem v_odd_mem {d:ℕ}(S:Finset (Fin d)):S∈vOdd d↔Odd S.card:=by simp [vOdd]

theorem v_toggle_inv {d:ℕ}(i:Fin d)(S:Finset (Fin d)):vToggle i (vToggle i S)=S:=by
  by_cases h:i∈S
  · simp [vToggle,h,Finset.insert_erase h]
  · simp [vToggle,h,Finset.erase_insert h]

theorem v_toggle_mod {d:ℕ}(i:Fin d)(S:Finset (Fin d)):
    (vToggle i S).card%2=1-S.card%2:=by
  by_cases h:i∈S
  · rw [vToggle,if_pos h]
    have H:=Finset.card_erase_add_one h
    omega
  · rw [vToggle,if_neg h,Finset.card_insert_of_notMem h]
    omega

theorem v_even_iff_mod (n:ℕ):Even n↔n%2=0:=
  Nat.not_odd_iff_even.symm.trans Nat.not_odd_iff

theorem v_toggle_even {d:ℕ}(i:Fin d)(S:Finset (Fin d)):Even (vToggle i S).card↔Odd S.card:=by
  rw [v_even_iff_mod,Nat.odd_iff,v_toggle_mod]
  omega

theorem v_toggle_odd {d:ℕ}(i:Fin d)(S:Finset (Fin d)):Odd (vToggle i S).card↔Even S.card:=by
  rw [Nat.odd_iff,v_even_iff_mod,v_toggle_mod]
  omega

theorem v_equal_parity_card {d:ℕ}(hd:0<d):(vEven d).card=(vOdd d).card:=by
  let i:Fin d:=⟨0,hd⟩
  apply Finset.card_nbij' (vToggle i) (vToggle i)
  · intro S hS
    exact (v_odd_mem _).mpr ((v_toggle_odd i S).mpr ((v_even_mem S).mp hS))
  · intro S hS
    exact (v_even_mem _).mpr ((v_toggle_even i S).mpr ((v_odd_mem S).mp hS))
  · intro S _
    exact v_toggle_inv i S
  · intro S _
    exact v_toggle_inv i S

theorem v_total_parity_card (d:ℕ):(vEven d).card+(vOdd d).card=2^d:=by
  have H:=Finset.card_filter_add_card_filter_not
    (s:=(Finset.univ:Finset (Fin d)).powerset) (fun S=>Even S.card)
  simpa only [vEven,vOdd,Nat.not_even_iff_odd,u_subset_count] using H

theorem v_parity_card {d:ℕ}(hd:0<d):(vEven d).card=2^(d-1) ∧ (vOdd d).card=2^(d-1):=by
  have he:=v_equal_parity_card hd
  have ht:=v_total_parity_card d
  have hp:(2:ℕ)^d=2^(d-1)*2:=by
    rw [←pow_succ]
    congr 1
    omega
  rw [hp] at ht
  omega

def vEvenIn {d:ℕ}(w:Fin d→ℝ)(T:ℝ):Finset (Finset (Fin d)):=
  (uTake w T).filter (fun S=>Even S.card)
def vOddIn {d:ℕ}(w:Fin d→ℝ)(T:ℝ):Finset (Finset (Fin d)):=
  (uTake w T).filter (fun S=>Odd S.card)

theorem v_even_subset {d:ℕ}(w:Fin d→ℝ)(T:ℝ):vEvenIn w T⊆vEven d:=by
  intro S hS
  exact (v_even_mem S).mpr (Finset.mem_filter.mp hS).2

theorem v_odd_subset {d:ℕ}(w:Fin d→ℝ)(T:ℝ):vOddIn w T⊆vOdd d:=by
  intro S hS
  exact (v_odd_mem S).mpr (Finset.mem_filter.mp hS).2

theorem v_coeff_difference {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(j:Fin d→ℕ):
    uCoeff w L j=((vEvenIn w (L-jCost w j)).card:ℤ)-((vOddIn w (L-jCost w j)).card:ℤ):=by
  let T:=uTake w (L-jCost w j)
  have hs:(∑ S∈T,(-1:ℤ)^S.card)=
      (∑ S∈T.filter (fun S=>Even S.card),(-1:ℤ)^S.card)+
      ∑ S∈T.filter (fun S=>¬Even S.card),(-1:ℤ)^S.card:=
    (Finset.sum_filter_add_sum_filter_not T (fun S=>Even S.card) (fun S=>(-1:ℤ)^S.card)).symm
  have he:(∑ S∈T.filter (fun S=>Even S.card),(-1:ℤ)^S.card)=
      ((T.filter (fun S=>Even S.card)).card:ℤ):=by
    calc
      _=∑ _∈T.filter (fun S=>Even S.card),(1:ℤ):=
        Finset.sum_congr rfl (fun S h=>((Finset.mem_filter.mp h).2).neg_one_pow)
      _=_:=by simp
  have ho:(∑ S∈T.filter (fun S=>¬Even S.card),(-1:ℤ)^S.card)=
      -((T.filter (fun S=>Odd S.card)).card:ℤ):=by
    rw [show T.filter (fun S=>¬Even S.card)=T.filter (fun S=>Odd S.card) by simp only [Nat.not_even_iff_odd]]
    calc
      _=∑ _∈T.filter (fun S=>Odd S.card),(-1:ℤ):=
        Finset.sum_congr rfl (fun S h=>((Finset.mem_filter.mp h).2).neg_one_pow)
      _=_:=by simp
  change (∑ S∈T,(-1:ℤ)^S.card)=_
  rw [hs,he,ho]
  rfl

theorem v_coeff_bound {d:ℕ}(hd:0<d)(w:Fin d→ℝ)(L:ℝ)(j:Fin d→ℕ):
    |uCoeff w L j|≤(2:ℤ)^(d-1):=by
  obtain ⟨hE,hO⟩:=v_parity_card hd
  have h1:((vEvenIn w (L-jCost w j)).card:ℤ)≤(2:ℤ)^(d-1):=by
    exact_mod_cast (Finset.card_le_card (v_even_subset w (L-jCost w j))).trans_eq hE
  have h2:((vOddIn w (L-jCost w j)).card:ℤ)≤(2:ℤ)^(d-1):=by
    exact_mod_cast (Finset.card_le_card (v_odd_subset w (L-jCost w j))).trans_eq hO
  rw [v_coeff_difference,abs_le]
  exact ⟨by omega,by omega⟩

theorem v_zero_mem {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L):(0:Fin d→ℕ)∈uIndex w L:=by
  apply (u_index_mem hw hL _).mpr
  simpa [jCost] using hL

theorem v_rule_const {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L):
    uRule w L (fun _ :Fin d→ℝ=>1)=1:=by
  unfold uRule
  simp_rw [e_D_const]
  rw [Finset.sum_ite_eq',if_pos (v_zero_mem hw hL)]

theorem v_coeff_sum {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L):
    ∑ j∈uIndex w L,uCoeff w L j=1:=by
  have H:=u_regroup hw hL (fun _ :Fin d→ℝ=>1)
  rw [v_rule_const hw hL] at H
  simp_rw [e_Q_const,mul_one] at H
  have h:((∑ j∈uIndex w L,uCoeff w L j:ℤ):ℂ)=1:=by push_cast;exact H.symm
  exact_mod_cast h

-- Complete line28: true subset parity, integer coefficient bound and true constant integration.
/-- Math Workspace anchor: h-670741b845da38c9
真实全集子集奇偶翻转双射，偶数和奇数基数子集分别恰2^(d−1)；实际预算内整数系数为允许偶、奇子集计数之差（整数减法），绝对值≤2^(d−1)。实际差分张量 D_0(1)=1，其余D_l(1)=0，故正实权重和非负预算下真实组合规则精确积分常数，实际整数系数总和1。 -/
theorem v_parity_and_constant {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L):
    (vEven d).card=2^(d-1) ∧ (vOdd d).card=2^(d-1) ∧
    (∀ j,uCoeff w L j=((vEvenIn w (L-jCost w j)).card:ℤ)-((vOddIn w (L-jCost w j)).card:ℤ)) ∧
    (∀ j,|uCoeff w L j|≤(2:ℤ)^(d-1)) ∧
    mD (0:Fin d→ℕ) (fun _=>1)=1 ∧ (∀ l:Fin d→ℕ,l≠0→mD l (fun _=>1)=0) ∧
    uRule w L (fun _=>1)=zI (fun _ :Fin d→ℝ=>1) ∧ (∑ j∈uIndex w L,uCoeff w L j)=1:=by
  obtain ⟨he,ho⟩:=v_parity_card hd
  refine ⟨he,ho,v_coeff_difference w L,v_coeff_bound hd w L,?_,?_,?_,v_coeff_sum hw hL⟩
  · rw [e_D_const,if_pos rfl]
  · intro l hl
    rw [e_D_const,if_neg hl]
  · rw [v_rule_const hw hL,z_I_const]

end
end MathLibrary.ApproximationTheory.WeightedSparseParity
