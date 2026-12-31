import MathLibrary.ApproximationTheory.WeightedSparseTwoDimension
import MathLibrary.ApproximationTheory.WeightedSparseGridNoise

namespace MathLibrary.ApproximationTheory.WeightedSparseTwoNoise
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SparseCombination
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.WeightedSparseCombination
open MathLibrary.ApproximationTheory.WeightedSparseGridNoise
open MathLibrary.ApproximationTheory.WeightedSparseTwoDimension
open Set Function
open scoped BigOperators Classical
noncomputable section

theorem q_top_member {a L:ℝ}(ha:1<a)(hL:0≤L)(j:ℕ)(hj:j≤tJ a L):
    tPair (tI a L j) j∈uIndex (tW a) L:=by
  apply (t_fibre_mem ha hL _ _).mp
  simp only [tFibres,Finset.mem_sigma,Finset.mem_range,Nat.lt_succ_iff]
  exact ⟨hj,le_rfl⟩

theorem q_base_member {a L:ℝ}(ha:1<a)(hL:0≤L):
    tPair ⌊L⌋₊ 0∈uIndex (tW a) L:=by
  simpa [tI] using q_top_member ha hL 0 (Nat.zero_le _)

theorem q_prev_member {a L:ℝ}(ha:1<a)(hL:0≤L)(j:ℕ)(hj:j+1≤tJ a L):
    tPair (tI a L (j+1)) j∈uIndex (tW a) L:=by
  apply u_index_downward (t_positive ha) hL (q_top_member ha hL (j+1) hj)
  intro k
  fin_cases k <;> simp [tPair]

theorem q_pair_noise {a L:ℝ}(ha:1<a)(hL:0≤L)(η:(Fin 2→ℝ)→ℂ){δ:ℝ}
    (hη:∀ x∈wGrid (tW a) L,‖η x‖≤δ)(j:ℕ)(hj:j+1≤tJ a L):
    ‖yQ (tPair (tI a L (j+1)) (j+1)) η-yQ (tPair (tI a L (j+1)) j) η‖≤2*δ:=by
  calc
    _≤‖yQ (tPair (tI a L (j+1)) (j+1)) η‖+‖yQ (tPair (tI a L (j+1)) j) η‖:=
      norm_sub_le _ _
    _≤δ+δ:=add_le_add (w_q_noise _ (q_top_member ha hL (j+1) hj) η δ hη)
      (w_q_noise _ (q_prev_member ha hL j hj) η δ hη)
    _=_:=by ring

theorem q_expanded_noise {a L:ℝ}(ha:1<a)(hL:0≤L)(f η:(Fin 2→ℝ)→ℂ){δ:ℝ}
    (hη:∀ x∈wGrid (tW a) L,‖η x‖≤δ):
    ‖uRule (tW a) L (fun x=>f x+η x)-uRule (tW a) L f‖≤δ*(1+2*(tJ a L:ℝ)):=by
  rw [w_rule_sub (by decide :0<2) (t_positive ha) hL f η,t_second_formula ha hL η]
  calc
    _≤‖yQ (tPair ⌊L⌋₊ 0) η‖+
      ‖∑ j∈Finset.range (tJ a L),
        (yQ (tPair (tI a L (j+1)) (j+1)) η-yQ (tPair (tI a L (j+1)) j) η)‖:=norm_add_le _ _
    _≤δ+∑ j∈Finset.range (tJ a L),
          ‖yQ (tPair (tI a L (j+1)) (j+1)) η-yQ (tPair (tI a L (j+1)) j) η‖:=
      add_le_add (w_q_noise _ (q_base_member ha hL) η δ hη) (norm_sum_le _ _)
    _≤δ+∑ _∈Finset.range (tJ a L),2*δ:=by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro j hj
      apply q_pair_noise ha hL η hη j
      have h:=Finset.mem_range.mp hj
      omega
    _=_:=by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring

theorem q_j_example:tJ 2 3=1:=by
  have h1:1≤tJ 2 3:=(t_j_le (by norm_num:1<(2:ℝ)) (by norm_num:0≤(3:ℝ)) 1).mpr (by norm_num)
  have h2:¬2≤tJ 2 3:=fun h=>by
    have H: (2:ℝ)*(2:ℕ)≤3:=(t_j_le (by norm_num:1<(2:ℝ)) (by norm_num:0≤(3:ℝ)) 2).mp h
    norm_num at H
  omega

theorem q_i_example:tI 2 3 1=1:=by
  unfold tI
  rw [show (3:ℝ)-2*((1:ℕ):ℝ)=((1:ℕ):ℝ) by norm_num,Nat.floor_natCast]

theorem q_numeric_combination (f:(Fin 2→ℝ)→ℂ):
    uRule (tW 2) 3 f=yQ (tPair 3 0) f+yQ (tPair 1 1) f-yQ (tPair 1 0) f:=by
  rw [t_second_formula (by norm_num:1<(2:ℝ)) (by norm_num:0≤(3:ℝ)) f,
    q_j_example,Finset.range_one,Finset.sum_singleton,show ⌊(3:ℝ)⌋₊=3 by exact Nat.floor_natCast (R:=ℝ) 3]
  simp only [Nat.zero_add,q_i_example]
  ring

theorem q_numeric_noise (f η:(Fin 2→ℝ)→ℂ){δ:ℝ}
    (hη:∀ x∈wGrid (tW 2) 3,‖η x‖≤δ):
    ‖uRule (tW 2) 3 (fun x=>f x+η x)-uRule (tW 2) 3 f‖≤3*δ:=by
  calc
    _≤δ*(1+2*(tJ 2 3:ℝ)):=q_expanded_noise (by norm_num) (by norm_num) f η hη
    _=_:=by rw [q_j_example,Nat.cast_one];ring

/-- Math Workspace anchor: h-94d223dcf8c3a9e3
真实共同网格同一点单值噪声和二维权重(1,a)，任意a>1、L≥0，实际每个真实张量Q噪声≤δ，实际展开的逐层差≤2δ，故真实观察规则误差≤δ(1+2J)；L=3,a=2时J=1，实际规则恰是Q3⊗Q0+Q1⊗Q1−Q1⊗Q0，组合噪声上界3δ。 -/
theorem q_two_noise_complete {a L:ℝ}(ha:1<a)(hL:0≤L)(f η:(Fin 2→ℝ)→ℂ){δ:ℝ}
    (hη:∀ x∈wGrid (tW a) L,‖η x‖≤δ):
    ‖uRule (tW a) L (fun x=>f x+η x)-uRule (tW a) L f‖≤δ*(1+2*(tJ a L:ℝ)) ∧
    tJ 2 3=1 ∧ (∀ g:(Fin 2→ℝ)→ℂ,
      uRule (tW 2) 3 g=yQ (tPair 3 0) g+yQ (tPair 1 1) g-yQ (tPair 1 0) g) ∧
    (∀ g ν:(Fin 2→ℝ)→ℂ,∀ ε:ℝ,(∀ x∈wGrid (tW 2) 3,‖ν x‖≤ε)→
      ‖uRule (tW 2) 3 (fun x=>g x+ν x)-uRule (tW 2) 3 g‖≤3*ε):=
  ⟨q_expanded_noise ha hL f η hη,q_j_example,q_numeric_combination,
    fun g ν _ h=>q_numeric_noise g ν h⟩

end
end MathLibrary.ApproximationTheory.WeightedSparseTwoNoise
