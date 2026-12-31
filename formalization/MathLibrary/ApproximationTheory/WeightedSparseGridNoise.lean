-- Ch74.2 source49–55: actual shared weighted-grid point noise, no claim of sharp merged gain yet.
import MathLibrary.ApproximationTheory.WeightedSparseBandCount
import MathLibrary.ApproximationTheory.SparseCombinationNoise
import MathLibrary.ApproximationTheory.AnisotropicWeightedGrid

namespace MathLibrary.ApproximationTheory.WeightedSparseGridNoise
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SparseCombination
open MathLibrary.ApproximationTheory.SparseCombinationNoise
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.AnisotropicWeightedGrid
open MathLibrary.ApproximationTheory.WeightedSparseCombination
open MathLibrary.ApproximationTheory.WeightedSparseParity
open MathLibrary.ApproximationTheory.WeightedSparseBandCount
open Set Function
open scoped BigOperators Classical
noncomputable section

def wGrid {d:ℕ}(w:Fin d→ℝ)(L:ℝ):Finset (Fin d→ℝ):=(uIndex w L).biUnion mGrid
def wCoeffMass {d:ℕ}(w:Fin d→ℝ)(L:ℝ):ℝ:=∑ j∈uBoundary w L,|(uCoeff w L j:ℝ)|

theorem w_grid_mem {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)(x:Fin d→ℝ):
    x∈wGrid w L↔∃ j:Fin d→ℕ,jCost w j≤L ∧ x∈mGrid j:=by
  simp only [wGrid,Finset.mem_biUnion,u_index_mem hw hL]

theorem w_grid_sub {d:ℕ}{w:Fin d→ℝ}{L:ℝ}{j:Fin d→ℕ}(hj:j∈uIndex w L):
    mGrid j⊆wGrid w L:=by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨j,hj,hx⟩

theorem w_band_grid_sub {d:ℕ}{w:Fin d→ℝ}{L:ℝ}{j:Fin d→ℕ}(hj:j∈uBoundary w L):
    mGrid j⊆wGrid w L:=w_grid_sub (Finset.mem_filter.mp hj).1

theorem w_grid_bridge {d L:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i):wGrid w (L:ℝ)=aGrid w L:=by
  rw [wGrid,aGrid,u_index_bridge hw]

theorem w_q_noise {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(j:Fin d→ℕ)(hj:j∈uIndex w L)
    (η:(Fin d→ℝ)→ℂ)(δ:ℝ)(hη:∀ x∈wGrid w L,‖η x‖≤δ):
    ‖yQ j η‖≤δ:=by
  unfold yQ
  calc
    _≤∑ x∈mGrid j,‖(∏ i,mQWeight (j i))*η x‖:=norm_sum_le _ _
    _=∑ x∈mGrid j,aWeight j*‖η x‖:=by
      apply Finset.sum_congr rfl
      intro x _
      rw [←a_weight_cast,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (a_weight_nonneg j)]
    _≤∑ _∈mGrid j,aWeight j*δ:=
      Finset.sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (hη x (w_grid_sub hj hx)) (a_weight_nonneg j))
    _=δ:=by rw [←Finset.sum_mul,a_weight_sum,one_mul]

theorem w_q_observed {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(j:Fin d→ℕ)(hj:j∈uIndex w L)(f η:(Fin d→ℝ)→ℂ)
    (δ:ℝ)(hη:∀ x∈wGrid w L,‖η x‖≤δ):
    ‖yQ j (fun x=>f x+η x)-yQ j f‖≤δ:=by
  rw [a_Q_sub]
  exact w_q_noise j hj η δ hη

theorem w_rule_sub {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (f η:(Fin d→ℝ)→ℂ):
    uRule w L (fun x=>f x+η x)-uRule w L f=uRule w L η:=by
  rw [u_band_formula hd hw hL (fun x=>f x+η x),u_band_formula hd hw hL f,
    u_band_formula hd hw hL η,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_sub,a_Q_sub]

theorem w_coeff_bound_real {d:ℕ}(hd:0<d)(w:Fin d→ℝ)(L:ℝ)(j:Fin d→ℕ):
    |(uCoeff w L j:ℝ)|≤(2:ℝ)^(d-1):=by
  rw [←Int.cast_abs]
  exact_mod_cast v_coeff_bound hd w L j

theorem w_mass_nonneg {d:ℕ}(w:Fin d→ℝ)(L:ℝ):0≤wCoeffMass w L:=
  Finset.sum_nonneg (fun _ _=>abs_nonneg _)

theorem w_mass_bound {d:ℕ}(hd:0<d)(w:Fin d→ℝ)(L:ℝ):
    wCoeffMass w L≤(2:ℝ)^(d-1)*((uBoundary w L).card:ℝ):=by
  unfold wCoeffMass
  calc
    _≤∑ _∈uBoundary w L,(2:ℝ)^(d-1):=Finset.sum_le_sum (fun j _=>w_coeff_bound_real hd w L j)
    _=_:=by rw [Finset.sum_const,nsmul_eq_mul];ring

theorem w_noise_combination {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (f η:(Fin d→ℝ)→ℂ){δ:ℝ}(hη:∀ x∈wGrid w L,‖η x‖≤δ):
    ‖uRule w L (fun x=>f x+η x)-uRule w L f‖≤δ*wCoeffMass w L:=by
  rw [w_rule_sub hd hw hL f η,u_band_formula hd hw hL η]
  calc
    _≤∑ j∈uBoundary w L,‖(uCoeff w L j:ℂ)*yQ j η‖:=norm_sum_le _ _
    _=∑ j∈uBoundary w L,|(uCoeff w L j:ℝ)| *‖yQ j η‖:=by
      simp only [norm_mul,Complex.norm_intCast]
    _≤∑ j∈uBoundary w L,|(uCoeff w L j:ℝ)| *δ:=
      Finset.sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_left
        (w_q_noise j (Finset.mem_filter.mp hj).1 η δ hη) (abs_nonneg _))
    _=δ*wCoeffMass w L:=by rw [wCoeffMass,←Finset.sum_mul,mul_comm]

theorem w_noise_bound {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (f η:(Fin d→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ)(hη:∀ x∈wGrid w L,‖η x‖≤δ):
    ‖uRule w L (fun x=>f x+η x)-uRule w L f‖≤δ*(2:ℝ)^(d-1)*((uBoundary w L).card:ℝ):=by
  calc
    _≤δ*wCoeffMass w L:=w_noise_combination hd hw hL f η hη
    _≤δ*((2:ℝ)^(d-1)*((uBoundary w L).card:ℝ)):=mul_le_mul_of_nonneg_left (w_mass_bound hd w L) hδ
    _=_:=by ring

theorem w_noise_poly {n:ℕ}{w:Fin (n+1)→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (f η:(Fin (n+1)→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ)(hη:∀ x∈wGrid w L,‖η x‖≤δ)(i:Fin (n+1)):
    ‖uRule w L (fun x=>f x+η x)-uRule w L f‖≤
      ((2:ℝ)^n*bPolyConstant w i)*δ*(1+L)^n:=by
  calc
    _≤δ*(2:ℝ)^n*((uBoundary w L).card:ℝ):=by
      simpa only [Nat.add_sub_cancel] using w_noise_bound (Nat.succ_pos n) hw hL f η hδ hη
    _≤δ*(2:ℝ)^n*(bPolyConstant w i*(1+L)^n):=
      mul_le_mul_of_nonneg_left (b_card_poly hw hL i) (mul_nonneg hδ (by positivity))
    _=_:=by ring

-- Complete independent source49–55, actual shared real-domain observations and actual weights.
/-- Math Workspace anchor: h-3a4292df5d93f753
真实加权公共网格为全部允许张量网格的并，实际张量均值权重非负且归一；同一公共节点单值噪声模长≤δ，真实每个张量均值扰动≤δ；真实规则差通过组合式得≤δΣ_{j∈B}|c_j|≤δ·2^(d−1)|B|。 -/
theorem w_common_noise_complete {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (f η:(Fin d→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ)(hη:∀ x∈wGrid w L,‖η x‖≤δ):
    (∀ x,x∈wGrid w L↔∃ j:Fin d→ℕ,jCost w j≤L ∧ x∈mGrid j) ∧
    (∀ j:Fin d→ℕ,j∈uIndex w L→mGrid j⊆wGrid w L) ∧
    (∀ j:Fin d→ℕ,0≤aWeight j ∧ (aWeight j:ℂ)=∏ i,mQWeight (j i) ∧ (∑ _∈mGrid j,aWeight j)=1) ∧
    (∀ j:Fin d→ℕ,j∈uIndex w L→‖yQ j (fun x=>f x+η x)-yQ j f‖≤δ) ∧
    ‖uRule w L (fun x=>f x+η x)-uRule w L f‖≤δ*∑ j∈uBoundary w L,|(uCoeff w L j:ℝ)| ∧
    δ*(∑ j∈uBoundary w L,|(uCoeff w L j:ℝ)|)≤δ*(2:ℝ)^(d-1)*((uBoundary w L).card:ℝ):=by
  refine ⟨w_grid_mem hw hL,fun _ hj=>w_grid_sub hj,fun j=>⟨a_weight_nonneg j,a_weight_cast j,a_weight_sum j⟩,
    fun j hj=>w_q_observed j hj f η δ hη,w_noise_combination hd hw hL f η hη,?_⟩
  calc
    _≤δ*((2:ℝ)^(d-1)*((uBoundary w L).card:ℝ)):=mul_le_mul_of_nonneg_left (w_mass_bound hd w L) hδ
    _=_:=by ring

end
end MathLibrary.ApproximationTheory.WeightedSparseGridNoise
