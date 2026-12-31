import MathLibrary.ApproximationTheory.SparseMergedNoiseGain
import Mathlib.RingTheory.PowerSeries.Inverse

namespace MathLibrary.ApproximationTheory.MinimalLayerWeights
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SparseMergedNoiseGain
open Set Function
open scoped BigOperators Classical
noncomputable section

def gV (u:ℕ):ℝ:=if u=0 then 1 else -(1/2:ℝ)^u
def gSeries:PowerSeries ℝ:=PowerSeries.mk gV
def gDen:PowerSeries ℝ:=1-PowerSeries.C (1/2:ℝ)*PowerSeries.X

theorem g_grid_iff {j:ℕ}{x:ℝ}(hx:x∈rH j)(l:ℕ):
    x∈xGrid l↔j≤l:=by
  constructor
  · intro hl
    obtain ⟨k,hk,hxk⟩:=r_H_cover l hl
    have H:j=k:=r_H_unique hx hxk
    rwa [H]
  · intro h
    exact n_grid_mono h (r_H_subset j hx)

theorem g_count_positive {j:ℕ}(hj:0<j):(rH j).card=2^(j-1):=by
  rw [r_H_card]
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp [rHn]

theorem g_inv_pow (l:ℕ):((2^l:ℕ):ℝ)⁻¹=(1/2:ℝ)^l:=by
  push_cast
  rw [one_div,inv_pow]

theorem g_q_weight {j:ℕ}{x:ℝ}(hx:x∈rH j)(l:ℕ):
    bQWeight l x=if j≤l then (1/2:ℝ)^l else 0:=by
  simp only [bQWeight,g_grid_iff hx l,g_inv_pow]

theorem g_diff_weight {j:ℕ}{x:ℝ}(hx:x∈rH j)(l:ℕ):
    bDWeight l x=if l<j then 0 else if l=j then (1/2:ℝ)^j else -(1/2:ℝ)^l:=by
  cases l with
  | zero=>
    rw [bDWeight,g_q_weight hx]
    by_cases hj:j=0
    · subst j
      simp
    · have hp:0<j:=Nat.pos_of_ne_zero hj
      simp [not_le.mpr hp,hp]
  | succ n=>
    rw [bDWeight,g_q_weight hx (n+1),g_q_weight hx n]
    by_cases h:j≤n
    · have h1:j≤n+1:=by omega
      have h2:¬n+1<j:=by omega
      have h3:¬n+1=j:=by omega
      simp only [if_pos h1,if_pos h,if_neg h2,if_neg h3]
      rw [pow_succ]
      ring
    · by_cases he:n+1=j
      · have h1:j≤n+1:=by omega
        have h2:¬n+1<j:=by omega
        simp only [if_pos h1,if_neg h,if_neg h2,if_pos he,sub_zero]
        rw [he]
      · have h1:¬j≤n+1:=by omega
        have h2:n+1<j:=by omega
        simp only [if_neg h1,if_neg h,if_pos h2,sub_zero]

theorem g_normalized_weight {j:ℕ}{x:ℝ}(hx:x∈rH j){l:ℕ}(hl:j≤l):
    bDWeight l x=(1/2:ℝ)^j*gV (l-j):=by
  rw [g_diff_weight hx,if_neg (not_lt.mpr hl)]
  by_cases he:l=j
  · subst l
    simp [gV]
  · have hz:l-j≠0:=by omega
    simp only [if_neg he,gV,if_neg hz,mul_neg,←pow_add,Nat.add_sub_of_le hl]

theorem g_normalized_all {j:ℕ}{x:ℝ}(hx:x∈rH j)(l:ℕ):
    bDWeight l x=if j≤l then (1/2:ℝ)^j*gV (l-j) else 0:=by
  by_cases h:j≤l
  · rw [if_pos h,g_normalized_weight hx h]
  · rw [if_neg h,g_diff_weight hx,if_pos (not_le.mp h)]

theorem g_coeff (u:ℕ):PowerSeries.coeff u gSeries=gV u:=PowerSeries.coeff_mk u gV

theorem g_den_mul:gDen*gSeries=1-PowerSeries.X:=by
  ext n
  simp only [gDen,sub_mul,one_mul,map_sub,mul_assoc,PowerSeries.coeff_C_mul,g_coeff]
  cases n with
  | zero=>simp [gV]
  | succ n=>
    rw [PowerSeries.coeff_succ_X_mul,g_coeff,PowerSeries.coeff_one,PowerSeries.coeff_X]
    cases n with
    | zero=>norm_num [gV]
    | succ n=>
      simp [gV,pow_succ]
      ring

theorem g_den_constant:PowerSeries.constantCoeff gDen=1:=by simp [gDen]

theorem g_formal_fraction:gSeries=(1-PowerSeries.X)*gDen⁻¹:=by
  have h:PowerSeries.constantCoeff gDen≠0:=by rw [g_den_constant];norm_num
  calc
    _=gDen⁻¹*(gDen*gSeries):=by rw [←mul_assoc,PowerSeries.inv_mul_cancel _ h,one_mul]
    _=_:=by rw [g_den_mul,mul_comm]

theorem g_formal_geometric:gSeries=1-PowerSeries.C (1/2:ℝ)*PowerSeries.X*gDen⁻¹:=by
  have h:PowerSeries.constantCoeff gDen≠0:=by rw [g_den_constant];norm_num
  have hhalf:(PowerSeries.C (1/2:ℝ):PowerSeries ℝ)+PowerSeries.C (1/2:ℝ)=1:=by
    rw [←map_add]
    norm_num
  have H:gDen-PowerSeries.C (1/2:ℝ)*PowerSeries.X=1-PowerSeries.X:=by
    unfold gDen
    calc
      _=1-(PowerSeries.C (1/2:ℝ)+PowerSeries.C (1/2:ℝ))*PowerSeries.X:=by ring
      _=_:=by rw [hhalf,one_mul]
  rw [g_formal_fraction,←H,sub_mul,PowerSeries.mul_inv_cancel _ h]

/-- Math Workspace anchor: h-75ca3f1fad4a88b9
真实嵌套周期网格G_l、最小层H_j及零层1、正层2^(j−1)节点数；任意实际x∈H_j，其真实归一Q_l点权重为j≤l时2^(-l)否则0；真实差值点权重三分段0、2^(-j)、−2^(-l)，含零层Q_{−1}=0；真实归一gV的0阶1、正阶−2^(−u)，Mathlib真实形式幂级数V=(1−X)/(1−X/2)=1−(X/2)/(1−X/2)。 -/
theorem g_minimal_layer_complete:
    Monotone xGrid ∧ rH 0=xGrid 0 ∧ (rH 0).card=1 ∧
    (∀ j:ℕ,0<j → rH j=xGrid j \ xGrid (j-1) ∧ (rH j).card=2^(j-1)) ∧
    (∀ j:ℕ,∀ x∈rH j,∀ l:ℕ,x∈xGrid l↔j≤l) ∧
    (∀ j:ℕ,∀ x∈rH j,∀ l:ℕ,bQWeight l x=if j≤l then (1/2:ℝ)^l else 0) ∧
    (∀ j:ℕ,∀ x∈rH j,∀ l:ℕ,
      bDWeight l x=if l<j then 0 else if l=j then (1/2:ℝ)^j else -(1/2:ℝ)^l) ∧
    (∀ j:ℕ,∀ x∈rH j,∀ l:ℕ,bDWeight l x=if j≤l then (1/2:ℝ)^j*gV (l-j) else 0) ∧
    gV 0=1 ∧ (∀ u:ℕ,0<u→gV u= -(1/2:ℝ)^u) ∧
    (∀ u:ℕ,PowerSeries.coeff u gSeries=gV u) ∧
    PowerSeries.constantCoeff gDen=1 ∧
    gSeries=(1-PowerSeries.X)*gDen⁻¹ ∧
    gSeries=1-PowerSeries.C (1/2:ℝ)*PowerSeries.X*gDen⁻¹:=by
  refine ⟨n_grid_mono,rfl,r_H_card 0,?_,fun _ _ hx l=>g_grid_iff hx l,
    fun _ _ hx l=>g_q_weight hx l,fun _ _ hx l=>g_diff_weight hx l,
    fun _ _ hx l=>g_normalized_all hx l,by simp [gV],fun u hu=>by simp [gV,hu.ne'],
    g_coeff,g_den_constant,g_formal_fraction,g_formal_geometric⟩
  intro j hj
  refine ⟨?_,g_count_positive hj⟩
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj.ne'
  rfl

/-- Math Workspace anchor: h-c66af868c7dc2fd5
完整配答1：从真实一维嵌套最小层隶属、Q点权重和Δ逐层差推三分段，真实零层权重1及归一gV系数，实际形式幂级数V及其两个等价有理表示完全对应。 -/
theorem g_ex1:
    (∀ j:ℕ,∀ x∈rH j,∀ l:ℕ,x∈xGrid l↔j≤l) ∧
    (∀ j:ℕ,∀ x∈rH j,∀ l:ℕ,bQWeight l x=if j≤l then (1/2:ℝ)^l else 0) ∧
    (∀ j:ℕ,∀ x∈rH j,∀ l:ℕ,
      bDWeight l x=if l<j then 0 else if l=j then (1/2:ℝ)^j else -(1/2:ℝ)^l) ∧
    (∀ x∈rH 0,bDWeight 0 x=1) ∧
    (∀ j:ℕ,∀ x∈rH j,∀ l:ℕ,bDWeight l x=if j≤l then (1/2:ℝ)^j*gV (l-j) else 0) ∧
    gV 0=1 ∧ (∀ u:ℕ,0<u→gV u= -(1/2:ℝ)^u) ∧
    (∀ u:ℕ,PowerSeries.coeff u gSeries=gV u) ∧
    gSeries=(1-PowerSeries.X)*gDen⁻¹ ∧
    gSeries=1-PowerSeries.C (1/2:ℝ)*PowerSeries.X*gDen⁻¹:=by
  refine ⟨fun _ _ hx l=>g_grid_iff hx l,fun _ _ hx l=>g_q_weight hx l,
    fun _ _ hx l=>g_diff_weight hx l,?_,fun _ _ hx l=>g_normalized_all hx l,
    by simp [gV],fun u hu=>by simp [gV,hu.ne'],g_coeff,g_formal_fraction,g_formal_geometric⟩
  intro x hx
  simpa using g_diff_weight hx 0

end
end MathLibrary.ApproximationTheory.MinimalLayerWeights
