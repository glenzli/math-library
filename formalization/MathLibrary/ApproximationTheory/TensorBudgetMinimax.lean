import MathLibrary.ApproximationTheory.TensorStripMinimax
import MathLibrary.ApproximationTheory.TensorBudgetAllocation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.TensorBudgetMinimax
open MathLibrary.ApproximationTheory.TensorStripTrapezoid
open MathLibrary.ApproximationTheory.TensorStripRate
open MathLibrary.ApproximationTheory.TensorStripMinimax
open MathLibrary.ApproximationTheory.TensorBudgetAllocation
open scoped BigOperators ENNReal
noncomputable section

def tBudget {d:ℕ}(P:ℕ):Type:={N:Fin d→ℕ // (∀ i,0<N i) ∧ wCount N≤P}
def tMinimax {d:ℕ}(M:ℝ)(a:Fin d→ℝ)(δ:ℝ)(P:ℕ):ℝ≥0∞:=⨅ N:tBudget (d:=d) P,sMinimax M a δ N.val
def tScale {d:ℕ}(P:ℕ)(a:Fin d→ℝ)(M δ:ℝ):ℝ:=max δ (M*Real.exp (-bT P a))
def tC {n:ℕ}(a:Fin (n+1)→ℝ):ℝ:=
  (1+rC (n+1) (rQ0 a))*Real.exp (bMax (Nat.succ_pos n) a)

theorem t_min_eq {n:ℕ}(a:Fin (n+1)→ℝ)(N:Fin (n+1)→ℕ):
    rMin a N=bMin (Nat.succ_pos n) a (fun i=>(N i:ℝ)):=rfl

theorem t_C_pos {n:ℕ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i):
    0≤rC (n+1) (rQ0 a) ∧ 0<tC a:=by
  obtain ⟨hq0,hq01⟩:=r_q0_lt_one ha
  have hd:0<1-rQ0 a:=by linarith
  have hc:0≤rC (n+1) (rQ0 a):=by
    unfold rC
    apply Finset.sum_nonneg
    intro k _
    positivity
  exact ⟨hc,mul_pos (by linarith) (Real.exp_pos _)⟩

theorem t_lower {n P:ℕ}{M δ:ℝ}{a:Fin (n+1)→ℝ}(hδ:0≤δ)(hδM:δ≤M)(ha:∀ i,0<a i):
    ENNReal.ofReal ((1/2:ℝ)*tScale P a M δ)≤tMinimax M a δ P:=by
  unfold tMinimax
  apply le_iInf
  intro N
  have hS:rMin a N.val≤bT P a:=by
    rw [t_min_eq]
    exact b_integer_upper (Nat.succ_pos n) a ha N.val N.property.2
  have hM:=hδ.trans hδM
  have hrate:tScale P a M δ≤max δ (M*Real.exp (-rMin a N.val)):=by
    unfold tScale
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hS)) hM)
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrate (by norm_num))).trans
    (s_lower hδ hδM ha N.val N.property.1).2

theorem t_upper {n P:ℕ}{M δ:ℝ}{a:Fin (n+1)→ℝ}(hδ:0≤δ)(hδM:δ≤M)(ha:∀ i,0<a i)
    (hT:bMax (Nat.succ_pos n) a≤bT P a):
    tMinimax M a δ P≤ENNReal.ofReal (tC a*tScale P a M δ):=by
  obtain ⟨hN,hcount,_,_⟩:=b_floor_optimal (Nat.succ_pos n) a ha hT
  let N:tBudget (d:=n+1) P:=⟨bFloor P a,hN,hcount⟩
  have hM:=hδ.trans hδM
  have H:=s_upper ha N.val N.property.1 (M:=M) (δ:=δ)
  have Hrate: max δ (M*Real.exp (-rMin a N.val))≤Real.exp (bMax (Nat.succ_pos n) a)*tScale P a M δ:=by
    change max δ (M*Real.exp (-rMin a (bFloor P a)))≤_
    rw [t_min_eq]
    exact (b_joint_rounding (Nat.succ_pos n) a ha hT hM hδ).2
  have hc:0≤1+rC (n+1) (rQ0 a):=by linarith [(t_C_pos ha).1]
  refine (iInf_le _ N).trans (H.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  unfold tC
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left Hrate hc

theorem t_threshold {M δ T:ℝ}(hM:0<M)(hδ:0<δ):
    Real.log (M/δ)≤T ↔ M*Real.exp (-T)≤δ:=by
  rw [Real.log_le_iff_le_exp (div_pos hM hδ),div_le_iff₀ hδ,Real.exp_neg,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos T),mul_comm δ]

theorem t_noise_floor {n P:ℕ}{M δ:ℝ}{a:Fin (n+1)→ℝ}(hM:0<M)(hδ:0<δ)(hδM:δ≤M)
    (ha:∀ i,0<a i)(hT:bMax (Nat.succ_pos n) a≤bT P a)
    (hlog:Real.log (M/δ)≤bT P a-bMax (Nat.succ_pos n) a):
    tScale P a M δ=δ ∧ max δ (M*Real.exp (-rMin a (bFloor P a)))=δ ∧
    ENNReal.ofReal δ≤tMinimax M a δ P ∧
    tMinimax M a δ P≤ENNReal.ofReal ((1+rC (n+1) (rQ0 a))*δ):=by
  have hA:0≤bMax (Nat.succ_pos n) a:=(ha 0).le.trans (b_max_ge _ a 0)
  have hlogT:Real.log (M/δ)≤bT P a:=by linarith
  have hScale:tScale P a M δ=δ:=max_eq_left ((t_threshold hM hδ).mp hlogT)
  obtain ⟨hN,hbudget,hl,_⟩:=b_floor_optimal (Nat.succ_pos n) a ha hT
  let N:tBudget (d:=n+1) P:=⟨bFloor P a,hN,hbudget⟩
  have hlogmin:Real.log (M/δ)≤rMin a (bFloor P a):=by rw [t_min_eq];exact hlog.trans hl
  have hmax:max δ (M*Real.exp (-rMin a (bFloor P a)))=δ:=
    max_eq_left ((t_threshold hM hδ).mp hlogmin)
  refine ⟨hScale,hmax,?_,?_⟩
  · unfold tMinimax
    exact le_iInf (fun n=>(s_noise_lower hδ.le hδM a n.val).2)
  · unfold tMinimax
    refine (iInf_le _ N).trans ?_
    have H:=s_upper ha N.val N.property.1 (M:=M) (δ:=δ)
    change sMinimax M a δ (bFloor P a)≤ENNReal.ofReal ((1+rC (n+1) (rQ0 a))*δ)
    change sMinimax M a δ (bFloor P a)≤
      ENNReal.ofReal ((1+rC (n+1) (rQ0 a))*max δ (M*Real.exp (-rMin a (bFloor P a)))) at H
    rwa [hmax] at H

/-- Math Workspace anchor: h-e828df7e81a83777
真实正整数张量网格预算集合的 minimax 为在固定网格真实全算法 infimum 之外再取网格 infimum；充分预算 T≥max a_i 时，原 max(δ,M exp(−T)) 的下界常数1/2、上界常数(1+C)exp(max a_i) 均与预算无关；明确 T=(P∏a_i)^(1/d) 及噪声 log(M/δ) 阈值和整数损失。 -/
theorem t_budget_rate {n P:ℕ}{M δ:ℝ}{a:Fin (n+1)→ℝ}(hδ:0≤δ)(hδM:δ≤M)(ha:∀ i,0<a i)
    (hT:bMax (Nat.succ_pos n) a≤bT P a):
    ENNReal.ofReal ((1/2:ℝ)*tScale P a M δ)≤tMinimax M a δ P ∧
    tMinimax M a δ P≤ENNReal.ofReal (tC a*tScale P a M δ) ∧ 0<tC a:=
  ⟨t_lower hδ hδM ha,t_upper hδ hδM ha hT,(t_C_pos ha).2⟩

def tA2:Fin 2→ℝ:=![1/2,2]
def tOpt2:Fin 2→ℕ:=![20,5]
def tUni2:Fin 2→ℕ:=![10,10]

theorem t_A2_pos:∀ i,0<tA2 i:=by intro i;fin_cases i <;> norm_num [tA2]
theorem t_opt2_pos:∀ i,0<tOpt2 i:=by intro i;fin_cases i <;> norm_num [tOpt2]
theorem t_uni2_pos:∀ i,0<tUni2 i:=by intro i;fin_cases i <;> norm_num [tUni2]

theorem t_example_T:bT 100 tA2=10:=by
  have H:=b_T_power (P:=100) (d:=2) (by decide) tA2 t_A2_pos
  norm_num [Fin.prod_univ_two,tA2] at H
  change (bT 100 tA2)^2=100 at H
  have hp:=b_T_positive (P:=100) (by decide) tA2 t_A2_pos
  exact (pow_left_inj₀ hp.le (by norm_num:(0:ℝ)≤10) (by decide:2≠0)).mp (by norm_num;exact H)

theorem t_example_floor:bFloor 100 tA2=tOpt2:=by
  funext i
  unfold bFloor bRelax
  rw [t_example_T]
  fin_cases i <;> norm_num [tA2,tOpt2]

theorem t_example_counts:wCount tOpt2=100 ∧ wCount tUni2=100:=by
  norm_num [wCount,Fin.prod_univ_two,tOpt2,tUni2]

theorem t_example_coordinates:
    (wScale tA2 tOpt2 0=10 ∧ wScale tA2 tOpt2 1=10) ∧
      (wScale tA2 tUni2 0=5 ∧ wScale tA2 tUni2 1=20):=by
  norm_num [wScale,tA2,tOpt2,tUni2]

theorem t_example_min:rMin (n:=1) tA2 tOpt2=10 ∧ rMin (n:=1) tA2 tUni2=5:=by
  constructor
  · rw [t_min_eq]
    apply le_antisymm
    · exact (b_min_le (Nat.succ_pos 1) tA2 (fun i=>(tOpt2 i:ℝ)) 0).trans_eq (by norm_num [tA2,tOpt2])
    · apply b_le_min
      intro i
      fin_cases i <;> norm_num [tA2,tOpt2]
  · rw [t_min_eq]
    apply le_antisymm
    · exact (b_min_le (Nat.succ_pos 1) tA2 (fun i=>(tUni2 i:ℝ)) 0).trans_eq (by norm_num [tA2,tUni2])
    · apply b_le_min
      intro i
      fin_cases i <;> norm_num [tA2,tUni2]

theorem t_example_ratio (M:ℝ):M*Real.exp (-5)=Real.exp 5*(M*Real.exp (-10)):=by
  rw [mul_left_comm,←Real.exp_add]
  norm_num

theorem t_example_noise {M δ:ℝ}(hM:0≤M):
    (M*Real.exp (-10)≤M*Real.exp (-5)) ∧
    (M*Real.exp (-5)≤δ→
      max δ (M*Real.exp (-10))=δ ∧ max δ (M*Real.exp (-5))=δ) ∧
    (M*Real.exp (-10)≤δ→δ≤M*Real.exp (-5)→
      max δ (M*Real.exp (-10))=δ ∧ max δ (M*Real.exp (-5))=M*Real.exp (-5)) ∧
    (δ≤M*Real.exp (-10)→
      max δ (M*Real.exp (-10))=M*Real.exp (-10) ∧ max δ (M*Real.exp (-5))=M*Real.exp (-5)):=by
  have H:M*Real.exp (-10)≤M*Real.exp (-5):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) hM
  exact ⟨H,fun h=>⟨max_eq_left (H.trans h),max_eq_left h⟩,
    fun h h'=>⟨max_eq_left h,max_eq_right h'⟩,fun h=>⟨max_eq_right h,max_eq_right (h.trans H)⟩⟩

theorem t_example_actual {M δ:ℝ}(hδ:0≤δ)(hδM:δ≤M):
    (ENNReal.ofReal ((1/2:ℝ)*max δ (M*Real.exp (-10)))≤sMinimax M tA2 δ tOpt2 ∧
      sMinimax M tA2 δ tOpt2≤ENNReal.ofReal ((1+rC 2 (rQ0 (n:=1) tA2))*max δ (M*Real.exp (-10)))) ∧
    (ENNReal.ofReal ((1/2:ℝ)*max δ (M*Real.exp (-5)))≤sMinimax M tA2 δ tUni2 ∧
      sMinimax M tA2 δ tUni2≤ENNReal.ofReal ((1+rC 2 (rQ0 (n:=1) tA2))*max δ (M*Real.exp (-5)))):=by
  have H:=s_minimax hδ hδM (n:=1) t_A2_pos tOpt2 t_opt2_pos
  have H' :=s_minimax hδ hδM (n:=1) t_A2_pos tUni2 t_uni2_pos
  rw [t_example_min.1] at H
  rw [t_example_min.2] at H'
  exact ⟨H,H'⟩

/-- Math Workspace anchor: h-6bb4bc56b7f67d28
真实 d=2 向量(1/2,2)，P=100，T=10，正整数下取整(20,5)，两种各100点，指数(10,10)与(5,20)、最小10和5；无噪声尺度相差 exp(5)，高/中/低噪声三段精确 max 值，真实两种网格 minimax 同阶显式常数。 -/
theorem t_ex5 {M δ:ℝ}(hδ:0≤δ)(hδM:δ≤M):
    bT 100 tA2=10 ∧ bFloor 100 tA2=tOpt2 ∧
    wCount tOpt2=100 ∧ wCount tUni2=100 ∧
    (wScale tA2 tOpt2 0=10 ∧ wScale tA2 tOpt2 1=10) ∧
    (wScale tA2 tUni2 0=5 ∧ wScale tA2 tUni2 1=20) ∧
    rMin (n:=1) tA2 tOpt2=10 ∧ rMin (n:=1) tA2 tUni2=5 ∧
    M*Real.exp (-5)=Real.exp 5*(M*Real.exp (-10)) ∧
    (δ=0→max δ (M*Real.exp (-10))=M*Real.exp (-10) ∧ max δ (M*Real.exp (-5))=M*Real.exp (-5)) ∧
    (M*Real.exp (-5)≤δ→max δ (M*Real.exp (-10))=δ ∧ max δ (M*Real.exp (-5))=δ) ∧
    (M*Real.exp (-10)≤δ→δ≤M*Real.exp (-5)→max δ (M*Real.exp (-10))=δ ∧ max δ (M*Real.exp (-5))=M*Real.exp (-5)) ∧
    (δ≤M*Real.exp (-10)→max δ (M*Real.exp (-10))=M*Real.exp (-10) ∧ max δ (M*Real.exp (-5))=M*Real.exp (-5)) ∧
    (ENNReal.ofReal ((1/2:ℝ)*max δ (M*Real.exp (-10)))≤sMinimax M tA2 δ tOpt2 ∧
      sMinimax M tA2 δ tOpt2≤ENNReal.ofReal ((1+rC 2 (rQ0 (n:=1) tA2))*max δ (M*Real.exp (-10)))) ∧
    (ENNReal.ofReal ((1/2:ℝ)*max δ (M*Real.exp (-5)))≤sMinimax M tA2 δ tUni2 ∧
      sMinimax M tA2 δ tUni2≤ENNReal.ofReal ((1+rC 2 (rQ0 (n:=1) tA2))*max δ (M*Real.exp (-5)))):=by
  have hM:=hδ.trans hδM
  obtain ⟨_,hhi,hmid,hlo⟩:=t_example_noise (δ:=δ) hM
  refine ⟨t_example_T,t_example_floor,t_example_counts.1,t_example_counts.2,
    t_example_coordinates.1,t_example_coordinates.2,t_example_min.1,t_example_min.2,
    t_example_ratio M,?_,hhi,hmid,hlo,(t_example_actual hδ hδM).1,(t_example_actual hδ hδM).2⟩
  intro h
  apply hlo
  rw [h]
  positivity

end
end MathLibrary.ApproximationTheory.TensorBudgetMinimax
