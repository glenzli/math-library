import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.TensorBudgetAllocation
open scoped BigOperators
noncomputable section

def bUnivNonempty {d:ℕ}(hd:0<d):(Finset.univ:Finset (Fin d)).Nonempty:=
  ⟨⟨0,hd⟩,Finset.mem_univ _⟩
def bT {d:ℕ}(P:ℕ)(a:Fin d→ℝ):ℝ:=((P:ℝ)*∏ i,a i)^(1/(d:ℝ))
def bMin {d:ℕ}(hd:0<d)(a n:Fin d→ℝ):ℝ:=
  Finset.univ.inf' (bUnivNonempty hd) (fun i=>a i*n i)
def bMax {d:ℕ}(hd:0<d)(a:Fin d→ℝ):ℝ:=
  Finset.univ.sup' (bUnivNonempty hd) a
def bRelax {d:ℕ}(P:ℕ)(a:Fin d→ℝ)(i:Fin d):ℝ:=bT P a/a i
def bFloor {d:ℕ}(P:ℕ)(a:Fin d→ℝ)(i:Fin d):ℕ:=⌊bRelax P a i⌋₊

theorem b_min_le {d:ℕ}(hd:0<d)(a n:Fin d→ℝ)(i:Fin d):bMin hd a n≤a i*n i:=
  Finset.inf'_le (fun i=>a i*n i) (Finset.mem_univ i)

theorem b_le_min {d:ℕ}(hd:0<d)(a n:Fin d→ℝ)(s:ℝ)(h:∀ i,s≤a i*n i):
    s≤bMin hd a n:=Finset.le_inf' _ _ (fun i _=>h i)

theorem b_max_ge {d:ℕ}(hd:0<d)(a:Fin d→ℝ)(i:Fin d):a i≤bMax hd a:=
  Finset.le_sup' a (Finset.mem_univ i)

theorem b_min_nonneg {d:ℕ}(hd:0<d)(a n:Fin d→ℝ)(ha:∀ i,0≤a i)(hn:∀ i,0≤n i):
    0≤bMin hd a n:=b_le_min hd a n 0 (fun i=>mul_nonneg (ha i) (hn i))

theorem b_T_positive {d P:ℕ}(hP:0<P)(a:Fin d→ℝ)(ha:∀ i,0<a i):0<bT P a:=by
  unfold bT
  have hprod:0<∏ i,a i:=Finset.prod_pos (fun i _=>ha i)
  positivity

theorem b_T_power {d P:ℕ}(hd:0<d)(a:Fin d→ℝ)(ha:∀ i,0<a i):
    (bT P a)^d=(P:ℝ)*∏ i,a i:=by
  have h:0≤(P:ℝ)*∏ i,a i:=mul_nonneg (Nat.cast_nonneg P) (Finset.prod_nonneg (fun i _=>(ha i).le))
  have hdc:(d:ℝ)≠0:=by exact_mod_cast hd.ne'
  unfold bT
  rw [←Real.rpow_natCast,←Real.rpow_mul h,one_div,inv_mul_cancel₀ hdc,Real.rpow_one]

theorem b_min_power {d:ℕ}(hd:0<d)(a n:Fin d→ℝ)(ha:∀ i,0≤a i)(hn:∀ i,0≤n i):
    (bMin hd a n)^d≤(∏ i,a i)*(∏ i,n i):=by
  calc
    _=∏ _i:Fin d,bMin hd a n:=by simp
    _≤∏ i,a i*n i:=Finset.prod_le_prod (fun _ _=>b_min_nonneg hd a n ha hn) (fun i _=>b_min_le hd a n i)
    _=_:=Finset.prod_mul_distrib

theorem b_budget_upper {d P:ℕ}(hd:0<d)(a n:Fin d→ℝ)(ha:∀ i,0<a i)(hn:∀ i,0≤n i)
    (hbudget:∏ i,n i≤(P:ℝ)):
    bMin hd a n≤bT P a:=by
  have hA:0≤∏ i,a i:=Finset.prod_nonneg (fun i _=>(ha i).le)
  have hT:0≤bT P a:=by unfold bT;exact Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hA) _
  apply le_of_pow_le_pow_left₀ hd.ne' hT
  rw [b_T_power hd a ha]
  exact (b_min_power hd a n (fun i=>(ha i).le) hn).trans
    ((mul_le_mul_of_nonneg_left hbudget hA).trans_eq (mul_comm _ _))

theorem b_relax_coordinate {d P:ℕ}(a:Fin d→ℝ)(ha:∀ i,0<a i)(i:Fin d):
    a i*bRelax P a i=bT P a:=by unfold bRelax;field_simp [(ha i).ne']

theorem b_relax_budget {d P:ℕ}(hd:0<d)(a:Fin d→ℝ)(ha:∀ i,0<a i):
    (∏ i,bRelax P a i)=(P:ℝ):=by
  have hA:0<∏ i,a i:=Finset.prod_pos (fun i _=>ha i)
  unfold bRelax
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,b_T_power hd a ha]
  field_simp [hA.ne']

theorem b_relax_exact {d P:ℕ}(hd:0<d)(hP:0<P)(a:Fin d→ℝ)(ha:∀ i,0<a i):
    (∀ i,0<bRelax P a i) ∧ (∏ i,bRelax P a i)=(P:ℝ) ∧
    bMin hd a (bRelax P a)=bT P a:=by
  refine ⟨fun i=>div_pos (b_T_positive hP a ha) (ha i),b_relax_budget hd a ha,?_⟩
  apply le_antisymm
  · exact (b_min_le hd a (bRelax P a) ⟨0,hd⟩).trans_eq (b_relax_coordinate a ha ⟨0,hd⟩)
  · exact b_le_min hd a _ _ (fun i=>(b_relax_coordinate a ha i).symm.le)

theorem b_floor_positive {d P:ℕ}(hd:0<d)(a:Fin d→ℝ)(ha:∀ i,0<a i)
    (hT:bMax hd a≤bT P a)(i:Fin d):0<bFloor P a i:=by
  have H:(1:ℝ)≤bT P a/a i:=(le_div_iff₀ (ha i)).mpr (by simpa using (b_max_ge hd a i).trans hT)
  have h:1≤bFloor P a i:=Nat.le_floor (by simpa only [Nat.cast_one,bRelax] using H)
  exact h

theorem b_floor_le {d P:ℕ}(hd:0<d)(a:Fin d→ℝ)(ha:∀ i,0<a i)
    (hT:bMax hd a≤bT P a)(i:Fin d):
    (bFloor P a i:ℝ)≤bRelax P a i:=by
  have hr:0≤bRelax P a i:=div_nonneg ((ha i).le.trans ((b_max_ge hd a i).trans hT)) (ha i).le
  exact Nat.floor_le hr

theorem b_floor_coordinate {d P:ℕ}(a:Fin d→ℝ)(ha:∀ i,0<a i)(i:Fin d):
    bT P a-a i≤a i*(bFloor P a i:ℝ):=by
  have H:bRelax P a i<((bFloor P a i:ℕ):ℝ)+1:=Nat.lt_floor_add_one _
  have H':a i*bRelax P a i≤a i*((bFloor P a i:ℝ)+1):=mul_le_mul_of_nonneg_left H.le (ha i).le
  rw [b_relax_coordinate a ha i,mul_add,mul_one] at H'
  linarith

theorem b_floor_budget {d P:ℕ}(hd:0<d)(a:Fin d→ℝ)(ha:∀ i,0<a i)
    (hT:bMax hd a≤bT P a):(∏ i,bFloor P a i)≤P:=by
  have H:(∏ i,(bFloor P a i:ℝ))≤(P:ℝ):=
    (Finset.prod_le_prod (fun _ _=>Nat.cast_nonneg _) (fun i _=>b_floor_le hd a ha hT i)).trans_eq
      (b_relax_budget hd a ha)
  exact_mod_cast H

theorem b_integer_upper {d P:ℕ}(hd:0<d)(a:Fin d→ℝ)(ha:∀ i,0<a i)(n:Fin d→ℕ)
    (hbudget:∏ i,n i≤P):
    bMin hd a (fun i=>(n i:ℝ))≤bT P a:=
  b_budget_upper hd a _ ha (fun _=>Nat.cast_nonneg _) (by exact_mod_cast hbudget)

/-- Math Workspace anchor: h-2c2f9a6525648630
有限维 d≥1 下具有真实正带宽 a_i 及总张量点数预算 P：最小方向指数 s≤T=(P∏a_i)^(1/d)，正实松弛 N_i=T/a_i 恰饱和预算并各方向等指数；T≥max a_i 时正整点数 floor(T/a_i)，预算不超 P 且最小指数在[T−max a_i,T]。 -/
theorem b_floor_optimal {d P:ℕ}(hd:0<d)(a:Fin d→ℝ)(ha:∀ i,0<a i)
    (hT:bMax hd a≤bT P a):
    (∀ i,0<bFloor P a i) ∧ (∏ i,bFloor P a i)≤P ∧
    bT P a-bMax hd a≤bMin hd a (fun i=>(bFloor P a i:ℝ)) ∧
    bMin hd a (fun i=>(bFloor P a i:ℝ))≤bT P a:=by
  refine ⟨b_floor_positive hd a ha hT,b_floor_budget hd a ha hT,?_,
    b_integer_upper hd a ha _ (b_floor_budget hd a ha hT)⟩
  apply b_le_min
  intro i
  exact (sub_le_sub_left (b_max_ge hd a i) _).trans (b_floor_coordinate a ha i)

theorem b_exp_rounding {d P:ℕ}(hd:0<d)(a:Fin d→ℝ)(ha:∀ i,0<a i)
    (hT:bMax hd a≤bT P a):
    Real.exp (-bT P a)≤Real.exp (-bMin hd a (fun i=>(bFloor P a i:ℝ))) ∧
    Real.exp (-bMin hd a (fun i=>(bFloor P a i:ℝ)))≤Real.exp (bMax hd a)*Real.exp (-bT P a):=by
  obtain ⟨_,_,hl,hu⟩:=b_floor_optimal hd a ha hT
  refine ⟨Real.exp_le_exp.mpr (by linarith),?_⟩
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Math Workspace anchor: h-ea7fba65a688bf83
证明 s^d≤∏(a_i N_i)≤P∏a_i=T^d、真实松弛最优及正整数下取整预算与精确逐方向损失，指数项的乘法损失至多 exp(max a_i)，与固定噪声最大值合并同样受此常数控制。 -/
theorem b_joint_rounding {d P:ℕ}(hd:0<d)(a:Fin d→ℝ)(ha:∀ i,0<a i)
    (hT:bMax hd a≤bT P a){M δ:ℝ}(hM:0≤M)(hδ:0≤δ):
    max δ (M*Real.exp (-bT P a))≤
      max δ (M*Real.exp (-bMin hd a (fun i=>(bFloor P a i:ℝ)))) ∧
    max δ (M*Real.exp (-bMin hd a (fun i=>(bFloor P a i:ℝ))))≤
      Real.exp (bMax hd a)*max δ (M*Real.exp (-bT P a)):=by
  obtain ⟨hl,hu⟩:=b_exp_rounding hd a ha hT
  have A:0≤bMax hd a:=(ha ⟨0,hd⟩).le.trans (b_max_ge hd a ⟨0,hd⟩)
  have hE:1≤Real.exp (bMax hd a):=Real.one_le_exp_iff.mpr A
  refine ⟨max_le_max le_rfl (mul_le_mul_of_nonneg_left hl hM),?_⟩
  apply max_le
  · calc
      _=1*δ:=by ring
      _≤Real.exp (bMax hd a)*δ:=mul_le_mul_of_nonneg_right hE hδ
      _≤_:=mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
  · calc
      _≤M*(Real.exp (bMax hd a)*Real.exp (-bT P a)):=mul_le_mul_of_nonneg_left hu hM
      _=Real.exp (bMax hd a)*(M*Real.exp (-bT P a)):=by ring
      _≤_:=mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le

end
end MathLibrary.ApproximationTheory.TensorBudgetAllocation
