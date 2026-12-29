import MathLibrary.ApproximationTheory.LegendreProjection
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecificLimits.Basic

namespace MathLibrary.ApproximationTheory
open Polynomial Set Filter MeasureTheory
open scoped Polynomial BigOperators Topology ENNReal Matrix
noncomputable section

structure UvMeasure where
  μ : Measure ℝ
  finite : IsFiniteMeasure μ
  bounded_support : ∃ a b : ℝ, μ.support ⊆ Icc a b
  infinite_support : Set.Infinite μ.support

instance (M : UvMeasure) : IsFiniteMeasure M.μ := M.finite

theorem uv_integrable (M : UvMeasure) (f : ℝ→ℝ) (hf : Continuous f) : Integrable f M.μ := by
  obtain ⟨a,b,hab⟩:=M.bounded_support
  have hS : Icc a b∈ae M.μ := Filter.mem_of_superset M.μ.support_mem_ae hab
  have h := hf.continuousOn.integrableOn_compact (μ:=M.μ) (isCompact_Icc (a:=a) (b:=b))
  unfold IntegrableOn at h
  have hr : M.μ.restrict (Icc a b)=M.μ := Measure.restrict_eq_self_of_ae_mem hS
  rwa [hr] at h

def uvInner (M : UvMeasure) (p q : ℝ[X]) : ℝ := ∫ x,p.eval x*q.eval x ∂M.μ
def uvEnergy (M : UvMeasure) (p : ℝ[X]) : ℝ := uvInner M p p

theorem uv_inner_integrable (M : UvMeasure) (p q : ℝ[X]) : Integrable (fun x=>p.eval x*q.eval x) M.μ :=
  uv_integrable M _ (p.continuous.mul q.continuous)

theorem uv_inner_comm (M : UvMeasure) (p q : ℝ[X]) : uvInner M p q=uvInner M q p := by
  unfold uvInner; congr 1; funext x; ring

theorem uv_inner_add (M : UvMeasure) (p q r : ℝ[X]) :
    uvInner M (p+q) r=uvInner M p r+uvInner M q r := by
  unfold uvInner
  simp only [eval_add,add_mul]
  exact integral_add (uv_inner_integrable M p r) (uv_inner_integrable M q r)

theorem uv_inner_sub (M : UvMeasure) (p q r : ℝ[X]) :
    uvInner M (p-q) r=uvInner M p r-uvInner M q r := by
  unfold uvInner
  simp only [eval_sub,sub_mul]
  exact integral_sub (uv_inner_integrable M p r) (uv_inner_integrable M q r)

theorem uv_inner_C (M : UvMeasure) (a : ℝ) (p q : ℝ[X]) :
    uvInner M (C a*p) q=a*uvInner M p q := by
  unfold uvInner
  simp only [eval_mul,eval_C,mul_assoc,integral_const_mul]

theorem uv_inner_zero (M : UvMeasure) (q : ℝ[X]) : uvInner M 0 q=0 := by simp [uvInner]

theorem uv_inner_sum (M : UvMeasure) {ι : Type*} (S : Finset ι) (p : ι→ℝ[X]) (q : ℝ[X]) :
    uvInner M (∑ i∈S,p i) q=∑ i∈S,uvInner M (p i) q := by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [uvInner]
  | insert i S h ih=>rw [Finset.sum_insert h,Finset.sum_insert h,uv_inner_add,ih]

theorem uv_energy_nonneg (M : UvMeasure) (p : ℝ[X]) : 0≤uvEnergy M p :=
  integral_nonneg fun x=>mul_self_nonneg (p.eval x)

theorem uv_energy_zero_iff (M : UvMeasure) (p : ℝ[X]) : uvEnergy M p=0 ↔ p=0 := by
  constructor
  · intro h
    have hae := (integral_eq_zero_iff_of_nonneg (fun x=>mul_self_nonneg (p.eval x)) (uv_inner_integrable M p p)).mp h
    have hz : {x:ℝ|p.IsRoot x}∈ae M.μ := by
      filter_upwards [hae] with x hx
      change p.eval x*p.eval x=0 at hx
      exact (mul_self_eq_zero.mp hx)
    have hClosed : IsClosed {x:ℝ|p.IsRoot x} := isClosed_eq p.continuous continuous_const
    have hsubset := M.μ.support_subset_of_isClosed hClosed hz
    exact eq_zero_of_infinite_isRoot p (M.infinite_support.mono hsubset)
  · rintro rfl; simp [uvEnergy,uvInner]

theorem uv_energy_pos (M : UvMeasure) (p : ℝ[X]) (hp : p≠0) : 0<uvEnergy M p :=
  lt_of_le_of_ne (uv_energy_nonneg M p) (Ne.symm (fun h=>(uv_energy_zero_iff M p).mp h |> hp))

theorem uv_energy_add (M : UvMeasure) (p q : ℝ[X]) :
    uvEnergy M (p+q)=uvEnergy M p+2*uvInner M p q+uvEnergy M q := by
  unfold uvEnergy
  rw [uv_inner_add M p q,uv_inner_comm M p (p+q),uv_inner_add,uv_inner_comm M q (p+q),uv_inner_add,uv_inner_comm M q p]
  ring

theorem uv_energy_C (M : UvMeasure) (a : ℝ) (p : ℝ[X]) :
    uvEnergy M (C a*p)=a^2*uvEnergy M p := by
  unfold uvEnergy
  rw [uv_inner_C,uv_inner_comm M p,uv_inner_C]
  ring

def uvAtom (c τ : ℝ) : Measure ℝ := ENNReal.ofReal τ • Measure.dirac c

instance (c τ : ℝ) : IsFiniteMeasure (uvAtom c τ) := Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem uv_atom_integrable (c τ : ℝ) (f : ℝ→ℝ) : Integrable f (uvAtom c τ) :=
  (integrable_dirac (a:=c) (f:=f) (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem uv_atom_integral (c τ : ℝ) (hτ : 0≤τ) (f : ℝ→ℝ) (_hf : Continuous f) :
    (∫ x,f x ∂(uvAtom c τ))=τ*f c := by
  rw [uvAtom,integral_smul_measure,ENNReal.toReal_ofReal hτ,smul_eq_mul,integral_dirac f c]

theorem uv_atom_null (c τ : ℝ) (s : Set ℝ) (hs : MeasurableSet s) (hc : c∉s) :
    uvAtom c τ s=0 := by simp [uvAtom,Measure.smul_apply,Measure.dirac_apply' _ hs,hc]

def uvAug (M : UvMeasure) {ι : Type*} [Fintype ι] (c τ : ι→ℝ) : UvMeasure where
  μ := M.μ + ∑ i, uvAtom (c i) (τ i)
  finite := inferInstance
  bounded_support := by
    obtain ⟨a,b,hI⟩:=M.bounded_support
    obtain ⟨l,hl⟩:= (Set.finite_range c).bddBelow
    obtain ⟨u,hu⟩:= (Set.finite_range c).bddAbove
    let L:=min a l
    let U:=max b u
    have hB : M.μ.support ⊆ Icc L U :=
      hI.trans (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
    have hAE : Icc L U∈ae M.μ := Filter.mem_of_superset M.μ.support_mem_ae hB
    have hmass : M.μ (Icc L U)ᶜ=0 := hAE
    refine ⟨L,U,Measure.support_subset_of_isClosed isClosed_Icc ?_⟩
    rw [mem_ae_iff,Measure.add_apply,Measure.finset_sum_apply,hmass,zero_add]
    apply Finset.sum_eq_zero
    intro i _
    apply uv_atom_null _ _ _ isClosed_Icc.isOpen_compl.measurableSet
    simp only [mem_compl_iff,not_not,mem_Icc]
    exact ⟨(min_le_right a l).trans (hl (mem_range_self i)),(hu (mem_range_self i)).trans (le_max_right b u)⟩
  infinite_support := M.infinite_support.mono (Measure.support_mono (Measure.le_add_right le_rfl))

theorem uv_aug_inner (M : UvMeasure) {ι : Type*} [Fintype ι] (c τ : ι→ℝ) (hτ : ∀ i,0≤τ i)
    (p q : ℝ[X]) :
    uvInner (uvAug M c τ) p q=uvInner M p q+∑ i,τ i*p.eval (c i)*q.eval (c i) := by
  unfold uvInner
  change (∫ x,p.eval x*q.eval x ∂(M.μ+∑ i,uvAtom (c i) (τ i)))=_
  rw [integral_add_measure (uv_inner_integrable M p q) (integrable_finset_sum_measure.mpr (fun i _=>uv_atom_integrable _ _ _)),integral_finset_sum_measure (fun i _=>uv_atom_integrable _ _ _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [uv_atom_integral (c i) (τ i) (hτ i) (fun x=>p.eval x*q.eval x) (p.continuous.mul q.continuous)]
  ring

def uvAdd (M : UvMeasure) (c τ : ℝ) : UvMeasure := uvAug M (fun _ : Unit=>c) (fun _=>τ)

theorem uv_add_measure (M : UvMeasure) (c τ : ℝ) : (uvAdd M c τ).μ=M.μ+uvAtom c τ := by
  simp [uvAdd,uvAug]

theorem uv_add_inner (M : UvMeasure) (c τ : ℝ) (hτ : 0≤τ) (p q : ℝ[X]) :
    uvInner (uvAdd M c τ) p q=uvInner M p q+τ*p.eval c*q.eval c := by
  simpa [uvAdd] using uv_aug_inner M (fun _ : Unit=>c) (fun _=>τ) (fun _=>hτ) p q

-- Recursive Gram–Schmidt in the true polynomial integral inner product.
def uvP (M : UvMeasure) (n : ℕ) : ℝ[X] :=
  X^n - ∑ j : Fin n, C (uvInner M (X^n) (uvP M j.val)/uvEnergy M (uvP M j.val))*uvP M j.val
termination_by n

theorem uv_P_rec (M : UvMeasure) (n : ℕ) :
    uvP M n=X^n-∑ j∈Finset.range n,C (uvInner M (X^n) (uvP M j)/uvEnergy M (uvP M j))*uvP M j := by
  rw [uvP]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun j=>C (uvInner M (X^n) (uvP M j)/uvEnergy M (uvP M j))*uvP M j) n

theorem uv_P0 (M : UvMeasure) : uvP M 0=1 := by rw [uv_P_rec]; simp

theorem uv_P_degree_monic (M : UvMeasure) (n : ℕ) :
    (uvP M n).natDegree=n ∧ (uvP M n).Monic := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases hn:n=0
    · subst n; simp [uv_P0]
    let r : ℝ[X] := ∑ j∈Finset.range n,C (uvInner M (X^n) (uvP M j)/uvEnergy M (uvP M j))*uvP M j
    have hd : r.natDegree≤n-1 := by
      apply natDegree_sum_le_of_forall_le
      intro j hj
      exact (natDegree_C_mul_le _ _).trans (by rw [(ih j (Finset.mem_range.mp hj)).1]; have h:=Finset.mem_range.mp hj; omega)
    rw [uv_P_rec]
    change ((X:ℝ[X])^n-r).natDegree=n ∧ ((X:ℝ[X])^n-r).Monic
    have htop : ((X:ℝ[X])^n-r).coeff n=1 := by
      simp [coeff_sub,coeff_X_pow,coeff_eq_zero_of_natDegree_lt (show r.natDegree<n by omega)]
    have hle : ((X:ℝ[X])^n-r).natDegree≤n :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by omega))
    have he : ((X:ℝ[X])^n-r).natDegree=n := le_antisymm hle (le_natDegree_of_ne_zero (by rw [htop]; norm_num))
    exact ⟨he,by rw [Monic,←coeff_natDegree,he,htop]⟩

theorem uv_P_degree (M : UvMeasure) (n : ℕ) : (uvP M n).natDegree=n := (uv_P_degree_monic M n).1
theorem uv_P_monic (M : UvMeasure) (n : ℕ) : (uvP M n).Monic := (uv_P_degree_monic M n).2
theorem uv_P_coeff (M : UvMeasure) (n : ℕ) : (uvP M n).coeff n=1 := by simpa only [←coeff_natDegree,uv_P_degree] using (uv_P_monic M n).leadingCoeff

def uvH (M : UvMeasure) (n : ℕ) : ℝ := uvEnergy M (uvP M n)

theorem uv_H_pos (M : UvMeasure) (n : ℕ) : 0<uvH M n :=
  uv_energy_pos M _ (uv_P_monic M n).ne_zero

theorem uv_P_orthogonal_low_basis (M : UvMeasure) (n : ℕ) :
    ∀ j<n, uvInner M (uvP M n) (uvP M j)=0 := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    intro j hj
    rw [uv_P_rec M n,uv_inner_sub,uv_inner_sum]
    classical
    rw [Finset.sum_eq_single j]
    · rw [uv_inner_C]
      change uvInner M (X^n) (uvP M j)-uvInner M (X^n) (uvP M j)/uvH M j*uvH M j=0
      rw [div_mul_cancel₀ _ (uv_H_pos M j).ne',sub_self]
    · intro k hk hkj
      rw [uv_inner_C]
      have hkn:=Finset.mem_range.mp hk
      rcases lt_or_gt_of_ne hkj with h|h
      · rw [uv_inner_comm M (uvP M k),ih j hj k h,mul_zero]
      · rw [ih k hkn j h,mul_zero]
    · intro h; exact (h (Finset.mem_range.mpr hj)).elim

theorem uv_P_orthogonal (M : UvMeasure) (n j : ℕ) (h : n≠j) : uvInner M (uvP M n) (uvP M j)=0 := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [uv_inner_comm]; exact uv_P_orthogonal_low_basis M j n h
  · exact uv_P_orthogonal_low_basis M n j h

theorem uv_cancel_top (M : UvMeasure) (n : ℕ) (hn : 0<n) (p : ℝ[X]) (hp : p.natDegree≤n) :
    (p-C (p.coeff n)*uvP M n).natDegree<n := by
  have h : (p-C (p.coeff n)*uvP M n).natDegree≤n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_sub,coeff_C_mul]
    rcases eq_or_lt_of_le (show n≤k by omega) with rfl|h
    · rw [uv_P_coeff,mul_one,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h),coeff_eq_zero_of_natDegree_lt (p:=uvP M n) (by rwa [uv_P_degree]),mul_zero,sub_zero]
  omega

theorem uv_span (M : UvMeasure) (n : ℕ) (p : ℝ[X]) (hp : p.natDegree≤n) :
    ∃ a : ℕ→ℝ, p=∑ j∈Finset.range (n+1),C (a j)*uvP M j := by
  induction n generalizing p with
  | zero=>exact ⟨fun _=>p.coeff 0,by simpa [uv_P0] using eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)⟩
  | succ n ih=>
    let c:=p.coeff (n+1)
    let r:=p-C c*uvP M (n+1)
    have hr : r.natDegree≤n := Nat.le_of_lt_succ (uv_cancel_top M (n+1) (by omega) p hp)
    obtain ⟨a,ha⟩:=ih r hr
    refine ⟨fun j=>if j=n+1 then c else a j,?_⟩
    rw [Finset.sum_range_succ]
    have hS : (∑ j∈Finset.range (n+1),C (if j=n+1 then c else a j)*uvP M j)=∑ j∈Finset.range (n+1),C (a j)*uvP M j := by
      apply Finset.sum_congr rfl; intro j hj
      rw [if_neg (by have h:=Finset.mem_range.mp hj; omega)]
    rw [hS,←ha]
    simp [r]

theorem uv_P_orthogonal_low (M : UvMeasure) (n : ℕ) (q : ℝ[X]) (hq : q.natDegree<n) :
    uvInner M (uvP M n) q=0 := by
  obtain ⟨a,ha⟩:=uv_span M (n-1) q (by omega)
  rw [uv_inner_comm,ha,uv_inner_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [uv_inner_C,uv_P_orthogonal _ _ _ (by have h:=Finset.mem_range.mp hj; omega),mul_zero]

theorem uv_monic_unique (M : UvMeasure) (n : ℕ) (p : ℝ[X])
    (hp : p.Monic) (hd : p.natDegree=n) (ho : ∀ q : ℝ[X],q.natDegree<n→uvInner M p q=0) :
    p=uvP M n := by
  by_cases hn:n=0
  · have hp0 := eq_C_of_natDegree_eq_zero (hd.trans hn)
    have hc : p.coeff 0=1 := by simpa only [←coeff_natDegree,hd,hn] using hp.leadingCoeff
    rw [hn,uv_P0,hp0,hc,C_1]
  have hr : (p-uvP M n).natDegree<n := by
    have hc : p.coeff n=1 := by rw [←hd,coeff_natDegree]; exact hp.leadingCoeff
    simpa [hc] using uv_cancel_top M n (Nat.pos_of_ne_zero hn) p hd.le
  have he : uvEnergy M (p-uvP M n)=0 := by
    unfold uvEnergy
    rw [uv_inner_sub,ho _ hr,uv_P_orthogonal_low _ _ _ hr,sub_self]
  exact sub_eq_zero.mp ((uv_energy_zero_iff M _).mp he)

def uvK (M : UvMeasure) (n : ℕ) (y : ℝ) : ℝ[X] :=
  ∑ j∈Finset.range (n+1), C ((uvP M j).eval y/uvH M j)*uvP M j

theorem uv_basis_sum_degree (M : UvMeasure) (n : ℕ) (a : ℕ→ℝ) :
    (∑ j∈Finset.range (n+1),C (a j)*uvP M j).natDegree≤n := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans (by rw [uv_P_degree]; have h:=Finset.mem_range.mp hj; omega)

theorem uv_K_degree (M : UvMeasure) (n : ℕ) (y : ℝ) : (uvK M n y).natDegree≤n :=
  uv_basis_sum_degree _ _ _

theorem uv_K_eval (M : UvMeasure) (n : ℕ) (x y : ℝ) :
    (uvK M n y).eval x=∑ j∈Finset.range (n+1),(uvP M j).eval x*(uvP M j).eval y/uvH M j := by
  simp only [uvK,eval_finset_sum,eval_mul,eval_C]
  apply Finset.sum_congr rfl; intro j _; ring

theorem uv_K_symm (M : UvMeasure) (n : ℕ) (x y : ℝ) : (uvK M n y).eval x=(uvK M n x).eval y := by
  rw [uv_K_eval,uv_K_eval]
  apply Finset.sum_congr rfl; intro j _; ring

theorem uv_K_diag_pos (M : UvMeasure) (n : ℕ) (y : ℝ) : 0<(uvK M n y).eval y := by
  rw [uv_K_eval,Finset.sum_range_succ']
  have hS : 0≤∑ j∈Finset.range n,(uvP M (j+1)).eval y*(uvP M (j+1)).eval y/uvH M (j+1) := by
    apply Finset.sum_nonneg; intro j _
    exact div_nonneg (mul_self_nonneg _) (uv_H_pos M _).le
  simp [uv_P0]
  exact add_pos_of_nonneg_of_pos hS (inv_pos.mpr (uv_H_pos M 0))

theorem uv_basis_sum_inner (M : UvMeasure) (n j : ℕ) (hj : j≤n) (a : ℕ→ℝ) :
    uvInner M (∑ k∈Finset.range (n+1),C (a k)*uvP M k) (uvP M j)=a j*uvH M j := by
  rw [uv_inner_sum]
  classical
  rw [Finset.sum_eq_single j]
  · rw [uv_inner_C]; rfl
  · intro k _ h; rw [uv_inner_C,uv_P_orthogonal _ _ _ h,mul_zero]
  · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim

theorem uv_K_inner_basis (M : UvMeasure) (n j : ℕ) (hj : j≤n) (y : ℝ) :
    uvInner M (uvK M n y) (uvP M j)=(uvP M j).eval y := by
  rw [uvK,uv_basis_sum_inner M n j hj,div_mul_cancel₀ _ (uv_H_pos M j).ne']

/-- Math Workspace anchor: h-7fde39bad3663386
任意实线上有限正测度、支撑在紧区间且无限：所有实际多项式乘积可积，平方积分真正正定。递归构造每一真实首一正交多项式 P_j，次数恰 j、范数 h_j>0，核 K_n 为原有限和，对全部次数≤n 的实多项式再生且唯一。单点质量为真实 Dirac 测度和，新内积增加 τp(c)q(c)。 -/
theorem uv_K_reproduces (M : UvMeasure) (n : ℕ) (y : ℝ) (p : ℝ[X]) (hp : p.natDegree≤n) :
    uvInner M p (uvK M n y)=p.eval y := by
  obtain ⟨a,ha⟩:=uv_span M n p hp
  rw [ha,uv_inner_sum,eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [uv_inner_C,uv_inner_comm M (uvP M j),uv_K_inner_basis M n j (by have h:=Finset.mem_range.mp hj; omega),eval_mul,eval_C]

theorem uv_K_unique (M : UvMeasure) (n : ℕ) (y : ℝ) (p : ℝ[X]) (hp : p.natDegree≤n)
    (h : ∀ q : ℝ[X],q.natDegree≤n→uvInner M q p=q.eval y) :
    p=uvK M n y := by
  let r:=p-uvK M n y
  have hr : r.natDegree≤n := (natDegree_sub_le _ _).trans (max_le hp (uv_K_degree M n y))
  have he : uvEnergy M r=0 := by
    change uvInner M r (p-uvK M n y)=0
    rw [uv_inner_comm,uv_inner_sub,uv_inner_comm M p r,uv_inner_comm M (uvK M n y) r,h _ hr,uv_K_reproduces M n y r hr,sub_self]
  exact sub_eq_zero.mp ((uv_energy_zero_iff M r).mp he)

def uvUpdatedK (M : UvMeasure) (n : ℕ) (c τ y : ℝ) : ℝ[X] :=
  uvK M n y-C (τ*(uvK M n y).eval c/(1+τ*(uvK M n c).eval c))*uvK M n c

theorem uv_denom_pos (M : UvMeasure) (n : ℕ) (c τ : ℝ) (hτ : 0≤τ) :
    0<1+τ*(uvK M n c).eval c := by
  linarith [mul_nonneg hτ (uv_K_diag_pos M n c).le]

theorem uv_updatedK_at_c (M : UvMeasure) (n : ℕ) (c τ y : ℝ) (hτ : 0≤τ) :
    (uvUpdatedK M n c τ y).eval c=(uvK M n y).eval c/(1+τ*(uvK M n c).eval c) := by
  simp only [uvUpdatedK,eval_sub,eval_mul,eval_C]
  field_simp [(uv_denom_pos M n c τ hτ).ne']
  ring

theorem uv_kernel_update (M : UvMeasure) (n : ℕ) (c τ y : ℝ) (hτ : 0≤τ) :
    uvK (uvAdd M c τ) n y=uvUpdatedK M n c τ y := by
  symm
  apply uv_K_unique
  · exact (natDegree_sub_le _ _).trans (max_le (uv_K_degree M n y) ((natDegree_C_mul_le _ _).trans (uv_K_degree M n c)))
  · intro q hq
    rw [uv_add_inner M c τ hτ,uv_updatedK_at_c M n c τ y hτ,uvUpdatedK,uv_inner_comm M q,uv_inner_sub,
      uv_inner_comm M (uvK M n y) q,uv_K_reproduces M n y q hq,uv_inner_C,uv_inner_comm M (uvK M n c) q,uv_K_reproduces M n c q hq]
    ring

/-- Math Workspace anchor: h-32746fe25434dafd
对任意次数 n、任意实际测度及单点 c、非负质量 τ，新核 K_n^τ(x,y)=K_n(x,y)−τK_n(x,c)K_n(c,y)/(1+τK_n(c,c))，包含在同一真实多项式空间内。 -/
theorem uv_kernel_update_eval (M : UvMeasure) (n : ℕ) (c τ x y : ℝ) (hτ : 0≤τ) :
    (uvK (uvAdd M c τ) n y).eval x=(uvK M n y).eval x-
      τ*(uvK M n c).eval x*(uvK M n y).eval c/(1+τ*(uvK M n c).eval c) := by
  rw [uv_kernel_update M n c τ y hτ]
  simp only [uvUpdatedK,eval_sub,eval_mul,eval_C]
  ring

theorem uv_kernel_column (M : UvMeasure) (n : ℕ) (c τ x : ℝ) (hτ : 0≤τ) :
    (uvK (uvAdd M c τ) n c).eval x=(uvK M n c).eval x/(1+τ*(uvK M n c).eval c) := by
  rw [uv_kernel_update_eval M n c τ x c hτ]
  field_simp [(uv_denom_pos M n c τ hτ).ne']
  ring

def uvMinimum (M : UvMeasure) (n : ℕ) (y : ℝ) : ℝ := ((uvK M n y).eval y)⁻¹
def uvMinimizer (M : UvMeasure) (n : ℕ) (y : ℝ) : ℝ[X] :=
  C (uvMinimum M n y)*uvK M n y

theorem uv_minimizer_properties (M : UvMeasure) (n : ℕ) (y : ℝ) :
    (uvMinimizer M n y).natDegree≤n ∧ (uvMinimizer M n y).eval y=1 ∧
      uvEnergy M (uvMinimizer M n y)=uvMinimum M n y := by
  refine ⟨(natDegree_C_mul_le _ _).trans (uv_K_degree M n y),?_,?_⟩
  · simp [uvMinimizer,uvMinimum,(uv_K_diag_pos M n y).ne']
  · rw [uvMinimizer,uv_energy_C]
    unfold uvEnergy
    rw [uv_K_reproduces M n y _ (uv_K_degree M n y)]
    unfold uvMinimum
    field_simp [(uv_K_diag_pos M n y).ne']

theorem uv_minimizer_optimal (M : UvMeasure) (n : ℕ) (y : ℝ) (p : ℝ[X])
    (hp : p.natDegree≤n) (hy : p.eval y=1) :
    uvMinimum M n y≤uvEnergy M p ∧ (uvEnergy M p=uvMinimum M n y ↔ p=uvMinimizer M n y) := by
  let q:=uvMinimizer M n y
  let r:=p-q
  have hq := uv_minimizer_properties M n y
  have hr : r.natDegree≤n := (natDegree_sub_le _ _).trans (max_le hp hq.1)
  have hz : r.eval y=0 := by simp [r,q,hy,hq.2.1]
  have hin : uvInner M q r=0 := by
    dsimp [q,uvMinimizer]
    rw [uv_inner_C,uv_inner_comm M _ r,uv_K_reproduces M n y _ hr,hz,mul_zero]
  have he : uvEnergy M p=uvMinimum M n y+uvEnergy M r := by
    have hp' : p=q+r := by dsimp [r]; abel
    conv_lhs => rw [hp',uv_energy_add,hin,mul_zero,add_zero]
    rw [hq.2.2]
  refine ⟨by linarith [uv_energy_nonneg M r],?_⟩
  constructor
  · intro h
    have h0 : uvEnergy M r=0 := by linarith
    exact sub_eq_zero.mp ((uv_energy_zero_iff M r).mp h0)
  · intro h; rw [h,hq.2.2]

theorem uv_minimum_update (M : UvMeasure) (n : ℕ) (c τ : ℝ) (hτ : 0≤τ) :
    uvMinimum (uvAdd M c τ) n c=uvMinimum M n c+τ := by
  unfold uvMinimum
  rw [uv_kernel_column M n c τ c hτ]
  field_simp [(uv_K_diag_pos M n c).ne',(uv_denom_pos M n c τ hτ).ne']

/-- Math Workspace anchor: h-fbaad4477d5b2625
在新增点整个核列精确缩放。任意 y 处取一的最小平方能量 Λ=1/K(y,y)，唯一最优者是归一化核；在 c 加质量后 Λ 恰增 τ，最优多项式不变。 -/
theorem uv_minimizer_update (M : UvMeasure) (n : ℕ) (c τ : ℝ) (hτ : 0≤τ) :
    uvMinimizer (uvAdd M c τ) n c=uvMinimizer M n c := by
  apply Polynomial.funext
  intro x
  simp only [uvMinimizer,eval_mul,eval_C]
  rw [uv_minimum_update M n c τ hτ,uv_kernel_column M n c τ x hτ]
  unfold uvMinimum
  have hK := (uv_K_diag_pos M n c).ne'
  have hD := (uv_denom_pos M n c τ hτ).ne'
  rw [←mul_div_assoc,div_eq_iff hD]
  field_simp [hK]

theorem uv_correct_monic_degree (M : UvMeasure) (n : ℕ) (_hn : 0<n) (r : ℝ[X]) (hr : r.natDegree<n) :
    (uvP M n-r).natDegree=n ∧ (uvP M n-r).Monic := by
  have htop : (uvP M n-r).coeff n=1 := by rw [coeff_sub,uv_P_coeff,coeff_eq_zero_of_natDegree_lt hr,sub_zero]
  have hle : (uvP M n-r).natDegree≤n := (natDegree_sub_le _ _).trans (max_le (by rw [uv_P_degree]) hr.le)
  have he := le_antisymm hle (le_natDegree_of_ne_zero (by rw [htop]; norm_num))
  exact ⟨he,by rw [Monic,←coeff_natDegree,he,htop]⟩

def uvUpdatedP (M : UvMeasure) (n : ℕ) (c τ : ℝ) : ℝ[X] :=
  uvP M n-C (τ*(uvP M n).eval c/(1+τ*(uvK M (n-1) c).eval c))*uvK M (n-1) c

theorem uv_updatedP_at_c (M : UvMeasure) (n : ℕ) (c τ : ℝ) (hτ : 0≤τ) :
    (uvUpdatedP M n c τ).eval c=(uvP M n).eval c/(1+τ*(uvK M (n-1) c).eval c) := by
  simp only [uvUpdatedP,eval_sub,eval_mul,eval_C]
  field_simp [(uv_denom_pos M (n-1) c τ hτ).ne']
  ring

/-- Math Workspace anchor: h-5245ddc395598843
任意 n≥1，真实新增测度的首一正交多项式 P_n^τ=P_n−τP_n(c)K_{n−1}(·,c)/(1+τK_{n−1}(c,c))，平方范数 h_n^τ=h_n+τP_n(c)²/(1+τK_{n−1}(c,c))；n=0 首一常数不变且平方范数由原测度质量增加 τ。 -/
theorem uv_poly_update (M : UvMeasure) (n : ℕ) (hn : 0<n) (c τ : ℝ) (hτ : 0≤τ) :
    uvP (uvAdd M c τ) n=uvUpdatedP M n c τ := by
  symm
  have hdeg := uv_correct_monic_degree M n hn
    (C (τ*(uvP M n).eval c/(1+τ*(uvK M (n-1) c).eval c))*uvK M (n-1) c)
    ((natDegree_C_mul_le _ _).trans_lt ((uv_K_degree M (n-1) c).trans_lt (by omega)))
  apply uv_monic_unique _ n _ hdeg.2 hdeg.1
  intro q hq
  change uvInner (uvAdd M c τ) (uvUpdatedP M n c τ) q=0
  rw [uv_add_inner M c τ hτ,uv_updatedP_at_c M n c τ hτ,uvUpdatedP,uv_inner_sub,
    uv_P_orthogonal_low M n q hq,uv_inner_C,uv_inner_comm M (uvK M (n-1) c) q,
    uv_K_reproduces M (n-1) c q (by omega)]
  ring

theorem uv_norm_update (M : UvMeasure) (n : ℕ) (hn : 0<n) (c τ : ℝ) (hτ : 0≤τ) :
    uvH (uvAdd M c τ) n=uvH M n+τ*(uvP M n).eval c^2/(1+τ*(uvK M (n-1) c).eval c) := by
  let N:=uvAdd M c τ
  have h : uvInner N (uvP N n) (uvP N n-uvP M n)=0 := by
    apply uv_P_orthogonal_low N n
    rw [show uvP N n=uvUpdatedP M n c τ from uv_poly_update M n hn c τ hτ,uvUpdatedP]
    have he : uvP M n-C (τ*(uvP M n).eval c/(1+τ*(uvK M (n-1) c).eval c))*uvK M (n-1) c-uvP M n=
        -(C (τ*(uvP M n).eval c/(1+τ*(uvK M (n-1) c).eval c))*uvK M (n-1) c) := by abel
    rw [he,natDegree_neg]
    exact (natDegree_C_mul_le _ _).trans_lt ((uv_K_degree M (n-1) c).trans_lt (by omega))
  have he : uvH N n=uvInner N (uvP N n) (uvP M n) := by
    rw [uv_inner_comm N _ (_-_),uv_inner_sub,uv_inner_comm N (uvP M n)] at h
    unfold uvH uvEnergy
    linarith
  rw [show uvH (uvAdd M c τ) n=uvH N n from rfl,he,show N=uvAdd M c τ from rfl,uv_poly_update M n hn c τ hτ,
    uv_add_inner _ _ _ hτ,uv_updatedP_at_c _ _ _ _ hτ,uvUpdatedP,uv_inner_sub,uv_inner_C,
    uv_inner_comm M (uvK M (n-1) c),uv_P_orthogonal_low M n _ ((uv_K_degree M (n-1) c).trans_lt (by omega)),mul_zero,sub_zero]
  unfold uvH uvEnergy
  ring

theorem uv_H_zero_mass (M : UvMeasure) : uvH M 0=(M.μ Set.univ).toReal := by
  simp [uvH,uvEnergy,uvInner,uv_P0,Measure.real_def]

theorem uv_degree_zero_update (M : UvMeasure) (c τ : ℝ) (hτ : 0≤τ) :
    uvP (uvAdd M c τ) 0=1 ∧ uvH (uvAdd M c τ) 0=uvH M 0+τ := by
  constructor
  · exact uv_P0 _
  · unfold uvH uvEnergy
    rw [uv_P0,uv_P0,uv_add_inner M c τ hτ]
    simp

theorem uv_root_unchanged (M : UvMeasure) (n : ℕ) (hn : 0<n) (c τ : ℝ) (hτ : 0≤τ)
    (hc : (uvP M n).eval c=0) :
    uvP (uvAdd M c τ) n=uvP M n ∧ uvH (uvAdd M c τ) n=uvH M n := by
  rw [uv_poly_update M n hn c τ hτ,uv_norm_update M n hn c τ hτ]
  simp [uvUpdatedP,hc]

def uvGram (M : UvMeasure) {ι : Type*} (n : ℕ) (c : ι→ℝ) : Matrix ι ι ℝ :=
  fun i j=>(uvK M n (c j)).eval (c i)

def uvCorrection (M : UvMeasure) {ι : Type*} [Fintype ι] (n : ℕ) (c d : ι→ℝ) : ℝ[X] :=
  ∑ j,C (d j)*uvK M n (c j)

theorem uv_correction_degree (M : UvMeasure) {ι : Type*} [Fintype ι] (n : ℕ) (c d : ι→ℝ) :
    (uvCorrection M n c d).natDegree≤n := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (uv_K_degree M n (c j))

theorem uv_correction_eval (M : UvMeasure) {ι : Type*} [Fintype ι] (n : ℕ) (c d : ι→ℝ) (x : ℝ) :
    (uvCorrection M n c d).eval x=∑ j,d j*(uvK M n (c j)).eval x := by
  simp [uvCorrection,eval_finset_sum]

theorem uv_correction_inner (M : UvMeasure) {ι : Type*} [Fintype ι] (n : ℕ) (c d : ι→ℝ)
    (q : ℝ[X]) (hq : q.natDegree≤n) :
    uvInner M (uvCorrection M n c d) q=∑ j,d j*q.eval (c j) := by
  rw [uvCorrection,uv_inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [uv_inner_C,uv_inner_comm,uv_K_reproduces M n (c i) q hq]

theorem uv_gram_mul (M : UvMeasure) {ι : Type*} [Fintype ι] (n : ℕ) (c d : ι→ℝ) (i : ι) :
    (uvGram M n c *ᵥ d) i=(uvCorrection M n c d).eval (c i) := by
  rw [uv_correction_eval]
  unfold Matrix.mulVec dotProduct uvGram
  apply Finset.sum_congr rfl; intro j _; ring

theorem uv_gram_quadratic (M : UvMeasure) {ι : Type*} [Fintype ι] (n : ℕ) (c d : ι→ℝ) :
    d ⬝ᵥ (uvGram M n c *ᵥ d)=uvEnergy M (uvCorrection M n c d) := by
  unfold uvEnergy
  rw [uv_correction_inner M n c d _ (uv_correction_degree M n c d)]
  unfold dotProduct
  apply Finset.sum_congr rfl; intro j _; rw [uv_gram_mul]

theorem uv_gram_nonneg (M : UvMeasure) {ι : Type*} [Fintype ι] (n : ℕ) (c d : ι→ℝ) :
    0≤d ⬝ᵥ (uvGram M n c *ᵥ d) := by
  rw [uv_gram_quadratic]
  exact uv_energy_nonneg _ _

def uvSystem (M : UvMeasure) {ι : Type*} [DecidableEq ι] (n : ℕ) (c τ : ι→ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i=>(τ i)⁻¹)+uvGram M n c

theorem uv_system_mul (M : UvMeasure) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (c τ d : ι→ℝ) (i : ι) :
    (uvSystem M n c τ *ᵥ d) i=(τ i)⁻¹*d i+(uvCorrection M n c d).eval (c i) := by
  rw [uvSystem,Matrix.add_mulVec,Pi.add_apply,uv_gram_mul,Matrix.mulVec_diagonal]

theorem uv_system_quadratic (M : UvMeasure) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (c τ d : ι→ℝ) :
    d ⬝ᵥ (uvSystem M n c τ *ᵥ d)=∑ i,(d i)^2/τ i+uvEnergy M (uvCorrection M n c d) := by
  rw [uvSystem,Matrix.add_mulVec,dotProduct_add,uv_gram_quadratic]
  congr 1
  unfold dotProduct
  apply Finset.sum_congr rfl; intro i _
  simp only [Matrix.mulVec_diagonal]; ring

theorem uv_system_pos (M : UvMeasure) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (c τ : ι→ℝ) (hτ : ∀ i,0<τ i) : (uvSystem M n c τ).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    change star ((uvSystem M n c τ) j i)=(uvSystem M n c τ) i j
    simp only [star_trivial,uvSystem,Matrix.add_apply,uvGram]
    by_cases h:i=j
    · subst j; rfl
    · rw [Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (Ne.symm h),zero_add,zero_add,uv_K_symm]
  · intro d hd
    have hd' : ∃ i,d i≠0 := by
      by_contra! h
      exact hd (funext h)
    obtain ⟨i,hi⟩:=hd'
    have hS : 0<∑ j,(d j)^2/τ j := Finset.sum_pos' (fun j _=>div_nonneg (sq_nonneg _) (hτ j).le)
      ⟨i,Finset.mem_univ i,div_pos (sq_pos_of_ne_zero hi) (hτ i)⟩
    have hstar : star d=d := by ext j; simp
    rw [hstar,uv_system_quadratic]
    exact add_pos_of_pos_of_nonneg hS (uv_energy_nonneg _ _)

def uvRhs (M : UvMeasure) {ι : Type*} (n : ℕ) (c : ι→ℝ) : ι→ℝ := fun i=>(uvP M n).eval (c i)

theorem uv_system_unique_solution (M : UvMeasure) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (c τ : ι→ℝ) (hτ : ∀ i,0<τ i) :
    ∃! d : ι→ℝ, uvSystem M (n-1) c τ *ᵥ d=uvRhs M n c := by
  have hu := (uv_system_pos M (n-1) c τ hτ).isUnit
  obtain ⟨d,hd⟩:=Matrix.mulVec_surjective_iff_isUnit.mpr hu (uvRhs M n c)
  exact ⟨d,hd,fun e he=>Matrix.mulVec_injective_iff_isUnit.mpr hu (he.trans hd.symm)⟩

/-- Math Workspace anchor: h-da0f0e11ae58ef5c
任意有限索引类型、位置 c_i 与严格正质量 τ_i，真实新增测度是 μ+∑τ_iδ_{c_i}。G_ij=K_{n−1}(c_i,c_j)，W⁻¹+G 的真实二次型正定、矩阵可逆，精确线性方程唯一解 d，并且新首一正交多项式等于 P_n−∑d_iK_{n−1}(·,c_i)。 -/
theorem uv_multi_update (M : UvMeasure) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : 0<n) (c τ d : ι→ℝ) (hτ : ∀ i,0<τ i)
    (hd : uvSystem M (n-1) c τ *ᵥ d=uvRhs M n c) :
    uvP (uvAug M c τ) n=uvP M n-uvCorrection M (n-1) c d := by
  symm
  have hdeg := uv_correct_monic_degree M n hn (uvCorrection M (n-1) c d)
    ((uv_correction_degree M (n-1) c d).trans_lt (by omega))
  apply uv_monic_unique _ _ _ hdeg.2 hdeg.1
  intro q hq
  rw [uv_aug_inner _ _ _ (fun i=>(hτ i).le),uv_inner_sub,uv_P_orthogonal_low M n q hq,uv_correction_inner M (n-1) c d q (by omega),zero_sub]
  have he : ∀ i, (uvP M n-uvCorrection M (n-1) c d).eval (c i)=(τ i)⁻¹*d i := by
    intro i
    have h := congrFun hd i
    rw [uv_system_mul] at h
    simp only [uvRhs] at h
    rw [eval_sub]
    linarith
  simp_rw [he,←mul_assoc,mul_inv_cancel₀ (hτ _).ne',one_mul]
  abel

def uvHard (M : UvMeasure) (n : ℕ) (c : ℝ) : ℝ[X] :=
  uvP M n-C ((uvP M n).eval c/(uvK M (n-1) c).eval c)*uvK M (n-1) c

theorem uv_hard_properties (M : UvMeasure) (n : ℕ) (hn : 0<n) (c : ℝ) :
    (uvHard M n c).natDegree=n ∧ (uvHard M n c).Monic ∧ (uvHard M n c).eval c=0 := by
  have hd:=uv_correct_monic_degree M n hn (C ((uvP M n).eval c/(uvK M (n-1) c).eval c)*uvK M (n-1) c)
    ((natDegree_C_mul_le _ _).trans_lt ((uv_K_degree M (n-1) c).trans_lt (by omega)))
  refine ⟨hd.1,hd.2,?_⟩
  simp only [uvHard,eval_sub,eval_mul,eval_C]
  rw [div_mul_cancel₀ _ (uv_K_diag_pos M (n-1) c).ne',sub_self]

theorem uv_hard_unique_min (M : UvMeasure) (n : ℕ) (hn : 0<n) (c : ℝ) (p : ℝ[X])
    (hp : p.Monic) (hdeg : p.natDegree=n) (hc : p.eval c=0) :
    uvEnergy M (uvHard M n c)≤uvEnergy M p ∧
    (uvEnergy M p=uvEnergy M (uvHard M n c)↔p=uvHard M n c) := by
  let r:=p-uvHard M n c
  have hh:=uv_hard_properties M n hn c
  have htop : p.coeff n=1 := by simpa only [←coeff_natDegree,hdeg] using hp.leadingCoeff
  have htop' : (uvHard M n c).coeff n=1 := by simpa only [←coeff_natDegree,hh.1] using hh.2.1.leadingCoeff
  have hrd : r.natDegree<n := by
    have he : r.natDegree≤n-1 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      change (p-uvHard M n c).coeff k=0
      rw [coeff_sub]
      rcases eq_or_lt_of_le (show n≤k by omega) with rfl|h
      · rw [htop,htop',sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt h),coeff_eq_zero_of_natDegree_lt (hh.1.trans_lt h),sub_self]
    omega
  have hr0 : r.eval c=0 := by simp [r,hc,hh.2.2]
  have hin : uvInner M (uvHard M n c) r=0 := by
    rw [uvHard,uv_inner_sub,uv_P_orthogonal_low M n r hrd,uv_inner_C,uv_inner_comm M _ r,
      uv_K_reproduces M (n-1) c r (by omega),hr0,mul_zero,sub_self]
  have he : uvEnergy M p=uvEnergy M (uvHard M n c)+uvEnergy M r := by
    have hp' : p=uvHard M n c+r := by dsimp [r]; abel
    conv_lhs => rw [hp',uv_energy_add,hin,mul_zero,add_zero]
  refine ⟨by linarith [uv_energy_nonneg M r],?_⟩
  constructor
  · intro h
    have h0 : uvEnergy M r=0 := by linarith
    exact sub_eq_zero.mp ((uv_energy_zero_iff M r).mp h0)
  · intro h; rw [h]

theorem uv_param_limit (M : UvMeasure) (n : ℕ) (c : ℝ) :
    Tendsto (fun τ : ℝ=>τ*(uvP M n).eval c/(1+τ*(uvK M (n-1) c).eval c)) atTop
      (𝓝 ((uvP M n).eval c/(uvK M (n-1) c).eval c)) := by
  let v:=(uvP M n).eval c
  let k:=(uvK M (n-1) c).eval c
  have hk : k≠0 := (uv_K_diag_pos M (n-1) c).ne'
  have h := tendsto_const_nhds (x:=v) |>.div ((tendsto_inv_atTop_zero (𝕜:=ℝ)).add tendsto_const_nhds) (by simpa using hk : (0:ℝ)+k≠0)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with τ hτ
  change v/(τ⁻¹+k)=τ*v/(1+τ*k)
  have hD : 1+τ*k≠0 := (uv_denom_pos M (n-1) c τ hτ.le).ne'
  have hD' : τ⁻¹+k≠0 := (add_pos (inv_pos.mpr hτ) (uv_K_diag_pos M (n-1) c)).ne'
  field_simp [hτ.ne',hD,hD']

/-- Math Workspace anchor: h-70bea89ec0023ead
任意 n≥1、任意 c，τ→∞ 时真实新首一多项式逐系数趋于 P∞=P_n−P_n(c)K_{n−1}(·,c)/K_{n−1}(c,c)；P∞ 首一次数 n 且在 c 取零，且在所有这样多项式中旧能量唯一最小。 -/
theorem uv_hard_coeff_limit (M : UvMeasure) (n : ℕ) (hn : 0<n) (c : ℝ) (j : ℕ) :
    Tendsto (fun τ : ℝ=>(uvP (uvAdd M c τ) n).coeff j) atTop (𝓝 ((uvHard M n c).coeff j)) := by
  have h := tendsto_const_nhds (x:=(uvP M n).coeff j) |>.sub
    ((uv_param_limit M n c).mul (tendsto_const_nhds (x:=(uvK M (n-1) c).coeff j)))
  simp only [uvHard,coeff_sub,coeff_C_mul]
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with τ hτ
  rw [uv_poly_update M n hn c τ hτ.le,uvUpdatedP,coeff_sub,coeff_C_mul]

def uvUniform : UvMeasure where
  μ := (1/2:ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (-1) 1)
  finite := Measure.smul_finite _ (by norm_num)
  bounded_support := by
    refine ⟨-1,1,?_⟩
    have h := Measure.smul_absolutelyContinuous (c:=(1/2:ℝ≥0∞))
      (μ:=(volume : Measure ℝ).restrict (Icc (-1) 1))
    exact h.support_mono.trans ((Measure.support_restrict_subset (μ:=(volume : Measure ℝ)) (s:=Icc (-1) 1)).trans
      (by rw [isClosed_Icc.closure_eq]; exact inter_subset_left))
  infinite_support := by
    apply (Set.Ioo_infinite (show (-1:ℝ)<1 by norm_num)).mono
    apply Subset.trans _ (Measure.absolutelyContinuous_smul (μ:=(volume : Measure ℝ).restrict (Icc (-1) 1)) (c:=(1/2:ℝ≥0∞)) (by norm_num)).support_mono
    have h := Measure.interior_inter_support (μ:=(volume : Measure ℝ)) (s:=Icc (-1) 1)
    rwa [interior_Icc,Measure.support_eq_univ,inter_univ] at h

theorem uv_uniform_inner (p q : ℝ[X]) : uvInner uvUniform p q=legInner p q/2 := by
  unfold uvInner legInner
  change (∫ x,p.eval x*q.eval x ∂((1/2:ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (-1) 1)))=_
  rw [integral_smul_measure,ENNReal.toReal_div,ENNReal.toReal_one,show ENNReal.toReal (2:ℝ≥0∞)=2 by norm_num,smul_eq_mul,
    intervalIntegral.integral_of_le (show (-1:ℝ)≤1 by norm_num),integral_Icc_eq_integral_Ioc]
  ring

theorem uv_uniform_mass : uvUniform.μ Set.univ=1 := by
  change ((1/2:ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (-1) 1)) Set.univ=1
  rw [Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem uv_uniform_P (n : ℕ) : uvP uvUniform n=C (legL n)⁻¹*legP n := by
  symm
  apply uv_monic_unique uvUniform n
  · rw [Monic,leadingCoeff_mul,leadingCoeff_C,leg_P_leading,inv_mul_cancel₀ (leg_L_pos n).ne']
  · rw [natDegree_C_mul (inv_ne_zero (leg_L_pos n).ne'),leg_P_degree]
  · intro q hq
    rw [uv_uniform_inner,leg_inner_C,leg_orthogonal_low n q hq,mul_zero,zero_div]

theorem uv_uniform_H (n : ℕ) : uvH uvUniform n=1/((2*(n:ℝ)+1)*(legL n)^2) := by
  unfold uvH uvEnergy
  rw [uv_uniform_P,uv_uniform_inner,leg_inner_C,leg_inner_comm (legP n),leg_inner_C]
  change (legL n)⁻¹*((legL n)⁻¹*legEnergy (legP n))/2=_
  rw [leg_norm]
  have h : (2*(n:ℝ)+1)≠0 := by positivity
  field_simp [(leg_L_pos n).ne',h]

theorem uv_uniform_P1 : uvP uvUniform 1=X := by
  rw [uv_uniform_P,leg_P1]; norm_num [legL,Nat.factorial]

theorem uv_uniform_P2 : uvP uvUniform 2=X^2-C (1/3) := by
  apply Polynomial.funext
  intro x
  rw [uv_uniform_P,eval_mul,eval_C,leg_P2_eval]
  norm_num [legL,Nat.factorial]
  ring

theorem uv_uniform_H0 : uvH uvUniform 0=1 := by norm_num [uv_uniform_H,legL,Nat.factorial]
theorem uv_uniform_H1 : uvH uvUniform 1=1/3 := by norm_num [uv_uniform_H,legL,Nat.factorial]

theorem uv_uniform_K0 (y : ℝ) : uvK uvUniform 0 y=1 := by simp [uvK,uv_P0,uv_uniform_H0]

theorem uv_uniform_K1 (y : ℝ) : uvK uvUniform 1 y=1+C (3*y)*X := by
  simp [uvK,Finset.sum_range_succ,uv_P0,uv_uniform_P1,uv_uniform_H0,uv_uniform_H1,div_eq_mul_inv,mul_comm]

theorem uv_uniform_K1_eval (x y : ℝ) : (uvK uvUniform 1 y).eval x=1+3*x*y := by
  simp [uv_uniform_K1]; ring

/-- Math Workspace anchor: h-61c60df00b30248c
[-1,1] 上真实均匀概率测度（质量1，Lebesgue 限制再乘1/2），P₁=x、K₀=1；加 τδ₁ 后为 x−τ/(1+τ)，根小于1且 τ→∞ 极限为1。 -/
theorem uv_uniform_mean_shift (τ : ℝ) (hτ : 0≤τ) :
    uvP (uvAdd uvUniform 1 τ) 1=X-C (τ/(1+τ)) := by
  rw [uv_poly_update _ 1 (by decide) _ _ hτ,uvUpdatedP,uv_uniform_P1]
  simp [uv_uniform_K0]

theorem uv_uniform_root_shift (τ : ℝ) (hτ : 0≤τ) :
    (uvP (uvAdd uvUniform 1 τ) 1).eval (τ/(1+τ))=0 ∧ τ/(1+τ)<1 := by
  rw [uv_uniform_mean_shift τ hτ]
  simp only [eval_sub,eval_X,eval_C,sub_self,true_and]
  apply (div_lt_iff₀ (by linarith : 0<1+τ)).mpr
  linarith

theorem uv_uniform_mean_limit :
    Tendsto (fun τ:ℝ=>τ/(1+τ)) atTop (𝓝 1) := by
  simpa [uv_uniform_P1,uv_uniform_K0] using uv_param_limit uvUniform 1 1

theorem uv_uniform_inner_X_one : uvInner uvUniform X 1=0 := by
  rw [uv_uniform_inner]
  have h:=leg_orthogonal_low 1 (1:ℝ[X]) (by simp)
  rw [leg_P1] at h
  rw [h,zero_div]

theorem uv_uniform_inner_one_one : uvInner uvUniform 1 1=1 := by
  simpa [uvH,uvEnergy,uv_P0] using uv_uniform_H0

theorem uv_uniform_inner_X_X : uvInner uvUniform X X=1/3 := by
  simpa [uvH,uvEnergy,uv_uniform_P1] using uv_uniform_H1

theorem uv_uniform_inner_X2_one : uvInner uvUniform (X^2) 1=1/3 := by
  have h:=uv_P_orthogonal_low uvUniform 2 (1:ℝ[X]) (by simp)
  rw [uv_uniform_P2,uv_inner_sub,show (C (1/3):ℝ[X])=C (1/3)*1 by simp,uv_inner_C,uv_uniform_inner_one_one] at h
  linarith

/-- Math Workspace anchor: h-7dbad7c71dda4594
均匀概率测度加 δ₁，新 P₁=x−1/2、新平方范数5/6；旧积分 −1/2、新点值1/2，新积分0；旧平方积分1/3+1/4、新平方积分5/6。 -/
theorem uv_exercise_one (q : ℝ[X]) (hq : q=X-C (1/2)) :
    uvP (uvAdd uvUniform 1 1) 1=q ∧ uvH (uvAdd uvUniform 1 1) 1=5/6 ∧
    uvInner uvUniform q 1= -1/2 ∧ q.eval 1=1/2 ∧
    uvInner (uvAdd uvUniform 1 1) q 1=0 ∧ uvEnergy uvUniform q=1/3+1/4 ∧
    uvEnergy (uvAdd uvUniform 1 1) q=5/6 := by
  subst q
  have hP := uv_uniform_mean_shift 1 (by norm_num)
  have hH := uv_norm_update uvUniform 1 (by decide) 1 1 (by norm_num)
  rw [uv_uniform_H1,uv_uniform_P1] at hH
  norm_num [uv_uniform_K0] at hP hH
  have hq : uvInner uvUniform (X-C (1/2)) 1= -1/2 := by
    rw [uv_inner_sub,uv_uniform_inner_X_one,show (C (1/2):ℝ[X])=C (1/2)*1 by simp,uv_inner_C,uv_uniform_inner_one_one]
    norm_num
  have he : uvEnergy uvUniform (X-C (1/2))=1/3+1/4 := by
    rw [show (X-C (1/2):ℝ[X])=X+C (-1/2)*1 by apply Polynomial.funext; intro x; simp; ring,uv_energy_add,
      uv_inner_comm uvUniform X,uv_inner_C,uv_inner_comm uvUniform 1 X,uv_uniform_inner_X_one,uv_energy_C]
    change uvInner uvUniform X X+2*((-1/2)*0)+(-1/2)^2*uvInner uvUniform 1 1=_
    rw [uv_uniform_inner_X_X,uv_uniform_inner_one_one]
    norm_num
  refine ⟨hP,hH,hq,by norm_num,?_,he,?_⟩
  · rw [uv_add_inner _ _ _ (by norm_num),hq]
    norm_num
  · unfold uvEnergy at *
    rw [uv_add_inner _ _ _ (by norm_num),he]
    norm_num

/-- Math Workspace anchor: h-a406eca3c8a8c0db
均匀概率加半单位 δ₁，真实 K₁^τ(1,1)=4/3、K₁^τ(0,0)=5/6；在1取一的最优者仍(1+3x)/4，最小能量3/4，在0取一则6/5。 -/
theorem uv_exercise_two :
    (uvK (uvAdd uvUniform 1 (1/2)) 1 1).eval 1=4/3 ∧
    (uvK (uvAdd uvUniform 1 (1/2)) 1 0).eval 0=5/6 ∧
    uvMinimizer (uvAdd uvUniform 1 (1/2)) 1 1=C (1/4)*(1+C 3*X) ∧
    uvMinimum (uvAdd uvUniform 1 (1/2)) 1 1=3/4 ∧
    uvMinimum (uvAdd uvUniform 1 (1/2)) 1 0=6/5 := by
  have h1 : (uvK (uvAdd uvUniform 1 (1/2)) 1 1).eval 1=4/3 := by
    rw [uv_kernel_column _ _ _ _ _ (by norm_num),uv_uniform_K1_eval]; norm_num
  have h0 : (uvK (uvAdd uvUniform 1 (1/2)) 1 0).eval 0=5/6 := by
    rw [uv_kernel_update_eval _ _ _ _ _ _ (by norm_num)]
    norm_num [uv_uniform_K1_eval]
  refine ⟨h1,h0,?_,?_,?_⟩
  · rw [uv_minimizer_update _ _ _ _ (by norm_num),uvMinimizer,uvMinimum,uv_uniform_K1_eval,uv_uniform_K1]
    norm_num
  · unfold uvMinimum; rw [h1]; norm_num
  · unfold uvMinimum; rw [h0]; norm_num

/-- Math Workspace anchor: h-91e1bd42b1b8b8cf
任意 n≥1、P_n(c)=0 且 τ>0，真实首一正交多项式及平方范数不变；均匀概率 P₁=x，在0增加质量后 K₁(0,0) 从1变成1/(1+τ)且严格不同。 -/
theorem uv_exercise_three (τ : ℝ) (hτ : 0<τ) :
    uvP (uvAdd uvUniform 0 τ) 1=X ∧ uvH (uvAdd uvUniform 0 τ) 1=1/3 ∧
    (uvK uvUniform 1 0).eval 0=1 ∧ (uvK (uvAdd uvUniform 0 τ) 1 0).eval 0=1/(1+τ) ∧
      (uvK (uvAdd uvUniform 0 τ) 1 0).eval 0≠(uvK uvUniform 1 0).eval 0 := by
  have hroot := uv_root_unchanged uvUniform 1 (by decide) 0 τ hτ.le (by simp [uv_uniform_P1])
  rw [uv_uniform_P1,uv_uniform_H1] at hroot
  have hk : (uvK uvUniform 1 0).eval 0=1 := by simp [uv_uniform_K1_eval]
  have hnew : (uvK (uvAdd uvUniform 0 τ) 1 0).eval 0=1/(1+τ) := by
    rw [uv_kernel_column _ _ _ _ _ hτ.le,hk]; ring_nf
  refine ⟨hroot.1,hroot.2,hk,hnew,?_⟩
  rw [hnew,hk]
  intro h
  have he := (div_eq_iff (show 1+τ≠0 by positivity)).mp h
  linarith

def uvTwoPoints : Fin 2→ℝ := ![-1,1]
def uvTwoWeights : Fin 2→ℝ := fun _=>1
def uvTwoCoeffs : Fin 2→ℝ := fun _=>2/9

theorem uv_two_matrix :
    uvSystem uvUniform 1 uvTwoPoints uvTwoWeights=!![5,-2;-2,5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [uvSystem,uvGram,uvTwoPoints,uvTwoWeights,uv_uniform_K1_eval,Matrix.diagonal_apply]

theorem uv_two_rhs : uvRhs uvUniform 2 uvTwoPoints=fun _=>2/3 := by
  ext i; fin_cases i <;> norm_num [uvRhs,uvTwoPoints,uv_uniform_P2]

theorem uv_two_coeffs_solve :
    uvSystem uvUniform 1 uvTwoPoints uvTwoWeights *ᵥ uvTwoCoeffs=uvRhs uvUniform 2 uvTwoPoints := by
  rw [uv_two_matrix,uv_two_rhs]
  ext i; fin_cases i <;> norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_two,uvTwoCoeffs]

theorem uv_two_correction : uvCorrection uvUniform 1 uvTwoPoints uvTwoCoeffs=C (4/9) := by
  apply Polynomial.funext; intro x
  rw [uv_correction_eval,Fin.sum_univ_two]
  simp [uv_uniform_K1_eval,uvTwoCoeffs,uvTwoPoints]
  ring

/-- Math Workspace anchor: h-2291946d844019b4
均匀概率同时加左右单位点质量：实际系统矩阵 [[5,−2],[−2,5]]、右侧(2/3,2/3)，唯一解(2/9,2/9)。新首一二次多项式 x²−7/9，同时直接检验与常数和 x 的真正正交。 -/
theorem uv_two_poly :
    uvP (uvAug uvUniform uvTwoPoints uvTwoWeights) 2=X^2-C (7/9) := by
  have h := uv_multi_update uvUniform 2 (by decide) uvTwoPoints uvTwoWeights uvTwoCoeffs
    (fun _=>by norm_num [uvTwoWeights]) (by simpa using uv_two_coeffs_solve)
  rw [h,uv_uniform_P2,uv_two_correction]
  apply Polynomial.funext; intro x
  simp; ring

theorem uv_two_direct_one :
    uvInner uvUniform (X^2-C (7/9)) 1= -4/9 ∧
    (X^2-C (7/9):ℝ[X]).eval (-1)=2/9 ∧ (X^2-C (7/9):ℝ[X]).eval 1=2/9 ∧
    uvInner (uvAug uvUniform uvTwoPoints uvTwoWeights) (X^2-C (7/9)) 1=0 := by
  have h : uvInner uvUniform (X^2-C (7/9)) 1= -4/9 := by
    rw [uv_inner_sub,uv_uniform_inner_X2_one,show (C (7/9):ℝ[X])=C (7/9)*1 by simp,uv_inner_C,uv_uniform_inner_one_one]
    norm_num
  refine ⟨h,by norm_num,by norm_num,?_⟩
  rw [uv_aug_inner _ _ _ (fun _=>by norm_num [uvTwoWeights]),h,Fin.sum_univ_two]
  norm_num [uvTwoWeights,uvTwoPoints]

theorem uv_two_direct_X :
    uvInner (uvAug uvUniform uvTwoPoints uvTwoWeights) (X^2-C (7/9)) X=0 := by
  -- directly verify the old odd contribution, and opposite new contributions
  rw [uv_aug_inner _ _ _ (fun _=>by norm_num [uvTwoWeights]),
    uv_inner_sub,show (C (7/9):ℝ[X])=C (7/9)*1 by simp,uv_inner_C,uv_inner_comm uvUniform 1 X,
    uv_uniform_inner_X_one,Fin.sum_univ_two]
  have h : uvInner uvUniform (X^2) X=0 := by
    rw [uv_uniform_inner]
    unfold legInner
    simp only [eval_pow,eval_X,←pow_succ]
    rw [integral_pow]
    norm_num
  rw [h]
  norm_num [uvTwoPoints,uvTwoWeights]

theorem uv_measure_ext (M N : UvMeasure) (h : M.μ=N.μ) : M=N := by
  cases M; cases N; cases h; rfl

theorem uv_two_sequential (M : UvMeasure) (c₁ c₂ τ₁ τ₂ : ℝ) :
    uvAug M (![c₁,c₂]:Fin 2→ℝ) (![τ₁,τ₂]:Fin 2→ℝ)=uvAdd (uvAdd M c₁ τ₁) c₂ τ₂ := by
  apply uv_measure_ext
  rw [uv_add_measure,uv_add_measure]
  change M.μ+∑ i : Fin 2,uvAtom (![c₁,c₂] i) (![τ₁,τ₂] i)=_
  rw [Fin.sum_univ_two]
  simp [add_assoc]

/-- Math Workspace anchor: h-f9ab5096bdd7893b
任意两个点的实际新增测度等于逐点新增测度；第二次必须基于第一次实际更新后的核。原均匀概率两点例中，将两个旧核单独修正直接相加与真实二点同时更新所得多项式不同。 -/
theorem uv_two_sequential_update (M : UvMeasure) (n : ℕ) (hn : 0<n) (c₁ c₂ τ₁ τ₂ : ℝ)
    (hτ₂ : 0≤τ₂) :
    uvP (uvAug M (![c₁,c₂]:Fin 2→ℝ) (![τ₁,τ₂]:Fin 2→ℝ)) n=
      uvUpdatedP (uvAdd M c₁ τ₁) n c₂ τ₂ := by
  rw [uv_two_sequential,uv_poly_update _ _ hn _ _ hτ₂]

theorem uv_two_naive_nonadditivity :
    uvP (uvAug uvUniform uvTwoPoints uvTwoWeights) 2≠
      uvUpdatedP uvUniform 2 (-1) 1+uvUpdatedP uvUniform 2 1 1-uvP uvUniform 2 := by
  intro h
  have he:=congrArg (Polynomial.eval (0:ℝ)) h
  rw [uv_two_poly] at he
  simp [uvUpdatedP,uv_uniform_P2,uv_uniform_K1_eval] at he
  norm_num at he

end
end MathLibrary.ApproximationTheory
