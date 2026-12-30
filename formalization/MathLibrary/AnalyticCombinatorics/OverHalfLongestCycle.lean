import MathLibrary.AnalyticCombinatorics.ShortCycleRecurrence
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv Filter
open scoped Classical Topology
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Actual incidence pairs of a permutation and a label belonging to an
orbit of specified length. Both counting orders are genuine finite sets. Math Workspace anchor: h-7a4f030f1329dc50 -/
def longCycle_incidenceEquiv (l : ℕ) :
    (Σ a : α,ReadCycleFiber a l) ≃ Σ σ : Perm α,{a : α//readCycleLength σ a=l} where
  toFun d:=⟨d.2.val,⟨d.1,d.2.prop⟩⟩
  invFun d:=⟨d.2.val,⟨d.1,d.2.prop⟩⟩
  left_inv:=by rintro ⟨a,σ⟩; rfl
  right_inv:=by rintro ⟨σ,a⟩; rfl

/-- Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem longCycle_incidence_card (n l : ℕ) (hl : 0<l) (hm : l≤n) :
    l*(∑ σ : Perm (Fin n),(fullCycleType σ).count l)=n.factorial := by
  have h := Fintype.card_congr (longCycle_incidenceEquiv (α:=Fin n) l)
  rw [Fintype.card_sigma,Fintype.card_sigma] at h
  have hr (a : Fin n) : Fintype.card (ReadCycleFiber a l)=(n-1).factorial := by
    simpa only [Fintype.card_fin] using readCycleFiber_card a l hl (by simpa using hm)
  simp_rw [hr,sizeBiased_actualLabel_card] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin] at h
  rw [←mul_sum] at h
  change n*(n-1).factorial=l*(∑ σ : Perm (Fin n),(fullCycleType σ).count l) at h
  have hn : n≠0 := by omega
  rw [←Nat.mul_factorial_pred hn]
  exact h.symm

/-- The uniform permutation expectation of the actual number of length-l
cycles is 1/l, derived by the source's actual label double counting. Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem longCycle_count_expectation (n l : ℕ) (hl : 0<l) (hm : l≤n) :
    (∑ σ : Perm (Fin n),((fullCycleType σ).count l:ℝ))/(n.factorial:ℝ)=1/(l:ℝ) := by
  have h := congrArg (fun k : ℕ=>(k:ℝ)) (longCycle_incidence_card n l hl hm)
  push_cast at h
  have hn : (n.factorial:ℝ)≠0 := by positivity
  have hl' : (l:ℝ)≠0 := by exact_mod_cast hl.ne'
  apply (div_eq_div_iff hn hl').mpr
  simpa only [mul_comm,mul_one,one_mul] using h

/-- Actual number of cycles longer than the cutoff, including the true
positive length multiset, not a fictitious independent family. Math Workspace anchor: h-7a4f030f1329dc50 -/
def longCycleCount (σ : Perm α) (m : ℕ) : ℕ :=
  ((fullCycleType σ).filter (fun l=>m<l)).card

/-- Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem longCycleCount_le_one (σ : Perm α) (m : ℕ) (hm : Fintype.card α≤2*m) :
    longCycleCount σ m≤1 := by
  let t:Multiset ℕ := (fullCycleType σ).filter (fun l=>m<l)
  have h : ∀ l∈t,m+1≤l := fun l hl=>Nat.succ_le_of_lt (Multiset.mem_filter.mp hl).2
  have hsum := Multiset.card_nsmul_le_sum h
  rw [nsmul_eq_mul] at hsum
  change t.card*(m+1)≤t.sum at hsum
  have he := congrArg Multiset.sum (Multiset.filter_add_not (fun l=>m<l) (fullCycleType σ))
  rw [Multiset.sum_add,fullCycleType_sum] at he
  change t.sum+((fullCycleType σ).filter (fun l=>¬ m<l)).sum=Fintype.card α at he
  have ht : t.sum≤Fintype.card α := by omega
  unfold longCycleCount
  change t.card≤1
  by_contra! hc
  have hmul := Nat.mul_le_mul_right (m+1) (show 2≤t.card by omega)
  omega

/-- Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem longCycleCount_zero_iff (σ : Perm α) (m : ℕ) :
    longCycleCount σ m=0 ↔ shortCycleCondition σ m := by
  rw [longCycleCount,Multiset.card_eq_zero,shortCycle_condition_iff_fullType]
  constructor
  · intro h l hl
    by_contra! hn
    have hh : l∈(fullCycleType σ).filter (fun l=>m<l) := Multiset.mem_filter.mpr ⟨hl,hn⟩
    rw [h] at hh
    exact Multiset.notMem_zero _ hh
  · intro h
    apply Multiset.eq_zero_of_forall_notMem
    intro l hl
    exact (not_lt_of_ge (h l (Multiset.mem_filter.mp hl).1)) (Multiset.mem_filter.mp hl).2

/-- Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem longCycleCount_indicator (σ : Perm α) (m : ℕ) (hm : Fintype.card α≤2*m) :
    longCycleCount σ m=if shortCycleCondition σ m then 0 else 1 := by
  by_cases h : shortCycleCondition σ m
  · simp [h,(longCycleCount_zero_iff σ m).mpr h]
  · have hp : longCycleCount σ m≠0 := fun hz=>h ((longCycleCount_zero_iff σ m).mp hz)
    have hle:=longCycleCount_le_one σ m hm
    simp only [if_neg h]
    omega

/-- Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem longCycle_type_length_le (σ : Perm α) (l : ℕ) (hl : l∈fullCycleType σ) :
    l≤Fintype.card α := by
  have hp : 0<l*(fullCycleType σ).count l :=
    Nat.mul_pos (fullCycleType_positive σ hl) (Multiset.count_pos.mpr hl)
  rw [←sizeBiased_actualLabel_card σ l] at hp
  obtain ⟨⟨a,ha⟩⟩:=Fintype.card_pos_iff.mp hp
  rw [←ha]
  exact readCycleLength_le σ a

/-- Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem longCycleCount_eq_sum (σ : Perm (Fin n)) (m : ℕ) :
    longCycleCount σ m=∑ l∈Icc (m+1) n,(fullCycleType σ).count l := by
  let t : Multiset ℕ := (fullCycleType σ).filter (fun l=>m<l)
  have h : ∀ l∈t,l∈Icc (m+1) n := by
    intro l hl
    obtain ⟨h₁,h₂⟩:=Multiset.mem_filter.mp hl
    exact mem_Icc.mpr ⟨h₂,by simpa using longCycle_type_length_le σ l h₁⟩
  have he := (Multiset.sum_count_eq_card (s:=Icc (m+1) n) h).symm
  unfold longCycleCount
  change t.card=_
  rw [he]
  apply sum_congr rfl
  intro l hl
  exact Multiset.count_filter_of_pos (mem_Icc.mp hl).1

/-- Since there is at most one over-half cycle, the actual complement
event cardinality is exactly the total number of such cycles. Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem longCycleCount_sum_event (n m : ℕ) (hm : n≤2*m) :
    (∑ σ : Perm (Fin n),longCycleCount σ m)=Fintype.card {σ : Perm (Fin n)//¬shortCycleCondition σ m} := by
  have h (σ : Perm (Fin n)) : longCycleCount σ m=if ¬shortCycleCondition σ m then 1 else 0 := by
    rw [longCycleCount_indicator σ m (by simpa using hm)]
    by_cases hs : shortCycleCondition σ m <;> simp [hs]
  simp_rw [h]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  symm
  exact Fintype.card_of_subtype _ (fun _=>by simp)

/-- Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem longCycleCount_mean (n m : ℕ) :
    (∑ σ : Perm (Fin n),(longCycleCount σ m:ℝ))/(n.factorial:ℝ)=
      ∑ l∈Icc (m+1) n,1/(l:ℝ) := by
  simp_rw [longCycleCount_eq_sum,Nat.cast_sum]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro l hl
  exact longCycle_count_expectation n l (by have h:=(mem_Icc.mp hl).1; omega) (mem_Icc.mp hl).2

/-- Exact longest-cycle probability for every over-half cutoff. Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem overHalf_longestCycle_probability (n m : ℕ) (hm : n≤2*m) :
    shortCycleProbability n m=1-∑ l∈Icc (m+1) n,1/(l:ℝ) := by
  rw [shortCycleProbability_eq_count,←longCycleCount_mean,←Nat.cast_sum,longCycleCount_sum_event n m hm,
    Fintype.card_subtype_compl,Fintype.card_perm,Fintype.card_fin]
  have hs : shortCycleCount n m≤n.factorial := by
    have h := Fintype.card_le_of_injective (Subtype.val : ShortCyclePerm (Fin n) m→Perm (Fin n))
      Subtype.val_injective
    rw [Fintype.card_perm,Fintype.card_fin] at h
    exact h
  rw [Nat.cast_sub (show Fintype.card {σ : Perm (Fin n)//shortCycleCondition σ m}≤n.factorial from hs)]
  change (shortCycleCount n m:ℝ)/(n.factorial:ℝ)=1-((n.factorial:ℝ)-(shortCycleCount n m:ℝ))/(n.factorial:ℝ)
  field_simp [show (n.factorial:ℝ)≠0 by positivity]
  ring

/-- Exact harmonic tail identity, so the moving-cutoff limit can reuse
Mathlib's independently established Euler-Mascheroni convergence rather
than redevelop its harmonic asymptotics. Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem overHalf_harmonic_range (n : ℕ) :
    (∑ l∈range (n+1),1/(l:ℝ))=(harmonic n:ℝ) := by
  rw [sum_range_succ']
  simp [harmonic,Rat.cast_sum,Rat.cast_inv,one_div]

/-- Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem overHalf_harmonic_tail (m n : ℕ) (hm : m≤n) :
    (∑ l∈Icc (m+1) n,1/(l:ℝ))=(harmonic n:ℝ)-(harmonic m:ℝ) := by
  rw [←Ico_add_one_right_eq_Icc]
  have h := sum_range_add_sum_Ico (fun l : ℕ=>1/(l:ℝ)) (Nat.succ_le_succ hm)
  rw [overHalf_harmonic_range,overHalf_harmonic_range] at h
  exact eq_sub_of_add_eq' h

/-- Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem overHalf_cutoff_atTop (m : ℕ→ℕ) (hm : ∀ᶠ n in atTop,n≤2*m n) :
    Tendsto m atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [hm,eventually_ge_atTop (2*N)] with n hn hj
  omega

/-- The exact moving harmonic tail converges for all source-admissible
cutoffs with m/n tending to any x in [1/2,1]. Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem overHalf_harmonic_tail_limit (m : ℕ→ℕ) (x : ℝ) (hx : 1/2≤x) (_hx' : x≤1)
    (hm : ∀ᶠ n in atTop,n≤2*m n ∧ m n≤n)
    (hRatio : Tendsto (fun n : ℕ=>(m n:ℝ)/n) atTop (𝓝 x)) :
    Tendsto (fun n=>∑ l∈Icc (m n+1) n,1/(l:ℝ)) atTop (𝓝 (-Real.log x)) := by
  have hmAt := overHalf_cutoff_atTop m (hm.mono fun _ h=>h.1)
  have hA := Real.tendsto_harmonic_sub_log
  have hB := Real.tendsto_harmonic_sub_log.comp hmAt
  have hAB : Tendsto (fun n : ℕ=>((harmonic n:ℝ)-Real.log n)-
      ((harmonic (m n):ℝ)-Real.log (m n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self] using hA.sub hB
  have hx0 : 0<x := by linarith
  have hlog := (Real.continuousAt_log hx0.ne').tendsto.comp hRatio
  have ht := hAB.sub hlog
  simp only [zero_sub,Function.comp_def] at ht
  refine ht.congr' ?_
  filter_upwards [hm,eventually_gt_atTop (0:ℕ)] with n hmn hn
  have hm0 : 0<m n := by omega
  rw [overHalf_harmonic_tail (m n) n hmn.2,
    Real.log_div (by exact_mod_cast hm0.ne') (by exact_mod_cast hn.ne')]
  ring

/-- Full original limiting longest-cycle law on the source's half-to-one
interval, with the true finite longest-cycle event. Math Workspace anchor: h-7a4f030f1329dc50 -/
theorem overHalf_longestCycle_limit (m : ℕ→ℕ) (x : ℝ) (hx : 1/2≤x) (hx' : x≤1)
    (hm : ∀ᶠ n in atTop,n≤2*m n ∧ m n≤n)
    (hRatio : Tendsto (fun n : ℕ=>(m n:ℝ)/n) atTop (𝓝 x)) :
    Tendsto (fun n=>shortCycleProbability n (m n)) atTop (𝓝 (1+Real.log x)) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub
      (overHalf_harmonic_tail_limit m x hx hx' hm hRatio)
  simp only [sub_neg_eq_add] at ht
  refine ht.congr' ?_
  filter_upwards [hm] with n hn
  exact (overHalf_longestCycle_probability n (m n) hn.1).symm

end
end MathLibrary.AnalyticCombinatorics
