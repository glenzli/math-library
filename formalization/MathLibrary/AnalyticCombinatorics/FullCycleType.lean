import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators Equiv

/-- All genuine permutation cycle lengths, including every fixed point.
Mathlib's cycleType itself omits fixed points; its partition includes them. 
Math Workspace anchor: h-73c49dd924593778
-/
def fullCycleType {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : Multiset ℕ :=
  σ.partition.parts

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullCycleType_decomposition {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    fullCycleType σ = σ.cycleType +
      Multiset.replicate (Fintype.card α - σ.cycleType.sum) 1 := by
  rw [fullCycleType,Equiv.Perm.parts_partition,Equiv.Perm.sum_cycleType]

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullCycleType_sum {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (fullCycleType σ).sum = Fintype.card α := σ.partition.parts_sum

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullCycleType_positive {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {j : ℕ} (hj : j ∈ fullCycleType σ) : 0 < j :=
  σ.partition.parts_pos hj

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullCycleType_filter {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (fullCycleType σ).filter (fun j => 2 ≤ j) = σ.cycleType :=
  Equiv.Perm.filter_parts_partition_eq_cycleType

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullCycleType_fixedPoints {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (fullCycleType σ).count 1 = Fintype.card (Function.fixedPoints σ) := by
  rw [fullCycleType_decomposition,Multiset.count_add,Multiset.count_replicate_self,
      Equiv.Perm.card_fixedPoints]
  have h1 : 1 ∉ σ.cycleType := fun h => by
    have h' := Equiv.Perm.two_le_of_mem_cycleType h
    omega
  rw [Multiset.count_eq_zero.mpr h1,zero_add]

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullCycleType_nontrivial_count {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (j : ℕ) (hj : 2 ≤ j) :
    (fullCycleType σ).count j = σ.cycleType.count j := by
  rw [← fullCycleType_filter σ,Multiset.count_filter_of_pos hj]

/-- The actual exponent vector for all cycle-length markers. 
Math Workspace anchor: h-73c49dd924593778
-/
noncomputable def cycleProfile {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : ℕ →₀ ℕ :=
  (fullCycleType σ).toFinsupp

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem cycleProfile_apply {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (j : ℕ) : cycleProfile σ j = (fullCycleType σ).count j := rfl

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem cycleProfile_zero_index {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    cycleProfile σ 0 = 0 := by
  rw [cycleProfile_apply,Multiset.count_eq_zero]
  intro h
  exact (Nat.lt_irrefl 0) (fullCycleType_positive σ h)

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem cycleProfile_fixedPoints {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    cycleProfile σ 1 = Fintype.card (Function.fixedPoints σ) :=
  fullCycleType_fixedPoints σ

/-- Math Workspace anchor: h-73c49dd924593778 -/
noncomputable def cycleProfileWeight (m : ℕ →₀ ℕ) : ℕ :=
  ∑ j ∈ m.support, j * m j

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem cycleProfileWeight_multiset (m : ℕ →₀ ℕ) :
    cycleProfileWeight m = m.toMultiset.sum := by
  rw [Finsupp.sum_toMultiset]
  simp only [cycleProfileWeight,Finsupp.sum,nsmul_eq_mul,mul_comm]
  rfl

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem cycleProfileWeight_actual {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    cycleProfileWeight (cycleProfile σ) = Fintype.card α := by
  rw [cycleProfileWeight_multiset,cycleProfile,Multiset.toFinsupp_toMultiset,fullCycleType_sum]

/-- This elementary change of representation separates the singleton cycles
from the standard Mathlib nontrivial cycleType. 
Math Workspace anchor: h-73c49dd924593778
-/
theorem fullProfile_split (m : Multiset ℕ) (hm : ∀ j ∈ m, 0 < j) :
    m = m.filter (fun j => 2 ≤ j) + Multiset.replicate (m.count 1) 1 := by
  have hf : m.filter (fun j => ¬ 2 ≤ j) = m.filter (fun j => j=1) := by
    apply Multiset.filter_congr
    intro j hj
    have h := hm j hj
    omega
  rw [Multiset.filter_eq'] at hf
  rw [← hf,Multiset.filter_add_not]

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullProfile_split_sum (m : Multiset ℕ) (hm : ∀ j ∈ m, 0 < j) :
    m.sum = (m.filter (fun j => 2 ≤ j)).sum + m.count 1 := by
  conv => lhs; rw [fullProfile_split m hm]
  rw [Multiset.sum_add,Multiset.sum_replicate,nsmul_eq_mul,mul_one]
  rfl

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullProfile_split_prod (m : Multiset ℕ) (hm : ∀ j ∈ m, 0 < j) :
    m.prod = (m.filter (fun j => 2 ≤ j)).prod := by
  conv => lhs; rw [fullProfile_split m hm]
  rw [Multiset.prod_add,Multiset.prod_replicate,one_pow,mul_one]

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullProfile_nontrivial_support (m : Multiset ℕ) (hm : ∀ j ∈ m, 0 < j) :
    (m.filter (fun j => 2 ≤ j)).toFinset = m.toFinset.erase 1 := by
  ext j
  simp only [Multiset.mem_toFinset,Multiset.mem_filter,mem_erase]
  constructor
  · rintro ⟨hj,hj2⟩
    exact ⟨by omega,hj⟩
  · rintro ⟨hj1,hj⟩
    have hpos := hm j hj
    exact ⟨hj,by omega⟩

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullProfile_split_factorials (m : Multiset ℕ) (hm : ∀ j ∈ m, 0 < j) :
    (∏ j ∈ m.toFinset, (m.count j).factorial) =
      (m.count 1).factorial *
        ∏ j ∈ (m.filter (fun j => 2 ≤ j)).toFinset,
          ((m.filter (fun j => 2 ≤ j)).count j).factorial := by
  have hp : (∏ j ∈ (m.filter (fun j => 2 ≤ j)).toFinset,
          ((m.filter (fun j => 2 ≤ j)).count j).factorial) =
      ∏ j ∈ m.toFinset.erase 1, (m.count j).factorial := by
    rw [← fullProfile_nontrivial_support m hm]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Multiset.count_filter_of_pos (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hj)).2]
  rw [hp]
  by_cases h1 : 1 ∈ m.toFinset
  · rw [mul_comm,Finset.prod_erase_mul _ _ h1]
  · rw [Finset.erase_eq_of_notMem h1,Multiset.count_eq_zero.mpr (fun h => h1 (Multiset.mem_toFinset.mpr h)),
      Nat.factorial_zero,one_mul]

/-- Equality of full cycle types is equivalent to equality of the nontrivial
types when the supplied full type has exactly the original label mass. 
Math Workspace anchor: h-73c49dd924593778
-/
theorem fullProfile_eq_iff_cycleType {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (m : Multiset ℕ) (hm : ∀ j ∈ m, 0 < j)
    (hs : m.sum = Fintype.card α) :
    fullCycleType σ = m ↔ σ.cycleType = m.filter (fun j => 2 ≤ j) := by
  constructor
  · intro h
    rw [← h,fullCycleType_filter]
  · intro h
    have hs' := fullProfile_split_sum m hm
    rw [hs] at hs'
    rw [fullCycleType_decomposition,h,show Fintype.card α-(m.filter (fun j => 2 ≤ j)).sum =
      m.count 1 by omega]
    exact (fullProfile_split m hm).symm

/-- Count the true permutation fiber (not a sequence defined by a formula). 
Math Workspace anchor: h-73c49dd924593778
-/
noncomputable def fullCycleTypeCard (n : ℕ) (m : Multiset ℕ) : ℕ :=
  (univ.filter (fun σ : Equiv.Perm (Fin n) => fullCycleType σ = m)).card

/-- Math Workspace anchor: h-73c49dd924593778 -/
noncomputable def fullCycleTypeDenominator (m : Multiset ℕ) : ℕ :=
  ∏ j ∈ m.toFinset, j^(m.count j) * (m.count j).factorial

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullCycleTypeDenominator_pos (m : Multiset ℕ) (hm : ∀ j ∈ m, 0 < j) :
    0 < fullCycleTypeDenominator m := by
  unfold fullCycleTypeDenominator
  exact Finset.prod_pos (fun j hj => Nat.mul_pos
    (Nat.pow_pos (hm j (Multiset.mem_toFinset.mp hj))) (Nat.factorial_pos _))

/-- Mathlib supplies the exact cycleType count for the nontrivial cycles.
The singleton factorial and labels are recovered from the actual full profile,
so the source's formula has no missing fixed-point factor. 
Math Workspace anchor: h-73c49dd924593778
-/
theorem fullCycleType_card_mul (n : ℕ) (m : Multiset ℕ)
    (hm : ∀ j ∈ m, 0 < j) (hs : m.sum=n) :
    fullCycleTypeCard n m * fullCycleTypeDenominator m = n.factorial := by
  let p := m.filter (fun j => 2 ≤ j)
  have hs' : n = p.sum + m.count 1 := by
    rw [← hs]; exact fullProfile_split_sum m hm
  have hp : ∀ j ∈ p, 2 ≤ j := fun j hj => (Multiset.mem_filter.mp hj).2
  have hcard : fullCycleTypeCard n m =
      (univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = p)).card := by
    unfold fullCycleTypeCard
    congr 1
    ext σ
    simp only [mem_filter,mem_univ,true_and]
    exact fullProfile_eq_iff_cycleType σ m hm (by simpa using hs)
  have hd : fullCycleTypeDenominator m =
      (n-p.sum).factorial * p.prod * ∏ j ∈ p.toFinset, (p.count j).factorial := by
    unfold fullCycleTypeDenominator
    rw [Finset.prod_mul_distrib,← Finset.prod_multiset_count,
      fullProfile_split_prod m hm,fullProfile_split_factorials m hm]
    change p.prod * ((m.count 1).factorial * ∏ j ∈ p.toFinset, (p.count j).factorial) = _
    rw [show n-p.sum=m.count 1 by omega]
    ring
  rw [hcard,hd]
  simpa only [Fintype.card_fin,if_pos (show p.sum ≤ n ∧ ∀ j ∈ p,2 ≤ j by exact ⟨by omega,hp⟩)]
    using Equiv.Perm.card_of_cycleType_mul_eq (Fin n) p

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullCycleType_card_exact (n : ℕ) (m : Multiset ℕ)
    (hm : ∀ j ∈ m, 0 < j) (hs : m.sum=n) :
    fullCycleTypeCard n m = n.factorial / fullCycleTypeDenominator m :=
  (Nat.div_eq_of_eq_mul_left (fullCycleTypeDenominator_pos m hm)
    (fullCycleType_card_mul n m hm hs).symm).symm

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullCycleType_card_zero_size (n : ℕ) (m : Multiset ℕ) (hm : m.sum≠n) :
    fullCycleTypeCard n m = 0 := by
  unfold fullCycleTypeCard
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro σ _ hs
  apply hm
  rw [← hs,fullCycleType_sum,Fintype.card_fin]

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullCycleType_card_zero_length (n : ℕ) (m : Multiset ℕ) (hm : 0 ∈ m) :
    fullCycleTypeCard n m = 0 := by
  unfold fullCycleTypeCard
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro σ _ hs
  rw [← hs] at hm
  exact (lt_irrefl 0) (fullCycleType_positive σ hm)

/-- Math Workspace anchor: h-73c49dd924593778 -/
noncomputable def cycleProfileCard (n : ℕ) (m : ℕ →₀ ℕ) : ℕ :=
  (univ.filter (fun σ : Equiv.Perm (Fin n) => cycleProfile σ = m)).card

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem cycleProfileCard_multiset (n : ℕ) (m : ℕ →₀ ℕ) :
    cycleProfileCard n m = fullCycleTypeCard n m.toMultiset := by
  unfold cycleProfileCard fullCycleTypeCard
  congr 1
  ext σ
  simp only [mem_filter,mem_univ,true_and,cycleProfile,Multiset.toFinsupp_eq_iff]

/-- Math Workspace anchor: h-73c49dd924593778 -/
noncomputable def cycleProfileDenominator (m : ℕ →₀ ℕ) : ℕ :=
  ∏ j ∈ m.support, j^(m j) * (m j).factorial

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem cycleProfileDenominator_multiset (m : ℕ →₀ ℕ) :
    cycleProfileDenominator m = fullCycleTypeDenominator m.toMultiset := by
  simp [cycleProfileDenominator,fullCycleTypeDenominator]

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem cycleProfileMultiset_positive (m : ℕ →₀ ℕ) (hm : m 0=0) :
    ∀ j ∈ m.toMultiset, 0 < j := by
  intro j hj
  by_contra h
  have hj0 : j=0 := by omega
  subst j
  have hcount := Multiset.count_pos.mpr hj
  rw [Finsupp.count_toMultiset,hm] at hcount
  omega

/-- Exact version of source Corollary 7.2 for the finitely supported full
cycle multiplicity vector on positive lengths. It is a translation of
Mathlib's standard count, including the omitted singleton part. 
Math Workspace anchor: h-73c49dd924593778
-/
theorem cycleProfile_card_exact (n : ℕ) (m : ℕ →₀ ℕ) (hm : m 0=0) :
    cycleProfileCard n m =
      if cycleProfileWeight m = n then n.factorial / cycleProfileDenominator m else 0 := by
  rw [cycleProfileCard_multiset,cycleProfileWeight_multiset,cycleProfileDenominator_multiset]
  split_ifs with hs
  · exact fullCycleType_card_exact n m.toMultiset (cycleProfileMultiset_positive m hm) hs
  · exact fullCycleType_card_zero_size n m.toMultiset hs

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem cycleProfile_card_mul (n : ℕ) (m : ℕ →₀ ℕ) (hm : m 0=0)
    (hs : cycleProfileWeight m=n) :
    cycleProfileCard n m * cycleProfileDenominator m = n.factorial := by
  rw [cycleProfileCard_multiset,cycleProfileDenominator_multiset]
  exact fullCycleType_card_mul n m.toMultiset (cycleProfileMultiset_positive m hm)
    (by rwa [cycleProfileWeight_multiset] at hs)

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem cycleProfile_card_zero_length (n : ℕ) (m : ℕ →₀ ℕ) (hm : m 0≠0) :
    cycleProfileCard n m = 0 := by
  rw [cycleProfileCard_multiset]
  exact fullCycleType_card_zero_length n _ (by rwa [← Multiset.count_ne_zero,Finsupp.count_toMultiset])

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem cycleProfileCard_normalized (n : ℕ) (m : ℕ →₀ ℕ) (hm : m 0=0) :
    (cycleProfileCard n m : ℚ)/(n.factorial : ℚ) =
      if cycleProfileWeight m=n then (cycleProfileDenominator m : ℚ)⁻¹ else 0 := by
  have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  split_ifs with hs
  · have hd : 0 < cycleProfileDenominator m := by
      rw [cycleProfileDenominator_multiset]
      exact fullCycleTypeDenominator_pos _ (cycleProfileMultiset_positive m hm)
    have hh : (cycleProfileCard n m:ℚ)*(cycleProfileDenominator m:ℚ) = (n.factorial:ℚ) := by
      exact_mod_cast cycleProfile_card_mul n m hm hs
    have hd' : (cycleProfileDenominator m:ℚ)≠0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
    field_simp [hf,hd']
    exact hh
  · rw [cycleProfile_card_exact n m hm,if_neg hs,Nat.cast_zero,zero_div]

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem cycleProfileDenominator_inverse (m : ℕ →₀ ℕ) :
    (cycleProfileDenominator m : ℚ)⁻¹ =
      ∏ j ∈ m.support, (1 / ((j:ℚ)^m j * ((m j).factorial:ℚ))) := by
  rw [cycleProfileDenominator,Nat.cast_prod, ← Finset.prod_inv_distrib]
  simp [one_div,mul_inv_rev]

/-- Math Workspace anchor: h-73c49dd924593778 -/
theorem fullCycle_single_count (j : ℕ) (hj : 0 < j) :
    fullCycleTypeCard j ({j}:Multiset ℕ) = (j-1).factorial := by
  have hmul := fullCycleType_card_mul j ({j}:Multiset ℕ) (by simpa using hj) (by simp)
  have hd : fullCycleTypeDenominator ({j}:Multiset ℕ) = j := by simp [fullCycleTypeDenominator]
  rw [hd,← Nat.mul_factorial_pred (ne_of_gt hj)] at hmul
  exact Nat.eq_of_mul_eq_mul_right hj (by simpa [mul_comm] using hmul)

end MathLibrary.AnalyticCombinatorics
