import MathLibrary.Combinatorics.SymmetricChains.Products
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The strong Sperner bound from symmetric chains

The upper bound counts points on the actual partition chains. The matching family
is the union of consecutive middle ranks, with exact intersection sizes per chain.
-/

open scoped BigOperators

namespace MathLibrary.Combinatorics.SymmetricChains.StrongSperner

open Finset

noncomputable section

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
variable {rank : P → ℕ} {top : ℕ}
variable (D : SymmetricChainPartition P rank top)

/-- The family admits an increasing sequence with the indicated number of points. -/
def AdmitsChain (F : Finset P) (size : ℕ) : Prop :=
  ∃ f : Fin size → P, StrictMono f ∧ ∀ i, f i ∈ F

omit [DecidableEq P] in
private theorem finite_indices : Finite D.Index :=
  Finite.of_injective (fun i => D.points ⟨i, 0⟩) (fun _ _ h => congrArg Sigma.fst (D.points.injective h))

/-- Count at most `k` points on each actual partition chain. -/
def chain_capacity (k : ℕ) : ℕ := by
  letI : Finite D.Index := finite_indices D
  letI : Fintype D.Index := Fintype.ofFinite D.Index
  exact ∑ i : D.Index, min k (D.steps i + 1)

/-- The integer interval from `center_start` up to, but excluding, `center_start + k`. -/
def center_start (top k : ℕ) : ℕ := (top + 1 - k) / 2

def middle_layers (rank : P → ℕ) (top k : ℕ) : Finset P :=
  univ.filter (fun p => center_start top k ≤ rank p ∧ rank p < center_start top k + k)

private def chain_fiber (F : Finset P) (i : D.Index) : Finset (Fin (D.steps i + 1)) :=
  univ.filter (fun t => D.points ⟨i, t⟩ ∈ F)

omit [Fintype P] in
private theorem mem_chain_fiber {F : Finset P} {i : D.Index} {t : Fin (D.steps i + 1)} :
    t ∈ chain_fiber D F i ↔ D.points ⟨i, t⟩ ∈ F := by
  simp only [chain_fiber, mem_filter, mem_univ, true_and]

omit [Fintype P] in
private theorem card_eq_sum_fiber [Fintype D.Index] [DecidableEq D.Index] (F : Finset P) :
    F.card = ∑ i : D.Index, (chain_fiber D F i).card := by
  have hmap : ((univ : Finset D.Index).sigma (chain_fiber D F)).map D.points.toEmbedding = F := by
    ext p
    rw [mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_chain_fiber D).mp (mem_sigma.mp hx).2
    · intro hp
      obtain ⟨x, rfl⟩ := D.points.surjective p
      exact ⟨x, mem_sigma.mpr ⟨mem_univ _, (mem_chain_fiber D).mpr hp⟩, rfl⟩
  calc
    F.card = (((univ : Finset D.Index).sigma (chain_fiber D F)).map D.points.toEmbedding).card :=
      congrArg Finset.card hmap.symm
    _ = ∑ i : D.Index, (chain_fiber D F i).card := by rw [card_map, card_sigma]

omit [Fintype P] in
private theorem card_fiber_le (F : Finset P) (k : ℕ) (hF : ¬ AdmitsChain F (k + 1)) (i : D.Index) :
    (chain_fiber D F i).card ≤ min k (D.steps i + 1) := by
  apply le_min
  · by_contra! h
    let slice := chain_fiber D F i
    have enough : k + 1 ≤ slice.card := by
      change k + 1 ≤ (chain_fiber D F i).card
      omega
    let initial (t : Fin (k + 1)) : Fin slice.card := ⟨t.val, t.isLt.trans_le enough⟩
    have hinitial : StrictMono initial := fun _ _ lt => lt
    let sorted := slice.orderEmbOfFin rfl
    exact hF ⟨fun t => D.points ⟨i, sorted (initial t)⟩,
      (D.chain_strictMono i).comp (sorted.strictMono.comp hinitial),
      fun t => (mem_chain_fiber D).mp (slice.orderEmbOfFin_mem rfl (initial t))⟩
  · have h := Finset.card_le_univ (chain_fiber D F i)
    simpa only [Fintype.card_fin] using h

/-- The upper bound follows from the cardinalities of the disjoint chain fibers. -/
theorem bound_of_symmetric_chains (F : Finset P) (k : ℕ) (hF : ¬ AdmitsChain F (k + 1)) :
    F.card ≤ chain_capacity D k := by
  classical
  letI : Finite D.Index := finite_indices D
  letI : Fintype D.Index := Fintype.ofFinite D.Index
  unfold chain_capacity
  rw [card_eq_sum_fiber D F]
  exact sum_le_sum (fun i _ => card_fiber_le D F k hF i)

omit [DecidableEq P] in
/-- Strict rank increase forbids `k + 1` ordered points in `k` consecutive ranks. -/
theorem middle_layers_admits_no_long_chain (rank : P → ℕ) (strict_rank : StrictMono rank)
    (top k : ℕ) : ¬ AdmitsChain (middle_layers rank top k) (k + 1) := by
  rintro ⟨f, hf, members⟩
  have bounds (i : Fin (k + 1)) : center_start top k ≤ rank (f i) ∧ rank (f i) < center_start top k + k :=
    (mem_filter.mp (members i)).2
  let shift_rank (j : Fin (k + 1)) : Fin k := ⟨rank (f j) - center_start top k, by
    have interval := bounds j
    omega⟩
  have hinj : Function.Injective shift_rank := by
    intro i j h
    have numbers := congrArg Fin.val h
    change rank (f i) - center_start top k = rank (f j) - center_start top k at numbers
    apply (strict_rank.comp hf).injective
    change rank (f i) = rank (f j)
    have hi := (bounds i).1
    have hj := (bounds j).1
    omega
  have impossible := Fintype.card_le_of_injective shift_rank hinj
  simp only [Fintype.card_fin] at impossible
  omega

private theorem mem_middle_fiber (k : ℕ) (i : D.Index) (t : Fin (D.steps i + 1)) :
    t ∈ chain_fiber D (middle_layers rank top k) i ↔
    center_start top k ≤ rank (D.points ⟨i, 0⟩) + t.val ∧
      rank (D.points ⟨i, 0⟩) + t.val < center_start top k + k := by
  rw [mem_chain_fiber, middle_layers, mem_filter]
  simp only [mem_univ, true_and]
  rw [D.rank_at i t]

/-- A middle rank interval meets each partition chain in exactly its capacity. -/
theorem card_middle_fiber (k : ℕ) (within : k ≤ top + 1) (i : D.Index) :
    (chain_fiber D (middle_layers rank top k) i).card = min k (D.steps i + 1) := by
  let a := rank (D.points ⟨i, 0⟩)
  let j := center_start top k
  have symmetric := D.endpoint_rank_sum i
  rw [D.rank_at i (Fin.last (D.steps i))] at symmetric
  change a + (a + D.steps i) = top at symmetric
  have midpoint : j = (top + 1 - k) / 2 := rfl
  let slice := chain_fiber D (middle_layers rank top k) i
  by_cases hsize : k ≤ D.steps i + 1
  · have hstart : a ≤ j := by omega
    have hend : j + k ≤ a + D.steps i + 1 := by omega
    let shift (x : Fin k) : Fin (D.steps i + 1) := ⟨j - a + x.val, by
      have hx := x.isLt
      omega⟩
    let unshift (t : Fin (D.steps i + 1)) (ht : t ∈ slice) : Fin k :=
      ⟨a + t.val - j, by
        have limits := (mem_middle_fiber D k i t).mp ht
        change j ≤ a + t.val ∧ a + t.val < j + k at limits
        omega⟩
    have same : (univ : Finset (Fin k)).card = slice.card := by
      refine card_bij' (fun x _ => shift x) unshift ?_ ?_ ?_ ?_
      · intro x _
        apply (mem_middle_fiber D k i _).mpr
        change j ≤ a + (j - a + x.val) ∧ a + (j - a + x.val) < j + k
        have hx := x.isLt
        omega
      · intro _ _
        exact mem_univ _
      · intro x h
        apply Fin.ext
        change a + (j - a + x.val) - j = x.val
        omega
      · intro t ht
        have limits := (mem_middle_fiber D k i t).mp ht
        change j ≤ a + t.val ∧ a + t.val < j + k at limits
        apply Fin.ext
        change j - a + (a + t.val - j) = t.val
        omega
    rw [card_univ, Fintype.card_fin] at same
    exact same.symm.trans (min_eq_left hsize).symm
  · have hstart : j ≤ a := by omega
    have hend : a + D.steps i < j + k := by omega
    have all : slice = univ := eq_univ_of_forall fun t => by
      apply (mem_middle_fiber D k i t).mpr
      change j ≤ a + t.val ∧ a + t.val < j + k
      have ht := t.isLt
      omega
    rw [min_eq_right (by omega)]
    change slice.card = D.steps i + 1
    rw [all, card_univ, Fintype.card_fin]

/-- The union of the consecutive middle ranks attains the chain upper bound. -/
theorem middle_layers_card (k : ℕ) (within : k ≤ top + 1) :
    (middle_layers rank top k).card = chain_capacity D k := by
  classical
  letI : Finite D.Index := finite_indices D
  letI : Fintype D.Index := Fintype.ofFinite D.Index
  unfold chain_capacity
  rw [card_eq_sum_fiber D (middle_layers rank top k)]
  exact sum_congr rfl (fun i _ => card_middle_fiber D k within i)

omit [PartialOrder P] [DecidableEq P] in
/-- For positive length, the half-open rank range is exactly the textbook closed interval. -/
theorem mem_middle_layers_closed (rank : P → ℕ) {top k : ℕ} (positive : 1 ≤ k) (p : P) :
    p ∈ middle_layers rank top k ↔
      center_start top k ≤ rank p ∧ rank p ≤ center_start top k + (k - 1) := by
  simp only [middle_layers, mem_filter, mem_univ, true_and]
  omega

/-- The full strong Sperner extremal statement, with its actual attaining family. -/
theorem strong_sperner (strict_rank : StrictMono rank) (k : ℕ) (positive : 1 ≤ k) (within : k ≤ top + 1) :
    (∀ F : Finset P, ¬ AdmitsChain F (k + 1) → F.card ≤ chain_capacity D k) ∧
    (¬ AdmitsChain (middle_layers rank top k) (k + 1)) ∧
    (middle_layers rank top k).card = chain_capacity D k ∧
    (∀ p, p ∈ middle_layers rank top k ↔
      center_start top k ≤ rank p ∧ rank p ≤ center_start top k + (k - 1)) :=
  ⟨fun F hF => bound_of_symmetric_chains D F k hF,
    middle_layers_admits_no_long_chain rank strict_rank top k,
    middle_layers_card D k within, mem_middle_layers_closed rank positive⟩

/-- For `k = 1` the middle antichain has one point on each partition chain. -/
theorem middle_antichain_card (strict_rank : StrictMono rank) :
    (¬ AdmitsChain (middle_layers rank top 1) 2) ∧
      (middle_layers rank top 1).card = Nat.card D.Index := by
  classical
  letI : Finite D.Index := finite_indices D
  letI : Fintype D.Index := Fintype.ofFinite D.Index
  refine ⟨middle_layers_admits_no_long_chain rank strict_rank top 1, ?_⟩
  rw [middle_layers_card D 1 (by omega), Nat.card_eq_fintype_card]
  unfold chain_capacity
  simp only [min_eq_left (Nat.succ_le_succ (Nat.zero_le _)), sum_const, card_univ, nsmul_eq_mul]
  exact Nat.mul_one _

end

end MathLibrary.Combinatorics.SymmetricChains.StrongSperner
