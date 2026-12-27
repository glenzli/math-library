import MathLibrary.Topology.PersistenceStability.PartialMatching
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Bottleneck distance for finite barcodes

A finite barcode is a family of nonempty intervals on a finite type of labels.
A matching costs the maximum of its pair and diagonal costs. Including zero
gives the same convention when the barcodes are both empty. The least cost
is attained because the set of possible partial bijections is finite.
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.PersistenceStability

variable {ι κ τ : Type*}

noncomputable section

namespace PartialMatching

/-- The partial bijection with no paired labels. -/
def empty : PartialMatching ι κ where
  pairs _ _ := False
  left_unique := by
    intro _ _ _ impossible _
    exact impossible.elim
  right_unique := by
    intro _ _ _ impossible _
    exact impossible.elim

private def relation_set (M : PartialMatching ι κ) : Set (ι × κ) :=
  fun p => M.pairs p.1 p.2

private theorem relation_set_injective : Function.Injective (relation_set (ι := ι) (κ := κ)) := by
  intro M N equal
  rcases M with ⟨R, _, _⟩
  rcases N with ⟨S, _, _⟩
  have relation_eq : R = S := funext fun i => funext fun j => congrFun equal (i, j)
  subst S
  rfl

/-- A partial bijection on finite label sets is determined by a subset of their product. -/
instance instFinite [Finite ι] [Finite κ] : Finite (PartialMatching ι κ) :=
  Finite.of_injective relation_set relation_set_injective

variable [Fintype ι] [Fintype κ]

private def cost_values (M : PartialMatching ι κ) (A : ι → Interval) (B : κ → Interval) :
    Finset (WithTop ℝ) := by
  classical
  let pairs := Finset.univ.filter (fun p : ι × κ => M.pairs p.1 p.2)
  let left := Finset.univ.filter (fun i => ¬ ∃ j, M.pairs i j)
  let right := Finset.univ.filter (fun j => ¬ ∃ i, M.pairs i j)
  exact insert 0 (pairs.image (fun p => (A p.1).pairCost (B p.2)) ∪
    (left.image (fun i => (A i).diagonalCost) ∪ right.image (fun j => (B j).diagonalCost)))

private theorem mem_cost_values (M : PartialMatching ι κ) (A : ι → Interval) (B : κ → Interval)
    (c : WithTop ℝ) :
    c ∈ cost_values M A B ↔
      c = 0 ∨
      (∃ i j, M.pairs i j ∧ (A i).pairCost (B j) = c) ∨
      (∃ i, (¬ ∃ j, M.pairs i j) ∧ (A i).diagonalCost = c) ∨
      (∃ j, (¬ ∃ i, M.pairs i j) ∧ (B j).diagonalCost = c) := by
  classical
  simp only [cost_values, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]

private theorem zero_mem_cost_values (M : PartialMatching ι κ) (A : ι → Interval)
    (B : κ → Interval) : 0 ∈ cost_values M A B :=
  (mem_cost_values M A B 0).mpr (Or.inl rfl)

/-- The maximum cost charged for the matching, with zero included for the empty case.

Math Workspace anchor: h-485c5ec1314e5c08 -/
def totalCost (M : PartialMatching ι κ) (A : ι → Interval) (B : κ → Interval) : WithTop ℝ :=
  (cost_values M A B).max' ⟨0, zero_mem_cost_values M A B⟩

theorem totalCost_nonneg (M : PartialMatching ι κ) (A : ι → Interval) (B : κ → Interval) :
    0 ≤ M.totalCost A B :=
  Finset.le_max' _ _ (zero_mem_cost_values M A B)

/-- A matching has cost at most a real number exactly when it fits that finite budget. -/
theorem totalCost_le_iff (M : PartialMatching ι κ) (A : ι → Interval) (B : κ → Interval) (ε : ℝ) :
    M.totalCost A B ≤ (ε : WithTop ℝ) ↔ M.WithinBudget A B ε := by
  rw [totalCost, Finset.max'_le_iff]
  constructor
  · intro bounded
    have hzero := bounded 0 (zero_mem_cost_values M A B)
    have nonnegative : 0 ≤ ε := WithTop.coe_le_coe.mp (by simpa only [WithTop.coe_zero] using hzero)
    refine ⟨nonnegative, ?_, ?_, ?_⟩
    · intro i j matched
      exact bounded _ ((mem_cost_values M A B _).mpr (Or.inr (Or.inl ⟨i, j, matched, rfl⟩)))
    · intro i absent
      exact bounded _ ((mem_cost_values M A B _).mpr (Or.inr (Or.inr (Or.inl ⟨i, absent, rfl⟩))))
    · intro j absent
      exact bounded _ ((mem_cost_values M A B _).mpr (Or.inr (Or.inr (Or.inr ⟨j, absent, rfl⟩))))
  · intro budget c mem
    rcases (mem_cost_values M A B c).mp mem with rfl | ⟨i, j, matched, rfl⟩ |
      ⟨i, absent, rfl⟩ | ⟨j, absent, rfl⟩
    · have h : ((0 : ℝ) : WithTop ℝ) ≤ (ε : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr budget.nonnegative
      simpa only [WithTop.coe_zero] using h
    · exact budget.matched matched
    · exact budget.left_unmatched i absent
    · exact budget.right_unmatched j absent

end PartialMatching

variable [Fintype ι] [Fintype κ]

private def matching_costs (A : ι → Interval) (B : κ → Interval) : Finset (WithTop ℝ) := by
  classical
  letI : Fintype (PartialMatching ι κ) := Fintype.ofFinite _
  exact Finset.univ.image (fun M : PartialMatching ι κ => M.totalCost A B)

private theorem mem_matching_costs (A : ι → Interval) (B : κ → Interval) (c : WithTop ℝ) :
    c ∈ matching_costs A B ↔ ∃ M : PartialMatching ι κ, M.totalCost A B = c := by
  classical
  simp only [matching_costs, Finset.mem_image, Finset.mem_univ, true_and]

private theorem matching_costs_nonempty (A : ι → Interval) (B : κ → Interval) :
    (matching_costs A B).Nonempty :=
  ⟨_, (mem_matching_costs A B _).mpr ⟨PartialMatching.empty, rfl⟩⟩

/-- The minimum matching cost of two finite barcodes, possibly infinite.

Math Workspace anchor: h-485c5ec1314e5c08 -/
def bottleneck (A : ι → Interval) (B : κ → Interval) : WithTop ℝ :=
  (matching_costs A B).min' (matching_costs_nonempty A B)

/-- Some actual partial bijection attains the bottleneck distance.

Math Workspace anchor: h-485c5ec1314e5c08 -/
theorem exists_totalCost_eq_bottleneck (A : ι → Interval) (B : κ → Interval) :
    ∃ M : PartialMatching ι κ, M.totalCost A B = bottleneck A B :=
  (mem_matching_costs A B _).mp ((matching_costs A B).min'_mem (matching_costs_nonempty A B))

/-- Every individual matching cost is at least the bottleneck distance. -/
theorem bottleneck_le_totalCost (A : ι → Interval) (B : κ → Interval) (M : PartialMatching ι κ) :
    bottleneck A B ≤ M.totalCost A B :=
  Finset.min'_le _ _ ((mem_matching_costs A B _).mpr ⟨M, rfl⟩)

theorem bottleneck_nonneg (A : ι → Interval) (B : κ → Interval) : 0 ≤ bottleneck A B := by
  obtain ⟨M, cost⟩ := exists_totalCost_eq_bottleneck A B
  rw [← cost]
  exact M.totalCost_nonneg A B

/-- The distance is bounded by a finite budget exactly when there is a matching at that budget.

Math Workspace anchor: h-485c5ec1314e5c08 -/
theorem bottleneck_le_iff (A : ι → Interval) (B : κ → Interval) (ε : ℝ) :
    bottleneck A B ≤ (ε : WithTop ℝ) ↔ HasMatching A B ε := by
  constructor
  · intro bound
    obtain ⟨M, cost⟩ := exists_totalCost_eq_bottleneck A B
    exact ⟨M, (M.totalCost_le_iff A B ε).mp (cost.le.trans bound)⟩
  · rintro ⟨M, budget⟩
    exact (bottleneck_le_totalCost A B M).trans ((M.totalCost_le_iff A B ε).mpr budget)

/-- The triangle inequality for the extended-real bottleneck distance.

Math Workspace anchor: h-fc77e6f3eae32c8c -/
theorem bottleneck_triangle [Fintype τ] (A : ι → Interval) (B : κ → Interval) (C : τ → Interval) :
    bottleneck A C ≤ bottleneck A B + bottleneck B C := by
  cases hAB : bottleneck A B using WithTop.recTopCoe with
  | top => simp
  | coe a =>
      cases hBC : bottleneck B C using WithTop.recTopCoe with
      | top => simp
      | coe b =>
          have first := (bottleneck_le_iff A B a).mp hAB.le
          have second := (bottleneck_le_iff B C b).mp hBC.le
          simpa only [WithTop.coe_add]
            using (bottleneck_le_iff A C (a + b)).mpr (first.trans second)

end

end MathLibrary.Topology.PersistenceStability
