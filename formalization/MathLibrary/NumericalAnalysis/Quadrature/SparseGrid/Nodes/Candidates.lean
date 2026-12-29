import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Nodes.Indices
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp

/-! # Exact candidate nodes by their first dyadic level -/

open Finset

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

/-- The actual rational abscissas of the dyadic trapezoid. -/
def dyadicGrid (n : ℕ) : Finset ℚ :=
  (range (2 ^ n + 1)).image (fun j : ℕ => (j : ℚ) / (2 : ℚ) ^ n)

/-- The new dyadic points: two endpoints, followed by odd numerators. -/
def birthGrid (n : ℕ) : Finset ℚ :=
  match n with
  | 0 => {0, 1}
  | k + 1 => (range (2 ^ k)).image (fun j : ℕ => ((↑(2 * j + 1) : ℚ)) / (2 : ℚ) ^ (k + 1))

/-- The sizes appearing in the source's exact count. -/
def birthSize (n : ℕ) : ℕ :=
  match n with
  | 0 => 2
  | k + 1 => 2 ^ k

theorem mem_dyadicGrid {n : ℕ} {x : ℚ} :
    x ∈ dyadicGrid n ↔ ∃ j : ℕ, j ≤ 2 ^ n ∧ (j : ℚ) / (2 : ℚ) ^ n = x := by
  simp [dyadicGrid, Nat.lt_succ_iff]

theorem mem_birthGrid_succ {n : ℕ} {x : ℚ} :
    x ∈ birthGrid (n + 1) ↔ ∃ j : ℕ, j < 2 ^ n ∧
      ((↑(2 * j + 1) : ℚ)) / (2 : ℚ) ^ (n + 1) = x := by
  simp [birthGrid]

private theorem even_refine (n j : ℕ) :
    (↑(2 * j) : ℚ) / (2 : ℚ) ^ (n + 1) = (j : ℚ) / (2 : ℚ) ^ n := by
  rw [pow_succ]
  push_cast
  field_simp

theorem dyadicGrid_zero : dyadicGrid 0 = birthGrid 0 := by
  ext x
  rw [mem_dyadicGrid]
  simp only [pow_zero, div_one, birthGrid, mem_insert, mem_singleton]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩

theorem dyadicGrid_partition (n : ℕ) : dyadicGrid (n + 1) = dyadicGrid n ∪ birthGrid (n + 1) := by
  ext x
  rw [mem_union, mem_dyadicGrid, mem_dyadicGrid, mem_birthGrid_succ]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [pow_succ] at hj
    by_cases even : j % 2 = 0
    · left
      have eq : 2 * (j / 2) = j := by omega
      exact ⟨j / 2, by omega, (even_refine n (j / 2)).symm.trans
        (congrArg (fun k : ℕ => (k : ℚ) / (2 : ℚ) ^ (n + 1)) eq)⟩
    · right
      have eq : 2 * (j / 2) + 1 = j := by omega
      exact ⟨j / 2, by omega, congrArg (fun k : ℕ => (k : ℚ) / (2 : ℚ) ^ (n + 1)) eq⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨2 * j, by rw [pow_succ]; omega, even_refine n j⟩
    · exact ⟨2 * j + 1, by rw [pow_succ]; omega, rfl⟩

theorem dyadicGrid_mono : Monotone dyadicGrid := by
  apply monotone_nat_of_le_succ
  intro n
  rw [dyadicGrid_partition]
  exact subset_union_left

theorem birthGrid_subset (n : ℕ) : birthGrid n ⊆ dyadicGrid n := by
  cases n with
  | zero => rw [dyadicGrid_zero]
  | succ n => rw [dyadicGrid_partition]; exact subset_union_right

theorem dyadicGrid_birth_disjoint (n : ℕ) : Disjoint (dyadicGrid n) (birthGrid (n + 1)) := by
  rw [Finset.disjoint_left]
  intro x hg hb
  obtain ⟨j, _, jx⟩ := mem_dyadicGrid.mp hg
  obtain ⟨k, _, kx⟩ := mem_birthGrid_succ.mp hb
  have same := ((even_refine n j).trans jx).trans kx.symm
  have nz : (2 : ℚ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by decide)
  have numerator := mul_right_cancel₀ nz ((div_eq_div_iff nz nz).mp same)
  have h : 2 * j = 2 * k + 1 := by exact_mod_cast numerator
  omega

theorem birthGrid_disjoint {a b : ℕ} (h : a ≠ b) : Disjoint (birthGrid a) (birthGrid b) := by
  have below {u v : ℕ} (h : u < v) : Disjoint (birthGrid u) (birthGrid v) := by
    cases v with
    | zero => omega
    | succ v =>
      exact (dyadicGrid_birth_disjoint v).mono_left
        ((birthGrid_subset u).trans (dyadicGrid_mono (Nat.le_of_lt_succ h)))
  rcases lt_or_gt_of_ne h with h | h
  · exact below h
  · exact (below h).symm

theorem dyadicGrid_has_birth {k : ℕ} {x : ℚ} (hx : x ∈ dyadicGrid k) :
    ∃ n ≤ k, x ∈ birthGrid n := by
  induction k with
  | zero => exact ⟨0, le_rfl, dyadicGrid_zero ▸ hx⟩
  | succ k ih =>
    rw [dyadicGrid_partition, mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨n, hn, hb⟩ := ih hx
      exact ⟨n, hn.trans (Nat.le_succ _), hb⟩
    · exact ⟨k + 1, le_rfl, hx⟩

/-- Math Workspace anchor: h-a242bfbf3d2afc69
The birth levels have the endpoint and odd-numerator cardinalities in the text. -/
theorem birthGrid_card (n : ℕ) : (birthGrid n).card = birthSize n := by
  cases n with
  | zero => simp [birthGrid, birthSize]
  | succ n =>
    rw [birthGrid, birthSize, Finset.card_image_of_injective, card_range]
    intro i j eq
    have nz : (2 : ℚ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by decide)
    have eq' := mul_right_cancel₀ nz ((div_eq_div_iff nz nz).mp eq)
    have eq'' : 2 * i + 1 = 2 * j + 1 := by exact_mod_cast eq'
    omega

/-- Candidate nodes are the union of the actual tensor grids that occur in the truncation. -/
def candidateNodes (d L : ℕ) : Finset (Fin d → ℚ) :=
  (levelIndices d L).biUnion (fun level => Fintype.piFinset (fun i => dyadicGrid (level i)))

/-- Grouping the same candidate nodes by coordinatewise birth gives a disjoint union. -/
theorem candidateNodes_by_birth (d L : ℕ) :
    candidateNodes d L =
      (levelIndices d L).biUnion (fun level => Fintype.piFinset (fun i => birthGrid (level i))) := by
  classical
  ext x
  simp only [candidateNodes, mem_biUnion, Fintype.mem_piFinset, mem_levelIndices]
  constructor
  · rintro ⟨level, hL, hx⟩
    choose b hb hbx using fun i => dyadicGrid_has_birth (hx i)
    have bound : totalLevel b ≤ totalLevel level := Finset.sum_le_sum (fun i _ => hb i)
    exact ⟨b, bound.trans hL, hbx⟩
  · rintro ⟨level, hL, hx⟩
    exact ⟨level, hL, fun i => birthGrid_subset _ (hx i)⟩

/-- Math Workspace anchor: h-a242bfbf3d2afc69
Each candidate node is counted exactly once, whether or not its merged weight vanishes. -/
theorem candidateNodes_card (d L : ℕ) :
    (candidateNodes d L).card = ∑ level ∈ levelIndices d L, ∏ i, birthSize (level i) := by
  classical
  rw [candidateNodes_by_birth, card_biUnion]
  · simp only [Fintype.card_piFinset, birthGrid_card]
  · intro level _ other _ diff
    change Disjoint (Fintype.piFinset (fun i => birthGrid (level i)))
      (Fintype.piFinset (fun i => birthGrid (other i)))
    rw [Finset.disjoint_left]
    intro x hl hr
    apply diff
    funext i
    by_contra! h
    exact Finset.disjoint_left.mp (birthGrid_disjoint h)
      (Fintype.mem_piFinset.mp hl i) (Fintype.mem_piFinset.mp hr i)

end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
