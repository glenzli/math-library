import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Bisection.Core

/-! # The distinct nodes in the uniform-depth stopping exercise -/

open Finset

namespace MathLibrary.NumericalAnalysis.Quadrature.Simpson

noncomputable section

/-- The j-th fine Simpson sample within the i-th leaf of the uniform dyadic subdivision. -/
def uniformSimpsonNode (depth i j : ℕ) : ℝ :=
  (i : ℝ) / (2 : ℝ) ^ depth + (j : ℝ) / (4 * (2 : ℝ) ^ depth)

/-- The set of actual sample locations across all leaves, without duplicated endpoints. -/
def uniformSimpsonSamples (depth : ℕ) : Finset ℝ :=
  (range (2 ^ depth)).biUnion (fun i => (range 5).image (uniformSimpsonNode depth i))

private theorem integer_leaf_indices {N : ℕ} (hN : 0 < N) :
    ((range N).biUnion fun i => (range 5).image (fun j => 4 * i + j)) = range (4 * N + 1) := by
  ext k
  constructor
  · intro hk
    obtain ⟨i, hi, present⟩ := mem_biUnion.mp hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp present
    rw [mem_range] at hi hj ⊢
    omega
  · intro hk
    rw [mem_range] at hk
    have divmod := Nat.mod_add_div k 4
    have modlim := Nat.mod_lt k (by decide : 0 < 4)
    by_cases h : k / 4 < N
    · exact mem_biUnion.mpr ⟨k / 4, mem_range.mpr h,
        mem_image.mpr ⟨k % 4, mem_range.mpr (by omega), by omega⟩⟩
    · exact mem_biUnion.mpr ⟨N - 1, mem_range.mpr (by omega),
        mem_image.mpr ⟨4, mem_range.mpr (by decide), by omega⟩⟩

private theorem combine_node (d i j : ℕ) :
    uniformSimpsonNode d i j = ((4 * i + j : ℕ) : ℝ) / (4 * (2 : ℝ) ^ d) := by
  unfold uniformSimpsonNode
  push_cast
  have nonzero : (2 : ℝ)^d ≠ 0 := by positivity
  field_simp

/-- Math Workspace anchor: h-a0e5bfdc6fa92069
For an arbitrary depth the union of the physical samples is the uniform fine grid. -/
theorem uniformSimpsonSamples_grid (d : ℕ) :
    uniformSimpsonSamples d =
      (range (4 * 2 ^ d + 1)).image (fun k : ℕ => (k : ℝ) / (4 * (2 : ℝ) ^ d)) := by
  have Npos : 0 < (2 : ℕ) ^ d := pow_pos (by decide) _
  rw [← integer_leaf_indices Npos]
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, present⟩ := mem_biUnion.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp present
    exact mem_image.mpr ⟨4 * i + j, mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨j,hj,rfl⟩⟩,
      (combine_node d i j).symm⟩
  · intro hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    obtain ⟨i, hi, present⟩ := mem_biUnion.mp hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp present
    exact mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨j, hj, combine_node d i j⟩⟩

/-- Math Workspace anchor: h-a0e5bfdc6fa92069
Samples from all ancestor levels can be reused without adding nodes to the final grid. -/
theorem uniformSimpsonSamples_nested {d e : ℕ} (hde : d ≤ e) :
    uniformSimpsonSamples d ⊆ uniformSimpsonSamples e := by
  rw [uniformSimpsonSamples_grid, uniformSimpsonSamples_grid]
  intro x hx
  obtain ⟨k, hkr, rfl⟩ := mem_image.mp hx
  let factor := (2 : ℕ) ^ (e - d)
  have levels : (2 : ℕ) ^ e = (2 : ℕ) ^ d * factor := by
    dsimp [factor]
    rw [← pow_add, Nat.add_sub_of_le hde]
  have kr : k ≤ 4 * 2 ^ d := Nat.le_of_lt_succ (mem_range.mp hkr)
  refine mem_image.mpr ⟨k * factor, mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
  · rw [levels, ← mul_assoc]
    exact Nat.mul_le_mul_right factor kr
  · have e_eq : (2 : ℝ)^e = (2 : ℝ)^d * (factor : ℝ) := by exact_mod_cast levels
    have factor_pos : 0 < (factor : ℝ) := by dsimp [factor]; positivity
    rw [e_eq]
    push_cast
    field_simp

/-- Math Workspace anchor: h-906ede70b47ac219
With constant bound 24, the stopping test first succeeds at uniform depth three. -/
theorem simpson_unit_minimum_depth :
    IsLeast {k : ℕ | simpsonAccept (fun _ _ => 24) (1 / 1000000) 1 0 (1 / (2 : ℝ)^k)} 3 := by
  refine ⟨?_, ?_⟩
  · norm_num [simpsonAccept]
  · intro k hk
    by_contra! h
    change simpsonAccept (fun _ _ => 24) (1 / 1000000) 1 0 (1 / (2 : ℝ)^k) at hk
    interval_cases k <;> norm_num [simpsonAccept] at hk

/-- Math Workspace anchor: h-a0e5bfdc6fa92069
At the first permitted depth there are eight leaves, thirty-three distinct nodes, and no extra earlier nodes. -/
theorem simpson_unit_leaf_and_sample_counts :
    (2 : ℕ) ^ 3 = 8 ∧
      uniformSimpsonSamples 3 = (range 33).image (fun k : ℕ => (k : ℝ) / 32) ∧
      (uniformSimpsonSamples 3).card = 33 ∧
      ∀ d ≤ 3, uniformSimpsonSamples d ⊆ uniformSimpsonSamples 3 := by
  have grid := uniformSimpsonSamples_grid 3
  norm_num at grid
  refine ⟨by decide, grid, ?_, fun _ hd => uniformSimpsonSamples_nested hd⟩
  rw [grid, card_image_of_injective, card_range]
  intro i j h
  have eq : (i : ℝ) = j := by linarith only [h]
  exact_mod_cast eq

/-- Math Workspace anchor: h-a0e5bfdc6fa92069
The actual adaptive traversal reaches exactly those eight ordered leaves with depth three. -/
theorem simpson_unit_uniform_traversal :
    simpsonBisect (fun _ _ => 24) (1 / 1000000) 1 2 0 1 = none ∧
      simpsonBisect (fun _ _ => 24) (1 / 1000000) 1 3 0 1 =
        some [(0, 1/8), (1/8, 1/4), (1/4, 3/8), (3/8, 1/2), (1/2, 5/8), (5/8, 3/4),
          (3/4, 7/8), (7/8, 1)] := by
  norm_num [simpsonBisect, simpsonAccept, panelMidpoint]

end
end MathLibrary.NumericalAnalysis.Quadrature.Simpson
