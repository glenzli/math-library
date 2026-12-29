import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Error.Tensor
import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Nodes.Exercise
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Weighted level sets and the actual candidate grids -/

open Finset

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- The real weighted sum of the coordinate levels. -/
def weightedLevel {d : ℕ} (weight : Fin d → ℝ) (level : Fin d → ℕ) : ℝ :=
  ∑ i, weight i * (level i : ℝ)

/-- The finite implementation of the weighted truncation. -/
def weightedIndices {d : ℕ} (weight : Fin d → ℝ) (L : ℝ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun i => range (⌊L / weight i⌋₊ + 1))).filter
    (fun level => weightedLevel weight level ≤ L)

/-- Math Workspace anchor: h-9498c4d94a7caa47
Positive weights make the coordinatewise cutoff exactly the weighted level constraint. -/
theorem weightedIndices_mem {d : ℕ} {weight : Fin d → ℝ} (positive : ∀ i, 0 < weight i)
    {L : ℝ} {level : Fin d → ℕ} :
    level ∈ weightedIndices weight L ↔ weightedLevel weight level ≤ L := by
  simp only [weightedIndices, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  intro i
  apply Nat.le_floor
  apply (le_div_iff₀ (positive i)).mpr
  rw [mul_comm]
  exact (Finset.single_le_sum (fun j _ =>
    mul_nonneg (positive j).le (Nat.cast_nonneg _)) (mem_univ i)).trans h

/-- Math Workspace anchor: h-9498c4d94a7caa47
Lowering any coordinate levels preserves membership. -/
theorem weightedIndices_downward {d : ℕ} {weight : Fin d → ℝ} (positive : ∀ i, 0 < weight i)
    {L : ℝ} {lower upper : Fin d → ℕ} (ord : ∀ i, lower i ≤ upper i)
    (member : upper ∈ weightedIndices weight L) : lower ∈ weightedIndices weight L := by
  apply (weightedIndices_mem positive).mpr
  have bound : weightedLevel weight lower ≤ weightedLevel weight upper := by
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast ord i) (positive i).le)
  exact bound.trans ((weightedIndices_mem positive).mp member)

/-- The source's costs use the sum of smoothness and one in each direction. -/
def smoothnessWeight {d : ℕ} (rate : Fin d → ℝ) (i : Fin d) : ℝ := rate i + 1

/-- Equation (18.2), using the actual signed tensor block of the preceding chapter. -/
def weightedRule {d : ℕ} (rate : Fin d → ℝ) (L : ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ level ∈ weightedIndices (smoothnessWeight rate) L, dyadicBlock level f

/-- Math Workspace anchor: h-9498c4d94a7caa47
The source's dyadic work scale bounds the size of each actual birth block. -/
theorem birthBlock_work_bound {d : ℕ} (level : Fin d → ℕ) :
    (Fintype.piFinset (fun i => birthGrid (level i))).card ≤ 2 ^ d * 2 ^ totalLevel level := by
  rw [Fintype.card_piFinset]
  simp only [birthGrid_card]
  have pt (i : Fin d) : birthSize (level i) ≤ 2 * 2 ^ level i := by
    cases h : level i with
    | zero => simp [birthSize]
    | succ n =>
      simp only [birthSize, pow_succ]
      have hpow : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
      omega
  refine (Finset.prod_le_prod' (fun i _ => pt i)).trans_eq ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, totalLevel]

/-- Math Workspace anchor: h-9498c4d94a7caa47
Dividing the envelope by the dyadic work scale adds one to each exponent. -/
theorem weighted_decay_per_work {d : ℕ} (rate : Fin d → ℝ) (level : Fin d → ℕ) :
    (2 : ℝ) ^ (-weightedLevel rate level) / (2 : ℝ) ^ (totalLevel level) =
      (2 : ℝ) ^ (-weightedLevel (smoothnessWeight rate) level) := by
  have sum : weightedLevel (smoothnessWeight rate) level =
      weightedLevel rate level + (totalLevel level : ℝ) := by
    unfold weightedLevel smoothnessWeight totalLevel
    push_cast
    simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  rw [sum, ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Candidate points from all included tensor grids, including any zero merged weights. -/
def weightedCandidates {d : ℕ} (weight : Fin d → ℝ) (L : ℝ) : Finset (Fin d → ℚ) :=
  (weightedIndices weight L).biUnion (fun level => Fintype.piFinset (fun i => dyadicGrid (level i)))

/-- Math Workspace anchor: h-9498c4d94a7caa47
The actual candidate grids can be replaced by their disjoint coordinate birth blocks. -/
theorem weightedCandidates_by_birth {d : ℕ} {weight : Fin d → ℝ}
    (positive : ∀ i, 0 < weight i) (L : ℝ) :
    weightedCandidates weight L =
      (weightedIndices weight L).biUnion (fun level => Fintype.piFinset (fun i => birthGrid (level i))) := by
  classical
  ext x
  simp only [weightedCandidates, mem_biUnion, Fintype.mem_piFinset]
  constructor
  · rintro ⟨level, member, nodes⟩
    choose b comparison birth using fun i => dyadicGrid_has_birth (nodes i)
    exact ⟨b, weightedIndices_downward positive comparison member, birth⟩
  · rintro ⟨level, member, nodes⟩
    exact ⟨level, member, fun i => birthGrid_subset _ (nodes i)⟩

/-- Math Workspace anchor: h-9498c4d94a7caa47
Candidate cardinality counts each occupied point once, by the levels of its coordinates. -/
theorem weightedCandidates_card {d : ℕ} {weight : Fin d → ℝ}
    (positive : ∀ i, 0 < weight i) (L : ℝ) :
    (weightedCandidates weight L).card =
      ∑ level ∈ weightedIndices weight L, ∏ i, birthSize (level i) := by
  classical
  rw [weightedCandidates_by_birth positive, card_biUnion]
  · simp only [Fintype.card_piFinset, birthGrid_card]
  · intro l _ k _ unequal
    change Disjoint (Fintype.piFinset (fun i => birthGrid (l i)))
      (Fintype.piFinset (fun i => birthGrid (k i)))
    rw [Finset.disjoint_left]
    intro p hl hk
    apply unequal
    funext i
    by_contra! h
    exact Finset.disjoint_left.mp (birthGrid_disjoint h)
      (Fintype.mem_piFinset.mp hl i) (Fintype.mem_piFinset.mp hk i)

private theorem two_three_pos (i : Fin 2) : 0 < (![2, 3] : Fin 2 → ℝ) i := by
  fin_cases i <;> norm_num

private theorem two_three_load (level : Fin 2 → ℕ) :
    weightedLevel ![2, 3] level ≤ 6 ↔ 2 * level 0 + 3 * level 1 ≤ 6 := by
  simp only [weightedLevel, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact_mod_cast (Iff.rfl :
    ((2 : ℝ) * (level 0 : ℝ) + 3 * (level 1 : ℝ) ≤ 6) ↔
    ((2 : ℝ) * (level 0 : ℝ) + 3 * (level 1 : ℝ) ≤ 6))

private theorem pair_eq {u : Fin 2 → ℕ} {a b : ℕ} : u = ![a, b] ↔ u 0 = a ∧ u 1 = b := by
  refine ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, ?_⟩
  rintro ⟨h0, h1⟩
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- Math Workspace anchor: h-e534416291163d3b
The rates (1,2) give exactly the weights (2,3) used in the example. -/
theorem one_two_weights : smoothnessWeight (![1, 2] : Fin 2 → ℝ) = ![2, 3] := by
  funext i
  fin_cases i <;> norm_num [smoothnessWeight]

/-- Math Workspace anchor: h-e534416291163d3b
Exercise 18.1 includes exactly the seven prescribed index pairs. -/
theorem two_three_six_indices :
    weightedIndices (![2, 3] : Fin 2 → ℝ) 6 =
      {![0, 0], ![1, 0], ![2, 0], ![3, 0], ![0, 1], ![1, 1], ![0, 2]} := by
  ext level
  rw [weightedIndices_mem two_three_pos, two_three_load]
  simp only [mem_insert, mem_singleton, pair_eq]
  omega

/-- Math Workspace anchor: h-817c2debea3b9f63
The weighted example uses 25 true candidate points versus 37 at equal first-axis depth. -/
theorem weighted_example_comparison :
    (weightedCandidates (![2, 3] : Fin 2 → ℝ) 6).card = 25 ∧
      (candidateNodes 2 3).card = 37 ∧
      (∀ level ∈ weightedIndices (![2, 3] : Fin 2 → ℝ) 6, level 0 ≤ 3) ∧
      (∃ level ∈ weightedIndices (![2, 3] : Fin 2 → ℝ) 6, level 0 = 3) ∧
      (∀ level ∈ levelIndices 2 3, level 0 ≤ 3) ∧
      (∃ level ∈ levelIndices 2 3, level 0 = 3) := by
  refine ⟨?_, sparse_candidate_counts.2.2, ?_, ?_, ?_, ?_⟩
  · rw [weightedCandidates_card two_three_pos, two_three_six_indices]
    decide
  · intro level h
    rw [weightedIndices_mem two_three_pos, two_three_load] at h
    omega
  · refine ⟨![3, 0], (weightedIndices_mem two_three_pos).mpr ((two_three_load _).mpr (by decide)), rfl⟩
  · intro level h
    have h' := mem_levelIndices.mp h
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (level j)) (mem_univ 0)).trans h'
  · exact ⟨![3, 0], mem_levelIndices.mpr (by decide), rfl⟩

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
