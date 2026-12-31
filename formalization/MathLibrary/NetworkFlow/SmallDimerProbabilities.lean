import MathLibrary.NetworkFlow.DimerMarginalIdentities
import MathLibrary.NetworkFlow.OrientedPfaffianExamples
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open SimpleGraph

namespace MathLibrary.NetworkFlow.DimerMarginals.SmallGraphs

open OrientedPfaffian TutteMatrix

abbrev Vertex := Fin 4

private def consecutive (closed : Bool) (i j : Vertex) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (closed = true ∧ ((i = 0 ∧ j = 3) ∨ (j = 0 ∧ i = 3)))

private instance (closed : Bool) (i j : Vertex) : Decidable (consecutive closed i j) := by
  unfold consecutive
  infer_instance

/-- The four-vertex path, with the closing edge optionally added to form the square. -/
def graph (closed : Bool) : SimpleGraph Vertex where
  Adj := consecutive closed
  symm := fun i j => (by decide : ∀ c u v, consecutive c u v → consecutive c v u) closed i j
  loopless := ⟨fun i => (by decide : ∀ c u, ¬ consecutive c u u) closed i⟩

private instance (closed : Bool) (i j : Vertex) : Decidable ((graph closed).Adj i j) :=
  inferInstanceAs (Decidable (consecutive closed i j))

private def firstMate : Vertex → Vertex := ![1, 0, 3, 2]
private def secondMate : Vertex → Vertex := ![3, 2, 1, 0]

private def matchingFromMate (closed : Bool) (mate : Vertex → Vertex)
    (hInv : Function.Involutive mate) (hAdj : ∀ i, (graph closed).Adj i (mate i)) : (graph closed).Subgraph where
  verts := Set.univ
  Adj i j := mate i = j
  adj_sub := by rintro i j rfl; exact hAdj i
  edge_vert := fun _ => Set.mem_univ _
  symm := by rintro i j rfl; exact hInv i

private theorem mate_perfect (closed : Bool) (mate : Vertex → Vertex) (hInv : Function.Involutive mate)
    (hAdj : ∀ i, (graph closed).Adj i (mate i)) : (matchingFromMate closed mate hInv hAdj).IsPerfectMatching := by
  refine ⟨?_, fun _ => Set.mem_univ _⟩
  intro i _
  exact ⟨mate i, rfl, fun j h => (show mate i = j from h).symm⟩

/-- The two end edges of the path, also a matching of the square. -/
def firstMatching (closed : Bool) : (graph closed).Subgraph :=
  matchingFromMate closed firstMate (fun i => (by decide : ∀ j, firstMate (firstMate j) = j) i)
    (fun i => (by decide : ∀ c j, (graph c).Adj j (firstMate j)) closed i)

/-- The other pair of opposite edges of the square. -/
def secondMatching : (graph true).Subgraph :=
  matchingFromMate true secondMate (fun i => (by decide : ∀ j, secondMate (secondMate j) = j) i) (by decide)

theorem first_perfect (closed : Bool) : (firstMatching closed).IsPerfectMatching := by
  unfold firstMatching
  apply mate_perfect

theorem second_perfect : secondMatching.IsPerfectMatching := by
  unfold secondMatching
  apply mate_perfect

private theorem neighbors0 : ∀ c (j : Vertex), (graph c).Adj 0 j → j = 1 ∨ (j = 3 ∧ c = true) := by decide
private theorem neighbors1 : ∀ c (j : Vertex), (graph c).Adj 1 j → j = 0 ∨ j = 2 := by decide
private theorem neighbors2 : ∀ c (j : Vertex), (graph c).Adj 2 j → j = 1 ∨ j = 3 := by decide

private theorem mate_cases {closed : Bool} (M : (graph closed).Subgraph) (hM : M.IsPerfectMatching) :
    (∀ i, M.Adj i (firstMate i)) ∨ (closed = true ∧ ∀ i, M.Adj i (secondMate i)) := by
  obtain ⟨j, hj, _⟩ := hM.1 (hM.2 0)
  rcases neighbors0 closed j (M.adj_sub hj) with rfl | ⟨rfl, hc⟩
  · have h23 : M.Adj 2 3 := by
      obtain ⟨k, hk, _⟩ := hM.1 (hM.2 2)
      rcases neighbors2 closed k (M.adj_sub hk) with rfl | rfl
      · exact (by decide : (2 : Vertex) ≠ 0) (hM.1.eq_of_adj_left (M.symm hk) (M.symm hj)) |>.elim
      · exact hk
    left
    intro i
    fin_cases i
    exacts [hj, M.symm hj, h23, M.symm h23]
  · have h12 : M.Adj 1 2 := by
      obtain ⟨k, hk, _⟩ := hM.1 (hM.2 1)
      rcases neighbors1 closed k (M.adj_sub hk) with rfl | rfl
      · exact (by decide : (1 : Vertex) ≠ 3) (hM.1.eq_of_adj_left (M.symm hk) hj) |>.elim
      · exact hk
    right
    refine ⟨hc, ?_⟩
    intro i
    fin_cases i
    exacts [hj, h12, M.symm h12, M.symm hj]

private theorem eq_matchingFromMate {closed : Bool} (M : (graph closed).Subgraph) (hM : M.IsPerfectMatching)
    (mate : Vertex → Vertex) (hInv : Function.Involutive mate) (hAdj : ∀ i, (graph closed).Adj i (mate i))
    (h : ∀ i, M.Adj i (mate i)) : M = matchingFromMate closed mate hInv hAdj := by
  apply SimpleGraph.Subgraph.ext
  · ext i
    exact iff_of_true (hM.2 i) ((mate_perfect closed mate hInv hAdj).2 i)
  · funext i j
    apply propext
    change M.Adj i j ↔ mate i = j
    constructor
    · exact hM.1.eq_of_adj_left (h i)
    · rintro rfl
      exact h i

theorem path_perfect_unique (M : (graph false).Subgraph) (hM : M.IsPerfectMatching) :
    M = firstMatching false := by
  rcases mate_cases M hM with h | ⟨h, _⟩
  · exact eq_matchingFromMate M hM _ _ _ h
  · contradiction

theorem square_perfect_choices (M : (graph true).Subgraph) (hM : M.IsPerfectMatching) :
    M = firstMatching true ∨ M = secondMatching := by
  rcases mate_cases M hM with h | ⟨_, h⟩
  · exact Or.inl (eq_matchingFromMate M hM _ _ _ h)
  · exact Or.inr (eq_matchingFromMate M hM _ _ _ h)

private theorem first_edges (closed : Bool) :
    (firstMatching closed).edgeSet = {s((0 : Vertex), 1), s(2, 3)} := by
  ext e
  induction e using Sym2.ind with
  | h i j =>
    change firstMate i = j ↔ s(i, j) ∈ ({s(0, 1), s(2, 3)} : Set (Sym2 Vertex))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ i j, firstMate i = j ↔ s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3)) i j

private theorem second_edges : secondMatching.edgeSet = {s((0 : Vertex), 3), s(1, 2)} := by
  ext e
  induction e using Sym2.ind with
  | h i j =>
    change secondMate i = j ↔ s(i, j) ∈ ({s(0, 3), s(1, 2)} : Set (Sym2 Vertex))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ i j, secondMate i = j ↔ s(i, j) = s(0, 3) ∨ s(i, j) = s(1, 2)) i j

/-- With positive path weights, the end edge is forced and the middle edge is excluded.

Math Workspace anchor: h-9088f910da9ae11e -/
theorem path_marginals (w : Sym2 Vertex → ℝ) (hw : ∀ e ∈ (graph false).edgeSet, 0 < w e) :
    marginal (graph false) w s(0, 1) = 1 ∧ marginal (graph false) w s(1, 2) = 0 := by
  have hZ : partition (graph false) w ≠ 0 :=
    ne_of_gt (partition_pos w ⟨⟨firstMatching false, first_perfect false⟩⟩ hw)
  have h₀ (M : PerfectMatchings (graph false)) : indicator M s(0, 1) = 1 := by
    simp [indicator, path_perfect_unique M.val M.property, first_edges]
  have h₁ (M : PerfectMatchings (graph false)) : indicator M s(1, 2) = 0 := by
    have hn₀ : s((1 : Vertex), 2) ≠ s(0, 1) := by decide
    have hn₁ : s((1 : Vertex), 2) ≠ s(2, 3) := by decide
    simp [indicator, path_perfect_unique M.val M.property, first_edges, hn₀, hn₁]
  constructor
  · simp only [marginal, expectation, h₀, mul_one]
    change partition (graph false) w / partition (graph false) w = 1
    exact div_self hZ
  · simp [marginal, expectation, h₁]

/-- The complementary two-vertex minor gives one on the end edge and zero on the middle edge. -/
theorem path_pfaffian_ratios (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    let K := squareMatrix false a b c 0
    pfaffianFour K = a * c ∧
      K 0 1 * K 2 3 / pfaffianFour K = 1 ∧ K 1 2 * K 0 3 / pfaffianFour K = 0 := by
  dsimp only
  have hPf : pfaffianFour (squareMatrix false a b c 0) = a * c := by
    simpa using (oriented_square a b c 0).2.1
  rw [hPf]
  simp [squareMatrix, div_self (mul_ne_zero (ne_of_gt ha) (ne_of_gt hc))]

/-- The two complementary matchings of the square. -/
noncomputable def squareEquiv : Bool ≃ PerfectMatchings (graph true) := by
  let f : Bool → PerfectMatchings (graph true) := fun b =>
    if b then ⟨secondMatching, second_perfect⟩ else ⟨firstMatching true, first_perfect true⟩
  apply Equiv.ofBijective f
  constructor
  · have hNe : firstMatching true ≠ secondMatching := by
      intro h
      have hAdj : (firstMatching true).Adj 0 1 := rfl
      rw [h] at hAdj
      exact (by decide : (3 : Vertex) ≠ 1) hAdj
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (hNe (congrArg Subtype.val h)).elim
    · exact (hNe (congrArg Subtype.val h).symm).elim
    · rfl
  · intro M
    rcases square_perfect_choices M.val M.property with h | h
    · exact ⟨false, Subtype.ext h.symm⟩
    · exact ⟨true, Subtype.ext h.symm⟩

/-- The prescribed four rational weights, viewed as real weights on unordered edges. -/
noncomputable def squareWeights (e : Sym2 Vertex) : ℝ :=
  if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else if e = s(2, 3) then 3 else if e = s(0, 3) then 4 else 0

private theorem squareEquiv_false : (squareEquiv false).val = firstMatching true := rfl
private theorem squareEquiv_true : (squareEquiv true).val = secondMatching := rfl

private theorem square_weight_first : matchingWeight squareWeights (squareEquiv false) = 3 := by
  have h₀ : s((2 : Vertex), 3) ≠ s(0, 1) := by decide
  have h₁ : s((2 : Vertex), 3) ≠ s(1, 2) := by decide
  norm_num [matchingWeight, squareEquiv_false, first_edges, squareWeights, h₀, h₁, Ne.symm h₀]

private theorem square_weight_second : matchingWeight squareWeights (squareEquiv true) = 8 := by
  have h₀ : s((0 : Vertex), 3) ≠ s(0, 1) := by decide
  have h₁ : s((0 : Vertex), 3) ≠ s(1, 2) := by decide
  have h₂ : s((0 : Vertex), 3) ≠ s(2, 3) := by decide
  have h₃ : s((1 : Vertex), 2) ≠ s(0, 1) := by decide
  norm_num [matchingWeight, squareEquiv_true, second_edges, squareWeights, h₀, h₁, h₂, h₃]

private theorem square_expectation (X : PerfectMatchings (graph true) → ℝ) :
    expectation squareWeights X = (3 * X (squareEquiv false) + 8 * X (squareEquiv true)) / 11 := by
  letI : Fintype (PerfectMatchings (graph true)) := Fintype.ofFinite _
  unfold expectation partition
  rw [← Equiv.sum_comp squareEquiv (fun M => matchingWeight squareWeights M * X M),
    ← Equiv.sum_comp squareEquiv (matchingWeight squareWeights)]
  norm_num [Fintype.sum_bool, square_weight_first, square_weight_second, add_comm]

private theorem matching_memberships :
    (firstMatching true).Adj 0 1 ∧ (firstMatching true).Adj 2 3 ∧ ¬ (firstMatching true).Adj 1 2 ∧
      ¬ secondMatching.Adj 0 1 ∧ ¬ secondMatching.Adj 2 3 ∧ secondMatching.Adj 1 2 := by
  change firstMate 0 = 1 ∧ firstMate 2 = 3 ∧ firstMate 1 ≠ 2 ∧
    secondMate 0 ≠ 1 ∧ secondMate 2 ≠ 3 ∧ secondMate 1 = 2
  decide

/-- The three requested marginals for the weights (1,2,3,4).

Math Workspace anchor: h-e18eee9e100769f5 -/
theorem square_marginals :
    marginal (graph true) squareWeights s(0, 1) = 3 / 11 ∧
      marginal (graph true) squareWeights s(2, 3) = 3 / 11 ∧
      marginal (graph true) squareWeights s(1, 2) = 8 / 11 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := matching_memberships
  norm_num [marginal, square_expectation, indicator, squareEquiv_false, squareEquiv_true, h₁, h₂, h₃, h₄, h₅, h₆]

theorem square_joint_probabilities :
    expectation (G := graph true) squareWeights (fun M => indicator M s(0, 1) * indicator M s(2, 3)) = 3 / 11 ∧
      expectation (G := graph true) squareWeights (fun M => indicator M s(0, 1) * indicator M s(1, 2)) = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := matching_memberships
  norm_num [square_expectation, indicator, squareEquiv_false, squareEquiv_true, h₁, h₂, h₃, h₄, h₅, h₆]

theorem square_covariances :
    covariance (G := graph true) squareWeights (fun M => indicator M s(0, 1)) (fun M => indicator M s(2, 3)) =
      24 / 121 ∧
    covariance (G := graph true) squareWeights (fun M => indicator M s(0, 1)) (fun M => indicator M s(1, 2)) =
      -24 / 121 := by
  obtain ⟨h₁₂, h₃₄, h₂₃⟩ := square_marginals
  obtain ⟨h₁, h₂⟩ := square_joint_probabilities
  unfold marginal at h₁₂ h₃₄ h₂₃
  norm_num [covariance, h₁₂, h₃₄, h₂₃, h₁, h₂]

end MathLibrary.NetworkFlow.DimerMarginals.SmallGraphs
