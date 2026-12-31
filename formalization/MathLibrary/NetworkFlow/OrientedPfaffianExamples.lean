import MathLibrary.NetworkFlow.CompleteBipartiteDecomposition
import MathLibrary.NetworkFlow.TutteMatrixPolynomialExamples
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.OrientedPfaffian

open SimpleGraph Equiv TutteMatrix

section Square

variable {R : Type*} [CommRing R]

/-- The square is ordered clockwise. Only the orientation of the closing edge can change. -/
def squareMatrix (allClockwise : Bool) (w₁₂ w₂₃ w₃₄ w₁₄ : R) : Matrix (Fin 4) (Fin 4) R :=
  let w := if allClockwise then -w₁₄ else w₁₄
  !![0, w₁₂, 0, w; -w₁₂, 0, w₂₃, 0; 0, -w₂₃, 0, w₃₄; -w, 0, -w₃₄, 0]

/-- Whether the edge from the given vertex to the next clockwise vertex agrees with the boundary. -/
def agreesClockwise (allClockwise : Bool) (i : Fin 4) : Bool :=
  if i = 3 then allClockwise else true

/-- The first orientation has three agreeing edges. Its two terms have the same sign, and
reversing the closing edge makes the unit-weight terms cancel.

Math Workspace anchor: h-37687b83dd56ef0b -/
theorem oriented_square (w₁₂ w₂₃ w₃₄ w₁₄ : R) :
    (Finset.univ.filter (fun i => agreesClockwise false i = true)).card = 3 ∧
      pfaffianFour (squareMatrix false w₁₂ w₂₃ w₃₄ w₁₄) = w₁₂ * w₃₄ + w₁₄ * w₂₃ ∧
      pfaffianFour (squareMatrix true w₁₂ w₂₃ w₃₄ w₁₄) = w₁₂ * w₃₄ - w₁₄ * w₂₃ ∧
      pfaffianFour (squareMatrix true (1 : R) 1 1 1) = 0 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [pfaffian_four_formula]
    simp [squareMatrix]
  · rw [pfaffian_four_formula]
    simp [squareMatrix, sub_eq_add_neg]
  · rw [pfaffian_four_formula]
    simp [squareMatrix]

end Square

namespace K33

open TutteDeficiency.CompleteBipartite

abbrev Side := Fin 3
abbrev graph := completeBipartiteGraph Side Side

/-- The matching joining each left vertex to its image on the right. -/
def matching (p : Perm Side) : graph.Subgraph := matchingOfEmbedding p.toEmbedding

theorem matching_perfect (p : Perm Side) : (matching p).IsPerfectMatching := by
  refine ⟨embedding_isMatching p.toEmbedding, ?_⟩
  rintro (i | j)
  · trivial
  · exact ⟨p.symm j, p.apply_symm_apply j⟩

private theorem right_partner {M : graph.Subgraph} (hM : M.IsPerfectMatching) (i : Side) :
    ∃ j : Side, M.Adj (Sum.inl i) (Sum.inr j) := by
  obtain ⟨j, hj, _⟩ := hM.1 (hM.2 (Sum.inl i))
  cases j with
  | inl j =>
    exfalso
    simpa [graph, completeBipartiteGraph] using M.adj_sub hj
  | inr j => exact ⟨j, hj⟩

private theorem left_partner {M : graph.Subgraph} (hM : M.IsPerfectMatching) (j : Side) :
    ∃ i : Side, M.Adj (Sum.inl i) (Sum.inr j) := by
  obtain ⟨i, hi, _⟩ := hM.1 (hM.2 (Sum.inr j))
  cases i with
  | inl i => exact ⟨i, M.symm hi⟩
  | inr i =>
    exfalso
    simpa [graph, completeBipartiteGraph] using M.adj_sub hi

/-- Every perfect matching of the native complete bipartite graph determines exactly one permutation. -/
theorem matching_classification (M : graph.Subgraph) (hM : M.IsPerfectMatching) :
    ∃! p : Perm Side, matching p = M := by
  classical
  let f (i : Side) := (right_partner hM i).choose
  have hf (i : Side) : M.Adj (Sum.inl i) (Sum.inr (f i)) := (right_partner hM i).choose_spec
  have hInj : Function.Injective f := by
    intro i j hij
    have hj : M.Adj (Sum.inr (f i)) (Sum.inl j) := by rw [hij]; exact M.symm (hf j)
    exact Sum.inl.inj (hM.1.eq_of_adj_left (M.symm (hf i)) hj)
  have hSurj : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := left_partner hM j
    exact ⟨i, Sum.inr.inj (hM.1.eq_of_adj_left (hf i) hi)⟩
  let p := Equiv.ofBijective f ⟨hInj, hSurj⟩
  have hCross (i j : Side) : f i = j ↔ M.Adj (Sum.inl i) (Sum.inr j) := by
    constructor
    · rintro rfl
      exact hf i
    · intro h
      exact Sum.inr.inj (hM.1.eq_of_adj_left (hf i) h)
  refine ⟨p, ?_, ?_⟩
  · apply SimpleGraph.Subgraph.ext
    · ext x
      exact iff_of_true ((matching_perfect p).2 x) (hM.2 x)
    · funext x y
      apply propext
      cases x <;> cases y
      · exact iff_of_false id (fun h => by simpa [graph, completeBipartiteGraph] using M.adj_sub h)
      · exact hCross _ _
      · exact (hCross _ _).trans (M.symm.iff _ _)
      · exact iff_of_false id (fun h => by simpa [graph, completeBipartiteGraph] using M.adj_sub h)
  · intro q hq
    apply Equiv.ext
    intro i
    have hAdj : (matching q).Adj (Sum.inl i) (Sum.inr (q i)) := rfl
    rw [hq] at hAdj
    exact ((hCross i (q i)).mpr hAdj).symm

private def baseInterleaving : Perm (Fin 6) :=
  Equiv.swap 1 2 * Equiv.swap 1 4 * Equiv.swap 1 3

abbrev groupedVertices : Side ⊕ Side ≃ Fin 6 := finSumFinEquiv

/-- The sequence of the three canonical pairs, encoded as a permutation of the grouped vertices. -/
def matchingOrder (p : Perm Side) : Perm (Fin 6) :=
  groupedVertices.permCongr (Equiv.sumCongr (Equiv.refl Side) p) * baseInterleaving

theorem matchingOrder_pairs (p : Perm Side) :
    matchingOrder p 0 = groupedVertices (.inl 0) ∧ matchingOrder p 1 = groupedVertices (.inr (p 0)) ∧
    matchingOrder p 2 = groupedVertices (.inl 1) ∧ matchingOrder p 3 = groupedVertices (.inr (p 1)) ∧
    matchingOrder p 4 = groupedVertices (.inl 2) ∧ matchingOrder p 5 = groupedVertices (.inr (p 2)) := by
  have h₀ : baseInterleaving 0 = groupedVertices (.inl 0) := by decide
  have h₁ : baseInterleaving 1 = groupedVertices (.inr 0) := by decide
  have h₂ : baseInterleaving 2 = groupedVertices (.inl 1) := by decide
  have h₃ : baseInterleaving 3 = groupedVertices (.inr 1) := by decide
  have h₄ : baseInterleaving 4 = groupedVertices (.inl 2) := by decide
  have h₅ : baseInterleaving 5 = groupedVertices (.inr 2) := by decide
  simp [matchingOrder, h₀, h₁, h₂, h₃, h₄, h₅]

/-- A Boolean assigns the direction to each of the nine edges from left to right. -/
def edgeSign (orientation : Side → Side → Bool) (i j : Side) : ℤ :=
  if orientation i j then 1 else -1

/-- The coefficient of the matching monomial in the ordered Pfaffian expansion. -/
def coefficient (orientation : Side → Side → Bool) (p : Perm Side) : ℤ :=
  ((Perm.sign (matchingOrder p) : ℤˣ) : ℤ) * ∏ i : Side, edgeSign orientation i (p i)

theorem coefficient_formula (orientation : Side → Side → Bool) (p : Perm Side) :
    coefficient orientation p = -((Perm.sign p : ℤˣ) : ℤ) * ∏ i : Side, edgeSign orientation i (p i) := by
  have hbase : Perm.sign baseInterleaving = -1 := by
    simp [baseInterleaving, Perm.sign_swap (by decide : (1 : Fin 6) ≠ 2),
      Perm.sign_swap (by decide : (1 : Fin 6) ≠ 4), Perm.sign_swap (by decide : (1 : Fin 6) ≠ 3)]
  simp [coefficient, matchingOrder, Perm.sign_permCongr, Perm.sign_sumCongr, hbase]

private def listedPermutation : Fin 6 → Perm Side :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1]

private theorem listedPermutation_bijective : Function.Bijective listedPermutation := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by norm_num [Fintype.card_perm, Nat.factorial]⟩
  intro i j h
  have distinguish : ∀ u v : Fin 6,
      listedPermutation u 0 = listedPermutation v 0 →
      listedPermutation u 1 = listedPermutation v 1 → u = v := by decide
  exact distinguish i j (congrArg (fun p : Perm Side => p 0) h) (congrArg (fun p : Perm Side => p 1) h)

private theorem edgeSign_squared (orientation : Side → Side → Bool) (i j : Side) :
    edgeSign orientation i j ^ 2 = 1 := by
  cases h : orientation i j <;> norm_num [edgeSign, h]

theorem coefficient_sign (orientation : Side → Side → Bool) (p : Perm Side) :
    coefficient orientation p = 1 ∨ coefficient orientation p = -1 := by
  have hSign : (-((Perm.sign p : ℤˣ) : ℤ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Perm.sign p) with h | h <;> norm_num [h]
  have hSquare : coefficient orientation p ^ 2 = 1 := by
    rw [coefficient_formula, mul_pow, hSign, ← Finset.prod_pow]
    simp [edgeSign_squared]
  exact Int.eq_one_or_neg_one_of_mul_eq_one (by simpa [pow_two] using hSquare)

private theorem coefficient_table (orientation : Side → Side → Bool) :
    let s := edgeSign orientation
    (fun j => coefficient orientation (listedPermutation j)) =
      ![-(s 0 0 * s 1 1 * s 2 2), s 0 1 * s 1 0 * s 2 2, s 0 2 * s 1 1 * s 2 0,
        s 0 0 * s 1 2 * s 2 1, -(s 0 2 * s 1 0 * s 2 1), -(s 0 1 * s 1 2 * s 2 0)] := by
  dsimp only
  funext j
  fin_cases j <;> rw [coefficient_formula] <;>
    simp [listedPermutation, Fin.prod_univ_three, Equiv.swap_apply_def, Perm.mul_apply]

/-- The six matching coefficients always multiply to minus one. -/
theorem coefficient_product (orientation : Side → Side → Bool) :
    ∏ p : Perm Side, coefficient orientation p = -1 := by
  rw [← listedPermutation_bijective.prod_comp (coefficient orientation)]
  rw [coefficient_table]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
  calc
    _ = -(∏ i : Side, ∏ j : Side, edgeSign orientation i j ^ 2) := by
      simp only [Fin.prod_univ_three]
      ring
    _ = -1 := by simp [edgeSign_squared]

/-- No orientation of the nine edges can give a common coefficient sign to all six matchings.

Math Workspace anchor: h-8e7ffd4f056ca19f -/
theorem no_constant_sign (orientation : Side → Side → Bool) :
    ¬ ∃ c : ℤ, ∀ p : Perm Side, coefficient orientation p = c := by
  rintro ⟨c, hc⟩
  have h := coefficient_product orientation
  simp only [hc, Finset.prod_const, Finset.card_univ] at h
  have hCard : Fintype.card (Perm Side) = 6 := by norm_num [Fintype.card_perm, Nat.factorial]
  rw [hCard] at h
  have hn : 0 ≤ c ^ 6 := by positivity
  omega

end K33

end MathLibrary.NetworkFlow.OrientedPfaffian
