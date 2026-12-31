import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open SimpleGraph Matrix

namespace MathLibrary.NetworkFlow.OrientedPfaffian

variable {V : Type*}

/-- Reverse edges at one vertex, with the Boolean indicating agreement with the ordered edge. -/
noncomputable def reverseAt (orientation : V → V → Bool) (v i j : V) : Bool :=
  if i = v ∨ j = v then !(orientation i j) else orientation i j

/-- Count occurrences in a cyclic walk, so edges traversed more than once are counted each time. -/
def boundaryAgreement {n : ℕ} (boundary : Fin n → V) (orientation : V → V → Bool) : ℕ :=
  ∑ i, if orientation (boundary i) (boundary (finRotate n i)) = true then 1 else 0

/-- A vertex reversal preserves face parity for every closed boundary walk in the graph.

Math Workspace anchor: h-4b67645ec9d54565 -/
theorem boundary_parity_reverse {G : SimpleGraph V} {n : ℕ} (boundary : Fin n → V)
    (hWalk : ∀ i, G.Adj (boundary i) (boundary (finRotate n i)))
    (orientation : V → V → Bool) (v : V) :
    boundaryAgreement boundary (reverseAt orientation v) % 2 = boundaryAgreement boundary orientation % 2 := by
  classical
  let outgoing (i : Fin n) : ℕ := if boundary i = v then 1 else 0
  let incoming (i : Fin n) : ℕ := outgoing (finRotate n i)
  let agrees (i : Fin n) := orientation (boundary i) (boundary (finRotate n i)) = true
  let newAgreement (i : Fin n) := reverseAt orientation v (boundary i) (boundary (finRotate n i)) = true
  let both (i : Fin n) : ℕ := if (boundary i = v ∨ boundary (finRotate n i) = v) ∧ agrees i then 1 else 0
  have hAt (i : Fin n) :
      (if newAgreement i then 1 else 0) + 2 * both i = (if agrees i then 1 else 0) + outgoing i + incoming i := by
    have hne := (hWalk i).ne
    by_cases hi : boundary i = v <;> by_cases hj : boundary (finRotate n i) = v
    · exact (hne (hi.trans hj.symm)).elim
    all_goals
      by_cases h : orientation (boundary i) (boundary (finRotate n i)) = true
      · simp only [newAgreement, reverseAt, agrees, both, outgoing, incoming, h]
        simp [hi, hj]
      · have hFalse := Bool.eq_false_of_not_eq_true h
        simp only [newAgreement, reverseAt, agrees, both, outgoing, incoming, hFalse]
        simp [hi, hj]
  have hSum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hAt i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
  have hIncoming : (∑ i, incoming i) = ∑ i, outgoing i := Equiv.sum_comp (finRotate n) outgoing
  change boundaryAgreement boundary (reverseAt orientation v) + 2 * (∑ i, both i) =
    boundaryAgreement boundary orientation + (∑ i, outgoing i) + ∑ i, incoming i at hSum
  rw [hIncoming] at hSum
  omega

section MatchingPairs

variable {G : SimpleGraph V} {M : G.Subgraph}

private noncomputable def partner (hM : M.IsPerfectMatching) (v : V) : V :=
  (hM.1 (hM.2 v)).exists.choose

private theorem partner_adj (hM : M.IsPerfectMatching) (v : V) : M.Adj v (partner hM v) :=
  (hM.1 (hM.2 v)).exists.choose_spec

private theorem partner_involutive (hM : M.IsPerfectMatching) (v : V) : partner hM (partner hM v) = v :=
  hM.1.eq_of_adj_left (partner_adj hM (partner hM v)) (M.symm (partner_adj hM v))

private theorem partner_ne (hM : M.IsPerfectMatching) (v : V) : v ≠ partner hM v :=
  (M.adj_sub (partner_adj hM v)).ne

variable [LinearOrder V]

private abbrev First (hM : M.IsPerfectMatching) := {v : V // v < partner hM v}

private noncomputable def pairedVertices (hM : M.IsPerfectMatching) : First hM × Bool ≃ V where
  toFun pair := if pair.2 then partner hM pair.1.val else pair.1.val
  invFun v :=
    if h : v < partner hM v then (⟨v, h⟩, false)
    else (⟨partner hM v, by rw [partner_involutive]; exact lt_of_le_of_ne (le_of_not_gt h) (partner_ne hM v).symm⟩, true)
  left_inv := by
    rintro ⟨⟨v, h⟩, b⟩
    cases b
    · simp [h]
    · have hp : ¬ partner hM v < v := not_lt_of_gt h
      simp [hp, partner_involutive]
  right_inv := by
    intro v
    by_cases h : v < partner hM v <;> simp [h, partner_involutive]

/-- The permutation from sorted vertices to the matching's lexicographically ordered pairs.
Each pair starts at its smaller endpoint, and the pairs are sorted by that endpoint. -/
noncomputable def pairingPermutation [Fintype V] (hM : M.IsPerfectMatching) : Equiv.Perm V := by
  letI : Fintype (First hM) := Fintype.ofFinite _
  let packed : Lex (First hM × Bool) ≃ V := ofLex.trans (pairedVertices hM)
  let toSorted := Fintype.orderIsoFinOfCardEq V rfl
  let toPairs := Fintype.orderIsoFinOfCardEq (Lex (First hM × Bool)) (Fintype.card_congr packed)
  exact toSorted.symm.toEquiv.trans (toPairs.toEquiv.trans packed)

omit [LinearOrder V] in
private theorem unique_incident (hM : M.IsPerfectMatching) (v : V) :
    ∃! e : Sym2 V, e ∈ M.edgeSet ∧ v ∈ e := by
  refine ⟨s(v, partner hM v), ⟨M.mem_edgeSet.mpr (partner_adj hM v), by simp⟩, ?_⟩
  intro e he
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he.2
  have hw : w = partner hM v := hM.1.eq_of_adj_left (M.mem_edgeSet.mp he.1) (partner_adj hM v)
  rw [hw]

end MatchingPairs

section MatrixReversal

variable {R : Type*} [CommRing R]

private noncomputable def vertexFactor (v i : V) : R := if i = v then -1 else 1

/-- The weighted oriented matrix after the reversal, by multiplying its row and column at the vertex by minus one. -/
noncomputable def reverseMatrixAt (A : Matrix V V R) (v : V) : Matrix V V R :=
  fun i j => vertexFactor v i * A i j * vertexFactor v j

theorem reverseMatrixAt_entry (A : Matrix V V R) (v : V) {i j : V} (hne : i ≠ j) :
    reverseMatrixAt A v i j = if i = v ∨ j = v then -A i j else A i j := by
  classical
  by_cases hi : i = v <;> by_cases hj : j = v
  · exact (hne (hi.trans hj.symm)).elim
  all_goals simp [reverseMatrixAt, vertexFactor, hi, hj]

theorem det_reverseMatrixAt [Fintype V] (A : Matrix V V R) (v : V) :
    (reverseMatrixAt A v).det = A.det := by
  classical
  have hMatrix : reverseMatrixAt A v = Matrix.diagonal (vertexFactor v) * A * Matrix.diagonal (vertexFactor v) := by
    ext i j
    simp [reverseMatrixAt, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hDiag : (Matrix.diagonal (vertexFactor v) : Matrix V V R).det = -1 := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single v]
    · simp [vertexFactor]
    · intro i _ hi
      simp [vertexFactor, hi]
    · simp
  rw [hMatrix, Matrix.det_mul, Matrix.det_mul, hDiag]
  simp

variable [LinearOrder V] [Fintype V]

/-- The perfect matchings indexed as subgraphs of the support graph. -/
abbrev PerfectMatchings (G : SimpleGraph V) := {M : G.Subgraph // M.IsPerfectMatching}

private noncomputable def orderedEntry (A : Matrix V V R) (e : Sym2 V) : R :=
  A (min e.out.1 e.out.2) (max e.out.1 e.out.2)

/-- The Pfaffian term of an actual perfect matching, with the canonical pairing sign. -/
noncomputable def matchingTerm {G : SimpleGraph V} (A : Matrix V V R) (M : PerfectMatchings G) : R :=
  (((Equiv.Perm.sign (pairingPermutation M.property) : ℤˣ) : ℤ) : R) *
    ∏ e ∈ M.val.edgeSet.toFinset, orderedEntry A e

/-- The Pfaffian expansion over perfect matchings of the graph. Matrix entries at nonedges
are omitted, as in an oriented weighted adjacency matrix. -/
noncomputable def supportedPfaffian (G : SimpleGraph V) (A : Matrix V V R) : R := by
  letI : Fintype (PerfectMatchings G) := Fintype.ofFinite _
  exact ∑ M : PerfectMatchings G, matchingTerm A M

private noncomputable def incidentFactor (v : V) (e : Sym2 V) : R := if v ∈ e then -1 else 1

omit [Fintype V] in
private theorem reverse_ordered_entry {G : SimpleGraph V} {M : G.Subgraph} (A : Matrix V V R) (v : V)
    {e : Sym2 V} (he : e ∈ M.edgeSet) :
    orderedEntry (reverseMatrixAt A v) e = incidentFactor v e * orderedEntry A e := by
  have hPair : s(e.out.1, e.out.2) = e := e.out_eq
  have he' : s(e.out.1, e.out.2) ∈ M.edgeSet := by rwa [hPair]
  have hAdj : M.Adj e.out.1 e.out.2 := M.mem_edgeSet.mp he'
  have hEndpoint : v ∈ e ↔ v = e.out.1 ∨ v = e.out.2 := by
    calc
      v ∈ e ↔ v ∈ s(e.out.1, e.out.2) := by rw [hPair]
      _ ↔ _ := Sym2.mem_iff
  rcases le_total e.out.1 e.out.2 with hle | hle
  · rw [orderedEntry, min_eq_left hle, max_eq_right hle, reverseMatrixAt_entry A v (M.adj_sub hAdj).ne]
    have hMem : v ∈ e ↔ e.out.1 = v ∨ e.out.2 = v := by simpa [eq_comm] using hEndpoint
    by_cases hv : v ∈ e <;> simp [orderedEntry, min_eq_left hle, max_eq_right hle, incidentFactor, hv, ← hMem]
  · rw [orderedEntry, min_eq_right hle, max_eq_left hle, reverseMatrixAt_entry A v (M.adj_sub hAdj).ne.symm]
    have hMem : v ∈ e ↔ e.out.2 = v ∨ e.out.1 = v := by simpa [eq_comm, or_comm] using hEndpoint
    by_cases hv : v ∈ e <;> simp [orderedEntry, min_eq_right hle, max_eq_left hle, incidentFactor, hv, ← hMem]

/-- Exactly one matching factor changes sign at any vertex, even when other edges repeat in a face. -/
theorem matchingTerm_reverse {G : SimpleGraph V} (A : Matrix V V R) (M : PerfectMatchings G) (v : V) :
    matchingTerm (reverseMatrixAt A v) M = -matchingTerm A M := by
  obtain ⟨e, he, hOnly⟩ := unique_incident M.property v
  have hEntries : ∏ b ∈ M.val.edgeSet.toFinset, orderedEntry (reverseMatrixAt A v) b =
      ∏ b ∈ M.val.edgeSet.toFinset, incidentFactor v b * orderedEntry A b := by
    exact Finset.prod_congr rfl (fun b hb => reverse_ordered_entry A v (Set.mem_toFinset.mp hb))
  have hFactors : (∏ b ∈ M.val.edgeSet.toFinset, incidentFactor v b : R) = -1 := by
    rw [Finset.prod_eq_single_of_mem e (Set.mem_toFinset.mpr he.1)]
    · simp [incidentFactor, he.2]
    · intro b hb hne
      have hNot : v ∉ b := fun h => hne (hOnly b ⟨Set.mem_toFinset.mp hb, h⟩)
      simp [incidentFactor, hNot]
  simp only [matchingTerm, hEntries, Finset.prod_mul_distrib, hFactors, neg_one_mul, mul_neg]

/-- Reversing the edges adjacent to one vertex negates the whole Pfaffian. -/
theorem supportedPfaffian_reverse (G : SimpleGraph V) (A : Matrix V V R) (v : V) :
    supportedPfaffian G (reverseMatrixAt A v) = -supportedPfaffian G A := by
  simp only [supportedPfaffian, matchingTerm_reverse, Finset.sum_neg_distrib]

end MatrixReversal

theorem abs_supportedPfaffian_reverse [LinearOrder V] [Fintype V]
    (G : SimpleGraph V) (A : Matrix V V ℝ) (v : V) :
    |supportedPfaffian G (reverseMatrixAt A v)| = |supportedPfaffian G A| := by
  rw [supportedPfaffian_reverse, abs_neg]

end MathLibrary.NetworkFlow.OrientedPfaffian
