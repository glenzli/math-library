import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.SetTheory.Cardinal.Finite

/-! # Recovering degree multiplicities from star homomorphisms -/

set_option autoImplicit false
set_option warningAsError true

open SimpleGraph
open scoped BigOperators Polynomial

namespace MathLibrary.Combinatorics.StarProbe

variable {V W : Type*}

/-- The actual complete bipartite graph with a singleton center side. -/
abbrev star (r : ℕ) : SimpleGraph (Unit ⊕ Fin r) :=
  completeBipartiteGraph Unit (Fin r)

section Fiber

variable (G : SimpleGraph V)

/-- A homomorphism chooses the image of the center and independently chooses
one neighbor for each of the leaves.

Math Workspace anchor: h-221513abf7209e27 -/
def hom_equiv_center (r : ℕ) :
    (star r →g G) ≃ Σ v : V, Fin r → G.neighborSet v where
  toFun f := ⟨f (.inl ()), fun i =>
    ⟨f (.inr i), f.map_adj (by simp [star] : (star r).Adj (.inl ()) (.inr i))⟩⟩
  invFun data :=
    { toFun := Sum.elim (fun _ => data.1) (fun i => (data.2 i).val)
      map_rel' := by
        rintro (a | i) (b | j) h
        · simp [star] at h
        · exact (data.2 j).property
        · exact G.symm (data.2 i).property
        · simp [star] at h }
  left_inv f := by
    apply RelHom.ext
    rintro (u | i)
    · cases u
      rfl
    · rfl
  right_inv := by
    rintro ⟨v, f⟩
    rfl

end Fiber

section Moments

variable (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The total homomorphism count of the actual star is the degree power sum.

Math Workspace anchor: h-221513abf7209e27 -/
theorem card_star_hom (r : ℕ) :
    Nat.card (star r →g G) = ∑ v, G.degree v ^ r := by
  rw [Nat.card_congr (hom_equiv_center G r), Nat.card_eq_fintype_card]
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, card_neighborSet_eq_degree]

/-- The probe with no leaves has one homomorphism for each target vertex.

Math Workspace anchor: h-221513abf7209e27 -/
theorem card_star_zero : Nat.card (star 0 →g G) = Fintype.card V := by
  rw [card_star_hom]
  simp

/-- The number of actual target vertices of the given degree. -/
def degree_count (j : ℕ) : ℕ :=
  ((Finset.univ : Finset V).filter fun v => G.degree v = j).card

private theorem degree_count_zero_of_absent (j : ℕ) (h : ∀ v, G.degree v ≠ j) :
    degree_count G j = 0 := by
  have empty : ((Finset.univ : Finset V).filter fun v => G.degree v = j) = ∅ :=
    Finset.filter_false_of_mem fun v _ => h v
  rw [degree_count, empty, Finset.card_empty]

private theorem degree_count_zero_of_card_le (j : ℕ) (h : Fintype.card V ≤ j) :
    degree_count G j = 0 :=
  degree_count_zero_of_absent G j fun v => ne_of_lt ((G.degree_lt_card_verts v).trans_le h)

private def degree_node {n : ℕ} (i : Fin n) : ℚ := i.val

private theorem degree_node_injective {n : ℕ} : Function.Injective (@degree_node n) := by
  intro i j h
  apply Fin.ext
  exact Nat.cast_injective (R := ℚ) h

/-- The cardinal Lagrange polynomial at the integer degree node `j`. -/
noncomputable def degree_indicator {n : ℕ} (j : Fin n) : ℚ[X] :=
  Lagrange.basis Finset.univ degree_node j

/-- The exact product of normalized factors at the other integer degree nodes.

Math Workspace anchor: h-221513abf7209e27 -/
theorem degree_indicator_eval_product {n : ℕ} (j : Fin n) (x : ℚ) :
    (degree_indicator j).eval x =
      ∏ i ∈ (Finset.univ : Finset (Fin n)).erase j,
        (x - (i.val : ℚ)) / ((j.val : ℚ) - (i.val : ℚ)) := by
  simp only [degree_indicator, Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, degree_node,
    div_eq_mul_inv, mul_comm]

/-- The degree polynomial evaluates to the Kronecker indicator on the degree nodes.

Math Workspace anchor: h-221513abf7209e27 -/
theorem degree_indicator_eval {n : ℕ} (j k : Fin n) :
    (degree_indicator j).eval (k.val : ℚ) = if k = j then 1 else 0 := by
  by_cases h : k = j
  · subst k
    rw [if_pos rfl]
    exact Lagrange.eval_basis_self (s := Finset.univ) (v := degree_node)
      degree_node_injective.injOn (Finset.mem_univ j)
  · rw [if_neg h]
    exact Lagrange.eval_basis_of_ne (s := Finset.univ) (v := degree_node)
      (Ne.symm h) (Finset.mem_univ k)

/-- The polynomial uses powers with exponents smaller than the number of nodes.

Math Workspace anchor: h-221513abf7209e27 -/
theorem degree_indicator_natDegree {n : ℕ} (j : Fin n) :
    (degree_indicator j).natDegree = n - 1 := by
  simpa only [degree_indicator, Finset.card_univ, Fintype.card_fin] using
    (Lagrange.natDegree_basis (s := Finset.univ) (v := degree_node)
      degree_node_injective.injOn (Finset.mem_univ j))

/-- A degree multiplicity is the explicit coefficient-weighted linear combination
of the star counts of orders below the degree bound.

Math Workspace anchor: h-221513abf7209e27 -/
theorem degree_count_eq_star_combination (n : ℕ) (hdeg : ∀ v, G.degree v < n) (j : Fin n) :
    (degree_count G j.val : ℚ) =
      ∑ r ∈ Finset.range n, (degree_indicator j).coeff r * (Nat.card (star r →g G) : ℚ) := by
  have degreeBound : (degree_indicator j).natDegree < n := by
    rw [degree_indicator_natDegree]
    exact Nat.sub_lt (Nat.zero_lt_of_lt j.isLt) (by decide)
  calc
    _ = ∑ v, if G.degree v = j.val then (1 : ℚ) else 0 :=
      (Finset.sum_boole (fun v : V => G.degree v = j.val) Finset.univ).symm
    _ = ∑ v, (degree_indicator j).eval (G.degree v : ℚ) := by
      apply Finset.sum_congr rfl
      intro v _
      let k : Fin n := ⟨G.degree v, hdeg v⟩
      have hk : k = j ↔ G.degree v = j.val := Fin.ext_iff
      change (if k.val = j.val then (1 : ℚ) else 0) = (degree_indicator j).eval (k.val : ℚ)
      rw [degree_indicator_eval]
      by_cases h : k = j
      · rw [if_pos h, if_pos (hk.mp h)]
      · rw [if_neg h, if_neg (mt hk.mpr h)]
    _ = ∑ v, ∑ r ∈ Finset.range n, (degree_indicator j).coeff r * (G.degree v : ℚ)^r := by
      apply Finset.sum_congr rfl
      intro v _
      exact Polynomial.eval_eq_sum_range' degreeBound _
    _ = ∑ r ∈ Finset.range n, (degree_indicator j).coeff r * ∑ v, (G.degree v : ℚ)^r := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      exact (Finset.mul_sum _ _ _).symm
    _ = _ := by simp only [card_star_hom, Nat.cast_sum, Nat.cast_pow]

/-- Equal degree multiplicities give equal star counts via the power-sum expression. -/
theorem card_star_hom_eq_sum_degree_counts (n : ℕ) (hdeg : ∀ v, G.degree v < n) (r : ℕ) :
    Nat.card (star r →g G) = ∑ j ∈ Finset.range n, degree_count G j * j^r := by
  have hmaps : ∀ v ∈ (Finset.univ : Finset V), G.degree v ∈ Finset.range n :=
    fun v _ => Finset.mem_range.mpr (hdeg v)
  rw [card_star_hom]
  calc
    _ = ∑ j ∈ Finset.range n, ∑ _v ∈ (Finset.univ : Finset V).filter (fun v => G.degree v = j), j^r :=
      (Finset.sum_fiberwise_of_maps_to' hmaps (fun j => j^r)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_const, Nat.nsmul_eq_mul, degree_count]

section Comparison

variable (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]

/-- For equally sized target graphs, the first `n` star counts determine all degree multiplicities.

Math Workspace anchor: h-221513abf7209e27 -/
theorem degree_counts_eq_of_star_counts (hsize : Fintype.card V = Fintype.card W)
    (hstar : ∀ r < Fintype.card V, Nat.card (star r →g G) = Nat.card (star r →g H)) :
    ∀ j, degree_count G j = degree_count H j := by
  have hleft : ∀ v, G.degree v < Fintype.card V := G.degree_lt_card_verts
  have hright : ∀ w, H.degree w < Fintype.card V :=
    fun w => by simpa only [hsize] using H.degree_lt_card_verts w
  intro j
  by_cases hj : j < Fintype.card V
  · let i : Fin (Fintype.card V) := ⟨j, hj⟩
    apply Nat.cast_injective (R := ℚ)
    change (degree_count G i.val : ℚ) = (degree_count H i.val : ℚ)
    rw [degree_count_eq_star_combination G _ hleft i, degree_count_eq_star_combination H _ hright i]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hstar r (Finset.mem_range.mp hr)]
  · have hleft_card : Fintype.card V ≤ j := Nat.le_of_not_gt hj
    have hright_card : Fintype.card W ≤ j := hsize ▸ hleft_card
    exact (degree_count_zero_of_card_le G j hleft_card).trans
      (degree_count_zero_of_card_le H j hright_card).symm

/-- All degree multiplicities determine the full sequence of star counts. -/
theorem star_counts_eq_of_degree_counts (hsize : Fintype.card V = Fintype.card W)
    (hcount : ∀ j, degree_count G j = degree_count H j) :
    ∀ r, Nat.card (star r →g G) = Nat.card (star r →g H) := by
  have hright : ∀ w, H.degree w < Fintype.card V :=
    fun w => by simpa only [hsize] using H.degree_lt_card_verts w
  intro r
  rw [card_star_hom_eq_sum_degree_counts G _ G.degree_lt_card_verts r,
    card_star_hom_eq_sum_degree_counts H _ hright r]
  simp only [hcount]

end Comparison
end Moments

section Refinement

variable (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- One refinement of a coloring compares old colors and actual neighbor counts
in every old color class. -/
def same_after_refinement {C : Type*} [DecidableEq C] (initial : V → C) (u v : V) : Prop :=
  initial u = initial v ∧ ∀ c,
    ((G.neighborFinset u).filter (fun x => initial x = c)).card =
      ((G.neighborFinset v).filter (fun x => initial x = c)).card

/-- Starting with one color gives precisely the degree partition.

Math Workspace anchor: h-221513abf7209e27 -/
theorem uniform_refinement_iff (u v : V) :
    same_after_refinement G (fun _ => ()) u v ↔ G.degree u = G.degree v := by
  have allNeighbors (a : V) :
      (G.neighborFinset a).filter (fun _ => () = ()) = G.neighborFinset a :=
    Finset.filter_true_of_mem (fun _ _ => rfl)
  constructor
  · intro h
    have counts := h.2 ()
    change ((G.neighborFinset u).filter (fun _ => () = ())).card =
      ((G.neighborFinset v).filter (fun _ => () = ())).card at counts
    rw [allNeighbors u, allNeighbors v] at counts
    exact counts
  · intro h
    refine ⟨rfl, ?_⟩
    intro c
    cases c
    change ((G.neighborFinset u).filter (fun _ => () = ())).card =
      ((G.neighborFinset v).filter (fun _ => () = ())).card
    rw [allNeighbors u, allNeighbors v]
    exact h

end Refinement

section Joint

variable (G : SimpleGraph V) (H : SimpleGraph W)

/-- The actual neighbors of a vertex in the left summand are its original neighbors. -/
private def sum_left_neighbors (v : V) :
    (G.sum H).neighborSet (.inl v) ≃ G.neighborSet v where
  toFun neighbor := match neighbor with
    | ⟨.inl u, hu⟩ => ⟨u, hu⟩
    | ⟨.inr _, hu⟩ => by simp [SimpleGraph.sum] at hu
  invFun neighbor := ⟨.inl neighbor.val, neighbor.property⟩
  left_inv := by
    rintro ⟨u, hu⟩
    cases u with
    | inl a => rfl
    | inr b => simp [SimpleGraph.sum] at hu
  right_inv := by
    rintro ⟨u, hu⟩
    rfl

variable [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]

local instance sum_adj_decidable : DecidableRel (G.sum H).Adj :=
  fun a b => match a, b with
    | .inl x, .inl y => inferInstanceAs (Decidable (G.Adj x y))
    | .inr x, .inr y => inferInstanceAs (Decidable (H.Adj x y))
    | .inl _, .inr _ => isFalse (by simp [SimpleGraph.sum])
    | .inr _, .inl _ => isFalse (by simp [SimpleGraph.sum])

private theorem degree_sum_left (v : V) :
    (G.sum H).degree (.inl v) = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (sum_left_neighbors G H v)

private theorem degree_sum_right (w : W) :
    (G.sum H).degree (.inr w) = H.degree w := by
  have h := (SimpleGraph.Iso.sumComm (G := G) (H := H)).degree_eq (.inr w)
  change (H.sum G).degree (.inl w) = (G.sum H).degree (.inr w) at h
  exact h.symm.trans (degree_sum_left H G w)

/-- Each class after one round from a uniform coloring on the actual disjoint
sum has the same number of vertices from the left and right summands. -/
noncomputable def first_round_balanced : Prop := by
  classical
  exact ∀ u : V ⊕ W,
    ((Finset.univ : Finset V).filter
      (fun v => same_after_refinement (G.sum H) (fun _ => ()) u (.inl v))).card =
    ((Finset.univ : Finset W).filter
      (fun w => same_after_refinement (G.sum H) (fun _ => ()) u (.inr w))).card

/-- First-round classes on the disjoint sum are balanced precisely when the two degree histograms agree.

Math Workspace anchor: h-221513abf7209e27 -/
theorem first_round_balanced_iff_degree_counts :
    first_round_balanced G H ↔ ∀ j, degree_count G j = degree_count H j := by
  classical
  have leftCount (u : V ⊕ W) :
      ((Finset.univ : Finset V).filter
        (fun v => same_after_refinement (G.sum H) (fun _ => ()) u (.inl v))).card =
        degree_count G ((G.sum H).degree u) := by
    unfold degree_count
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, uniform_refinement_iff, degree_sum_left]
    exact eq_comm
  have rightCount (u : V ⊕ W) :
      ((Finset.univ : Finset W).filter
        (fun w => same_after_refinement (G.sum H) (fun _ => ()) u (.inr w))).card =
        degree_count H ((G.sum H).degree u) := by
    unfold degree_count
    apply congrArg Finset.card
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, uniform_refinement_iff, degree_sum_right]
    exact eq_comm
  unfold first_round_balanced
  simp only [leftCount, rightCount]
  constructor
  · intro h j
    by_cases hv : ∃ v, G.degree v = j
    · obtain ⟨v, hv⟩ := hv
      simpa only [degree_sum_left, hv] using h (.inl v)
    · by_cases hw : ∃ w, H.degree w = j
      · obtain ⟨w, hw⟩ := hw
        simpa only [degree_sum_right, hw] using h (.inr w)
      · exact (degree_count_zero_of_absent G j (fun v he => hv ⟨v, he⟩)).trans
          (degree_count_zero_of_absent H j (fun w he => hw ⟨w, he⟩)).symm
  · intro h u
    exact h ((G.sum H).degree u)

/-- The prescribed star probes decide first-round balance for equally sized graphs.

Math Workspace anchor: h-221513abf7209e27 -/
theorem star_counts_iff_first_round_balance (hsize : Fintype.card V = Fintype.card W) :
    (∀ r < Fintype.card V, Nat.card (star r →g G) = Nat.card (star r →g H)) ↔
      first_round_balanced G H := by
  rw [first_round_balanced_iff_degree_counts]
  exact ⟨degree_counts_eq_of_star_counts G H hsize,
    fun h r _ => star_counts_eq_of_degree_counts G H hsize h r⟩

end Joint

end MathLibrary.Combinatorics.StarProbe
