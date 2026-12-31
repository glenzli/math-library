import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-! # Four-vertex path homomorphisms, indexed by their middle dart -/

set_option autoImplicit false
set_option warningAsError true

open SimpleGraph
open scoped BigOperators

namespace MathLibrary.Combinatorics.PathFour

private theorem path_four_adj_cases {a b : Fin 4} (h : (pathGraph 4).Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨
    (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by
  have check : ∀ x y : Fin 4, (x.val + 1 = y.val ∨ y.val + 1 = x.val) →
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨
      (x = 2 ∧ y = 1) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) := by decide
  exact check a b (pathGraph_adj.mp h)

variable {V : Type*} (W : SimpleGraph V)

private def hom_of_neighbors (d : W.Dart) (l : W.neighborSet d.fst)
    (r : W.neighborSet d.snd) : pathGraph 4 →g W where
  toFun := ![(l : V), d.fst, d.snd, (r : V)]
  map_rel' := by
    intro a b h
    have hl : W.Adj d.fst (l : V) := l.prop
    have hr : W.Adj d.snd (r : V) := r.prop
    rcases path_four_adj_cases h with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hl.symm
    · exact hl
    · exact d.adj
    · exact d.adj.symm
    · exact hr
    · exact hr.symm

/-- A four-vertex path homomorphism chooses its middle dart and then independently
chooses one neighbor of each incident vertex.

Math Workspace anchor: h-f9cd768f07824c41 -/
def hom_equiv_middle_dart :
    (pathGraph 4 →g W) ≃ Σ d : W.Dart, W.neighborSet d.fst × W.neighborSet d.snd where
  toFun f :=
    let d : W.Dart := ⟨(f 1, f 2), f.map_adj (pathGraph_adj.mpr (Or.inl rfl))⟩
    ⟨d, ⟨f 0, (f.map_adj (pathGraph_adj.mpr (Or.inl rfl))).symm⟩,
        ⟨f 3, f.map_adj (pathGraph_adj.mpr (Or.inl rfl))⟩⟩
  invFun data := hom_of_neighbors W data.1 data.2.1 data.2.2
  left_inv f := by
    apply RelHom.ext
    intro a
    fin_cases a <;> rfl
  right_inv := by
    rintro ⟨⟨⟨u, v⟩, _⟩, ⟨⟨a, _⟩, ⟨b, _⟩⟩⟩
    rfl

section Counting

variable [Fintype V] [DecidableRel W.Adj]

/-- Counting the two independent neighbor choices over the middle dart. -/
theorem hom_card_eq_sum_darts :
    Nat.card (pathGraph 4 →g W) = ∑ d : W.Dart, W.degree d.fst * W.degree d.snd := by
  rw [Nat.card_congr (hom_equiv_middle_dart W), Nat.card_eq_fintype_card]
  simp only [Fintype.card_sigma, Fintype.card_prod, card_neighborSet_eq_degree]

/-- Product of endpoint degrees, well-defined on unordered vertex pairs. -/
def edge_degree_product : Sym2 V → ℕ :=
  Sym2.lift ⟨fun a b => W.degree a * W.degree b, fun a b => Nat.mul_comm (W.degree a) (W.degree b)⟩

theorem edge_degree_product_mk (a b : V) :
    edge_degree_product W s(a, b) = W.degree a * W.degree b := rfl

/-- Summing any weight pulled back from unordered edges counts that weight twice. -/
theorem sum_darts_of_edge_weight [DecidableEq V] (weight : Sym2 V → ℕ) :
    (∑ d : W.Dart, weight d.edge) = 2 * ∑ e ∈ W.edgeFinset, weight e := by
  have maps_to : ∀ d ∈ (Finset.univ : Finset W.Dart), d.edge ∈ W.edgeFinset :=
    fun d _ => mem_edgeFinset.mpr d.edge_mem
  calc
    _ = ∑ e ∈ W.edgeFinset, ∑ _d ∈ (Finset.univ : Finset W.Dart).filter
          (fun d => d.edge = e), weight e :=
      (Finset.sum_fiberwise_of_maps_to' maps_to weight).symm
    _ = ∑ e ∈ W.edgeFinset, 2 * weight e := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_const, Nat.nsmul_eq_mul, W.dart_edge_fiber_card e (mem_edgeFinset.mp he)]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The number of homomorphisms from the actual four-vertex path is twice the
sum of the products of endpoint degrees over unordered edges.

Math Workspace anchor: h-f9cd768f07824c41 -/
theorem hom_card_eq_twice_sum_edges [DecidableEq V] :
    Nat.card (pathGraph 4 →g W) = 2 * ∑ e ∈ W.edgeFinset, edge_degree_product W e := by
  rw [hom_card_eq_sum_darts W]
  exact sum_darts_of_edge_weight W (edge_degree_product W)

end Counting

section PairSums

variable [Fintype V] [DecidableRel W.Adj]

/-- An ordered-pair sum with contributions only on adjacent pairs. -/
def ordered_pair_sum (weight : V → V → ℕ) : ℕ :=
  ∑ a, ∑ b, if W.Adj a b then weight a b else 0

private def dart_equiv_adj_pairs : W.Dart ≃ {p : V × V // W.Adj p.1 p.2} where
  toFun d := ⟨d.toProd, d.adj⟩
  invFun p := ⟨p.val, p.prop⟩
  left_inv := by intro d; cases d; rfl
  right_inv := by intro p; cases p; rfl

theorem sum_darts_eq_ordered_pairs (weight : V → V → ℕ) :
    (∑ d : W.Dart, weight d.fst d.snd) = ordered_pair_sum W weight := by
  let belongs (p : V × V) : Prop := W.Adj p.1 p.2
  let term (p : V × V) : ℕ := weight p.1 p.2
  letI : DecidablePred belongs := fun p => inferInstanceAs (Decidable (W.Adj p.1 p.2))
  calc
    _ = ∑ p : Subtype belongs, term p :=
      Fintype.sum_equiv (dart_equiv_adj_pairs W) _ _ (fun _ => rfl)
    _ = ∑ p ∈ (Finset.univ : Finset (V × V)).filter belongs, term p :=
      (Finset.sum_subtype (p := belongs) ((Finset.univ : Finset (V × V)).filter belongs)
        (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) term).symm
    _ = _ := by
      rw [Finset.sum_filter]
      simpa only [term, belongs, ordered_pair_sum] using
        (Fintype.sum_prod_type (fun p : V × V => if W.Adj p.1 p.2 then weight p.1 p.2 else 0))

theorem hom_card_eq_ordered_pairs :
    Nat.card (pathGraph 4 →g W) =
      ordered_pair_sum W (fun a b => W.degree a * W.degree b) :=
  (hom_card_eq_sum_darts W).trans
    (sum_darts_eq_ordered_pairs W (fun a b => W.degree a * W.degree b))

/-- The number of edges whose unordered pair of endpoint degrees is the given pair. -/
def degree_pair_edge_count [DecidableEq V] (i j : ℕ) : ℕ :=
  (W.edgeFinset.filter fun e => e.map (fun v => W.degree v) = s(i, j)).card

theorem twice_degree_pair_edge_count [DecidableEq V] (i j : ℕ) :
    2 * degree_pair_edge_count W i j =
      ordered_pair_sum W (fun a b => if s(W.degree a, W.degree b) = s(i, j) then 1 else 0) := by
  let term (e : Sym2 V) : ℕ := if e.map (fun v => W.degree v) = s(i, j) then 1 else 0
  calc
    _ = 2 * ∑ e ∈ W.edgeFinset, term e :=
      congrArg (fun n : ℕ => 2 * n)
        (Finset.sum_boole (fun e : Sym2 V => e.map (fun v => W.degree v) = s(i, j)) W.edgeFinset).symm
    _ = ∑ d : W.Dart, term d.edge := (sum_darts_of_edge_weight W term).symm
    _ = _ := sum_darts_eq_ordered_pairs W
      (fun a b => if s(W.degree a, W.degree b) = s(i, j) then 1 else 0)

private def degree_from_filter (a : V) : ℕ :=
  ((Finset.univ : Finset V).filter (fun b => W.Adj a b)).card

private theorem degree_eq_filter (a : V) : W.degree a = degree_from_filter W a :=
  congrArg Finset.card (W.neighborFinset_eq_filter (v := a))

private theorem degree_pair_count_of_ordered_sum [DecidableEq V] (i j k : ℕ)
    (h : ordered_pair_sum W
      (fun a b => if s(degree_from_filter W a, degree_from_filter W b) = s(i, j)
        then 1 else 0) = 2 * k) :
    degree_pair_edge_count W i j = k := by
  have hcount := twice_degree_pair_edge_count W i j
  simp only [degree_eq_filter] at hcount
  rw [h] at hcount
  omega

private theorem path_five_adj_cases {a b : Fin 5} (h : (pathGraph 5).Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by
  have adjacent_cases : ∀ x y : Fin 5, (x.val + 1 = y.val ∨ y.val + 1 = x.val) →
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
      (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3) := by decide
  exact adjacent_cases a b (pathGraph_adj.mp h)

private abbrev Arm (v : V) :=
  Σ n : W.neighborSet v, W.neighborSet n.val

private def hom_from_arms (v : V) (left right : Arm W v) : pathGraph 5 →g W where
  toFun := ![left.2.val, left.1.val, v, right.1.val, right.2.val]
  map_rel' := by
    intro a b h
    have leftOuter : W.Adj left.1.val left.2.val := left.2.property
    have leftInner : W.Adj v left.1.val := left.1.property
    have rightInner : W.Adj v right.1.val := right.1.property
    have rightOuter : W.Adj right.1.val right.2.val := right.2.property
    rcases path_five_adj_cases h with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact leftOuter.symm
    · exact leftOuter
    · exact leftInner.symm
    · exact leftInner
    · exact rightInner
    · exact rightInner.symm
    · exact rightOuter
    · exact rightOuter.symm

private def hom_equiv_arms : (pathGraph 5 →g W) ≃ Σ v : V, Arm W v × Arm W v where
  toFun f :=
    let middle := f 2
    let left : Arm W middle :=
      ⟨⟨f 1, (f.map_adj (pathGraph_adj.mpr (Or.inl rfl) : (pathGraph 5).Adj 1 2)).symm⟩,
        ⟨f 0, (f.map_adj (pathGraph_adj.mpr (Or.inl rfl) : (pathGraph 5).Adj 0 1)).symm⟩⟩
    let right : Arm W middle :=
      ⟨⟨f 3, f.map_adj (pathGraph_adj.mpr (Or.inl rfl) : (pathGraph 5).Adj 2 3)⟩,
        ⟨f 4, f.map_adj (pathGraph_adj.mpr (Or.inl rfl) : (pathGraph 5).Adj 3 4)⟩⟩
    ⟨middle, left, right⟩
  invFun data := hom_from_arms W data.1 data.2.1 data.2.2
  left_inv f := by
    apply RelHom.ext
    intro a
    fin_cases a <;> rfl
  right_inv := by
    rintro ⟨v, ⟨⟨⟨l, _⟩, ⟨a, _⟩⟩, ⟨⟨r, _⟩, ⟨b, _⟩⟩⟩⟩
    rfl

private theorem neighbor_weight_sum (v : V) (weight : V → ℕ) :
    (∑ u : W.neighborSet v, weight u.val) = ∑ u, if W.Adj v u then weight u else 0 := by
  let neighbors := (Finset.univ : Finset V).filter (W.Adj v)
  calc
    _ = ∑ u ∈ neighbors, weight u :=
      (Finset.sum_subtype (p := (· ∈ W.neighborSet v)) neighbors
        (fun u => by simp [neighbors]) weight).symm
    _ = _ := by simp only [neighbors, Finset.sum_filter]

private theorem path_five_hom_card_squares :
    Nat.card (pathGraph 5 →g W) =
      ∑ v, (∑ u, if W.Adj v u then W.degree u else 0)^2 := by
  rw [Nat.card_congr (hom_equiv_arms W), Nat.card_eq_fintype_card]
  simp only [Fintype.card_sigma, Fintype.card_prod, card_neighborSet_eq_degree, pow_two]
  apply Finset.sum_congr rfl
  intro v _
  rw [neighbor_weight_sum W v (fun u => W.degree u)]

end PairSums

section Examples

abbrev path_five_plus_three : SimpleGraph (Fin 5 ⊕ Fin 3) :=
  (pathGraph 5).sum (pathGraph 3)

abbrev path_four_plus_four : SimpleGraph (Fin 4 ⊕ Fin 4) :=
  (pathGraph 4).sum (pathGraph 4)

private def path_adjacency_decision (n : ℕ) (u v : Fin n) : Decidable ((pathGraph n).Adj u v) :=
  decidable_of_iff (u.val + 1 = v.val ∨ v.val + 1 = u.val) pathGraph_adj.symm

local instance path_sum_adj_decidable (n m : ℕ) :
    DecidableRel ((pathGraph n).sum (pathGraph m)).Adj :=
  fun a b =>
    match a, b with
    | .inl a, .inl b => path_adjacency_decision n a b
    | .inr a, .inr b => path_adjacency_decision m a b
    | .inl _, .inr _ => isFalse (by simp [SimpleGraph.sum])
    | .inr _, .inl _ => isFalse (by simp [SimpleGraph.sum])

/-- The first actual disjoint path graph has four edges of degree pair 1–2 and
two edges of degree pair 2–2.

Math Workspace anchor: h-f9cd768f07824c41 -/
theorem path_five_plus_three_edge_counts :
    degree_pair_edge_count path_five_plus_three 1 2 = 4 ∧
      degree_pair_edge_count path_five_plus_three 2 2 = 2 := by
  exact ⟨degree_pair_count_of_ordered_sum path_five_plus_three 1 2 4 (by decide),
    degree_pair_count_of_ordered_sum path_five_plus_three 2 2 2 (by decide)⟩

/-- The second actual disjoint path graph has the same two edge counts.

Math Workspace anchor: h-f9cd768f07824c41 -/
theorem path_four_plus_four_edge_counts :
    degree_pair_edge_count path_four_plus_four 1 2 = 4 ∧
      degree_pair_edge_count path_four_plus_four 2 2 = 2 := by
  exact ⟨degree_pair_count_of_ordered_sum path_four_plus_four 1 2 4 (by decide),
    degree_pair_count_of_ordered_sum path_four_plus_four 2 2 2 (by decide)⟩

/-- The four-vertex path has 32 homomorphisms into the five- and three-vertex paths.

Math Workspace anchor: h-f9cd768f07824c41 -/
theorem path_five_plus_three_hom_card :
    Nat.card (pathGraph 4 →g path_five_plus_three) = 32 := by
  rw [hom_card_eq_ordered_pairs path_five_plus_three]
  simp only [degree_eq_filter]
  decide

/-- The four-vertex path has 32 homomorphisms into two copies of itself.

Math Workspace anchor: h-f9cd768f07824c41 -/
theorem path_four_plus_four_hom_card :
    Nat.card (pathGraph 4 →g path_four_plus_four) = 32 := by
  rw [hom_card_eq_ordered_pairs path_four_plus_four]
  simp only [degree_eq_filter]
  decide

/-- The four-vertex probe gives the same count on the two target graphs.

Math Workspace anchor: h-f9cd768f07824c41 -/
theorem path_four_does_not_distinguish :
    Nat.card (pathGraph 4 →g path_five_plus_three) =
      Nat.card (pathGraph 4 →g path_four_plus_four) :=
  path_five_plus_three_hom_card.trans path_four_plus_four_hom_card.symm

/-- The five-vertex path in the original example gives different counts on the same targets.

Math Workspace anchor: h-f9cd768f07824c41 -/
theorem path_five_probe_cardinalities :
    Nat.card (pathGraph 5 →g path_five_plus_three) = 54 ∧
      Nat.card (pathGraph 5 →g path_four_plus_four) = 52 := by
  constructor
  · rw [path_five_hom_card_squares path_five_plus_three]
    simp only [degree_eq_filter]
    decide
  · rw [path_five_hom_card_squares path_four_plus_four]
    simp only [degree_eq_filter]
    decide

end Examples
end MathLibrary.Combinatorics.PathFour
