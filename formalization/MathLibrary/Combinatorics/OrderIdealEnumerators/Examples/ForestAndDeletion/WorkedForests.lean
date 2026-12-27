import MathLibrary.Combinatorics.OrderIdealEnumerators.Forests.Roots
import Mathlib.Tactic.DeriveFintype

namespace MathLibrary.Combinatorics.OrderIdealEnumerators.Examples.ForestAndDeletion

open Finset Polynomial SimpleGraph
open Forests Forests.GraphRootedTree
open scoped BigOperators Classical Sym2

private theorem tree_of_routes {n : ℕ} (edges : Finset (Sym2 (Fin n))) (r : Fin n)
    (route : ∀ v, (fromEdgeSet (edges : Set (Sym2 (Fin n)))).Walk r v)
    (no_diag : ∀ e ∈ edges, ¬ e.IsDiag) (nEdges : edges.card + 1 = n) :
    (fromEdgeSet (edges : Set (Sym2 (Fin n)))).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨{ preconnected := fun u v ↦ (route u).reachable.symm.trans (route v).reachable
            nonempty := ⟨r⟩ }, ?_⟩
  have hexact : (fromEdgeSet (edges : Set (Sym2 (Fin n)))).edgeSet = (edges : Set (Sym2 (Fin n))) := by
    rw [edgeSet_fromEdgeSet]
    ext e
    exact ⟨And.left, fun h ↦ ⟨h, no_diag e h⟩⟩
  rw [hexact, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact nEdges

private theorem from_edges_adjacent {n : ℕ} {edges : Finset (Sym2 (Fin n))} {u v : Fin n}
    (h : s(u,v) ∈ edges) (hne : u ≠ v) :
    (fromEdgeSet (edges : Set (Sym2 (Fin n)))).Adj u v :=
  (fromEdgeSet_adj _).mpr ⟨h, hne⟩

/-- The labels 0 through 5 represent r, a, b, c, d, e in that order. -/
def firstEdges : Finset (Sym2 (Fin 6)) :=
  {s(0,1), s(0,2), s(1,3), s(1,4), s(1,5)}

def firstGraph : SimpleGraph (Fin 6) := fromEdgeSet (firstEdges : Set (Sym2 (Fin 6)))

private theorem ra : firstGraph.Adj 0 1 := from_edges_adjacent (by decide : s(0,1) ∈ firstEdges) (by decide)
private theorem rb : firstGraph.Adj 0 2 := from_edges_adjacent (by decide : s(0,2) ∈ firstEdges) (by decide)
private theorem ac : firstGraph.Adj 1 3 := from_edges_adjacent (by decide : s(1,3) ∈ firstEdges) (by decide)
private theorem ad : firstGraph.Adj 1 4 := from_edges_adjacent (by decide : s(1,4) ∈ firstEdges) (by decide)
private theorem ae : firstGraph.Adj 1 5 := from_edges_adjacent (by decide : s(1,5) ∈ firstEdges) (by decide)

private def firstRoute : (v : Fin 6) → firstGraph.Walk 0 v
  | ⟨0, _⟩ => .nil
  | ⟨1, _⟩ => .cons ra .nil
  | ⟨2, _⟩ => .cons rb .nil
  | ⟨3, _⟩ => .cons ra (.cons ac .nil)
  | ⟨4, _⟩ => .cons ra (.cons ad .nil)
  | ⟨5, _⟩ => .cons ra (.cons ae .nil)
  | ⟨n + 6, h⟩ => False.elim (by omega)

private def firstRouteLabels : Fin 6 → List (Fin 6)
  | ⟨0, _⟩ => [0]
  | ⟨1, _⟩ => [0,1]
  | ⟨2, _⟩ => [0,2]
  | ⟨3, _⟩ => [0,1,3]
  | ⟨4, _⟩ => [0,1,4]
  | ⟨5, _⟩ => [0,1,5]
  | ⟨n + 6, h⟩ => False.elim (by omega)

/-- The specified six-vertex rooted tree. -/
def firstTree : GraphRootedTree (Fin 6) :=
  ⟨firstGraph, tree_of_routes firstEdges 0 firstRoute (by decide) (by decide), 0⟩

private theorem first_walk_support (v : Fin 6) :
    (firstTree.root_walk v).support = firstRouteLabels v := by
  have h : (firstRoute v).support = firstRouteLabels v := by
    fin_cases v <;> rfl
  have hp : (firstRoute v).IsPath := by
    rw [Walk.isPath_def, h]
    fin_cases v <;> decide
  exact (congrArg Walk.support (firstTree.root_walk_eq (firstRoute v) hp)).trans h

/-- The second tree is the single edge u--v, rooted at u. -/
def secondEdges : Finset (Sym2 (Fin 2)) := {s(0,1)}

def secondGraph : SimpleGraph (Fin 2) := fromEdgeSet (secondEdges : Set (Sym2 (Fin 2)))

private theorem uv : secondGraph.Adj 0 1 :=
  from_edges_adjacent (by decide : s(0,1) ∈ secondEdges) (by decide)

private def secondRoute : (v : Fin 2) → secondGraph.Walk 0 v
  | ⟨0, _⟩ => .nil
  | ⟨1, _⟩ => .cons uv .nil
  | ⟨n + 2, h⟩ => False.elim (by omega)

def secondTree : GraphRootedTree (Fin 2) :=
  ⟨secondGraph, tree_of_routes secondEdges 0 secondRoute (by decide) (by decide), 0⟩

/-- When all non-root vertices are neighbors of the root, each child branch is a singleton. -/
private theorem polynomial_root_with_leaf_children {V : Type*} [Fintype V]
    (T : GraphRootedTree V) (h : ∀ v, v ≠ T.root → T.graph.Adj T.root v) :
    size_polynomial T.Ancestry = 1 + X * (1 + X) ^ (Fintype.card V - 1) := by
  let equiv : T.Children ≃ {v : V // v ≠ T.root} :=
    ⟨fun c ↦ ⟨c.val, (show T.graph.Adj T.root c.val from c.property).ne.symm⟩,
      fun v ↦ ⟨v.val, h v.val v.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcard : Fintype.card T.Children = Fintype.card V - 1 := by
    rw [Fintype.card_congr equiv, Fintype.card_subtype_compl (· = T.root), Fintype.card_subtype_eq]
  have hbranch (c : T.Children) : size_polynomial (T.subtree c).Ancestry = 1 + X := by
    have hv (v : T.branch_set c) : v.val = c.val := by
      have hn : v.val ≠ T.root := fun he ↦ T.root_not_in_branch c (he ▸ v.property)
      have he := T.root_walk_eq (.cons (h v.val hn) .nil) (Path.singleton (h v.val hn)).property
      have hm : c.val ∈ (T.root_walk v.val).support := v.property
      rw [he, Walk.support_cons, List.mem_cons, Walk.mem_support_nil_iff] at hm
      exact (hm.resolve_left (show c.val ≠ T.root from
        (show T.graph.Adj T.root c.val from c.property).ne.symm)).symm
    letI : Subsingleton (T.branch_set c) :=
      ⟨fun u v ↦ Subtype.ext ((hv u).trans (hv v).symm)⟩
    exact (T.subtree c).size_polynomial_singleton
  rw [T.size_polynomial_root]
  have hp : (∏ c : T.Children, size_polynomial (T.subtree c).Ancestry) =
      (1 + X : Polynomial ℕ) ^ (Fintype.card V - 1) := by
    calc
      _ = ∏ _ : T.Children, (1 + X : Polynomial ℕ) :=
        prod_congr rfl (fun c _ ↦ hbranch c)
      _ = _ := by rw [prod_const, card_univ, hcard]
  rw [hp]

def childA : firstTree.Children := ⟨1, ra⟩

def childB : firstTree.Children := ⟨2, rb⟩

theorem first_tree_children (v : Fin 6) :
    firstTree.graph.Adj firstTree.root v ↔ v = 1 ∨ v = 2 := by
  change firstGraph.Adj 0 v ↔ _
  rw [firstGraph, fromEdgeSet_adj]
  exact (by decide : ∀ v : Fin 6, s(0,v) ∈ firstEdges ∧ 0 ≠ v ↔ v = 1 ∨ v = 2) v

theorem first_branch_a_vertices (v : Fin 6) :
    v ∈ firstTree.branch_set childA ↔ v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by
  change (1 : Fin 6) ∈ (firstTree.root_walk v).support ↔ _
  rw [first_walk_support]
  fin_cases v <;> decide

theorem first_branch_b_vertices (v : Fin 6) :
    v ∈ firstTree.branch_set childB ↔ v = 2 := by
  change (2 : Fin 6) ∈ (firstTree.root_walk v).support ↔ _
  rw [first_walk_support]
  fin_cases v <;> decide

theorem first_branch_a_polynomial : size_polynomial (firstTree.subtree childA).Ancestry =
    1 + X * (1 + X)^3 := by
  have h : ∀ v : firstTree.branch_set childA, v ≠ (firstTree.subtree childA).root →
      (firstTree.subtree childA).graph.Adj (firstTree.subtree childA).root v := by
    intro v hn
    have hvn : v.val ≠ 1 := fun he ↦ hn (Subtype.ext he)
    rcases (first_branch_a_vertices v.val).mp v.property with he | he | he | he
    · exact (hvn he).elim
    all_goals
      change firstGraph.Adj 1 v.val
      rw [he]
      first | exact ac | exact ad | exact ae
  have hc : Fintype.card (firstTree.branch_set childA) = 4 := by
    have hs : (univ : Finset (Fin 6)).filter (fun v ↦ v ∈ firstTree.branch_set childA) = {1,3,4,5} := by
      ext v
      simp [first_branch_a_vertices]
    rw [Fintype.card_subtype, hs]
    decide
  rw [polynomial_root_with_leaf_children (firstTree.subtree childA) h, hc]

theorem first_branch_b_polynomial : size_polynomial (firstTree.subtree childB).Ancestry = 1 + X := by
  letI : Subsingleton (firstTree.branch_set childB) :=
    ⟨fun u v ↦ Subtype.ext
      (((first_branch_b_vertices u.val).mp u.property).trans
        ((first_branch_b_vertices v.val).mp v.property).symm)⟩
  exact (firstTree.subtree childB).size_polynomial_singleton

theorem first_tree_polynomial_factored :
    size_polynomial firstTree.Ancestry = 1 + X * (1 + X) * (1 + X * (1 + X)^3) := by
  have hs : (univ : Finset firstTree.Children) = {childA,childB} := by
    ext u
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    rcases (first_tree_children u.val).mp u.property with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hne : childA ≠ childB := fun h ↦ (by decide : (1 : Fin 6) ≠ 2) (congrArg Subtype.val h)
  rw [firstTree.size_polynomial_root, hs, prod_insert (by simpa using hne), prod_singleton,
    first_branch_a_polynomial, first_branch_b_polynomial]
  ring

theorem first_tree_polynomial :
    size_polynomial firstTree.Ancestry =
      1 + X + C 2 * X^2 + C 4 * X^3 + C 6 * X^4 + C 4 * X^5 + X^6 := by
  rw [first_tree_polynomial_factored]
  norm_num
  ring

theorem second_tree_polynomial : size_polynomial secondTree.Ancestry = 1 + X + X^2 := by
  have h : ∀ v, v ≠ secondTree.root → secondTree.graph.Adj secondTree.root v := by
    intro v hv
    fin_cases v
    · exact (hv rfl).elim
    · exact uv
  rw [polynomial_root_with_leaf_children secondTree h, Fintype.card_fin]
  norm_num
  ring

/-- Boolean true selects the six-vertex tree and false the two-vertex tree. -/
def ForestVertex : Bool → Type
  | true => Fin 6
  | false => Fin 2

instance (i : Bool) : Fintype (ForestVertex i) := by cases i <;> exact Fin.fintype _

def workedTrees : (i : Bool) → GraphRootedTree (ForestVertex i)
  | true => firstTree
  | false => secondTree

abbrev WorkedForest := ForestOrder workedTrees

theorem worked_forest_polynomial : size_polynomial WorkedForest =
    1 + C 2 * X + C 4 * X^2 + C 7 * X^3 + C 12 * X^4 + C 14 * X^5 + C 11 * X^6 +
      C 5 * X^7 + X^8 := by
  rw [size_polynomial_forest, Fintype.prod_bool]
  change size_polynomial firstTree.Ancestry * size_polynomial secondTree.Ancestry = _
  rw [first_tree_polynomial, second_tree_polynomial]
  norm_num
  ring

theorem worked_forest_four : (size_polynomial WorkedForest).coeff 4 = 12 := by
  rw [worked_forest_polynomial]
  norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X]

theorem worked_forest_four_convolution :
    (size_polynomial WorkedForest).coeff 4 =
      (size_polynomial firstTree.Ancestry).coeff 4 +
        (size_polynomial firstTree.Ancestry).coeff 3 +
        (size_polynomial firstTree.Ancestry).coeff 2 := by
  rw [worked_forest_four, first_tree_polynomial]
  norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X]

/-- The five named elements of exercise 3.2. -/
inductive FivePoint
  | a
  | b
  | p
  | c
  | d
  deriving DecidableEq, Fintype

namespace FivePoint

/-- The four generating strict comparisons from the exercise. -/
def generating (x y : FivePoint) : Prop :=
  (x = a ∧ y = p) ∨ (x = b ∧ y = p) ∨ (x = p ∧ y = c) ∨ (x = b ∧ y = d)

instance : DecidableRel generating := fun _ _ ↦ by
  unfold generating
  infer_instance

/-- The strict closure adds exactly a<c and b<c. -/
def strictComparison (x y : FivePoint) : Prop :=
  generating x y ∨ (x = a ∧ y = c) ∨ (x = b ∧ y = c)

instance : DecidableRel strictComparison := fun _ _ ↦ by
  unfold strictComparison
  infer_instance

instance : PartialOrder FivePoint where
  le x y := x = y ∨ strictComparison x y
  le_refl x := Or.inl rfl
  le_trans := by
    have ht : ∀ x y z : FivePoint, strictComparison x y → strictComparison y z → strictComparison x z := by
      decide
    intro x y z h₁ h₂
    rcases h₁ with rfl | h₁
    · exact h₂
    · rcases h₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr (ht _ _ _ h₁ h₂)
  le_antisymm := by
    have hn : ∀ x y : FivePoint, strictComparison x y → ¬ strictComparison y x := by decide
    intro x y hx hy
    rcases hx with hx | hx
    · exact hx
    · rcases hy with hy | hy
      · exact hy.symm
      · exact (hn _ _ hx hy).elim

instance : DecidableLE FivePoint := fun x y ↦
  inferInstanceAs (Decidable (x = y ∨ strictComparison x y))

instance : DecidableLT FivePoint := fun x y ↦
  inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

theorem lt_iff_generated (x y : FivePoint) :
    x < y ↔ Relation.TransGen generating x y := by
  have hc : ∀ u v : FivePoint, u < v → strictComparison u v := by decide
  have hstep : ∀ u v : FivePoint, generating u v → u < v := by decide
  constructor
  · intro h
    rcases hc _ _ h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Relation.TransGen.single h
    · exact Relation.TransGen.tail (.single (by decide : generating a p)) (by decide : generating p c)
    · exact Relation.TransGen.tail (.single (by decide : generating b p)) (by decide : generating p c)
  · intro h
    induction h with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact ih.trans (hstep _ _ h)

theorem p_predecessors :
    a < p ∧ b < p ∧ ¬ a ≤ b ∧ ¬ b ≤ a := by decide

theorem pivot_lower_cone : lower_cone p = {a,b,p} := by
  ext x
  rw [mem_lower_cone]
  cases x <;> decide

theorem pivot_upper_cone : (univ : Finset FivePoint).filter (fun x ↦ p ≤ x) = {p,c} := by
  ext x
  simp only [mem_filter, mem_univ, true_and]
  cases x <;> decide

def omitA : WithoutUpper p := ⟨a, by decide⟩
def omitB : WithoutUpper p := ⟨b, by decide⟩
def omitD : WithoutUpper p := ⟨d, by decide⟩
def residualC : WithoutLower p := ⟨c, by decide⟩
def residualD : WithoutLower p := ⟨d, by decide⟩

theorem omitted_vertices (x : WithoutUpper p) : x = omitA ∨ x = omitB ∨ x = omitD := by
  rcases x with ⟨x, hx⟩
  cases x
  · exact Or.inl (Subtype.ext rfl)
  · exact Or.inr (Or.inl (Subtype.ext rfl))
  · exact (hx le_rfl).elim
  · exact (hx (by decide)).elim
  · exact Or.inr (Or.inr (Subtype.ext rfl))

theorem residual_vertices (x : WithoutLower p) : x = residualC ∨ x = residualD := by
  rcases x with ⟨x, hx⟩
  cases x
  · exact (hx (by decide)).elim
  · exact (hx (by decide)).elim
  · exact (hx le_rfl).elim
  · exact Or.inl (Subtype.ext rfl)
  · exact Or.inr (Subtype.ext rfl)

theorem omitted_order (x y : WithoutUpper p) :
    x ≤ y ↔ x = y ∨ (x = omitB ∧ y = omitD) := by
  rcases omitted_vertices x with rfl | rfl | rfl <;>
    rcases omitted_vertices y with rfl | rfl | rfl <;> decide

theorem residual_order (x y : WithoutLower p) : x ≤ y ↔ x = y := by
  rcases residual_vertices x with rfl | rfl <;>
    rcases residual_vertices y with rfl | rfl <;> decide

end FivePoint

open FivePoint

noncomputable section

private theorem singleton_size_polynomial (Q : Type*) [Fintype Q] [PartialOrder Q] [Unique Q] :
    size_polynomial Q = 1 + X := by
  let u : Q := default
  letI : IsEmpty (WithoutUpper u) := ⟨fun x ↦ x.property (le_of_eq (Subsingleton.elim u x.val))⟩
  letI : IsEmpty (WithoutLower u) := ⟨fun x ↦ x.property (le_of_eq (Subsingleton.elim x.val u))⟩
  have hc : lower_cone u = {u} := by
    ext q
    rw [mem_lower_cone, mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim q u, fun h ↦ h.le⟩
  rw [size_polynomial_deletion u, size_polynomial_empty (P := WithoutUpper u), hc,
    Finset.card_singleton, size_polynomial_empty (P := WithoutLower u)]
  simp

private theorem two_chain_size_polynomial {Q : Type*} [Fintype Q] [PartialOrder Q]
    {u v : Q} (hlt : u < v) (hall : ∀ x : Q, x = u ∨ x = v) :
    size_polynomial Q = 1 + X + X^2 := by
  letI : IsEmpty (WithoutUpper u) := ⟨fun x ↦ by
    rcases hall x.val with h | h
    · exact x.property (h.symm ▸ le_rfl)
    · exact x.property (h.symm ▸ hlt.le)⟩
  letI : Unique (WithoutLower u) :=
    ⟨⟨⟨v, hlt.not_ge⟩⟩, fun x ↦ by
      rcases hall x.val with h | h
      · exact (x.property (h.symm ▸ le_rfl)).elim
      · exact Subtype.ext h⟩
  have hc : lower_cone u = {u} := by
    ext x
    rw [mem_lower_cone, mem_singleton]
    rcases hall x with rfl | rfl
    · exact ⟨fun _ ↦ rfl, fun _ ↦ le_rfl⟩
    · exact ⟨fun h ↦ (hlt.not_ge h).elim, fun h ↦ (hlt.ne h.symm).elim⟩
  rw [size_polynomial_deletion u, size_polynomial_empty (P := WithoutUpper u),
    hc, Finset.card_singleton, singleton_size_polynomial (WithoutLower u)]
  rw [pow_one]
  ring

private theorem size_polynomial_fintype_eq {Q : Type*} [PartialOrder Q] (f g : Fintype Q) :
    @size_polynomial Q _ f = @size_polynomial Q _ g :=
  congrArg (fun I : Fintype Q ↦ @size_polynomial Q _ I) (Subsingleton.elim f g)

/-- A point incomparable with every other point supplies an independent
one-point factor in the size polynomial. -/
private theorem polynomial_split_isolated {Q : Type*} [Fintype Q] [PartialOrder Q]
    (u : Q) (h : ∀ x, x ≤ u ∨ u ≤ x → x = u) :
    size_polynomial Q = (1 + X) * size_polynomial {x : Q // x ≠ u} := by
  let blocks : Bool → Set Q := fun i ↦ if i then {u} else {v | v ≠ u}
  have hpart (v : Q) : ∃! i, v ∈ blocks i := by
    by_cases he : v = u
    · refine ⟨true, he, fun i hi ↦ ?_⟩
      cases i
      · exact (hi he).elim
      · rfl
    · refine ⟨false, he, fun i hi ↦ ?_⟩
      cases i
      · rfl
      · exact (he hi).elim
  have hsep ⦃x y i j⦄ (hx : x ∈ blocks i) (hy : y ∈ blocks j) (hxy : x ≤ y) : i = j := by
    cases i <;> cases j
    · rfl
    · have he : y = u := hy
      exact (hx (h x (Or.inl (he ▸ hxy)))).elim
    · have he : x = u := hx
      exact (hy (h y (Or.inr (he ▸ hxy)))).elim
    · rfl
  letI : Unique (blocks true) := ⟨⟨⟨u,rfl⟩⟩, fun x ↦ Subtype.ext x.property⟩
  have hs : size_polynomial (blocks true) = 1 + X := singleton_size_polynomial (blocks true)
  rw [size_polynomial_blocks blocks hpart hsep, Fintype.prod_bool, hs]
  exact congrArg (fun v : Polynomial ℕ ↦ (1 + X) * v) (size_polynomial_fintype_eq _ _)

theorem omitted_induced_polynomial :
    size_polynomial (WithoutUpper p) = (1 + X) * (1 + X + X^2) := by
  have ha (x : WithoutUpper p) : x ≤ omitA ∨ omitA ≤ x → x = omitA := by
    rcases omitted_vertices x with rfl | rfl | rfl <;> decide
  rw [polynomial_split_isolated omitA ha]
  let b₀ : {x : WithoutUpper p // x ≠ omitA} := ⟨omitB, by decide⟩
  let d₀ : {x : WithoutUpper p // x ≠ omitA} := ⟨omitD, by decide⟩
  have hlt : b₀ < d₀ := by
    change omitB < omitD
    decide
  have hall (x : {x : WithoutUpper p // x ≠ omitA}) : x = b₀ ∨ x = d₀ := by
    rcases omitted_vertices x.val with h | h | h
    · exact (x.property h).elim
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  apply congrArg (fun q : Polynomial ℕ ↦ (1 + X) * q)
  convert (two_chain_size_polynomial hlt hall) using 1
  exact size_polynomial_fintype_eq _ _

theorem included_residual_polynomial :
    size_polynomial (WithoutLower p) = (1 + X)^2 := by
  have hc (x : WithoutLower p) : x ≤ residualC ∨ residualC ≤ x → x = residualC := by
    rcases residual_vertices x with rfl | rfl <;> decide
  rw [polynomial_split_isolated residualC hc, pow_two]
  letI : Unique {v : WithoutLower p // v ≠ residualC} :=
    ⟨⟨⟨residualD, by decide⟩⟩, fun x ↦ by
      rcases residual_vertices x.val with h | h
      · exact (x.property h).elim
      · exact Subtype.ext h⟩
  rw [singleton_size_polynomial]

/-- The sum over actual ideals of the five-point order omitting p. -/
theorem omitted_p_polynomial :
    (∑ I : {I : OrderIdeal FivePoint // p ∉ I.val}, X ^ I.val.val.card : Polynomial ℕ) =
      (1 + X) * (1 + X + X^2) := by
  calc
    _ = size_polynomial (WithoutUpper p) :=
      Fintype.sum_equiv (omit_equiv p) _ _ (fun I ↦ by rw [omit_card])
    _ = _ := omitted_induced_polynomial

/-- The sum over actual ideals of the five-point order containing p. -/
theorem included_p_polynomial :
    (∑ I : {I : OrderIdeal FivePoint // p ∈ I.val}, X ^ I.val.val.card : Polynomial ℕ) =
      X^3 * (1 + X)^2 := by
  have hc : (lower_cone p).card = 3 := by
    rw [pivot_lower_cone]
    decide
  calc
    _ = X ^ (lower_cone p).card * size_polynomial (WithoutLower p) := by
      rw [size_polynomial, mul_sum]
      exact Fintype.sum_equiv (include_equiv p) _ _ (fun I ↦ by rw [include_card, pow_add])
    _ = _ := by rw [hc, included_residual_polynomial]

theorem five_point_polynomial : size_polynomial FivePoint =
    1 + C 2 * X + C 2 * X^2 + C 2 * X^3 + C 2 * X^4 + X^5 := by
  have hc : (lower_cone p).card = 3 := by
    rw [pivot_lower_cone]
    decide
  rw [size_polynomial_deletion p, hc]
  calc
    _ = size_polynomial (WithoutUpper p) + X^3 * size_polynomial (WithoutLower p) := by
      apply congrArg₂ (fun l r : Polynomial ℕ ↦ l + X^3 * r)
      · exact size_polynomial_fintype_eq _ _
      · exact size_polynomial_fintype_eq _ _
    _ = _ := by
      rw [omitted_induced_polynomial, included_residual_polynomial]
      norm_num
      ring

private theorem component_root_le {ι : Type*} {V : ι → Type*}
    (trees : ∀ i, GraphRootedTree (V i)) (x : ForestOrder trees) :
    (⟨x.1, (trees x.1).root_vertex⟩ : ForestOrder trees) ≤ x := by
  obtain ⟨i, x⟩ := x
  exact Sigma.mk_le_mk_iff.mpr ((trees i).root_le x)

/-- The two incomparable minimal predecessors of p cannot occur in a
single rooted-tree component, since it has a least root. -/
theorem five_point_not_forest_root_order {ι : Type*} {V : ι → Type*}
    (trees : ∀ i, GraphRootedTree (V i)) :
    ¬ Nonempty (FivePoint ≃o ForestOrder trees) := by
  rintro ⟨e⟩
  have ha : (e a).1 = (e p).1 := (Sigma.le_def.mp (e.monotone p_predecessors.1.le)).choose
  have hb : (e b).1 = (e p).1 := (Sigma.le_def.mp (e.monotone p_predecessors.2.1.le)).choose
  let r : ForestOrder trees := ⟨(e p).1, (trees (e p).1).root_vertex⟩
  have ha' : r ≤ e a := by
    change (⟨(e p).1, (trees (e p).1).root_vertex⟩ : ForestOrder trees) ≤ e a
    rw [← ha]
    exact component_root_le trees (e a)
  have hb' : r ≤ e b := by
    change (⟨(e p).1, (trees (e p).1).root_vertex⟩ : ForestOrder trees) ≤ e b
    rw [← hb]
    exact component_root_le trees (e b)
  have hmina : ∀ x : FivePoint, x ≤ a → x = a := by decide
  have hminb : ∀ x : FivePoint, x ≤ b → x = b := by decide
  have haEq := hmina (e.symm r) (by simpa using e.symm.monotone ha')
  have hbEq := hminb (e.symm r) (by simpa using e.symm.monotone hb')
  exact (by decide : a ≠ b) (haEq.symm.trans hbEq)

end

end MathLibrary.Combinatorics.OrderIdealEnumerators.Examples.ForestAndDeletion
