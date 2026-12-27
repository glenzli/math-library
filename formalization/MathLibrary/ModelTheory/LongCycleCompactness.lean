import MathLibrary.ModelTheory.GraphNeighborhoods
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Compactness from long finite cycles

The graph theory asserts two distinct neighbors at every vertex and excludes
each finite simple cycle length separately. A sufficiently long finite cycle
models any fragment. No finite nonempty graph models the whole theory.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open scoped Cardinal

namespace MathLibrary.ModelTheory

universe u

/-- The degree condition uses both the lower and the upper bound. -/
noncomputable def exactlyTwoNeighbors : Language.graph.Sentence :=
  let x : Language.graph.Term (Empty ⊕ Fin 1) := .var (Sum.inr 0)
  Formula.iAlls (Fin 1) ((atLeastNeighborsFormula adj x 2) ⊓ (atLeastNeighborsFormula adj x 3).not)

/-- Asserts an injective cyclic list of length n+3 with an edge at each step. -/
noncomputable def simpleCycleOfLength (n : ℕ) : Language.graph.Sentence :=
  let x (i : Fin (n+3)) : Language.graph.Term (Empty ⊕ Fin (n+3)) := .var (Sum.inr i)
  Formula.iExs (Fin (n+3)) (distinctTermValues x ⊓
    (Formula.iInf fun i : Fin (n+3) => adj.formula₂ (x i) (x (i+1))))

private theorem nonempty_fin_embedding_iff {V : Type u} (n : ℕ) :
    Nonempty (Fin n ↪ V) ↔ (n : Cardinal.{u}) ≤ #V := by
  rw [← Cardinal.lift_mk_le']
  simp

private theorem has_exactly_two {V : Type u} :
    (Nonempty (Fin 2 ↪ V) ∧ ¬ Nonempty (Fin 3 ↪ V)) ↔ #V = 2 := by
  rw [nonempty_fin_embedding_iff, nonempty_fin_embedding_iff, not_le]
  have three : (↑(3 : ℕ) : Cardinal.{u}) = Order.succ (↑(2 : ℕ) : Cardinal.{u}) :=
    (Nat.cast_succ (R := Cardinal.{u}) 2).trans (Cardinal.succ_natCast 2).symm
  rw [three, Order.lt_succ_iff]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge,h.le⟩⟩

theorem realize_exactlyTwoNeighbors {V : Type u} [Language.graph.Structure V]
    (G : SimpleGraph V) (agrees : ∀ a b, Structure.RelMap adj ![a,b] ↔ G.Adj a b) :
    V ⊨ exactlyTwoNeighbors ↔ ∀ a : V, #(G.neighborSet a) = 2 := by
  simp only [exactlyTwoNeighbors, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_not, realize_atLeastNeighborsFormula G adj agrees,
    Term.realize_var, Sum.elim_inr, has_exactly_two]
  exact ⟨fun all a => all (fun _ => a), fun all xs => all (xs 0)⟩

theorem realize_simpleCycleOfLength {V : Type u} [Language.graph.Structure V]
    (G : SimpleGraph V) (agrees : ∀ a b, Structure.RelMap adj ![a,b] ↔ G.Adj a b) (n : ℕ) :
    V ⊨ simpleCycleOfLength n ↔
      ∃ f : Fin (n+3) ↪ V, ∀ i : Fin (n+3), G.Adj (f i) (f (i+1)) := by
  simp only [simpleCycleOfLength, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iInf, realize_distinctTermValues, Formula.realize_rel₂, Term.realize_var,
    Sum.elim_inr, agrees]
  exact ⟨fun ⟨f, inj, adjacent⟩ => ⟨⟨f,inj⟩,adjacent⟩,
    fun ⟨f, adjacent⟩ => ⟨f, f.injective, adjacent⟩⟩

private theorem two_neighbors_cyclic_injection_surjective {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (connected : G.Preconnected)
    (degree : ∀ x, G.degree x = 2) (n : ℕ)
    (f : Fin (n+3) ↪ V) (edges : ∀ i, G.Adj (f i) (f (i+1))) :
    Function.Surjective f := by
  classical
  have closed (x y : V) (xy : G.Adj x y) (hx : x ∈ Set.range f) : y ∈ Set.range f := by
    obtain ⟨i,rfl⟩ := hx
    have previous : G.Adj (f i) (f (i-1)) := by
      have step := edges (i-1)
      rw [sub_add_cancel] at step
      exact step.symm
    have distinct : i - 1 ≠ i + 1 := by
      simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
      exact ne_of_beq_false rfl
    have pair_size : ({f (i-1),f (i+1)} : Finset V).card = 2 :=
      Finset.card_pair (fun e => distinct (f.injective e))
    have subset : ({f (i-1),f (i+1)} : Finset V) ⊆ G.neighborFinset (f i) := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact previous
      · obtain rfl := Finset.mem_singleton.mp hv
        exact edges i
    have neighbors := Finset.eq_of_subset_of_card_le subset
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, degree, pair_size])
    have hy : y ∈ G.neighborFinset (f i) := by rwa [SimpleGraph.mem_neighborFinset]
    rw [← neighbors] at hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨i-1,rfl⟩
    · obtain rfl := Finset.mem_singleton.mp hy
      exact ⟨i+1,rfl⟩
  intro y
  have chain := (SimpleGraph.reachable_iff_reflTransGen (f 0) y).mp (connected _ _)
  induction chain with
  | refl => exact ⟨0,rfl⟩
  | tail _ edge reachable => exact closed _ _ edge reachable

private theorem cycleGraph_realized_cycle_has_full_length (m n : ℕ)
    (f : Fin (n+3) ↪ Fin (m+3))
    (edges : ∀ i, (SimpleGraph.cycleGraph (m+3)).Adj (f i) (f (i+1))) : n = m := by
  classical
  let G := SimpleGraph.cycleGraph (m+3)
  have surjective := two_neighbors_cyclic_injection_surjective G SimpleGraph.cycleGraph_preconnected
    (fun _ => SimpleGraph.cycleGraph_degree_three_le) n f edges
  have size : n+3 = m+3 := by
    simpa using Fintype.card_congr (Equiv.ofBijective f ⟨f.injective,surjective⟩)
  omega

private noncomputable def longCycleLayer (k : ℕ) : Language.graph.Theory :=
  Theory.simpleGraph ∪ {exactlyTwoNeighbors} ∪ {φ | ∃ n ≤ k, φ = (simpleCycleOfLength n).not}

/-- The graph axioms, exact degree two, and all separate finite simple-cycle exclusions. -/
noncomputable def longCycleTheory : Language.graph.Theory := ⋃ k : ℕ, longCycleLayer k

private theorem longCycleLayer_mono {a b : ℕ} (hab : a ≤ b) : longCycleLayer a ⊆ longCycleLayer b := by
  rintro φ ((hs | ht) | ⟨n, hn, rfl⟩)
  · exact Or.inl (Or.inl hs)
  · exact Or.inl (Or.inr ht)
  · exact Or.inr ⟨n, hn.trans hab, rfl⟩

private theorem longCycleLayer_model (k : ℕ) :
    letI := (SimpleGraph.cycleGraph ((k+1)+3)).structure
    Fin ((k+1)+3) ⊨ longCycleLayer k := by
  classical
  let G := SimpleGraph.cycleGraph ((k+1)+3)
  letI := G.structure
  constructor
  intro φ belongs
  rcases belongs with (graphAxiom | degreeAxiom) | ⟨n, hn, rfl⟩
  · exact Theory.realize_sentence_of_mem Theory.simpleGraph graphAxiom
  · have identity : φ = exactlyTwoNeighbors := degreeAxiom
    rw [identity]
    apply (realize_exactlyTwoNeighbors G (fun _ _ => Iff.rfl)).mpr
    intro a
    rw [Cardinal.mk_fintype, SimpleGraph.card_neighborSet_eq_degree]
    exact congrArg (fun n : ℕ => (n : Cardinal)) SimpleGraph.cycleGraph_degree_three_le
  · rw [Sentence.realize_not]
    intro cycle
    obtain ⟨f, edges⟩ := (realize_simpleCycleOfLength G (fun _ _ => Iff.rfl) n).mp cycle
    have size := cycleGraph_realized_cycle_has_full_length (k+1) n f edges
    omega

/-- Each finite fragment has a finite model, even though the whole theory will
force an infinite carrier. -/
theorem longCycleTheory_finite_fragment_has_finite_model (Γ : Finset Language.graph.Sentence)
    (subset : (Γ : Language.graph.Theory) ⊆ longCycleTheory) :
    ∃ N : Theory.ModelType.{0,0,0} (Γ : Language.graph.Theory), Finite N := by
  classical
  have directed : Directed (· ⊆ ·) longCycleLayer := Monotone.directed_le
    (fun _ _ => longCycleLayer_mono)
  obtain ⟨k, enough⟩ := directed.exists_mem_subset_of_finset_subset_biUnion subset
  let V := Fin ((k+1)+3)
  letI := (SimpleGraph.cycleGraph ((k+1)+3)).structure
  haveI : V ⊨ longCycleLayer k := longCycleLayer_model k
  haveI : V ⊨ (Γ : Language.graph.Theory) := Theory.Model.mono
    (inferInstanceAs (V ⊨ longCycleLayer k)) enough
  exact ⟨Theory.ModelType.of _ V, inferInstanceAs (Finite V)⟩

private theorem cyclic_embedding_of_isCycle {V : Type u} {G : SimpleGraph V} {a : V}
    {p : G.Walk a a} (cycle : p.IsCycle) :
    ∃ n : ℕ, ∃ f : Fin (n+3) ↪ V, ∀ i, G.Adj (f i) (f (i+1)) := by
  let n := p.length - 3
  have enough : 3 ≤ p.length := cycle.three_le_length
  have size : n+3 = p.length := by dsimp [n]; omega
  let visit (i : Fin (n+3)) : V := p.getVert i.val
  have injective : Function.Injective visit := by
    intro i j same
    apply Fin.ext
    have i_bound := i.isLt
    have j_bound := j.isLt
    exact cycle.getVert_injOn' (by change i.val ≤ p.length-1; omega)
      (by change j.val ≤ p.length-1; omega) same
  refine ⟨n, ⟨visit,injective⟩, fun i => ?_⟩
  have hi := i.isLt
  have adjacent := p.adj_getVert_succ (show i.val < p.length by omega)
  change G.Adj (p.getVert i.val) (p.getVert ((i+1).val))
  rw [Fin.val_add, Fin.val_one]
  by_cases early : i.val + 1 < n+3
  · rw [Nat.mod_eq_of_lt early]
    exact adjacent
  · have last : i.val + 1 = n+3 := by omega
    rw [last, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
    have lastLen := last.trans size
    rwa [lastLen, SimpleGraph.Walk.getVert_length] at adjacent

/-- In a nonempty acyclic graph, exact degree two at every vertex forces infinitude. -/
theorem infinite_of_two_regular_acyclic {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (degree : ∀ a : V, #(G.neighborSet a) = 2) (acyclic : G.IsAcyclic) : Infinite V := by
  classical
  by_contra no
  haveI : Finite V := not_infinite_iff_finite.mp no
  letI : Fintype V := Fintype.ofFinite V
  have card (a : V) : (G.neighborSet a).ncard = 2 := by
    have h := degree a
    rw [Cardinal.mk_fintype] at h
    have size : Fintype.card (G.neighborSet a) = 2 := Nat.cast_inj.mp h
    rw [Set.ncard_eq_toFinset_card, Set.Finite.card_toFinset]
    exact size
  have cycles : G.IsCycles := fun {a} _ => card a
  obtain ⟨a⟩ := ‹Nonempty V›
  have neighbors : (G.neighborSet a).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by simp [card a])
  let component := G.connectedComponentMk a
  have belongs : a ∈ component.supp := (component.mem_supp_iff a).mpr rfl
  obtain ⟨p, cycle, _⟩ := cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    belongs neighbors
  exact acyclic p cycle

/-- Math Workspace anchor: h-753c9c858e383a8f (Long finite cycles and compactness).
Compactness gives a nonempty simple graph with exactly two neighbors per
vertex and no finite simple cycles. Every graph with these properties is infinite. -/
theorem longCycleTheory_has_infinite_acyclic_model :
    ∃ (V : Type) (G : SimpleGraph V), Infinite V ∧
      (∀ a : V, #(G.neighborSet a) = 2) ∧ G.IsAcyclic := by
  classical
  have satisfiable : longCycleTheory.IsSatisfiable := by
    apply Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
    intro Γ subset
    obtain ⟨N, _⟩ := longCycleTheory_finite_fragment_has_finite_model Γ subset
    exact ⟨N⟩
  obtain ⟨N⟩ := satisfiable
  have layerTruth (k : ℕ) (φ : Language.graph.Sentence) (mem : φ ∈ longCycleLayer k) :
      N ⊨ φ := N.is_model.realize_of_mem φ (Set.mem_iUnion_of_mem k mem)
  haveI : N ⊨ Theory.simpleGraph :=
    ⟨fun φ hφ => layerTruth 0 φ (Or.inl (Or.inl hφ))⟩
  let G := simpleGraphOfStructure N
  have degree := (realize_exactlyTwoNeighbors G (fun _ _ => Iff.rfl)).mp
    (layerTruth 0 exactlyTwoNeighbors (Or.inl (Or.inr rfl)))
  have acyclic : G.IsAcyclic := by
    intro a p cycle
    obtain ⟨n,f,edges⟩ := cyclic_embedding_of_isCycle cycle
    have model := (realize_simpleCycleOfLength G (fun _ _ => Iff.rfl) n).mpr ⟨f,edges⟩
    have forbids := layerTruth n (simpleCycleOfLength n).not (Or.inr ⟨n,le_rfl,rfl⟩)
    rw [Sentence.realize_not] at forbids
    exact forbids model
  exact ⟨N,G,infinite_of_two_regular_acyclic G degree acyclic,degree,acyclic⟩

end MathLibrary.ModelTheory
