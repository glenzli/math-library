import MathLibrary.ModelTheory.FiniteRealization
import Mathlib.ModelTheory.Graph
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# First-order neighborhoods and an infinite clique

A formula can assert arbitrarily many specified distinct neighbors, one finite
size at a time. Each finite old neighborhood is determined by a formula with
parameters for all of its vertices.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open scoped Cardinal

namespace MathLibrary.ModelTheory

universe u v w z t

/-- A finite conjunction stating that the values of the given terms are pairwise different. -/
noncomputable def distinctTermValues {L : Language.{u,v}} {α : Type w} {ι : Type t}
    [Finite ι] (terms : ι → L.Term α) : L.Formula α :=
  Formula.iInf fun p : {p : ι × ι // p.1 ≠ p.2} => ((terms p.val.1).equal (terms p.val.2)).not

theorem realize_distinctTermValues {L : Language.{u,v}} {α : Type w} {ι : Type t}
    {V : Type z} [Finite ι] [L.Structure V] (terms : ι → L.Term α) (values : α → V) :
    (distinctTermValues terms).Realize values ↔
      Function.Injective (fun i => (terms i).realize values) := by
  simp only [distinctTermValues, Formula.realize_iInf, Formula.realize_not, Formula.realize_equal]
  constructor
  · intro all i j equal
    by_contra different
    exact all ⟨(i,j),different⟩ equal
  · intro injective p equal
    exact p.property (injective equal)

/-- A formula asserting that the center has at least n distinct neighbors. -/
noncomputable def atLeastNeighborsFormula {L : Language.{u,v}} {α : Type w}
    (E : L.Relations 2) (center : L.Term α) (n : ℕ) : L.Formula α :=
  let center' : L.Term (α ⊕ Fin n) := center.relabel Sum.inl
  let vertex (i : Fin n) : L.Term (α ⊕ Fin n) := .var (Sum.inr i)
  Formula.iExs (Fin n) ((Formula.iInf fun i => E.formula₂ center' (vertex i)) ⊓
    distinctTermValues vertex)

theorem realize_atLeastNeighborsFormula {L : Language.{u,v}} {α : Type w} {V : Type z}
    [L.Structure V] (G : SimpleGraph V) (E : L.Relations 2)
    (agrees : ∀ a b, Structure.RelMap E ![a,b] ↔ G.Adj a b)
    (center : L.Term α) (n : ℕ) (values : α → V) :
    (atLeastNeighborsFormula E center n).Realize values ↔
      Nonempty (Fin n ↪ G.neighborSet (center.realize values)) := by
  simp only [atLeastNeighborsFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iInf, Formula.realize_rel₂, realize_distinctTermValues, Term.realize_relabel,
    Sum.elim_comp_inl, Term.realize_var, Sum.elim_inr, agrees]
  constructor
  · rintro ⟨points, adjacent, injective⟩
    exact ⟨⟨fun i => ⟨points i, adjacent i⟩, fun i j h => injective (congrArg Subtype.val h)⟩⟩
  · rintro ⟨points⟩
    exact ⟨fun i => (points i).val, fun i => (points i).property,
      fun _ _ h => points.injective (Subtype.ext h)⟩

private noncomputable def onlyListedNeighbors {ι : Type t} [Finite ι] :
    Language.graph.Formula (Option ι) :=
  let center : Language.graph.Term (Option ι ⊕ Fin 1) := .var (Sum.inl none)
  let x : Language.graph.Term (Option ι ⊕ Fin 1) := .var (Sum.inr 0)
  Formula.iAlls (Fin 1) ((adj.formula₂ center x).imp
    (Formula.iSup fun i : ι => x.equal (.var (Sum.inl (some i)))))

private theorem realize_onlyListedNeighbors {ι : Type t} [Finite ι] {V : Type z}
    [Language.graph.Structure V] (G : SimpleGraph V)
    (agrees : ∀ a b, Structure.RelMap adj ![a,b] ↔ G.Adj a b) (params : Option ι → V) :
    onlyListedNeighbors.Realize params ↔
      ∀ x : V, G.Adj (params none) x → ∃ i : ι, x = params (some i) := by
  simp only [onlyListedNeighbors, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_rel₂, Formula.realize_iSup, Formula.realize_equal,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, agrees]
  constructor
  · intro all x hx
    exact all (fun _ => x) hx
  · intro all f hf
    exact all (f 0) hf

/-- An old vertex with finitely many neighbors acquires no new neighbors under
an elementary embedding of graphs. -/
theorem elementaryEmbedding_neighbors_unchanged_of_finite
    {V : Type z} {W : Type t} [Language.graph.Structure V] [Language.graph.Structure W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (oldAdj : ∀ a b, Structure.RelMap adj ![a,b] ↔ G.Adj a b)
    (newAdj : ∀ a b, Structure.RelMap adj ![a,b] ↔ H.Adj a b)
    (e : V ↪ₑ[Language.graph] W) (a : V) [Finite (G.neighborSet a)] :
    ∀ b : W, H.Adj (e a) b → ∃ c : G.neighborSet a, e c.val = b := by
  let params : Option (G.neighborSet a) → V := fun
    | none => a
    | some c => c.val
  have old : onlyListedNeighbors.Realize params :=
    (realize_onlyListedNeighbors G oldAdj params).mpr (fun c hc => ⟨⟨c,hc⟩,rfl⟩)
  have new := (realize_onlyListedNeighbors H newAdj (e ∘ params)).mp
    ((e.map_formula onlyListedNeighbors params).mpr old)
  intro b hb
  obtain ⟨c,hc⟩ := new b hb
  exact ⟨c,hc.symm⟩

/-- There is one block of n+1 vertices for each natural number n. -/
abbrev FiniteCliqueVertex := Σ n : ℕ, Fin (n+1)

/-- The disjoint union of one nonempty finite clique of each size. -/
def finiteCliqueUnion : SimpleGraph FiniteCliqueVertex where
  Adj a b := a.fst = b.fst ∧ a ≠ b
  loopless := ⟨fun _ h => h.2 rfl⟩
  symm := by
    intro a b h
    exact ⟨h.1.symm, h.2.symm⟩

private theorem finiteCliqueUnion_finite_neighbors (a : FiniteCliqueVertex) :
    (finiteCliqueUnion.neighborSet a).Finite := by
  have block := Set.finite_range (fun i : Fin (a.fst+1) => (⟨a.fst,i⟩ : FiniteCliqueVertex))
  apply block.subset
  rintro ⟨n,j⟩ h
  change a.fst = n ∧ a ≠ ⟨n,j⟩ at h
  obtain ⟨same,_⟩ := h
  subst n
  exact ⟨j,rfl⟩

private theorem finiteCliqueUnion_rich_vertex (n : ℕ) :
    ∃ a : FiniteCliqueVertex, Nonempty (Fin n ↪ finiteCliqueUnion.neighborSet a) := by
  let a : FiniteCliqueVertex := ⟨n,0⟩
  let neighbor (i : Fin n) : FiniteCliqueVertex := ⟨n,i.succ⟩
  have adjacent (i : Fin n) : finiteCliqueUnion.Adj a (neighbor i) := by
    refine ⟨rfl, fun eq => ?_⟩
    have equalValues := congrArg (fun x : FiniteCliqueVertex => x.snd.val) eq
    change 0 = i.val + 1 at equalValues
    omega
  refine ⟨a, ⟨⟨fun i => ⟨neighbor i, adjacent i⟩, ?_⟩⟩⟩
  intro i j eq
  apply Fin.ext
  have equalValues := congrArg (fun x : finiteCliqueUnion.neighborSet a => x.val.snd.val) eq
  change i.val + 1 = j.val + 1 at equalValues
  omega

private def clusteredNeighborhoods : Language.graph.Sentence :=
  let x (i : Fin 3) : Language.graph.Term (Empty ⊕ Fin 3) := .var (Sum.inr i)
  (((adj.boundedFormula₂ (x 0) (x 1)) ⊓ (adj.boundedFormula₂ (x 0) (x 2)) ⊓
    (BoundedFormula.equal (x 1) (x 2)).not).imp (adj.boundedFormula₂ (x 1) (x 2))).alls

private theorem realize_clusteredNeighborhoods {V : Type z} [Language.graph.Structure V]
    (G : SimpleGraph V) (agrees : ∀ a b, Structure.RelMap adj ![a,b] ↔ G.Adj a b) :
    V ⊨ clusteredNeighborhoods ↔
      ∀ a b c : V, G.Adj a b → G.Adj a c → b ≠ c → G.Adj b c := by
  simp only [clusteredNeighborhoods, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr, agrees]
  change (∀ v : Fin 3 → V, (G.Adj (v 0) (v 1) ∧ G.Adj (v 0) (v 2)) ∧ v 1 ≠ v 2 →
    G.Adj (v 1) (v 2)) ↔ _
  constructor
  · intro all a b c ab ac ne
    exact all ![a,b,c] ⟨⟨ab,ac⟩,ne⟩
  · rintro all v ⟨⟨ab,ac⟩,ne⟩
    exact all _ _ _ ab ac ne

private noncomputable def requiredNeighbors (n : ℕ) :
    Language.graph[[FiniteCliqueVertex]].BoundedFormula Empty 1 :=
  BoundedFormula.relabel (Sum.inr : Fin 1 → Empty ⊕ Fin 1)
    (atLeastNeighborsFormula (L := Language.graph[[FiniteCliqueVertex]])
      (Sum.inl adj) (Term.var (0 : Fin 1)) n)

private theorem realize_requiredNeighbors {V : Type z} [Language.graph.Structure V]
    [Language.graph[[FiniteCliqueVertex]].Structure V]
    [(Language.graph.lhomWithConstants FiniteCliqueVertex).IsExpansionOn V]
    (G : SimpleGraph V) (agrees : ∀ a b, Structure.RelMap adj ![a,b] ↔ G.Adj a b)
    (n : ℕ) (a : V) :
    (requiredNeighbors n).Realize default (fun _ => a) ↔ Nonempty (Fin n ↪ G.neighborSet a) := by
  rw [requiredNeighbors, Formula.realize_relabel_sumInr]
  have namedAdj (b c : V) :
      Structure.RelMap (L := Language.graph[[FiniteCliqueVertex]]) (Sum.inl adj) ![b,c] ↔ G.Adj b c := by
    change Structure.RelMap ((Language.graph.lhomWithConstants FiniteCliqueVertex).onRelation adj)
      ![b,c] ↔ _
    rw [(Language.graph.lhomWithConstants FiniteCliqueVertex).map_onRelation]
    exact agrees b c
  exact realize_atLeastNeighborsFormula G _ namedAdj _ n (fun _ => a)

private local instance finiteCliqueUnionStructure : Language.graph.Structure FiniteCliqueVertex :=
  finiteCliqueUnion.structure

private noncomputable def unboundedNeighborsType :
    Set (Language.graph[[FiniteCliqueVertex]].BoundedFormula Empty 1) :=
  Set.range requiredNeighbors

private theorem unboundedNeighborsType_finitelyRealizable :
    FinitelyRealizable FiniteCliqueVertex unboundedNeighborsType := by
  classical
  intro Γ
  choose n hn using fun φ : Γ => φ.val.property
  obtain ⟨a,⟨witnesses⟩⟩ := finiteCliqueUnion_rich_vertex (Finset.univ.sup n)
  refine ⟨a, fun φ belongs => ?_⟩
  let i : Γ := ⟨φ, belongs⟩
  have same : requiredNeighbors (n i) = φ.val := hn i
  rw [← same]
  apply (realize_requiredNeighbors finiteCliqueUnion (fun _ _ => Iff.rfl) (n i) a).mpr
  exact ⟨(Fin.castLEEmb (Finset.le_sup (f := n) (Finset.mem_univ i))).trans witnesses⟩

/-- Math Workspace anchor: h-9569f5bef6c11948 (Infinite clique of new points).
The disjoint union of the finite cliques has an elementary extension
containing an infinite clique entirely outside the old model. -/
theorem exists_elementary_extension_with_all_new_infinite_clique :
    ∃ (N : Theory.ModelType.{0,0,0} Theory.simpleGraph)
      (e : FiniteCliqueVertex ↪ₑ[Language.graph] N) (C : Set N),
      C.Infinite ∧ (simpleGraphOfStructure N).IsClique C ∧
        (∀ x ∈ C, x ∉ Set.range e) := by
  classical
  obtain ⟨N, namedEmbedding, b, realizes, oldNames, reduct⟩ :=
    (finitelyRealizable_named_iff_exists FiniteCliqueVertex unboundedNeighborsType).mp
      unboundedNeighborsType_finitelyRealizable
  let inclusion := Language.graph.lhomWithConstants FiniteCliqueVertex
  letI : Language.graph.Structure N := inclusion.reduct N
  letI : inclusion.IsExpansionOn N := LHom.isExpansionOn_reduct inclusion N
  obtain ⟨e, e_eq⟩ := reduct
  haveI : N ⊨ Theory.simpleGraph := (e.theory_model_iff _).mp inferInstance
  letI : Nonempty N := ⟨b⟩
  let H := simpleGraphOfStructure N
  have abundant (n : ℕ) : Nonempty (Fin n ↪ H.neighborSet b) :=
    (realize_requiredNeighbors H (fun _ _ => Iff.rfl) n b).mp
      (realizes (requiredNeighbors n) ⟨n,rfl⟩)
  have infiniteNeighbors : (H.neighborSet b).Infinite :=
    Set.infinite_coe_iff.mp (Cardinal.infinite_iff.mpr (Cardinal.aleph0_le.mpr fun n => by
      obtain ⟨indices⟩ := abundant n
      simpa using Cardinal.mk_le_of_injective indices.injective))
  have unchanged (a : FiniteCliqueVertex) (x : N) (hx : H.Adj (e a) x) :
      ∃ c : finiteCliqueUnion.neighborSet a, e c.val = x := by
    haveI := (finiteCliqueUnion_finite_neighbors a).to_subtype
    exact elementaryEmbedding_neighbors_unchanged_of_finite finiteCliqueUnion H
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) e a x hx
  have bNew : b ∉ Set.range e := by
    rintro ⟨a, equal⟩
    have subset_old : H.neighborSet b ⊆ e '' finiteCliqueUnion.neighborSet a := by
      intro x hx
      have adjacent : H.Adj (e a) x := equal ▸ hx
      obtain ⟨c, hc⟩ := unchanged a x adjacent
      exact ⟨c.val,c.property,hc⟩
    exact infiniteNeighbors (((finiteCliqueUnion_finite_neighbors a).image e).subset subset_old)
  have allNew (x : N) (hx : H.Adj b x) : x ∉ Set.range e := by
    rintro ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := unchanged a b hx.symm
    exact bNew ⟨c.val,hc⟩
  have oldClustered : FiniteCliqueVertex ⊨ clusteredNeighborhoods :=
    (realize_clusteredNeighborhoods finiteCliqueUnion (fun _ _ => Iff.rfl)).mpr
      (fun _ _ _ h₁ h₂ ne => ⟨h₁.1.symm.trans h₂.1, ne⟩)
  have clustered := (realize_clusteredNeighborhoods H (fun _ _ => Iff.rfl)).mp
    ((e.map_sentence clusteredNeighborhoods).mp oldClustered)
  let C := insert b (H.neighborSet b)
  have clique : H.IsClique C := by
    intro x hx y hy ne
    rcases Set.mem_insert_iff.mp hx with rfl | adjacentX
    · rcases Set.mem_insert_iff.mp hy with rfl | adjacentY
      · exact (ne rfl).elim
      · exact adjacentY
    · rcases Set.mem_insert_iff.mp hy with rfl | adjacentY
      · exact adjacentX.symm
      · exact clustered b x y adjacentX adjacentY ne
  have CNew (x : N) (hx : x ∈ C) : x ∉ Set.range e := by
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact bNew
    · exact allNew x hx
  exact ⟨Theory.ModelType.of Theory.simpleGraph N, e, C,
    infiniteNeighbors.mono (Set.subset_insert _ _), clique, CNew⟩

end MathLibrary.ModelTheory
