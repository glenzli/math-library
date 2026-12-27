import Mathlib.ModelTheory.Graph
import Mathlib.Tactic.FinCases
import Mathlib.SetTheory.Cardinal.Finite

/-!
# First-order Scott sentences for finite simple graphs

The sentence names all vertices, requires them to be distinct, exhausts
the domain, and records both truth values of adjacency.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language Structure

namespace MathLibrary.ModelTheory

universe u

private noncomputable def distinctNames (n : ℕ) : Language.graph.Formula (Empty ⊕ Fin n) :=
  Formula.iInf (fun ij : Fin n × Fin n =>
    if ij.1 = ij.2 then ⊤
    else ((Term.var (.inr ij.1)).equal (.var (.inr ij.2))).not)

private noncomputable def coversDomain (n : ℕ) : Language.graph.Formula (Empty ⊕ Fin n) :=
  (BoundedFormula.iSup (fun i : Fin n =>
    (Term.var (.inl (.inr i))).bdEqual (Term.var (.inr 0)))).all

private noncomputable def adjacencyDiagram {n : ℕ} (G : SimpleGraph (Fin n)) :
    Language.graph.Formula (Empty ⊕ Fin n) := by
  classical
  exact Formula.iInf (fun ij : Fin n × Fin n =>
    let edge := adj.formula₂ (Term.var (.inr ij.1)) (Term.var (.inr ij.2))
    if G.Adj ij.1 ij.2 then edge else edge.not)

/-- The sentence asserting that the whole graph is a copy of the specified
finite simple graph. -/
noncomputable def finiteGraphScottSentence {n : ℕ} (G : SimpleGraph (Fin n)) :
    Language.graph.Sentence :=
  Formula.iExs (Fin n) (distinctNames n ⊓ coversDomain n ⊓ adjacencyDiagram G)

private theorem realizes_distinct_names {M : Type u} [Language.graph.Structure M]
    {n : ℕ} (a : Empty ⊕ Fin n → M) :
    (distinctNames n).Realize a ↔ Function.Injective (a ∘ Sum.inr) := by
  rw [distinctNames, Formula.realize_iInf]
  constructor
  · intro distinct i j eq
    by_contra diff
    have fact := distinct (i, j)
    have unequal : a (.inr i) ≠ a (.inr j) := by simpa [diff] using fact
    exact unequal eq
  · intro inj ⟨i, j⟩
    by_cases same : i = j
    · simp [same]
    · simpa [same] using inj.ne same

private theorem realizes_covers_domain {M : Type u} [Language.graph.Structure M]
    {n : ℕ} (a : Empty ⊕ Fin n → M) :
    (coversDomain n).Realize a ↔ Function.Surjective (a ∘ Sum.inr) := by
  simp only [coversDomain, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_iSup, BoundedFormula.realize_bdEqual, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Fin.snoc_zero]
  rfl

private theorem realizes_adjacency_diagram {M : Type u} [Language.graph.Structure M]
    {n : ℕ} (G : SimpleGraph (Fin n)) (a : Empty ⊕ Fin n → M) :
    (adjacencyDiagram G).Realize a ↔
      ∀ i j, G.Adj i j ↔ RelMap adj ![a (.inr i), a (.inr j)] := by
  classical
  rw [adjacencyDiagram, Formula.realize_iInf]
  constructor
  · intro diagram i j
    have entry := diagram (i, j)
    by_cases edge : G.Adj i j
    · exact iff_of_true edge (by simpa [edge, Formula.realize_rel₂, Term.realize_var] using entry)
    · exact iff_of_false edge (by simpa [edge, Formula.realize_rel₂, Term.realize_var] using entry)
  · intro diagram ⟨i, j⟩
    by_cases edge : G.Adj i j
    · simpa [edge, Formula.realize_rel₂, Term.realize_var] using (diagram i j).mp edge
    · simpa [edge, Formula.realize_rel₂, Term.realize_var] using fun hasEdge => edge ((diagram i j).mpr hasEdge)

private theorem realizes_finite_graph_enumeration {M : Type u} [Language.graph.Structure M]
    {n : ℕ} (G : SimpleGraph (Fin n)) :
    M ⊨ finiteGraphScottSentence G ↔
      ∃ a : Fin n → M, Function.Injective a ∧ Function.Surjective a ∧
        ∀ i j, G.Adj i j ↔ RelMap adj ![a i, a j] := by
  change Formula.Realize (finiteGraphScottSentence G) (default : Empty → M) ↔ _
  rw [finiteGraphScottSentence, Formula.realize_iExs]
  simp only [Formula.realize_inf, realizes_distinct_names, realizes_covers_domain,
    realizes_adjacency_diagram, Sum.elim_comp_inr, Sum.elim_inr, and_assoc]

/-- First-order realization is equivalent to isomorphism with the finite graph,
with no cardinality restriction on the comparison structure. -/
theorem realizes_finite_graph_scott_sentence_iff {M : Type u} [structureM : Language.graph.Structure M]
    {n : ℕ} (G : SimpleGraph (Fin n)) :
    M ⊨ finiteGraphScottSentence G ↔
      Nonempty (@Language.Equiv Language.graph (Fin n) M G.structure structureM) := by
  classical
  letI := G.structure
  rw [realizes_finite_graph_enumeration]
  constructor
  · rintro ⟨a, inj, surj, adjacency⟩
    refine ⟨⟨_root_.Equiv.ofBijective a ⟨inj, surj⟩, ?_, ?_⟩⟩
    · intro m op _
      exact Empty.elim op
    · intro m relation xs
      cases relation
      change RelMap adj (a ∘ xs) ↔ G.Adj (xs 0) (xs 1)
      have tuple : a ∘ xs = ![a (xs 0), a (xs 1)] := by
        funext i
        fin_cases i <;> rfl
      rw [tuple]
      exact (adjacency _ _).symm
  · rintro ⟨e⟩
    refine ⟨e, e.toEquiv.injective, e.toEquiv.surjective, ?_⟩
    intro i j
    have moved : (e ∘ (![i, j] : Fin 2 → Fin n)) = ![e i, e j] := by
      funext k
      fin_cases k <;> rfl
    change RelMap adj (![i, j] : Fin 2 → Fin n) ↔ RelMap adj ![e i, e j]
    rw [← moved]
    exact (e.map_rel adj ![i, j]).symm

/-- The graph on three mutually adjacent vertices and a fourth isolated vertex. -/
def triangleWithIsolatedVertex : SimpleGraph (Fin 4) where
  Adj i j := i.val < 3 ∧ j.val < 3 ∧ i ≠ j
  symm := fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

noncomputable def triangleWithIsolateScottSentence : Language.graph.Sentence :=
  finiteGraphScottSentence triangleWithIsolatedVertex

/-- Math Workspace anchor: h-9c30edf1609de2be (三角形和孤立点的 Scott 句).
Every model of the displayed sentence has exactly four vertices and the
indicated adjacency. -/
theorem triangle_with_isolate_scott_sentence_models {M : Type u} [S : Language.graph.Structure M] :
    M ⊨ triangleWithIsolateScottSentence ↔
      Nonempty (@Language.Equiv Language.graph (Fin 4) M triangleWithIsolatedVertex.structure S) :=
  realizes_finite_graph_scott_sentence_iff _

/-- Math Workspace anchor: h-9c30edf1609de2be (三角形和孤立点的 Scott 句). -/
theorem triangle_with_isolate_scott_sentence_has_card_four {M : Type u} [Language.graph.Structure M]
    (truth : M ⊨ triangleWithIsolateScottSentence) : Finite M ∧ Nat.card M = 4 := by
  letI := triangleWithIsolatedVertex.structure
  obtain ⟨e⟩ := triangle_with_isolate_scott_sentence_models.mp truth
  exact ⟨Finite.of_equiv (Fin 4) e.toEquiv, by simpa using Nat.card_congr e.toEquiv.symm⟩

end MathLibrary.ModelTheory
