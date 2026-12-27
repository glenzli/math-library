import MathLibrary.ModelTheory.FiniteRealization
import Mathlib.ModelTheory.Graph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Finite walks and elementary extensions of graphs

The formula for a walk of a fixed length allows repeated vertices. The whole
set of lengths is used externally as a family of formulas.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w z

private def extendTerm {L : Language.{u, v}} {α : Type w} {k : ℕ}
    (t : L.Term (α ⊕ Fin k)) : L.Term (α ⊕ Fin (k+1)) :=
  t.relabel (Sum.map id Fin.castSucc)

private theorem realize_extendTerm {L : Language.{u, v}} {α : Type w} {V : Type z}
    [L.Structure V] {k : ℕ} (t : L.Term (α ⊕ Fin k)) (v : α → V) (xs : Fin k → V) (a : V) :
    (extendTerm t).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  rw [extendTerm, Term.realize_relabel]
  congr 1
  funext i
  cases i <;> simp [Fin.snoc_castSucc]

/-- A formula for a walk of exactly the prescribed finite length. -/
def walkLengthFormula {L : Language.{u, v}} {α : Type w} (E : L.Relations 2) :
    (n : ℕ) → {k : ℕ} → L.Term (α ⊕ Fin k) → L.Term (α ⊕ Fin k) → L.BoundedFormula α k
  | 0, _, s, t => .equal s t
  | n+1, k, s, t =>
    let middle : L.Term (α ⊕ Fin (k+1)) := .var (Sum.inr (Fin.last k))
    ((E.boundedFormula₂ (extendTerm s) middle) ⊓
      walkLengthFormula E n middle (extendTerm t)).ex

/-- Existence of a genuine walk with the specified number of edges. -/
def HasWalkOfLength {V : Type z} (G : SimpleGraph V) (n : ℕ) (a b : V) : Prop :=
  ∃ p : G.Walk a b, p.length = n

private theorem walkLength_zero {V : Type z} (G : SimpleGraph V) (a b : V) :
    a = b ↔ HasWalkOfLength G 0 a b := by
  constructor
  · rintro rfl
    exact ⟨.nil, rfl⟩
  · rintro ⟨p, length⟩
    cases p with
    | nil => rfl
    | cons adjacent tail => simp at length

private theorem walkLength_succ {V : Type z} (G : SimpleGraph V) (n : ℕ) (a b : V) :
    (∃ c : V, G.Adj a c ∧ HasWalkOfLength G n c b) ↔
      HasWalkOfLength G (n+1) a b := by
  constructor
  · rintro ⟨c, adjacent, suffix, length⟩
    exact ⟨.cons adjacent suffix, by simp [length]⟩
  · rintro ⟨path, length⟩
    cases path with
    | nil => simp at length
    | cons adjacent suffix =>
      exact ⟨_, adjacent, suffix, by simpa only [SimpleGraph.Walk.length_cons, Nat.succ.injEq]
        using length⟩

/-- The syntactic length index agrees with the length of a genuine graph walk. -/
theorem realize_walkLengthFormula {L : Language.{u, v}} {α : Type w} {V : Type z}
    [L.Structure V] (G : SimpleGraph V) (E : L.Relations 2)
    (agrees : ∀ a b, Structure.RelMap E ![a,b] ↔ G.Adj a b)
    (n : ℕ) {k : ℕ} (s t : L.Term (α ⊕ Fin k)) (v : α → V) (xs : Fin k → V) :
    (walkLengthFormula E n s t).Realize v xs ↔
      HasWalkOfLength G n (s.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) := by
  induction n generalizing k with
  | zero =>
    exact walkLength_zero G _ _
  | succ n ih =>
    rw [walkLengthFormula, BoundedFormula.realize_ex]
    simp only [BoundedFormula.realize_inf, ih]
    simp only [BoundedFormula.realize_rel₂, realize_extendTerm,
      Term.realize_var, Sum.elim_inr, Fin.snoc_last, agrees]
    exact walkLength_succ G n _ _

/-- The simple integer graph with edges exactly between consecutive coordinates. -/
def integerLine : SimpleGraph ℤ where
  Adj a b := (a-b).natAbs = 1
  symm := by
    intro a b h
    rw [show b-a = -(a-b) by omega, Int.natAbs_neg]
    exact h
  loopless := ⟨fun a => by simp⟩

private theorem integerLine_succ (a : ℤ) : integerLine.Adj a (a+1) := by
  change (a-(a+1)).natAbs = 1
  rw [show a-(a+1) = -1 by omega]
  rfl

theorem integerLine_connected : integerLine.Connected := by
  apply (SimpleGraph.connected_iff integerLine).mpr
  refine ⟨?_, inferInstance⟩
  have ascending (a b : ℤ) (in_order : a ≤ b) : integerLine.Reachable a b :=
    Int.le_induction (SimpleGraph.Reachable.refl a)
      (fun k _ reach => reach.trans ((integerLine_succ k).reachable)) b in_order
  intro a b
  rcases le_total a b with hab | hba
  · exact ascending a b hab
  · exact (ascending b a hba).symm

theorem integerLine_displacement_le_length {a b : ℤ} (p : integerLine.Walk a b) :
    (a-b).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a c b edge tail distance =>
    change (a-c).natAbs = 1 at edge
    rw [SimpleGraph.Walk.length_cons]
    calc
      (a-b).natAbs = ((a-c)+(c-b)).natAbs := by congr 1; omega
      _ ≤ (a-c).natAbs + (c-b).natAbs := Int.natAbs_add_le _ _
      _ ≤ tail.length + 1 := by omega

private def avoidsOldZero (n : ℕ) : Language.graph[[ℤ]].BoundedFormula Empty 1 :=
  (walkLengthFormula (Sum.inl adj) n (Language.graph.con (0 : ℤ)).term
    (.var (Sum.inr 0))).not

private theorem realize_avoidsOldZero {V : Type z} [Language.graph.Structure V]
    [Language.graph[[ℤ]].Structure V] [(Language.graph.lhomWithConstants ℤ).IsExpansionOn V]
    (G : SimpleGraph V) (agrees : ∀ a b, Structure.RelMap adj ![a,b] ↔ G.Adj a b)
    (n : ℕ) (vertex : V) :
    (avoidsOldZero n).Realize default (fun _ => vertex) ↔
      ¬ HasWalkOfLength G n (constantMap (L := Language.graph[[ℤ]]) (M := V)
        (Language.graph.con (0 : ℤ))) vertex := by
  have named_agrees (a b : V) :
      Structure.RelMap (L := Language.graph[[ℤ]]) (Sum.inl adj) ![a,b] ↔ G.Adj a b := by
    change Structure.RelMap ((Language.graph.lhomWithConstants ℤ).onRelation adj) ![a,b] ↔ _
    rw [(Language.graph.lhomWithConstants ℤ).map_onRelation]
    exact agrees a b
  rw [avoidsOldZero, BoundedFormula.realize_not, realize_walkLengthFormula G _ named_agrees]
  simp only [Term.realize_var, Sum.elim_inr, Term.realize_constants]

private local instance integerLineStructure : Language.graph.Structure ℤ := integerLine.structure

private def noFiniteWalkType : Set (Language.graph[[ℤ]].BoundedFormula Empty 1) :=
  Set.range avoidsOldZero

private theorem noFiniteWalkType_finitelyRealizable : FinitelyRealizable ℤ noFiniteWalkType := by
  classical
  intro Γ
  choose n hn using fun φ : Γ => φ.val.property
  let x : ℕ := Finset.univ.sup n + 1
  refine ⟨(x : ℤ), fun φ belongs => ?_⟩
  let i : Γ := ⟨φ, belongs⟩
  have same : avoidsOldZero (n i) = φ.val := hn i
  rw [← same]
  apply (realize_avoidsOldZero integerLine (fun _ _ => Iff.rfl) (n i) (x : ℤ)).mpr
  rintro ⟨p, hp⟩
  change integerLine.Walk 0 (x : ℤ) at p
  have length : p.length = n i := hp
  have distance := integerLine_displacement_le_length p
  simp only [zero_sub, Int.natAbs_neg, Int.natAbs_natCast, length] at distance
  exact (not_le_of_gt (Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finset.mem_univ i)))) distance

/-- Math Workspace anchor: h-3d81eceec57c77d0 (Disconnected elementary extension).
The connected integer line has an infinite elementary extension with an
unreachable vertex, measured from the image of the old vertex zero. -/
theorem exists_disconnected_elementary_extension :
    ∃ (N : Theory.ModelType.{0,0,0} Theory.simpleGraph)
      (e : ℤ ↪ₑ[Language.graph] N) (b : N),
      Infinite N ∧ ¬ (simpleGraphOfStructure N).Reachable (e 0) b := by
  classical
  obtain ⟨N, namedEmbedding, b, hb, oldNames, elementaryReduct⟩ :=
    (finitelyRealizable_named_iff_exists ℤ noFiniteWalkType).mp
      noFiniteWalkType_finitelyRealizable
  let i := Language.graph.lhomWithConstants ℤ
  letI : Language.graph.Structure N := i.reduct N
  letI : i.IsExpansionOn N := LHom.isExpansionOn_reduct i N
  obtain ⟨e, e_eq⟩ := elementaryReduct
  haveI : N ⊨ Theory.simpleGraph := (e.theory_model_iff _).mp inferInstance
  letI : Nonempty N := ⟨b⟩
  let graph := simpleGraphOfStructure N
  refine ⟨Theory.ModelType.of Theory.simpleGraph N, e, b, Infinite.of_injective e e.injective, ?_⟩
  rintro ⟨path⟩
  have contradiction := (realize_avoidsOldZero graph (fun _ _ => Iff.rfl) path.length b).mp
    (hb (avoidsOldZero path.length) ⟨path.length,rfl⟩)
  have zero_name : constantMap (L := Language.graph[[ℤ]]) (M := N)
      (Language.graph.con (0 : ℤ)) = e 0 := ((e_eq 0).trans (oldNames 0)).symm
  apply contradiction
  rw [zero_name]
  exact ⟨path,rfl⟩

/-- Math Workspace anchor: h-eba1ac850528d26f (Nonaxiomatizability of connectedness).
No theory in the graph language characterizes the nonempty connected graphs. -/
theorem connected_graphs_not_first_order_axiomatizable :
    ¬ ∃ T : Language.graph.Theory, ∀ (V : Type) [Nonempty V] (G : SimpleGraph V),
      @Theory.Model Language.graph V G.structure T ↔ G.Connected := by
  rintro ⟨T, characterizes⟩
  have oldModel : ℤ ⊨ T := (characterizes ℤ integerLine).mpr integerLine_connected
  obtain ⟨N, e, b, _, unreachable⟩ := exists_disconnected_elementary_extension
  have newModel := (e.theory_model_iff T).mp oldModel
  have GModel : @Theory.Model Language.graph N (simpleGraphOfStructure N).structure T := by
    rw [structure_simpleGraphOfStructure]
    exact newModel
  exact unreachable ((characterizes N (simpleGraphOfStructure N)).mp GModel |>.preconnected _ _)

/-- A vertex is either an isolated point or the indicated endpoint of a matching edge. -/
abbrev MatchingVertex := ℕ ⊕ (ℕ × Bool)

private def matchingAdj : MatchingVertex → MatchingVertex → Prop
  | .inr (n, left), .inr (m, right) => n = m ∧ left ≠ right
  | _, _ => False

/-- Countably many isolated vertices and countably many components each consisting of one edge. -/
def matchingWithIsolatedVertices : SimpleGraph MatchingVertex where
  Adj := matchingAdj
  symm := by
    rintro (a | ⟨a,i⟩) (b | ⟨b,j⟩)
    · exact id
    · exact id
    · exact id
    · rintro ⟨same, different⟩
      exact ⟨same.symm, different.symm⟩
  loopless := ⟨by rintro (a | ⟨a,i⟩) <;> simp [matchingAdj]⟩

private def rematch : MatchingVertex ≃ Option MatchingVertex where
  toFun
    | .inl n => some (.inl (n+1))
    | .inr (0, false) => some (.inl 0)
    | .inr (0, true) => none
    | .inr (n+1, j) => some (.inr (n,j))
  invFun
    | none => .inr (0,true)
    | some (.inl 0) => .inr (0,false)
    | some (.inl (n+1)) => .inl n
    | some (.inr (n,j)) => .inr (n+1,j)
  left_inv := by
    intro x
    rcases x with n | ⟨n,j⟩
    · rfl
    · cases n <;> cases j <;> rfl
  right_inv := by
    rintro (_ | (n | ⟨n,j⟩))
    · rfl
    · cases n <;> rfl
    · rfl

/-- The same graph after adding an edge from the old isolated vertex zero to a new vertex. -/
def matchingAfterAddingEdge : SimpleGraph (Option MatchingVertex) :=
  matchingWithIsolatedVertices.comap rematch.symm

private theorem oldMatchingAdj (a b : MatchingVertex) :
    matchingAfterAddingEdge.Adj (some a) (some b) ↔ matchingWithIsolatedVertices.Adj a b := by
  change matchingAdj (rematch.symm (some a)) (rematch.symm (some b)) ↔ matchingAdj a b
  rcases a with a | ⟨a,i⟩ <;> rcases b with b | ⟨b,j⟩
  · cases a <;> cases b <;> simp [rematch, matchingAdj]
  · cases a <;> simp [rematch, matchingAdj]
  · cases b <;> simp [rematch, matchingAdj]
  · simp [rematch, matchingAdj]

private theorem newMatchingAdj (a : MatchingVertex) :
    matchingAfterAddingEdge.Adj (some a) none ↔ a = .inl 0 := by
  change matchingAdj (rematch.symm (some a)) (rematch.symm none) ↔ _
  rcases a with a | ⟨a,i⟩
  · cases a <;> simp [rematch, matchingAdj]
  · simp [rematch, matchingAdj]

private def hasNeighbor : Language.graph.Formula (Fin 1) :=
  (adj.boundedFormula₂ (.var (Sum.inl 0)) (.var (Sum.inr 0))).ex

private theorem realize_hasNeighbor {V : Type z} (G : SimpleGraph V) (x : V) :
    letI := G.structure
    hasNeighbor.Realize (fun _ => x) ↔ ∃ y : V, G.Adj x y := by
  letI := G.structure
  simp [hasNeighbor, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_rel₂,
    Fin.snoc_zero]
  rfl

private local instance oldMatchingStructure : Language.graph.Structure MatchingVertex :=
  matchingWithIsolatedVertices.structure

private local instance newMatchingStructure : Language.graph.Structure (Option MatchingVertex) :=
  matchingAfterAddingEdge.structure

/-- Math Workspace anchor: h-90c9c3fdc2eff7bf (Non-elementary inclusion).
The inclusion of the old vertices preserves graph adjacency in both directions, and
the two graphs are isomorphic. That specific inclusion fails elementarity. -/
theorem matching_isomorphic_with_nonelementary_inclusion :
    Nonempty (matchingWithIsolatedVertices ≃g matchingAfterAddingEdge) ∧
      (∀ a b : MatchingVertex,
        matchingAfterAddingEdge.Adj (some a) (some b) ↔ matchingWithIsolatedVertices.Adj a b) ∧
      (∀ a : MatchingVertex, matchingAfterAddingEdge.Adj (some a) none ↔ a = .inl 0) ∧
      ¬ ∃ e : MatchingVertex ↪ₑ[Language.graph] Option MatchingVertex,
        ∀ a : MatchingVertex, e a = some a := by
  refine ⟨⟨⟨rematch, fun {a b} => ?_⟩⟩, oldMatchingAdj, newMatchingAdj, ?_⟩
  · change matchingWithIsolatedVertices.Adj (rematch.symm (rematch a)) (rematch.symm (rematch b)) ↔ _
    simp
  · rintro ⟨e, inclusion⟩
    let old : MatchingVertex := .inl 0
    have oldIsolated : ¬ ∃ y, matchingWithIsolatedVertices.Adj old y := by
      rintro ⟨y, h⟩
      cases y <;> exact h
    have newNeighbor : ∃ y, matchingAfterAddingEdge.Adj (some old) y := ⟨none, (newMatchingAdj old).mpr rfl⟩
    have newTrue := (realize_hasNeighbor matchingAfterAddingEdge (some old)).mpr newNeighbor
    have same := e.map_formula hasNeighbor (fun _ => old)
    have oldTrue := same.mp (by simpa [Function.comp_def, inclusion] using newTrue)
    exact oldIsolated ((realize_hasNeighbor matchingWithIsolatedVertices old).mp oldTrue)

end MathLibrary.ModelTheory
