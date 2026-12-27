import MathLibrary.UniversalAlgebra.PolynomialCongruence
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Finite elementary-translation saturation

Enumerate the translations of the supplied finite operation tables, saturate the
generator edges, and then take ordinary undirected connectivity. This does not
require enumerating all unary polynomials.
-/

namespace MathLibrary.UniversalAlgebra

universe u
variable {A : Type u}

/-- Math Workspace anchor: h-54319668ee74a22a One variable slot, with all other slots held constant. Arity zero has no slot. -/
def elementary_translation {n : ℕ} (f : (Fin n → A) → A)
    (i : Fin n) (a : Fin n → A) : A → A :=
  fun x => f (fun j => if j = i then x else a j)

/-- Math Workspace anchor: h-54319668ee74a22a One genuine variable slot in an interpreted basic operation. -/
def ElementaryTranslation (S : FinitaryOperations A) (p : A → A) : Prop :=
  ∃ n f, f ∈ S n ∧ ∃ i a, p = elementary_translation (n := n) f i a

/-- Math Workspace anchor: h-54319668ee74a22a Closure of a binary relation under every elementary translation. -/
def PreservesElementaryTranslations (S : FinitaryOperations A) (R : A → A → Prop) : Prop :=
  ∀ p, ElementaryTranslation S p → ∀ a b, R a b → R (p a) (p b)

/-- Math Workspace anchor: h-54319668ee74a22a Every elementary translation is a unary polynomial. -/
theorem elementary_translation_is_polynomial {S : FinitaryOperations A}
    {p : A → A} (hp : ElementaryTranslation S p) : UnaryPolynomial S p := by
  rcases hp with ⟨n, f, hf, i, a, rfl⟩
  refine .op f hf (fun j x => if j = i then x else a j) ?_
  intro j
  by_cases hji : j = i
  · simpa [hji] using (UnaryPolynomial.var (S := S))
  · simpa [hji] using (UnaryPolynomial.parameter (S := S) (a j))

/-- Math Workspace anchor: h-54319668ee74a22a Every algebra congruence preserves elementary translations. -/
theorem algebra_congruence_preserves_translations {S : FinitaryOperations A}
    {R : A → A → Prop} (hR : IsAlgebraCongruence S R) :
    PreservesElementaryTranslations S R :=
  fun _ hp => (algebra_congruence_iff_preserves_polynomials hR.equivalence).mp hR _
    (elementary_translation_is_polynomial hp)

/-- Math Workspace anchor: h-54319668ee74a22a Replacing the finitely many input slots individually suffices. -/
theorem elementary_translation_criterion {S : FinitaryOperations A}
    {R : A → A → Prop} (hR : Equivalence R) :
    IsAlgebraCongruence S R ↔ PreservesElementaryTranslations S R := by
  constructor
  · exact algebra_congruence_preserves_translations
  · intro hp
    classical
    refine ⟨hR, ?_⟩
    intro n f hf a b hab
    let v (s : Finset (Fin n)) (j : Fin n) := if j ∈ s then b j else a j
    have hstep (s : Finset (Fin n)) : R (f a) (f (v s)) := by
      induction s using Finset.induction_on with
      | empty => simpa [v] using hR.refl (f a)
      | @insert i s hi ih =>
        have htrans : ElementaryTranslation S (elementary_translation f i (v s)) :=
          ⟨n, f, hf, i, v s, rfl⟩
        have ha : (fun j => if j = i then a i else v s j) = v s := by
          funext j
          by_cases hji : j = i
          · subst j
            simp [v, hi]
          · simp [hji]
        have hb : (fun j => if j = i then b i else v s j) = v (insert i s) := by
          funext j
          by_cases hji : j = i
          · subst j
            simp [v]
          · simp [v, hji]
        have hs := hp _ htrans _ _ (hab i)
        unfold elementary_translation at hs
        rw [ha, hb] at hs
        exact hR.trans ih hs
    simpa [v] using hstep Finset.univ

/-- Math Workspace anchor: h-54319668ee74a22a An input operation table consists of its finite arity and interpreted function. -/
abbrev BasicTable (A : Type u) := Σ n : ℕ, (Fin n → A) → A

/-- Math Workspace anchor: h-54319668ee74a22a The interpreted basic operation family of the finite input tables. -/
def operations_of_tables (T : List (BasicTable A)) : FinitaryOperations A :=
  fun n => {f | ⟨n, f⟩ ∈ T}

section Finite
variable [Fintype A] [DecidableEq A]

/-- Math Workspace anchor: h-54319668ee74a22a Exhaustively choose each slot and every tuple of fixed elements. -/
def table_translations (t : BasicTable A) : Finset (A → A) :=
  (Finset.univ : Finset (Fin t.1 × (Fin t.1 → A))).image
    (fun d => elementary_translation t.2 d.1 d.2)

/-- Math Workspace anchor: h-54319668ee74a22a The finite enumeration includes exactly the elementary translations of this table. -/
theorem mem_table_translations (t : BasicTable A) (p : A → A) :
    p ∈ table_translations t ↔ ∃ i a, p = elementary_translation t.2 i a := by
  constructor
  · intro h
    obtain ⟨⟨i, a⟩, _, heq⟩ := Finset.mem_image.mp h
    exact ⟨i, a, heq.symm⟩
  · rintro ⟨i, a, rfl⟩
    exact Finset.mem_image.mpr ⟨(i, a), Finset.mem_univ _, rfl⟩

/-- Math Workspace anchor: h-54319668ee74a22a Enumerate translations of all given tables by finite union. -/
def all_table_translations : List (BasicTable A) → Finset (A → A)
  | [] => ∅
  | t :: T => table_translations t ∪ all_table_translations T

/-- Math Workspace anchor: h-54319668ee74a22a The enumeration is sound and complete for the actual signature. -/
theorem mem_all_table_translations (T : List (BasicTable A)) (p : A → A) :
    p ∈ all_table_translations T ↔ ElementaryTranslation (operations_of_tables T) p := by
  induction T with
  | nil => simp [all_table_translations, ElementaryTranslation, operations_of_tables]
  | cons t T ih =>
    constructor
    · intro h
      rcases Finset.mem_union.mp h with ht | hT
      · obtain ⟨i, a, heq⟩ := (mem_table_translations t p).mp ht
        exact ⟨t.1, t.2, List.mem_cons_self, i, a, heq⟩
      · obtain ⟨n, f, hf, i, a, heq⟩ := ih.mp hT
        exact ⟨n, f, List.mem_cons_of_mem _ hf, i, a, heq⟩
    · rintro ⟨n, f, hf, i, a, rfl⟩
      change (⟨n, f⟩ : BasicTable A) ∈ t :: T at hf
      rcases List.mem_cons.mp hf with ht | hT
      · subst t
        exact Finset.mem_union_left _ ((mem_table_translations _ _).mpr ⟨i, a, rfl⟩)
      · exact Finset.mem_union_right _ (ih.mpr ⟨n, f, hT, i, a, rfl⟩)

/-- Math Workspace anchor: h-54319668ee74a22a The exact recurrence E ↦ E ∪ { (p a,p b) | (a,b) ∈ E, p ∈ P }. -/
def translation_step (P : Finset (A → A)) (E : Finset (A × A)) : Finset (A × A) :=
  E ∪ P.biUnion (fun p => E.image (fun e => (p e.1, p e.2)))

/-- Math Workspace anchor: h-54319668ee74a22a Iterate the exact finite edge recurrence starting with E. -/
def translation_rounds (P : Finset (A → A)) (E : Finset (A × A)) :
    ℕ → Finset (A × A)
  | 0 => E
  | n + 1 => translation_step P (translation_rounds P E n)

omit [Fintype A] in
/-- Math Workspace anchor: h-54319668ee74a22a Each step contains the input edge set. -/
theorem translation_step_includes (P : Finset (A → A)) (E : Finset (A × A)) :
    E ⊆ translation_step P E := fun _ h => Finset.mem_union_left _ h

omit [Fintype A] in
/-- Math Workspace anchor: h-54319668ee74a22a The finite edge rounds increase monotonically. -/
theorem translation_rounds_increase (P : Finset (A → A)) (E : Finset (A × A)) :
    Monotone (translation_rounds P E) := by
  apply monotone_nat_of_le_succ
  intro n
  exact translation_step_includes _ _

omit [Fintype A] in
/-- Math Workspace anchor: h-54319668ee74a22a Equality at one round propagates to every subsequent round. -/
theorem translation_rounds_stable_from {P : Finset (A → A)} {E : Finset (A × A)}
    {n : ℕ} (h : translation_rounds P E n = translation_rounds P E (n+1)) (m : ℕ) :
    translation_rounds P E (n+m) = translation_rounds P E (n+m+1) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    change translation_step P (translation_rounds P E (n+m)) =
      translation_step P (translation_rounds P E (n+m+1))
    rw [ih]

/-- Math Workspace anchor: h-54319668ee74a22a No more than |A|² rounds are necessary, including empty inputs. -/
theorem translation_rounds_bound (P : Finset (A → A)) (E : Finset (A × A)) :
    translation_rounds P E (Fintype.card A ^ 2) =
      translation_rounds P E (Fintype.card A ^ 2 + 1) := by
  let N := Fintype.card A ^ 2
  change translation_rounds P E N = translation_rounds P E (N+1)
  by_contra h
  have hstrict (n : ℕ) (hn : n ≤ N) : translation_rounds P E n ⊂ translation_rounds P E (n+1) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨translation_step_includes _ _, ?_⟩
    intro heq
    have hs := translation_rounds_stable_from heq (N-n)
    rw [Nat.add_sub_of_le hn] at hs
    exact h hs
  have hcard (n : ℕ) (hn : n ≤ N+1) : n ≤ (translation_rounds P E n).card := by
    induction n with
    | zero => omega
    | succ n ih =>
      have hs := Finset.card_lt_card (hstrict n (by omega))
      have hi := ih (by omega)
      omega
  have hu := Finset.card_le_univ (translation_rounds P E (N+1))
  rw [Fintype.card_prod] at hu
  have hN : Fintype.card A * Fintype.card A = N := by simp [N, pow_two]
  rw [hN] at hu
  have hl := hcard (N+1) (le_refl _)
  omega

/-- Math Workspace anchor: h-54319668ee74a22a A computable finite edge list; the proof of correctness does not use an oracle
for membership in an infinite polynomial clone. -/
def saturated_translation_edges (T : List (BasicTable A)) (E : Finset (A × A)) :
    Finset (A × A) :=
  translation_rounds (all_table_translations T) E (Fintype.card A ^ 2)

/-- Math Workspace anchor: h-54319668ee74a22a The bounded saturation contains all initial generators. -/
theorem saturated_translation_edges_contains (T : List (BasicTable A)) (E : Finset (A × A)) :
    E ⊆ saturated_translation_edges T E :=
  translation_rounds_increase _ _ (Nat.zero_le _)

/-- Math Workspace anchor: h-54319668ee74a22a The bounded saturation is closed under every elementary translation. -/
theorem saturated_translation_edges_closed (T : List (BasicTable A)) (E : Finset (A × A))
    {p : A → A} (hp : ElementaryTranslation (operations_of_tables T) p)
    {a b : A} (he : (a,b) ∈ saturated_translation_edges T E) :
    (p a,p b) ∈ saturated_translation_edges T E := by
  have hmem := (mem_all_table_translations T p).mpr hp
  unfold saturated_translation_edges at he ⊢
  rw [translation_rounds_bound]
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨p, hmem, Finset.mem_image.mpr ?_⟩
  exact ⟨(a,b), he, rfl⟩

/-- Math Workspace anchor: h-54319668ee74a22a A forward or reversed edge from the finite edge set. -/
def UndirectedFiniteEdge (E : Finset (A × A)) (a b : A) : Prop :=
  (a,b) ∈ E ∨ (b,a) ∈ E

/-- Math Workspace anchor: h-54319668ee74a22a The actual reflexive transitive undirected reachability relation. -/
def EdgeConnectivity (E : Finset (A × A)) : A → A → Prop :=
  Relation.ReflTransGen (UndirectedFiniteEdge E)

omit [Fintype A] [DecidableEq A] in
/-- Math Workspace anchor: h-54319668ee74a22a Undirected reachability is an equivalence relation. -/
theorem edge_connectivity_equivalence (E : Finset (A × A)) :
    Equivalence (EdgeConnectivity E) := by
  constructor
  · intro a
    exact .refl
  · intro a b h
    exact Relation.ReflTransGen.symmetric (fun _ _ h => h.elim Or.inr Or.inl) h
  · intro a b c hab hbc
    exact hab.trans hbc

/-- Math Workspace anchor: h-54319668ee74a22a Saturated connectivity is a compatible equivalence relation. -/
theorem saturated_connectivity_is_congruence (T : List (BasicTable A)) (E : Finset (A × A)) :
    IsAlgebraCongruence (operations_of_tables T)
      (EdgeConnectivity (saturated_translation_edges T E)) := by
  apply (elementary_translation_criterion (edge_connectivity_equivalence _)).mpr
  intro p hp a b h
  have hmap {x y : A}
      (h : UndirectedFiniteEdge (saturated_translation_edges T E) x y) :
      UndirectedFiniteEdge (saturated_translation_edges T E) (p x) (p y) :=
    h.elim (fun hx => Or.inl (saturated_translation_edges_closed T E hp hx))
      (fun hy => Or.inr (saturated_translation_edges_closed T E hp hy))
  induction h with
  | refl => exact .refl
  | tail h1 h2 ih => exact ih.tail (hmap h2)

/-- Math Workspace anchor: h-54319668ee74a22a The saturated connectivity relation contains every original generator. -/
theorem saturated_connectivity_contains (T : List (BasicTable A)) (E : Finset (A × A))
    (a b : A) (h : (a,b) ∈ E) :
    EdgeConnectivity (saturated_translation_edges T E) a b :=
  Relation.ReflTransGen.single (Or.inl (saturated_translation_edges_contains T E h))

/-- Math Workspace anchor: h-54319668ee74a22a Every congruence containing E contains each round of edges. -/
theorem translation_rounds_least {T : List (BasicTable A)} {E : Finset (A × A)}
    {R : A → A → Prop} (hR : IsAlgebraCongruence (operations_of_tables T) R)
    (hE : ∀ a b, (a,b) ∈ E → R a b) (n : ℕ) :
    ∀ a b, (a,b) ∈ translation_rounds (all_table_translations T) E n → R a b := by
  induction n with
  | zero => exact hE
  | succ n ih =>
    intro a b h
    change (a,b) ∈ translation_step _ _ at h
    rcases Finset.mem_union.mp h with h | h
    · exact ih a b h
    · obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨⟨x,y⟩, hxy, heq⟩ := Finset.mem_image.mp h
      have hrel := algebra_congruence_preserves_translations hR p
        ((mem_all_table_translations T p).mp hp) x y (ih x y hxy)
      obtain ⟨ha, hb⟩ := Prod.mk.inj heq
      simpa [ha, hb] using hrel

/-- Math Workspace anchor: h-54319668ee74a22a Minimality of the saturated connectivity relation. -/
theorem saturated_connectivity_least {T : List (BasicTable A)} {E : Finset (A × A)}
    {R : A → A → Prop} (hR : IsAlgebraCongruence (operations_of_tables T) R)
    (hE : ∀ a b, (a,b) ∈ E → R a b) {a b : A}
    (h : EdgeConnectivity (saturated_translation_edges T E) a b) : R a b := by
  have he {x y : A} (hxy : (x,y) ∈ saturated_translation_edges T E) : R x y :=
    translation_rounds_least hR hE _ x y hxy
  induction h with
  | refl => exact hR.equivalence.refl _
  | tail h1 h2 ih =>
    exact hR.equivalence.trans ih (h2.elim he (fun hr => hR.equivalence.symm (he hr)))

/-- Math Workspace anchor: h-54319668ee74a22a Exact equivalence with the actual least algebra congruence. -/
theorem translation_saturation_iff_generated_congruence (T : List (BasicTable A))
    (E : Finset (A × A)) (a b : A) :
    EdgeConnectivity (saturated_translation_edges T E) a b ↔
      GeneratedCongruence (operations_of_tables T) (fun x y => (x,y) ∈ E) a b := by
  constructor
  · intro h R hR hE
    exact saturated_connectivity_least hR hE h
  · intro h
    exact h _ (saturated_connectivity_is_congruence T E) (saturated_connectivity_contains T E)

/-- Math Workspace anchor: h-54319668ee74a22a Use Mathlib's existing finite-graph connectivity decision procedure. -/
def translation_edge_graph (E : Finset (A × A)) : SimpleGraph A :=
  SimpleGraph.fromRel (fun x y => (x,y) ∈ E)

/-- Math Workspace anchor: h-54319668ee74a22a Decidable adjacency for the actual finite edge graph. -/
instance translation_edge_graph_decidable (E : Finset (A × A)) :
    DecidableRel (translation_edge_graph E).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (fun x y => (x,y) ∈ E)).Adj)

omit [Fintype A] [DecidableEq A] in
/-- Math Workspace anchor: h-54319668ee74a22a The actual Mathlib graph has exactly the required connectivity. -/
theorem edge_connectivity_iff_reachable (E : Finset (A × A)) (a b : A) :
    EdgeConnectivity E a b ↔ (translation_edge_graph E).Reachable a b := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @tail x y h1 h2 ih =>
      by_cases heq : x = y
      · subst y
        exact ih
      · exact ih.tail ⟨heq, h2⟩
  · intro h
    induction h with
    | refl => exact .refl
    | tail h1 h2 ih => exact ih.tail h2.2

/-- Math Workspace anchor: h-54319668ee74a22a Equality of actual connected component classes is exactly generated congruence. -/
theorem saturated_components_iff_generated_congruence (T : List (BasicTable A))
    (E : Finset (A × A)) (a b : A) :
    (translation_edge_graph (saturated_translation_edges T E)).connectedComponentMk a =
      (translation_edge_graph (saturated_translation_edges T E)).connectedComponentMk b ↔
      GeneratedCongruence (operations_of_tables T) (fun x y => (x,y) ∈ E) a b := by
  rw [SimpleGraph.ConnectedComponent.eq, ← edge_connectivity_iff_reachable,
    translation_saturation_iff_generated_congruence]

/-- Math Workspace anchor: h-54319668ee74a22a Executable membership in the congruence generated by the input edge list. -/
def translation_congruence_decide (T : List (BasicTable A)) (E : Finset (A × A))
    (a b : A) : Bool :=
  decide ((translation_edge_graph (saturated_translation_edges T E)).Reachable a b)

/-- Math Workspace anchor: h-54319668ee74a22a Executable edge saturation followed by finite-graph connectivity decides exactly
the actual least algebra congruence, for the specified finite table family. -/
theorem translation_congruence_decide_iff (T : List (BasicTable A)) (E : Finset (A × A))
    (a b : A) :
    translation_congruence_decide T E a b = true ↔
      GeneratedCongruence (operations_of_tables T) (fun x y => (x,y) ∈ E) a b := by
  unfold translation_congruence_decide
  rw [decide_eq_true_eq, ← edge_connectivity_iff_reachable,
    translation_saturation_iff_generated_congruence]

omit [Fintype A] in
/-- Math Workspace anchor: h-54319668ee74a22a The empty or nullary-only table family leaves every round unchanged. -/
theorem translation_rounds_no_translations (E : Finset (A × A)) (n : ℕ) :
    translation_rounds (∅ : Finset (A → A)) E n = E := by
  induction n with
  | zero => rfl
  | succ n ih => simp [translation_rounds, ih, translation_step]

/-- Math Workspace anchor: h-54319668ee74a22a Nullary tables have no variable slot, so no translations. -/
theorem all_table_translations_eq_empty_of_nullary (T : List (BasicTable A))
    (hT : ∀ t ∈ T, t.1 = 0) : all_table_translations T = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨n, f, hf, i, a, heq⟩ := (mem_all_table_translations T p).mp hp
  have hn : n = 0 := hT ⟨n,f⟩ hf
  subst n
  exact Fin.elim0 i

/-- Math Workspace anchor: h-54319668ee74a22a No positive-arity operations implies the edges do not change. -/
theorem saturated_edges_eq_input_of_nullary (T : List (BasicTable A)) (E : Finset (A × A))
    (hT : ∀ t ∈ T, t.1 = 0) : saturated_translation_edges T E = E := by
  unfold saturated_translation_edges
  rw [all_table_translations_eq_empty_of_nullary T hT, translation_rounds_no_translations]

/-- Math Workspace anchor: h-54319668ee74a22a The nullary-only boundary directly gives ordinary connectivity. -/
theorem nullary_generated_congruence_iff_connectivity (T : List (BasicTable A))
    (E : Finset (A × A)) (hT : ∀ t ∈ T, t.1 = 0) (a b : A) :
    GeneratedCongruence (operations_of_tables T) (fun x y => (x,y) ∈ E) a b ↔
      EdgeConnectivity E a b := by
  rw [← translation_saturation_iff_generated_congruence,
    saturated_edges_eq_input_of_nullary T E hT]

end Finite
end MathLibrary.UniversalAlgebra
