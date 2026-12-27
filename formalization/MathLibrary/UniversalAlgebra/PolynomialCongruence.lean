import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Basic

/-!
# Unary polynomials and generated algebra congruences

The basic operations are represented by their interpreted functions, indexed by finite
arity (including zero). Symbols with identical interpretations make no difference to
polynomial functions or congruences.
-/

namespace MathLibrary.UniversalAlgebra

universe u

abbrev FinitaryOperations (A : Type u) :=
  (n : ℕ) → Set ((Fin n → A) → A)

/-- Unary polynomial functions built from one variable, parameters and basic operations. -/
inductive UnaryPolynomial {A : Type u} (S : FinitaryOperations A) : (A → A) → Prop
  | var : UnaryPolynomial S id
  | parameter (a : A) : UnaryPolynomial S (fun _ => a)
  | op {n : ℕ} (f : (Fin n → A) → A) (hf : f ∈ S n)
      (p : Fin n → A → A) (hp : ∀ i, UnaryPolynomial S (p i)) :
      UnaryPolynomial S (fun x => f (fun i => p i x))

theorem unary_polynomial_comp {A : Type u} {S : FinitaryOperations A}
    {p q : A → A} (hp : UnaryPolynomial S p) (hq : UnaryPolynomial S q) :
    UnaryPolynomial S (p ∘ q) := by
  induction hp with
  | var => exact hq
  | parameter a => exact .parameter a
  | op f hf p _ ih =>
    exact .op f hf (fun i => p i ∘ q) ih

/-- A congruence is an equivalence relation compatible with every basic operation. -/
structure IsAlgebraCongruence {A : Type u} (S : FinitaryOperations A)
    (R : A → A → Prop) : Prop where
  equivalence : Equivalence R
  compatible : ∀ n (f : (Fin n → A) → A), f ∈ S n →
    ∀ a b : Fin n → A, (∀ i, R (a i) (b i)) → R (f a) (f b)

def PreservesUnaryPolynomials {A : Type u} (S : FinitaryOperations A)
    (R : A → A → Prop) : Prop :=
  ∀ p : A → A, UnaryPolynomial S p → ∀ a b, R a b → R (p a) (p b)

theorem algebra_congruence_preserves_polynomials {A : Type u} {S : FinitaryOperations A}
    {R : A → A → Prop} (hR : IsAlgebraCongruence S R) :
    PreservesUnaryPolynomials S R := by
  intro p hp
  induction hp with
  | var => exact fun _ _ h => h
  | parameter a => exact fun _ _ _ => hR.equivalence.refl a
  | @op n f hf p _ ih =>
    intro a b h
    exact hR.compatible n f hf _ _ (fun i => ih i a b h)

theorem preserves_polynomials_implies_compatible {A : Type u} {S : FinitaryOperations A}
    {R : A → A → Prop} (hR : Equivalence R) (hp : PreservesUnaryPolynomials S R) :
    IsAlgebraCongruence S R := by
  classical
  refine ⟨hR, ?_⟩
  intro n f hf a b hab
  let v (s : Finset (Fin n)) (j : Fin n) := if j ∈ s then b j else a j
  have hstep (s : Finset (Fin n)) : R (f a) (f (v s)) := by
    induction s using Finset.induction_on with
    | empty => simpa [v] using hR.refl (f a)
    | @insert i s hi ih =>
      let p : A → A := fun x => f (fun j => if j = i then x else v s j)
      have hpoly : UnaryPolynomial S p := by
        refine .op f hf (fun j x => if j = i then x else v s j) ?_
        intro j
        by_cases hji : j = i
        · simpa [hji] using (UnaryPolynomial.var (S := S))
        · simpa [hji] using (UnaryPolynomial.parameter (S := S) (v s j))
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
      have hs := hp p hpoly (a i) (b i) (hab i)
      change R (f (fun j => if j = i then a i else v s j))
        (f (fun j => if j = i then b i else v s j)) at hs
      rw [ha, hb] at hs
      exact hR.trans ih hs
  simpa [v] using hstep Finset.univ

/-- Math Workspace anchor: h-7eaa277c70db46ab 一元多项式判据。 -/
theorem algebra_congruence_iff_preserves_polynomials {A : Type u}
    {S : FinitaryOperations A} {R : A → A → Prop} (hR : Equivalence R) :
    IsAlgebraCongruence S R ↔ PreservesUnaryPolynomials S R :=
  ⟨algebra_congruence_preserves_polynomials, preserves_polynomials_implies_compatible hR⟩

/-- The intersection of congruences containing a given binary relation. -/
def GeneratedCongruence {A : Type u} (S : FinitaryOperations A)
    (E : A → A → Prop) (a b : A) : Prop :=
  ∀ R : A → A → Prop, IsAlgebraCongruence S R →
    (∀ x y, E x y → R x y) → R a b

def PolynomialEdge {A : Type u} (S : FinitaryOperations A)
    (E : A → A → Prop) (a b : A) : Prop :=
  ∃ p : A → A, UnaryPolynomial S p ∧ ∃ x y, E x y ∧ a = p x ∧ b = p y

def UndirectedPolynomialEdge {A : Type u} (S : FinitaryOperations A)
    (E : A → A → Prop) (a b : A) : Prop :=
  PolynomialEdge S E a b ∨ PolynomialEdge S E b a

theorem undirected_polynomial_edge_symmetric {A : Type u} {S : FinitaryOperations A}
    {E : A → A → Prop} : Symmetric (UndirectedPolynomialEdge S E) :=
  fun _ _ h => h.elim Or.inr Or.inl

theorem polynomial_edge_map {A : Type u} {S : FinitaryOperations A}
    {E : A → A → Prop} {p : A → A} (hp : UnaryPolynomial S p)
    {a b : A} (h : PolynomialEdge S E a b) : PolynomialEdge S E (p a) (p b) := by
  obtain ⟨q, hq, x, y, hE, rfl, rfl⟩ := h
  exact ⟨p ∘ q, unary_polynomial_comp hp hq, x, y, hE, rfl, rfl⟩

theorem undirected_polynomial_edge_map {A : Type u} {S : FinitaryOperations A}
    {E : A → A → Prop} {p : A → A} (hp : UnaryPolynomial S p)
    {a b : A} (h : UndirectedPolynomialEdge S E a b) :
    UndirectedPolynomialEdge S E (p a) (p b) :=
  h.elim (fun h => Or.inl (polynomial_edge_map hp h))
    (fun h => Or.inr (polynomial_edge_map hp h))

/-- Finite chains of forward or reversed unary polynomial images of the generators.
The reflexive transitive closure uses one tail constructor per edge. -/
def PolynomialChain {A : Type u} (S : FinitaryOperations A)
    (E : A → A → Prop) : A → A → Prop :=
  Relation.ReflTransGen (UndirectedPolynomialEdge S E)

theorem polynomial_chain_is_congruence {A : Type u} (S : FinitaryOperations A)
    (E : A → A → Prop) : IsAlgebraCongruence S (PolynomialChain S E) := by
  apply preserves_polynomials_implies_compatible
  · constructor
    · intro a
      exact .refl
    · intro a b h
      exact Relation.ReflTransGen.symmetric undirected_polynomial_edge_symmetric h
    · intro a b c h1 h2
      exact h1.trans h2
  · intro p hp a b h
    induction h with
    | refl => exact .refl
    | tail h1 h2 ih => exact ih.tail (undirected_polynomial_edge_map hp h2)

theorem polynomial_chain_contains {A : Type u} (S : FinitaryOperations A)
    (E : A → A → Prop) (a b : A) (h : E a b) : PolynomialChain S E a b :=
  Relation.ReflTransGen.single (Or.inl ⟨id, .var, a, b, h, rfl, rfl⟩)

theorem polynomial_chain_least {A : Type u} {S : FinitaryOperations A}
    {E R : A → A → Prop} (hR : IsAlgebraCongruence S R)
    (hER : ∀ x y, E x y → R x y) {a b : A} (h : PolynomialChain S E a b) : R a b := by
  have hpoly := algebra_congruence_preserves_polynomials hR
  have hEdge (x y : A) (he : PolynomialEdge S E x y) : R x y := by
    obtain ⟨p, hp, s, t, hst, rfl, rfl⟩ := he
    exact hpoly p hp s t (hER s t hst)
  induction h with
  | refl => exact hR.equivalence.refl _
  | tail h1 h2 ih =>
    exact hR.equivalence.trans ih
      (h2.elim (fun he => hEdge _ _ he) (fun he => hR.equivalence.symm (hEdge _ _ he)))

/-- Math Workspace anchor: h-f1019ae1b9c36f91 生成同余的多项式链。 -/
theorem generated_congruence_iff_polynomial_chain {A : Type u}
    (S : FinitaryOperations A) (E : A → A → Prop) (a b : A) :
    GeneratedCongruence S E a b ↔ PolynomialChain S E a b := by
  constructor
  · intro h
    exact h _ (polynomial_chain_is_congruence S E) (polynomial_chain_contains S E)
  · intro h R hR hER
    exact polynomial_chain_least hR hER h

theorem generated_congruence_empty_iff {A : Type u} (S : FinitaryOperations A)
    (a b : A) : GeneratedCongruence S (fun _ _ => False) a b ↔ a = b := by
  constructor
  · intro h
    exact h Eq ⟨⟨Eq.refl, Eq.symm, Eq.trans⟩,
      fun _ f _ _ _ h => congrArg f (funext h)⟩ (fun _ _ h => h.elim)
  · intro h
    subst b
    exact fun _ hR _ => hR.equivalence.refl a

end MathLibrary.UniversalAlgebra
