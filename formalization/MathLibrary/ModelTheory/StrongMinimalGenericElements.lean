import MathLibrary.ModelTheory.StrongMinimalUniformFiniteness

/-!
# The type of a generic element in a strongly minimal theory

A nonalgebraic element belongs exactly to the cofinite definable sets over
the parameters. By uniform finiteness, equal parameter types then give
equal types for generic extensions.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w

/-- An element is algebraic over a set of parameters when some unary formula
over a finite tuple from that set has finitely many solutions and contains it. -/
def IsAlgebraicOver {L : Language.{u,v}} {M : Type w} [L.Structure M] (A : Set M) (x : M) :
    Prop :=
  ∃ (n : ℕ) (φ : L.BoundedFormula (Fin n) 1) (a : Fin n → M),
    (∀ i, a i ∈ A) ∧ φ.Realize a (fun _ => x) ∧ Finite (UnarySolutions φ a)

variable {L : Language.{u,v}} {T : L.Theory}
variable {M : Theory.ModelType.{u,v,max u v} T} {A : Set M} {x : M} {n : ℕ}

/-- A generic element realizes a formula over its parameters exactly when
the complement of that formula's unary fiber is finite. -/
theorem nonalgebraic_realizes_iff_cofinite (minimal : StronglyMinimalTheory T)
    (nonalgebraic : ¬ IsAlgebraicOver (L := L) A x)
    (φ : L.BoundedFormula (Fin n) 1) (a : Fin n → M) (parameters : ∀ i, a i ∈ A) :
    φ.Realize a (fun _ => x) ↔ Finite (UnarySolutions φ.not a) := by
  constructor
  · intro realized
    rcases (minimal M).2 φ a with finite | complementFinite
    · exact (nonalgebraic ⟨n, φ, a, parameters, realized, finite⟩).elim
    · exact complementFinite
  · intro complementFinite
    by_contra missing
    exact nonalgebraic ⟨n, φ.not, a, parameters, BoundedFormula.realize_not.mpr missing,
      complementFinite⟩

theorem nonalgebraic_realizes_iff_infinite (minimal : StronglyMinimalTheory T)
    (nonalgebraic : ¬ IsAlgebraicOver (L := L) A x)
    (φ : L.BoundedFormula (Fin n) 1) (a : Fin n → M) (parameters : ∀ i, a i ∈ A) :
    φ.Realize a (fun _ => x) ↔ Infinite (UnarySolutions φ a) := by
  constructor
  · intro realized
    apply not_finite_iff_infinite.mp
    exact fun finite => nonalgebraic ⟨n, φ, a, parameters, realized, finite⟩
  · intro infinite
    apply (nonalgebraic_realizes_iff_cofinite minimal nonalgebraic φ a parameters).mpr
    exact ((minimal M).2 φ a).resolve_left fun finite => Finite.not_infinite finite infinite

/-- Matching types of the old parameters give matching formula truth after
one generic element is added on each side.

Math Workspace anchor: h-68442e6aae2d8fe7 -/
theorem generic_extensions_of_same_parameter_type (minimal : StronglyMinimalTheory T)
    {N : Theory.ModelType.{u,v,max u v} T} {B : Set N} {y : N}
    (nx : ¬ IsAlgebraicOver (L := L) A x) (ny : ¬ IsAlgebraicOver (L := L) B y)
    (a : Fin n → M) (b : Fin n → N) (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B)
    (oldType : ∀ ψ : L.Formula (Fin n), ψ.Realize a ↔ ψ.Realize b)
    (φ : L.BoundedFormula (Fin n) 1) :
    φ.Realize a (fun _ => x) ↔ φ.Realize b (fun _ => y) := by
  obtain ⟨k, bound⟩ := strongly_minimal_uniform_finiteness minimal φ
  calc
    _ ↔ Infinite (UnarySolutions φ a) := nonalgebraic_realizes_iff_infinite minimal nx φ a ha
    _ ↔ (atLeastUnaryWitnesses φ (k + 1)).Realize a := ((bound M a).2.2).symm
    _ ↔ (atLeastUnaryWitnesses φ (k + 1)).Realize b := oldType _
    _ ↔ Infinite (UnarySolutions φ b) := (bound N b).2.2
    _ ↔ _ := (nonalgebraic_realizes_iff_infinite minimal ny φ b hb).symm

end MathLibrary.ModelTheory
