import MathLibrary.ModelTheory.StrongMinimalGenericElements

/-!
# Basic properties of algebraic closure

A parameter names its own singleton. Enlarging the parameter set preserves
every algebraic witness, and each witness uses only a finite tuple.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w

variable {L : Language.{u,v}} {M : Type w} [L.Structure M]
variable {A B : Set M} {x : M}

/-- A member of the parameter set is algebraic, witnessed by its singleton.

Math Workspace anchor: h-31525081fed5b41d -/
theorem algebraic_over_of_mem (mem : x ∈ A) : IsAlgebraicOver (L := L) A x := by
  let φ : L.BoundedFormula (Fin 1) 1 := (Term.var (.inr 0)).bdEqual (Term.var (.inl 0))
  let a : Fin 1 → M := fun _ => x
  have realizes (y : M) : φ.Realize a (fun _ => y) ↔ y = x := by simp [φ, a]
  letI : Subsingleton (UnarySolutions φ a) :=
    ⟨fun y z => Subtype.ext (((realizes _).mp y.property).trans ((realizes _).mp z.property).symm)⟩
  exact ⟨1, φ, a, fun _ => mem, (realizes x).mpr rfl, inferInstance⟩

/-- A finite defining witness over a smaller parameter set works over a larger one.

Math Workspace anchor: h-31525081fed5b41d -/
theorem algebraic_over_mono (included : A ⊆ B) (algebraic : IsAlgebraicOver (L := L) A x) :
    IsAlgebraicOver (L := L) B x := by
  obtain ⟨n, φ, a, parameters, realizes, finite⟩ := algebraic
  exact ⟨n, φ, a, fun i => included (parameters i), realizes, finite⟩

/-- Algebraicity has finite character, including when the witness names no parameters.

Math Workspace anchor: h-31525081fed5b41d -/
theorem algebraic_over_iff_finite_parameter_subset :
    IsAlgebraicOver (L := L) A x ↔
      ∃ F : Set M, F.Finite ∧ F ⊆ A ∧ IsAlgebraicOver (L := L) F x := by
  constructor
  · rintro ⟨n, φ, a, parameters, realizes, finite⟩
    refine ⟨Set.range a, Set.finite_range a, ?_, ⟨n, φ, a, ?_, realizes, finite⟩⟩
    · rintro _ ⟨i, rfl⟩
      exact parameters i
    · exact fun i => ⟨i, rfl⟩
  · rintro ⟨_, _, included, algebraic⟩
    exact algebraic_over_mono included algebraic

end MathLibrary.ModelTheory
