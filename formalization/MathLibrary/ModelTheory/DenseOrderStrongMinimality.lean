import MathLibrary.ModelTheory.DenseOrderUnaryDefinability
import MathLibrary.ModelTheory.StrongMinimalUniformFiniteness
import Mathlib.Order.Interval.Set.Infinite

/-!
# Dense linear orders and strong minimality

The algebraic closure is the parameter set, but a nontrivial cut has both
an infinite positive fiber and an infinite complement.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe w

private local instance {M : Type w} [LE M] : Language.order.Structure M :=
  Language.orderStructure M

private local instance {M : Type w} [LE M] : Language.order.OrderedStructure M where
  relMap_leSymb _ := Iff.rfl

/-- The formula `x < a` in the language whose primitive order symbol is `≤`. -/
def initialCutFormula : Language.order.BoundedFormula (Fin 1) 1 :=
  ((Term.var (.inl 0)).le (Term.var (.inr 0))).not

theorem realizes_initial_cut_formula {M : Type w} [LinearOrder M] (a x : M) :
    initialCutFormula.Realize (fun _ => a) (fun _ => x) ↔ x < a := by
  simp [initialCutFormula]

/-- A cut and its complement are both infinite when the order has no endpoints. -/
theorem initial_cut_both_fibers_infinite {M : Type w} [LinearOrder M] [NoMinOrder M] [NoMaxOrder M]
    (a : M) :
    Infinite (UnarySolutions initialCutFormula (fun _ => a)) ∧
      Infinite (UnarySolutions initialCutFormula.not (fun _ => a)) := by
  have left : {x : M | initialCutFormula.Realize (fun _ => a) (fun _ => x)} = Set.Iio a := by
    ext x
    exact realizes_initial_cut_formula a x
  have right : {x : M | initialCutFormula.not.Realize (fun _ => a) (fun _ => x)} = Set.Ici a := by
    ext x
    simp [realizes_initial_cut_formula, not_lt]
  constructor
  · change Infinite ({x : M | initialCutFormula.Realize (fun _ => a) (fun _ => x)} : Set M)
    rw [left]
    exact (Set.Iio_infinite a).to_subtype
  · change Infinite ({x : M | initialCutFormula.not.Realize (fun _ => a) (fun _ => x)} : Set M)
    rw [right]
    exact (Set.Ici_infinite a).to_subtype

/-- In the rational model, neither side of the cut at zero is finite.

Math Workspace anchor: h-055b80f4394dd57c -/
theorem dense_linear_order_theory_not_strongly_minimal :
    ¬ StronglyMinimalTheory Language.order.dlo := by
  intro minimal
  let M := Theory.ModelType.of Language.order.dlo ℚ
  have alternative := (minimal M).2 initialCutFormula (fun _ => (0 : ℚ))
  obtain ⟨left,right⟩ := initial_cut_both_fibers_infinite (0 : ℚ)
  exact alternative.elim (fun finite => Finite.not_infinite finite left)
    (fun finite => Finite.not_infinite finite right)

/-- Exchange holds for the algebraic closure of a dense linear order
because its closure equals the input set. -/
theorem dense_linear_order_algebraic_exchange {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    (A : Set M) {a b : M}
    (overB : a ∈ {x | ∃ S : Set M, S.Finite ∧ x ∈ S ∧ (insert b A).Definable₁ Language.order S})
    (outside : a ∉ {x | ∃ S : Set M, S.Finite ∧ x ∈ S ∧ A.Definable₁ Language.order S}) :
    b ∈ {x | ∃ S : Set M, S.Finite ∧ x ∈ S ∧ (insert a A).Definable₁ Language.order S} := by
  rw [(algebraic_and_definable_points_eq_parameters (insert b A)).1] at overB
  rw [(algebraic_and_definable_points_eq_parameters A).1] at outside
  rw [(algebraic_and_definable_points_eq_parameters (insert a A)).1]
  exact Set.mem_insert_iff.mpr (Or.inl ((Set.mem_insert_iff.mp overB).resolve_right outside).symm)

end MathLibrary.ModelTheory
