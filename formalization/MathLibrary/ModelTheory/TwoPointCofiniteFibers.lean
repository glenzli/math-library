import MathLibrary.ModelTheory.CofiniteReverseFibers
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A sharp example for the reverse-fiber bound

The ring-language relation that selects exactly zero and one in its first
argument has exactly two cofinite reverse fibers.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

/-- The formula `x = 0 ∨ x = 1`, with a second variable available. -/
def zeroOneRelationFormula : Language.ring.BoundedFormula (Fin 0) 2 :=
  let x : Language.ring.Term (Fin 0 ⊕ Fin 2) := Term.var (.inr 0)
  x.bdEqual 0 ⊔ x.bdEqual 1

variable {K : Type*} [Field K] [Ring.CompatibleRing K]

theorem realizes_zero_one_relation_formula (x y : K) :
    zeroOneRelationFormula.Realize Fin.elim0 ![x,y] ↔ x = 0 ∨ x = 1 := by
  simp only [zeroOneRelationFormula, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Ring.realize_zero, Ring.realize_one]

/-- The bound of two is attained in any algebraically closed field.

Math Workspace anchor: h-06db8a526d6204b0 -/
theorem zero_one_relation_sharp_bound [IsAlgClosed K] :
    (∀ y : K, ({x | zeroOneRelationFormula.Realize Fin.elim0 ![x,y]} : Set K).encard = 2) ∧
    ({x : K | ({y : K | ¬ zeroOneRelationFormula.Realize Fin.elim0 ![x,y]} : Set K).Finite} :
       Set K).encard = 2 := by
  have front (y : K) : {x | zeroOneRelationFormula.Realize Fin.elim0 ![x,y]} = ({0,1} : Set K) := by
    ext x
    simp [realizes_zero_one_relation_formula]
  have back : {x : K | ({y : K | ¬ zeroOneRelationFormula.Realize Fin.elim0 ![x,y]} : Set K).Finite}
      = ({0,1} : Set K) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hx : x = 0 ∨ x = 1
    · simp [hx, realizes_zero_one_relation_formula]
    · simp [hx, realizes_zero_one_relation_formula, Set.infinite_univ.not_finite]
  exact ⟨fun y => by rw [front]; exact Set.encard_pair zero_ne_one,
    by rw [back]; exact Set.encard_pair zero_ne_one⟩

end MathLibrary.ModelTheory
