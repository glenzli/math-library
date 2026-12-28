import MathLibrary.ModelTheory.StrongMinimalUniformFiniteness
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# A quadratic fiber in the ring language

This example computes the two-witness bound and its sharpness, and specializes
the first-order witness formula from uniform finiteness.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

attribute [local instance] Classical.propDecidable

/-- The bounded formula with free parameters `a,b` and bound variable `x`. -/
def quadraticZeroFormula : Language.ring.BoundedFormula (Fin 2) 1 :=
  let a : Language.ring.Term (Fin 2 ⊕ Fin 1) := Term.var (.inl 0)
  let b : Language.ring.Term (Fin 2 ⊕ Fin 1) := Term.var (.inl 1)
  let x : Language.ring.Term (Fin 2 ⊕ Fin 1) := Term.var (.inr 0)
  (a * (x * x) + b * x).bdEqual 0

variable {K : Type*} [Field K]

theorem realizes_quadratic_zero_formula [Ring.CompatibleRing K] (a b x : K) :
    quadraticZeroFormula.Realize ![a,b] (fun _ => x) ↔ a * x ^ 2 + b * x = 0 := by
  simp only [quadraticZeroFormula, BoundedFormula.realize_bdEqual, Ring.realize_add,
    Ring.realize_mul, Ring.realize_zero, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, pow_two]

/-- The set of solutions of the polynomial equation at the given parameters. -/
def quadraticZeroFiber (a b : K) : Set K := {x | a * x ^ 2 + b * x = 0}

theorem quadratic_zero_fiber_eq (a b : K) :
    quadraticZeroFiber a b =
      if a = 0 then (if b = 0 then Set.univ else {0}) else {0, -b / a} := by
  classical
  ext x
  have factored : a * x ^ 2 + b * x = x * (a * x + b) := by ring
  change (a * x ^ 2 + b * x = 0) ↔ _
  rw [factored, mul_eq_zero]
  by_cases ha : a = 0
  · by_cases hb : b = 0 <;> simp [ha, hb]
  · have linear : a * x + b = 0 ↔ x = -b / a := by
      rw [eq_div_iff ha, mul_comm x a]
      exact ⟨fun h => add_right_cancel (h.trans (neg_add_cancel b).symm),
        fun h => by rw [h, neg_add_cancel]⟩
    simp [ha, linear]

theorem quadratic_zero_fiber_finite_card (a b : K) (nonzero : ¬ (a = 0 ∧ b = 0)) :
    (quadraticZeroFiber a b).Finite ∧ (quadraticZeroFiber a b).ncard ≤ 2 := by
  rw [quadratic_zero_fiber_eq]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => nonzero ⟨ha, hb⟩
    simp [ha, hb]
  · simp only [ha, if_false]
    refine ⟨(Set.finite_singleton _).insert _, ?_⟩
    by_cases hz : (0 : K) = -b / a
    · simp [← hz]
    · rw [Set.ncard_pair hz]

theorem quadratic_zero_fiber_one_one_card : (quadraticZeroFiber (1 : K) 1).ncard = 2 := by
  rw [quadratic_zero_fiber_eq]
  simp only [one_ne_zero, if_false, div_one]
  exact Set.ncard_pair (by simp)

/-- The positive fiber is cofinite precisely when both coefficients vanish. -/
theorem quadratic_zero_fiber_cofinite_iff [Infinite K] (a b : K) :
    (quadraticZeroFiber a b)ᶜ.Finite ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro finiteComplement
    by_contra nonzero
    have all := (quadratic_zero_fiber_finite_card a b nonzero).1.union finiteComplement
    rw [Set.union_compl_self] at all
    exact Set.infinite_univ all
  · rintro ⟨rfl, rfl⟩
    simp [quadratic_zero_fiber_eq]

/-- At least three distinct witnesses holds exactly in the all-solution case.

Math Workspace anchor: h-c7bf2d338773b76d -/
theorem quadratic_three_witnesses_iff [Infinite K] [Ring.CompatibleRing K] (a b : K) :
    (atLeastUnaryWitnesses quadraticZeroFormula 3).Realize ![a,b] ↔ a = 0 ∧ b = 0 := by
  rw [realizes_at_least_unary_witnesses]
  constructor
  · rintro ⟨e⟩
    by_contra nonzero
    have ⟨finite, bound⟩ := quadratic_zero_fiber_finite_card a b nonzero
    letI := finite.to_subtype
    let embed : Fin 3 ↪ quadraticZeroFiber a b :=
      ⟨fun i => ⟨(e i).val, (realizes_quadratic_zero_formula a b _).mp (e i).property⟩,
        fun _ _ eq => e.injective (Subtype.ext (congrArg (fun z : quadraticZeroFiber a b => z.val) eq))⟩
    have lower : 3 ≤ (quadraticZeroFiber a b).ncard := by
      simpa only [Nat.card_fin, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective embed embed.injective
    exact (by decide : ¬ 3 ≤ 2) (lower.trans bound)
  · rintro ⟨rfl, rfl⟩
    let embed : Fin 3 ↪ K := (⟨Fin.val, Fin.val_injective⟩ : Fin 3 ↪ ℕ).trans (Infinite.natEmbedding K)
    exact ⟨⟨fun i => ⟨embed i, (realizes_quadratic_zero_formula 0 0 _).mpr (by simp)⟩,
      fun _ _ eq => embed.injective (congrArg Subtype.val eq)⟩⟩

end MathLibrary.ModelTheory
