import MathLibrary.ModelTheory.DenseRealSuborders
import Mathlib.NumberTheory.Real.Irrational

/-!
# The order with just multiplication

The rational numbers are an elementary suborder of the reals. Retaining a
single binary multiplication symbol changes this, because its interpretation
can express the presence of a positive square root of two.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open scoped Cardinal

namespace MathLibrary.ModelTheory

universe u v w z t r

/-- A single binary function symbol. -/
inductive MultiplicationSymbol : ℕ → Type
  | mul : MultiplicationSymbol 2

/-- The pure order language with a binary multiplication symbol and no constants. -/
def orderWithMultiplication : Language := ⟨MultiplicationSymbol, orderRel⟩

private local instance ordered : orderWithMultiplication.IsOrdered := ⟨.le⟩

private local instance mulOrderStructure {M : Type w} [LE M] [Mul M] :
    orderWithMultiplication.Structure M where
  funMap | .mul => fun x => x 0 * x 1
  RelMap | .le => fun x => x 0 ≤ x 1

private local instance mulOrderedStructure {M : Type w} [LE M] [Mul M] :
    orderWithMultiplication.OrderedStructure M := ⟨fun _ => Iff.rfl⟩

private local instance rationalOrderStructure : Language.order.Structure ℚ := orderStructure ℚ
private local instance realOrderStructure : Language.order.Structure ℝ := orderStructure ℝ

/-- Math Workspace anchor: h-db9f149e5000da58 (Elementary embeddings and reducts).
The same elementary map preserves all formulas in a reduct. -/
def elementaryEmbedding_reduct
    {L₀ : Language.{u,v}} {L : Language.{t,r}} {M : Type w} {N : Type z}
    [L₀.Structure M] [L₀.Structure N] [L.Structure M] [L.Structure N]
    (i : L₀ →ᴸ L) [i.IsExpansionOn M] [i.IsExpansionOn N] (e : M ↪ₑ[L] N) :
    M ↪ₑ[L₀] N where
  toFun := e
  map_formula' := fun _ φ xs =>
    (i.realize_onFormula φ).symm.trans ((e.map_formula (i.onFormula φ) xs).trans
      (i.realize_onFormula φ))

/-- Multiplication and order both agree with their restriction along the rational inclusion. -/
def ratRealMultiplicativeEmbedding : ℚ ↪[orderWithMultiplication] ℝ where
  toFun := (↑)
  inj' := (Rat.castOrderEmbedding (K := ℝ)).injective
  map_fun' {_} f x := by
    cases f
    exact Rat.cast_mul _ _
  map_rel' {_} r x := by
    cases r
    exact Rat.cast_le

private def squareBetween : orderWithMultiplication.BoundedFormula (Fin 2) 1 :=
  let a : orderWithMultiplication.Term (Fin 2 ⊕ Fin 1) := .var (Sum.inl 0)
  let b : orderWithMultiplication.Term (Fin 2 ⊕ Fin 1) := .var (Sum.inl 1)
  let x : orderWithMultiplication.Term (Fin 2 ⊕ Fin 1) := .var (Sum.inr 0)
  ((a.lt x) ⊓ (x.lt b)) ⊓ .equal (.func .mul ![x,x]) b

private theorem realize_squareBetween {M : Type w} [Preorder M] [Mul M]
    (v : Fin 2 → M) (x : M) :
    squareBetween.Realize v (fun _ => x) ↔ (v 0 < x ∧ x < v 1) ∧ x*x = v 1 := by
  simp only [squareBetween, BoundedFormula.realize_inf, Term.realize_lt, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr]
  rfl

private theorem realize_has_squareBetween {M : Type w} [Preorder M] [Mul M] (v : Fin 2 → M) :
    Formula.Realize squareBetween.ex v ↔ ∃ x : M, (v 0 < x ∧ x < v 1) ∧ x*x = v 1 := by
  simp only [Formula.Realize, BoundedFormula.realize_ex, Fin.snoc_zero, realize_squareBetween]

private theorem sqrt_two_witness :
    ((1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2) ∧ Real.sqrt 2 * Real.sqrt 2 = 2 :=
  ⟨⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)⟩,
    Real.mul_self_sqrt (by norm_num)⟩

/-- Math Workspace anchor: h-1d1fcb5291690026 (Multiplication changes elementarity).
The usual rational embedding is not elementary when multiplication is retained. -/
theorem ratRealMultiplicativeEmbedding_not_elementary :
    ¬ ∃ e : ℚ ↪ₑ[orderWithMultiplication] ℝ, ∀ q : ℚ, e q = ratRealMultiplicativeEmbedding q := by
  rintro ⟨e, agrees⟩
  let v : Fin 2 → ℚ := ![1,2]
  have inLarge : Formula.Realize squareBetween.ex (e ∘ v) := by
    refine (realize_has_squareBetween (e ∘ v)).mpr ⟨Real.sqrt 2, ?_⟩
    change (e 1 < Real.sqrt 2 ∧ Real.sqrt 2 < e 2) ∧ _ = e 2
    have e1 : e 1 = (1 : ℝ) := by
      rw [agrees]
      change ((1 : ℚ) : ℝ) = 1
      norm_num
    have e2 : e 2 = (2 : ℝ) := by
      rw [agrees]
      change ((2 : ℚ) : ℝ) = 2
      norm_num
    rw [e1,e2]
    exact sqrt_two_witness
  obtain ⟨q, between, square⟩ := (realize_has_squareBetween v).mp
    ((e.map_formula squareBetween.ex v).mp inLarge)
  have positive : 0 < (q : ℝ) := by
    have q_gt : (1 : ℚ) < q := between.1
    exact Rat.cast_pos.mpr (zero_lt_one.trans q_gt)
  have squareReal : (q : ℝ) * q = 2 := by exact_mod_cast square
  have eq := (Real.sqrt_eq_iff_mul_self_eq_of_pos positive).mpr squareReal
  exact irrational_sqrt_two ⟨q,eq.symm⟩

/-- A real order automorphism fixing one and two can move the square root of
two to three halves, but this particular map does not preserve multiplication. -/
theorem square_root_motion_fails_multiplicativity :
    ∃ h : ℝ ≃o ℝ, h 1 = 1 ∧ h 2 = 2 ∧ h (Real.sqrt 2) = 3/2 ∧
      h (Real.sqrt 2 * Real.sqrt 2) ≠ h (Real.sqrt 2) * h (Real.sqrt 2) := by
  have bounds := sqrt_two_witness.1
  obtain ⟨h, moved, fixed⟩ := exists_real_orderIso_fixing_finite_set {1,2} (Real.sqrt 2) (3/2)
    (by
      intro p hp
      simp at hp
      rcases hp with rfl | rfl
      · norm_num [bounds.1, not_lt_of_gt bounds.1]
      · norm_num [bounds.2, not_lt_of_gt bounds.2])
  have fixedTwo := fixed 2 (by simp)
  refine ⟨h,fixed 1 (by simp),fixedTwo,moved,?_⟩
  rw [sqrt_two_witness.2,fixedTwo,moved]
  norm_num

/-- The same inclusion is elementary with the order relation alone. -/
theorem forgetting_multiplication_changes_elementarity :
    (∃ e : ℚ ↪ₑ[Language.order] ℝ, ∀ q : ℚ, e q = ratRealMultiplicativeEmbedding q) ∧
      ¬ ∃ e : ℚ ↪ₑ[orderWithMultiplication] ℝ, ∀ q : ℚ, e q = ratRealMultiplicativeEmbedding q :=
  ⟨rational_real_order_elementary, ratRealMultiplicativeEmbedding_not_elementary⟩

private theorem sqrt_two_mem_with_rational_parameters
    (S : orderWithMultiplication.ElementarySubstructure ℝ) (one : (1 : ℝ) ∈ S)
    (two : (2 : ℝ) ∈ S) : Real.sqrt 2 ∈ S := by
  let e := S.subtype
  let v : Fin 2 → S := ![⟨1,one⟩,⟨2,two⟩]
  have inLarge : Formula.Realize squareBetween.ex (e ∘ v) :=
    (realize_has_squareBetween (e ∘ v)).mpr ⟨Real.sqrt 2, sqrt_two_witness⟩
  have inSmall := (e.map_formula squareBetween.ex v).mp inLarge
  have solvability : ∃ y : S,
      squareBetween.Realize v (fun _ => y) := by
    rw [Formula.Realize, BoundedFormula.realize_ex] at inSmall
    simpa only [Fin.snoc_zero] using inSmall
  obtain ⟨y, hy⟩ := solvability
  have transported := (e.map_boundedFormula squareBetween v (fun _ => y)).mpr hy
  have property := (realize_squareBetween (e ∘ v) (e y)).mp transported
  have positive : 0 < (y : ℝ) := zero_lt_one.trans property.1.1
  have same := (Real.sqrt_eq_iff_mul_self_eq_of_pos positive).mpr property.2
  exact same.symm ▸ y.property

private theorem orderWithMultiplication_card_le_aleph0 : orderWithMultiplication.card ≤ ℵ₀ := by
  letI : Unique (Σ n, orderWithMultiplication.Functions n) :=
    ⟨⟨⟨2,.mul⟩⟩, fun ⟨_,f⟩ => by cases f; rfl⟩
  letI : Finite (Σ n, orderWithMultiplication.Relations n) :=
    inferInstanceAs (Finite (Σ n, Language.order.Relations n))
  rw [Language.card]
  refine (add_le_add
    (Cardinal.lt_aleph0_of_finite (Σ n, orderWithMultiplication.Functions n)).le
    (Cardinal.lt_aleph0_of_finite (Σ n, orderWithMultiplication.Relations n)).le).trans_eq ?_
  exact Cardinal.add_eq_self le_rfl

/-- Math Workspace anchor: h-9f0ad3d8f861b0a5 (Countable elementary substructure).
A countable seed and the old rationals fit in a countable elementary
substructure. Every elementary substructure that contains the rationals
necessarily contains the positive square root of two. -/
theorem countable_elementary_multiplicative_substructure (D : Set ℝ) (countable : D.Countable) :
    (∃ S : orderWithMultiplication.ElementarySubstructure ℝ,
      #S = ℵ₀ ∧ (Set.range (fun q : ℚ => (q : ℝ)) ∪ D) ⊆ S) ∧
      ∀ S : orderWithMultiplication.ElementarySubstructure ℝ,
        Set.range (fun q : ℚ => (q : ℝ)) ⊆ S → Real.sqrt 2 ∈ S := by
  classical
  let seed := Set.range (fun q : ℚ => (q : ℝ)) ∪ D
  have seedBound : #seed ≤ ℵ₀ := ((Set.countable_range _).union countable).le_aleph0
  obtain ⟨S, includes, size⟩ := orderWithMultiplication.exists_elementarySubstructure_card_eq
    seed (ℵ₀ : Cardinal.{0}) le_rfl (by simpa using seedBound)
    (by simpa using orderWithMultiplication_card_le_aleph0) (by simp)
  refine ⟨⟨S, by simpa using size, includes⟩, fun T contains => ?_⟩
  exact sqrt_two_mem_with_rational_parameters T (contains ⟨1,by norm_num⟩)
    (contains ⟨2,by norm_num⟩)

end MathLibrary.ModelTheory
