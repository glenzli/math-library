import MathLibrary.ModelTheory.ElementaryExtensions
import Mathlib.ModelTheory.Complexity
import Mathlib.Logic.Equiv.Basic

/-!
# Finite definable sets in elementary substructures

Finite definable sets over old parameters are contained in the old model.
The converse fails even with no nonlogical symbols. Distinct constant symbols
also give an unavoidable cardinal lower bound on every substructure.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open scoped Cardinal

namespace MathLibrary.ModelTheory

universe u v w z t r

private theorem realize_old_parameters_relabel
    {L : Language.{u,v}} {α : Type t} {β : Type r} {V : Type w} [L.Structure V]
    (φ : L.Formula (α ⊕ Unit)) (v : α ⊕ β → V) (a : V) :
    (φ.relabel (Sum.map Sum.inl id)).Realize (Sum.elim v (fun _ => a)) ↔
      φ.Realize (Sum.elim (v ∘ Sum.inl) (fun _ => a)) := by
  rw [Formula.realize_relabel, Sum.elim_comp_map]
  rfl

private def otherThan {L : Language.{u,v}} {α : Type t} {β : Type r} (b : β) :
    L.Formula ((α ⊕ β) ⊕ Unit) :=
  ((Term.var (Sum.inr ())).equal (Term.var (Sum.inl (Sum.inr b)))).not

private theorem realize_otherThan_all {L : Language.{u,v}} {α : Type t} {β : Type r}
    {V : Type w} [L.Structure V] [Finite β] (v : α ⊕ β → V) (a : V) :
    (Formula.iInf otherThan (L := L)).Realize (Sum.elim v (fun _ => a)) ↔
      ∀ b : β, a ≠ v (Sum.inr b) := by
  simp [otherThan, Formula.realize_iInf, Formula.realize_not, Formula.realize_equal]

/-- Math Workspace anchor: h-b6c4a34435c8934c (Finite definable solutions).
Elementarity retains every solution of a one-variable formula with old
parameters whenever its solution set in the larger model is finite. -/
theorem finite_solutions_subset_elementary_image
    {L : Language.{u,v}} {M : Type w} {N : Type z} [L.Structure M] [L.Structure N]
    (e : M ↪ₑ[L] N) {α : Type t} (φ : L.Formula (α ⊕ Unit)) (params : α → M)
    (finite : {b : N | φ.Realize (Sum.elim (e ∘ params) (fun _ => b))}.Finite) :
    {b : N | φ.Realize (Sum.elim (e ∘ params) (fun _ => b))} ⊆ Set.range e := by
  classical
  let old : Set M := {a | φ.Realize (Sum.elim params (fun _ => a))}
  let all : Set N := {b | φ.Realize (Sum.elim (e ∘ params) (fun _ => b))}
  letI : Finite all := finite.to_subtype
  have preserved (a : M) : e a ∈ all ↔ a ∈ old := by
    have eq : e ∘ Sum.elim params (fun _ : Unit => a) =
        Sum.elim (e ∘ params) (fun _ => e a) := Sum.comp_elim _ _ _
    change φ.Realize (Sum.elim (e ∘ params) (fun _ => e a)) ↔ _
    rw [← eq]
    exact e.map_formula φ _
  let includeOld (a : old) : all := ⟨e a.val, (preserved a.val).mpr a.property⟩
  letI : Finite old := Finite.of_injective includeOld fun a b equal =>
    Subtype.ext (e.injective (congrArg Subtype.val equal))
  let expanded : L.Formula ((α ⊕ old) ⊕ Unit) := φ.relabel (Sum.map Sum.inl id)
  let witness := Formula.iExs Unit (expanded ⊓ Formula.iInf otherThan)
  let values : α ⊕ old → M := Sum.elim params Subtype.val
  intro b hb
  by_contra outside
  have exists_big : witness.Realize (e ∘ values) := by
    apply Formula.realize_iExs.mpr
    refine ⟨fun _ => b, Formula.realize_inf.mpr ⟨?_,?_⟩⟩
    · exact (realize_old_parameters_relabel φ (e ∘ values) b).mpr hb
    · exact (realize_otherThan_all (L := L) (e ∘ values) b).mpr (fun a same => outside ⟨a.val,same.symm⟩)
  obtain ⟨a, good⟩ := Formula.realize_iExs.mp ((e.map_formula witness values).mp exists_big)
  obtain ⟨solution, avoided⟩ := Formula.realize_inf.mp good
  have unitValues : (fun _ : Unit => a ()) = a := by
    funext i
    cases i
    rfl
  rw [← unitValues] at solution avoided
  have satisfies : a () ∈ old := (realize_old_parameters_relabel φ values (a ())).mp solution
  exact ((realize_otherThan_all (L := L) values (a ())).mp avoided) ⟨a (),satisfies⟩ rfl

private local instance emptyNat : Language.empty.Structure ℕ := Language.emptyStructure
private local instance emptyFinTwo : Language.empty.Structure (Fin 2) := Language.emptyStructure

private def smallEqualityInclusion : Fin 2 ↪[Language.empty] ℕ where
  toFun := Fin.val
  inj' := Fin.val_injective
  map_fun' {_} f _ := isEmptyElim f
  map_rel' {_} r _ := isEmptyElim r

private theorem two_point_equality_captures_finite_solutions
    {α : Type t} (φ : Language.empty.Formula (α ⊕ Unit)) (params : α → Fin 2)
    (finite : {n : ℕ | φ.Realize (Sum.elim (Fin.val ∘ params) (fun _ => n))}.Finite) :
    {n : ℕ | φ.Realize (Sum.elim (Fin.val ∘ params) (fun _ => n))} ⊆
      Set.range smallEqualityInclusion := by
  classical
  intro b hb
  by_contra outside
  have hb_large : 2 ≤ b := by
    by_contra! small
    exact outside ⟨⟨b,small⟩,rfl⟩
  have all_large (c : ℕ) (hc_large : 2 ≤ c) :
      φ.Realize (Sum.elim (Fin.val ∘ params) (fun _ => c)) := by
    let swap : ℕ ≃[Language.empty] ℕ := ⟨Equiv.swap b c, fun f _ => isEmptyElim f,
      fun r _ => isEmptyElim r⟩
    have values : swap ∘ Sum.elim (Fin.val ∘ params) (fun _ : Unit => b) =
        Sum.elim (Fin.val ∘ params) (fun _ : Unit => c) := by
      funext i
      rcases i with p | x
      · have small := (params p).isLt
        change Equiv.swap b c (params p).val = (params p).val
        exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      · exact Equiv.swap_apply_left b c
    rw [← values]
    exact (StrongHomClass.realize_formula swap φ).mpr hb
  let above (n : ℕ) := n + 2
  have infinite_range : (Set.range above).Infinite :=
    Set.infinite_range_of_injective (show Function.Injective above from fun _ _ h => Nat.add_right_cancel h)
  have included : Set.range above ⊆ {n : ℕ | φ.Realize (Sum.elim (Fin.val ∘ params) (fun _ => n))} := by
    rintro _ ⟨n,rfl⟩
    exact all_large (n+2) (by omega)
  exact (infinite_range.mono included) finite

private def outsideTwoParameters : Language.empty.BoundedFormula (Fin 2) 0 :=
  let x : Language.empty.Term (Fin 2 ⊕ Fin 1) := .var (Sum.inr 0)
  (((BoundedFormula.equal x (.var (Sum.inl 0))).not) ⊓
    ((BoundedFormula.equal x (.var (Sum.inl 1))).not)).ex

/-- Math Workspace anchor: h-b6c4a34435c8934c (The finite-solution converse fails).
A two-point subset of the equality structure on the natural numbers contains
all finite definable sets over its parameters but is not elementary. -/
theorem finite_solution_closure_does_not_imply_elementarity :
    ∃ j : Fin 2 ↪[Language.empty] ℕ, (∀ a, j a = a.val) ∧
      (∀ {α : Type t} (φ : Language.empty.Formula (α ⊕ Unit)) (params : α → Fin 2),
        {n : ℕ | φ.Realize (Sum.elim (j ∘ params) (fun _ => n))}.Finite →
        {n : ℕ | φ.Realize (Sum.elim (j ∘ params) (fun _ => n))} ⊆ Set.range j) ∧
      ¬ ∃ e : Fin 2 ↪ₑ[Language.empty] ℕ, ∀ a, e a = j a := by
  refine ⟨smallEqualityInclusion, fun _ => rfl, fun φ params finite =>
    two_point_equality_captures_finite_solutions φ params finite, ?_⟩
  rintro ⟨e,includes⟩
  have old : ¬ outsideTwoParameters.Realize id (default : Fin 0 → Fin 2) := by
    simp only [outsideTwoParameters, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, Fin.snoc_zero]
    rintro ⟨a,ne₀,ne₁⟩
    have cases : a = 0 ∨ a = 1 := by
      have lt := a.isLt
      by_cases zero : a.val = 0
      · exact Or.inl (Fin.ext zero)
      · exact Or.inr (Fin.ext (by change a.val = 1; omega))
    rcases cases with rfl | rfl
    · exact ne₀ rfl
    · exact ne₁ rfl
  have larger : outsideTwoParameters.Realize (e ∘ id) (e ∘ (default : Fin 0 → Fin 2)) := by
    simp only [outsideTwoParameters, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, Fin.snoc_zero]
    refine ⟨2, ?_, ?_⟩
    · change 2 ≠ e 0
      rw [includes]
      decide
    · change 2 ≠ e 1
      rw [includes]
      decide
  exact old ((e.map_boundedFormula outsideTwoParameters id default).mp larger)

/-- Math Workspace anchor: h-d4d7b4119078c111 (The language cardinal lower bound).
In a language with independent names for an uncountable type, their
interpretations force the minimum elementary substructure cardinality. -/
theorem least_elementary_cardinality_of_distinct_names (A M : Type w) [Nonempty M]
    [Language.empty[[A]].Structure M] (uncountable : ℵ₀ < #A)
    (distinct : Function.Injective (fun a : A =>
      constantMap (L := Language.empty[[A]]) (M := M) (Language.empty.con a)))
    (larger : #A < #M) :
    (∃ S : Language.empty[[A]].ElementarySubstructure M, #S = #A) ∧
    ∀ S : Language.empty[[A]].ElementarySubstructure M, #A ≤ #S := by
  classical
  have language_bound : (Language.empty[[A]]).card ≤ #A := by
    simp
  obtain ⟨S, _, size⟩ := (Language.empty[[A]]).exists_elementarySubstructure_card_eq
    (∅ : Set M) #A uncountable.le (by simp)
    (Cardinal.lift_le.mpr language_bound) (by simpa using larger.le)
  refine ⟨⟨S, by simpa using size⟩, fun T => ?_⟩
  let c (a : A) : T := ⟨_, T.toSubstructure.constants_mem (Language.empty.con a)⟩
  exact Cardinal.mk_le_of_injective (f := c) fun a b same =>
    distinct (congrArg Subtype.val same)

end MathLibrary.ModelTheory
