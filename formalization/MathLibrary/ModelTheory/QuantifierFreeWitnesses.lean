import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Graph

/-!
# Quantifier-free witnesses do not suffice

The old equivalence relation partitions pairs of natural numbers by their first
coordinate. The extension adds a singleton class. A strong embedding into the
larger structure can move the singleton to a fresh old class while fixing any
finite tuple of old parameters.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

private abbrev Pairs := ℕ × ℕ
private abbrev EnlargedPairs := Option Pairs

private def classKey : EnlargedPairs → Option ℕ := Option.map Prod.fst

private local instance pairStructure : Language.graph.Structure Pairs where
  RelMap | .adj => fun x => (x 0).1 = (x 1).1

private local instance enlargedPairStructure : Language.graph.Structure EnlargedPairs where
  RelMap | .adj => fun x => classKey (x 0) = classKey (x 1)

/-- The old pairs form an induced substructure under the option inclusion. -/
def pairClassInclusion : Pairs ↪[Language.graph] EnlargedPairs where
  toFun := some
  inj' := Option.some_injective _
  map_fun' {_} f _ := isEmptyElim f
  map_rel' {_} r x := by
    cases r
    change some (x 0).1 = some (x 1).1 ↔ (x 0).1 = (x 1).1
    exact Option.some_inj

private def shiftIndex (cut n : ℕ) : ℕ := if n < cut then n else n+1

private theorem shiftIndex_strictMono (cut : ℕ) : StrictMono (shiftIndex cut) := by
  intro a b ab
  unfold shiftIndex
  split_ifs <;> omega

private theorem shiftIndex_ne_cut (cut a : ℕ) : shiftIndex cut a ≠ cut := by
  unfold shiftIndex
  split_ifs <;> omega

private def shiftKey (cut : ℕ) : Option ℕ → ℕ
  | none => cut
  | some n => shiftIndex cut n

private theorem shiftKey_injective (cut : ℕ) : Function.Injective (shiftKey cut) := by
  rintro (_ | a) (_ | b) equal
  · rfl
  · exact (shiftIndex_ne_cut cut b equal.symm).elim
  · exact (shiftIndex_ne_cut cut a equal).elim
  · exact congrArg some ((shiftIndex_strictMono cut).injective equal)

private def moveSingleton (cut : ℕ) : EnlargedPairs → EnlargedPairs
  | none => some (cut,0)
  | some (n,k) => some (shiftIndex cut n,k)

private theorem classKey_moveSingleton (cut : ℕ) (x : EnlargedPairs) :
    classKey (moveSingleton cut x) = some (shiftKey cut (classKey x)) := by
  cases x with
  | none => rfl
  | some x => rcases x with ⟨_,_⟩; rfl

private def moveSingletonEmbedding (cut : ℕ) : EnlargedPairs ↪[Language.graph] EnlargedPairs where
  toFun := moveSingleton cut
  inj' := by
    intro a b same
    have sameKey := congrArg classKey same
    rw [classKey_moveSingleton, classKey_moveSingleton, Option.some_inj] at sameKey
    have oldKeys := shiftKey_injective cut sameKey
    rcases a with (_ | ⟨n,k⟩) <;> rcases b with (_ | ⟨m,j⟩)
    · rfl
    · cases oldKeys
    · cases oldKeys
    · have first : n = m := Option.some.inj oldKeys
      have second : k = j := congrArg Prod.snd (Option.some.inj same)
      exact congrArg some (Prod.ext first second)
  map_fun' {_} f _ := isEmptyElim f
  map_rel' {_} r x := by
    cases r
    change classKey (moveSingleton cut (x 0)) = classKey (moveSingleton cut (x 1)) ↔
      classKey (x 0) = classKey (x 1)
    simp only [classKey_moveSingleton, Option.some_inj]
    exact (shiftKey_injective cut).eq_iff

/-- Math Workspace anchor: h-02c0bc38eb8867e1 (Quantifier-free old witnesses).
Every witnessed quantifier-free condition over finitely many old parameters
already has a witness in the old domain. -/
theorem quantifierFree_witness_in_old_pair_classes
    {m : ℕ} (φ : Language.graph.BoundedFormula (Fin m) 1)
    (qf : φ.IsQF) (params : Fin m → Pairs) (x : EnlargedPairs)
    (satisfies : φ.Realize (some ∘ params) (fun _ => x)) :
    ∃ y : Pairs, φ.Realize (some ∘ params) (fun _ => some y) := by
  cases x with
  | some y => exact ⟨y,satisfies⟩
  | none =>
    let bound := Finset.univ.sup (fun i : Fin m => (params i).1)
    let cut := bound + 1
    let f := moveSingletonEmbedding cut
    have fixed : f ∘ (some ∘ params) = some ∘ params := by
      funext i
      have small : (params i).1 < cut :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (params i).1) (Finset.mem_univ i))
      change some (shiftIndex cut (params i).1, (params i).2) = some (params i)
      rw [shiftIndex, if_pos small]
    have moved : f ∘ (fun _ : Fin 1 => (none : EnlargedPairs)) = (fun _ => some (cut,0)) := rfl
    have transferred := (qf.realize_embedding f).mpr satisfies
    rw [fixed, moved] at transferred
    exact ⟨(cut,0), transferred⟩

private def hasSingletonClass : Language.graph.Sentence :=
  let x : Language.graph.Term (Empty ⊕ Fin 2) := .var (Sum.inr 0)
  let y : Language.graph.Term (Empty ⊕ Fin 2) := .var (Sum.inr 1)
  (((adj.boundedFormula₂ x y).imp (.equal y x)).all).ex

private theorem realize_hasSingletonClass {V : Type*} [Language.graph.Structure V]
    (E : V → V → Prop) (eqv : ∀ x y, Structure.RelMap adj ![x,y] ↔ E x y) :
    V ⊨ hasSingletonClass ↔ ∃ x : V, ∀ y : V, E x y → y = x := by
  simp only [hasSingletonClass, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Fin.snoc, eqv]
  rfl

/-- Math Workspace anchor: h-02c0bc38eb8867e1 (A singleton class distinguishes the structures).
The old pair relation has no one-element class, whereas the larger relation
does. Thus even agreement on quantifier-free witnesses does not give elementarity. -/
theorem pair_classes_not_elementarily_embeddable :
    ¬ Nonempty (Pairs ↪ₑ[Language.graph] EnlargedPairs) := by
  rintro ⟨e⟩
  have big : EnlargedPairs ⊨ hasSingletonClass :=
    (realize_hasSingletonClass (fun a b : EnlargedPairs => classKey a = classKey b)
      (fun _ _ => Iff.rfl)).mpr ⟨none, fun y hy => by
        cases y with
        | none => rfl
        | some y => cases hy⟩
  have small := (e.map_sentence hasSingletonClass).mpr big
  obtain ⟨⟨n,k⟩, singleton⟩ := (realize_hasSingletonClass (fun a b : Pairs => a.1 = b.1)
    (fun _ _ => Iff.rfl)).mp small
  have same := congrArg Prod.snd (singleton (n,k+1) rfl)
  omega

end MathLibrary.ModelTheory
