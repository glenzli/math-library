import MathLibrary.Combinatorics.AttributeClosure.Examples.FourAttributes
import MathLibrary.Combinatorics.AttributeClosure.Next.LecticSuccessors
import Mathlib.Tactic.FinCases

/-!
# Closure lattice and two concrete lectic steps

The fixed-point lattice is Mathlib's lattice lifted along the closure operator's
Galois insertion. The four-bit rule closure is bundled as a closure operator
and transported to the positions of the released lectic scan.
-/

namespace MathLibrary.Combinatorics.AttributeClosure.Examples.OrderExercises

open FourAttributes

section ClosedLattice

variable {α ι : Type*}

/-- The closed meet is the intersection of the underlying sets. -/
theorem closed_inf_eq_inter (c : ClosureOperator (Set α)) (A B : c.Closeds) :
    letI := c.gi.liftCompleteLattice
    (↑(A ⊓ B) : Set α) = (A : Set α) ∩ (B : Set α) := by
  letI := c.gi.liftCompleteLattice
  exact c.gi.gc.u_inf

/-- The closed join is the closure of the underlying union. -/
theorem closed_sup_eq_closure_union (c : ClosureOperator (Set α)) (A B : c.Closeds) :
    letI := c.gi.liftCompleteLattice
    (↑(A ⊔ B) : Set α) = c ((A : Set α) ∪ (B : Set α)) := by
  letI := c.gi.liftCompleteLattice
  exact congrArg Subtype.val (c.gi.l_sup_u A B).symm

/-- Arbitrary closed meets are also ordinary intersections. -/
theorem closed_iInf_eq_iInter (c : ClosureOperator (Set α)) (C : ι → c.Closeds) :
    letI := c.gi.liftCompleteLattice
    (↑(⨅ i, C i) : Set α) = ⋂ i, (C i : Set α) := by
  letI := c.gi.liftCompleteLattice
  exact c.gi.gc.u_iInf

/-- An arbitrary closed join is the closure of the union. -/
theorem closed_iSup_eq_closure_iUnion (c : ClosureOperator (Set α)) (C : ι → c.Closeds) :
    letI := c.gi.liftCompleteLattice
    (↑(⨆ i, C i) : Set α) = c (⋃ i, (C i : Set α)) := by
  letI := c.gi.liftCompleteLattice
  exact congrArg Subtype.val (c.gi.l_iSup_u C).symm

/-- The empty meet is the entire ground set and the empty join closes the empty set. -/
theorem closed_empty_meet_join (c : ClosureOperator (Set α)) :
    letI := c.gi.liftCompleteLattice
    ((↑(⊤ : c.Closeds) : Set α) = Set.univ) ∧ ((↑(⊥ : c.Closeds) : Set α) = c ∅) := by
  letI := c.gi.liftCompleteLattice
  constructor
  · simpa [iInf_of_empty] using closed_iInf_eq_iInter c (fun i : Empty => i.elim)
  · simpa [iSup_of_empty] using closed_iSup_eq_closure_iUnion c (fun i : Empty => i.elim)

end ClosedLattice

/-- The actual two-rule closure, on finite sets of the four named attributes. -/
def ruleClosure : ClosureOperator (Finset Attribute) :=
  ClosureOperator.ofPred (fun S => (closure (Mask.ofFinset S)).asFinset)
    (fun S => Closed (Mask.ofFinset S))
    (fun S => by simpa only [asFinset_ofFinset] using closure_extensive (Mask.ofFinset S))
    (fun S => by simpa only [ofFinset_asFinset] using closure_closed (Mask.ofFinset S))
    (fun S T h hy => by
      have hST : (Mask.ofFinset S).asFinset ⊆ (Mask.ofFinset T).asFinset := by
        simpa only [asFinset_ofFinset] using h
      simpa only [asFinset_ofFinset] using closure_least hST hy)

/-- The actual singleton `{b}`, as a closed point. -/
def closedB : ruleClosure.Closeds := ⟨{.b}, by change Closed (Mask.ofFinset {.b}); decide⟩

/-- The actual singleton `{c}`, as a closed point. -/
def closedC : ruleClosure.Closeds := ⟨{.c}, by change Closed (Mask.ofFinset {.c}); decide⟩

theorem b_union_c_not_closed : ¬ ruleClosure.IsClosed ((closedB : Finset Attribute) ∪ (closedC : Finset Attribute)) := by
  change ¬ Closed (Mask.ofFinset {.b, .c})
  decide

theorem b_join_c :
    letI := ruleClosure.gi.liftLattice
    (↑(closedB ⊔ closedC) : Finset Attribute) = {.b, .c, .d} := by
  change ruleClosure ({.b, .c} : Finset Attribute) = {.b, .c, .d}
  decide

/-- The positions are `a,b,c,d`, in that order. -/
def attributeIndex : Attribute ≃ Fin 4 where
  toFun
    | .a => 0
    | .b => 1
    | .c => 2
    | .d => 3
  invFun i :=
    match i.val with
    | 0 => .a
    | 1 => .b
    | 2 => .c
    | _ => .d
  left_inv attr := by cases attr <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Reindex finite attribute sets without changing inclusion. -/
def indexedSets : Finset Attribute ≃o Finset (Fin 4) where
  toEquiv := attributeIndex.finsetCongr
  map_rel_iff' := by
    intro A B
    change A.map attributeIndex.toEmbedding ⊆ B.map attributeIndex.toEmbedding ↔ A ⊆ B
    exact Finset.map_subset_map

/-- The same two rules, transported to the actual input type of the generic scan. -/
def indexedClosure : ClosureOperator (Finset (Fin 4)) := ruleClosure.conjBy indexedSets

/-- Concrete records written with positions numbered from zero. -/
def bd : Finset (Fin 4) := {1, 3}
def bcd : Finset (Fin 4) := {1, 2, 3}
def ab : Finset (Fin 4) := {0, 1}
def dOnly : Finset (Fin 4) := {3}

theorem bd_closed : indexedClosure bd = bd := by decide

theorem bd_skip_fourth : ¬ Admissible indexedClosure bd 3 := by decide

theorem bd_third_trial : prefixOf bd 2 = {1} ∧ candidate indexedClosure bd 2 = bcd ∧
    Admissible indexedClosure bd 2 := by decide

theorem bcd_first_trial : prefixOf bcd 0 = ∅ ∧ candidate indexedClosure bcd 0 = ab ∧
    admissiblePositions indexedClosure bcd = {0} := by decide

theorem bd_two_steps : lecticNext indexedClosure bd = some bcd ∧ lecticNext indexedClosure bcd = some ab := by
  decide

theorem empty_first_trial : candidate indexedClosure ∅ 0 = ab ∧ Admissible indexedClosure ∅ 0 := by decide

theorem empty_fourth_trial : candidate indexedClosure ∅ 3 = dOnly ∧ Admissible indexedClosure ∅ 3 := by decide

theorem d_before_ab : AttributeClosure.LecticLT dOnly ab := by
  refine ⟨0, by decide, by decide, fun i hi => (Fin.not_lt_zero i hi).elim⟩

theorem empty_fourth_is_largest : ∃ h : (admissiblePositions indexedClosure ∅).Nonempty,
    (admissiblePositions indexedClosure ∅).max' h = (3 : Fin 4) := by
  have hmem := (mem_admissiblePositions indexedClosure).mpr empty_fourth_trial.2
  exact ⟨⟨3, hmem⟩, (Fin.le_last _).antisymm (Finset.le_max' _ _ hmem)⟩

theorem empty_next : lecticNext indexedClosure ∅ = some dOnly := by decide

end MathLibrary.Combinatorics.AttributeClosure.Examples.OrderExercises
