import MathLibrary.UniversalAlgebra.CongruenceCounterexamples
import MathLibrary.UniversalAlgebra.ShortJonsson
import Mathlib.Tactic.DeriveFintype

namespace MathLibrary.UniversalAlgebra.LatticeDualMajority

open FirstOrder CongruenceCounterexamples ShortJonsson
attribute [local instance] latticeStructure

/-- Math Workspace anchor: h-a3c98bf0c63f816f meetTerm. -/
def meetTerm (s t : latticeLanguage.Term (Fin 3)) : latticeLanguage.Term (Fin 3) :=
  Language.Term.func LatticeSymbol.meet ![s,t]

/-- Math Workspace anchor: h-a3c98bf0c63f816f joinTerm. -/
def joinTerm (s t : latticeLanguage.Term (Fin 3)) : latticeLanguage.Term (Fin 3) :=
  Language.Term.func LatticeSymbol.join ![s,t]

/-- Math Workspace anchor: h-a3c98bf0c63f816f primalMajorityTerm. -/
def primalMajorityTerm : latticeLanguage.Term (Fin 3) :=
  let x := Language.Term.var 0
  let y := Language.Term.var 1
  let z := Language.Term.var 2
  joinTerm (joinTerm (meetTerm x y) (meetTerm x z)) (meetTerm y z)

/-- Math Workspace anchor: h-a3c98bf0c63f816f dualMajorityTerm. -/
def dualMajorityTerm : latticeLanguage.Term (Fin 3) :=
  let x := Language.Term.var 0
  let y := Language.Term.var 1
  let z := Language.Term.var 2
  meetTerm (meetTerm (joinTerm x y) (joinTerm x z)) (joinTerm y z)

/-- Math Workspace anchor: h-a3c98bf0c63f816f primal_majority_realize. -/
theorem primal_majority_realize {A : Type} [Lattice A] (x y z : A) :
    primalMajorityTerm.realize ![x,y,z] = (x ⊓ y) ⊔ (x ⊓ z) ⊔ (y ⊓ z) := rfl

/-- Math Workspace anchor: h-a3c98bf0c63f816f dual_majority_realize. -/
theorem dual_majority_realize {A : Type} [Lattice A] (x y z : A) :
    dualMajorityTerm.realize ![x,y,z] = (x ⊔ y) ⊓ (x ⊔ z) ⊓ (y ⊔ z) := rfl

/-- Math Workspace anchor: h-a3c98bf0c63f816f primal_lattice_majority. -/
theorem primal_lattice_majority {A : Type} [Lattice A] :
    MajorityIdentities (A:=A) primalMajorityTerm := by
  refine ⟨?_,?_,?_⟩
  · intro x z
    rw [primal_majority_realize,inf_idem,sup_inf_self,sup_inf_self]
  · intro x y
    rw [primal_majority_realize,inf_idem,inf_comm y x,sup_comm (x ⊓ y) x,sup_inf_self,sup_inf_self]
  · intro x z
    rw [primal_majority_realize,inf_idem,sup_idem,sup_comm,inf_comm x z,sup_inf_self]

/-- Math Workspace anchor: h-a3c98bf0c63f816f dual_lattice_majority. -/
theorem dual_lattice_majority {A : Type} [Lattice A] :
    MajorityIdentities (A:=A) dualMajorityTerm := by
  refine ⟨?_,?_,?_⟩
  · intro x z
    rw [dual_majority_realize,sup_idem,inf_sup_self,inf_sup_self]
  · intro x y
    rw [dual_majority_realize,sup_idem,sup_comm y x,inf_comm (x ⊔ y) x,inf_sup_self,inf_sup_self]
  · intro x z
    rw [dual_majority_realize,sup_idem,inf_idem,inf_comm,sup_comm x z,inf_sup_self]

/-- Math Workspace anchor: h-a3c98bf0c63f816f Diamond. -/
inductive Diamond
  | bottom | a | b | c | top
  deriving DecidableEq, Fintype

/-- Math Workspace anchor: h-a3c98bf0c63f816f diamondLE. -/
def diamondLE (x y : Diamond) : Prop := x=y ∨ x=.bottom ∨ y=.top

/-- Math Workspace anchor: h-a3c98bf0c63f816f diamondLEDec. -/
instance diamondLEDec (x y : Diamond) : Decidable (diamondLE x y) := by unfold diamondLE; infer_instance

/-- Math Workspace anchor: h-a3c98bf0c63f816f diamondInf. -/
def diamondInf (x y : Diamond) : Diamond :=
  if diamondLE x y then x else if diamondLE y x then y else .bottom

/-- Math Workspace anchor: h-a3c98bf0c63f816f diamondSup. -/
def diamondSup (x y : Diamond) : Diamond :=
  if diamondLE x y then y else if diamondLE y x then x else .top

/-- Math Workspace anchor: h-a3c98bf0c63f816f diamondLattice. -/
instance diamondLattice : Lattice Diamond where
  le := diamondLE
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := diamondSup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := diamondInf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Math Workspace anchor: h-a3c98bf0c63f816f diamond_card. -/
theorem diamond_card : Fintype.card Diamond = 5 := by decide

/-- Math Workspace anchor: h-a3c98bf0c63f816f diamond_middle_meets. -/
theorem diamond_middle_meets :
    Diamond.a ⊓ Diamond.b = Diamond.bottom ∧
    Diamond.a ⊓ Diamond.c = Diamond.bottom ∧
    Diamond.b ⊓ Diamond.c = Diamond.bottom := by decide

/-- Math Workspace anchor: h-a3c98bf0c63f816f diamond_middle_joins. -/
theorem diamond_middle_joins :
    Diamond.a ⊔ Diamond.b = Diamond.top ∧
    Diamond.a ⊔ Diamond.c = Diamond.top ∧
    Diamond.b ⊔ Diamond.c = Diamond.top := by decide

/-- Math Workspace anchor: h-a3c98bf0c63f816f diamond_middle_incomparable. -/
theorem diamond_middle_incomparable :
    ¬ Diamond.a ≤ Diamond.b ∧ ¬ Diamond.b ≤ Diamond.a ∧
    ¬ Diamond.a ≤ Diamond.c ∧ ¬ Diamond.c ≤ Diamond.a ∧
    ¬ Diamond.b ≤ Diamond.c ∧ ¬ Diamond.c ≤ Diamond.b := by
  change ¬ diamondLE .a .b ∧ ¬ diamondLE .b .a ∧ ¬ diamondLE .a .c ∧
    ¬ diamondLE .c .a ∧ ¬ diamondLE .b .c ∧ ¬ diamondLE .c .b
  decide

/-- Math Workspace anchor: h-a3c98bf0c63f816f diamond_bottom_and_top_bounds. -/
theorem diamond_bottom_and_top_bounds :
    (∀ x : Diamond, Diamond.bottom ≤ x) ∧ (∀ x : Diamond, x ≤ Diamond.top) := by
  constructor
  · intro x
    exact Or.inr (Or.inl rfl)
  · intro x
    exact Or.inr (Or.inr rfl)

/-- Math Workspace anchor: h-a3c98bf0c63f816f diamond_primal_majority_value. -/
theorem diamond_primal_majority_value :
    primalMajorityTerm.realize ![Diamond.a,Diamond.b,Diamond.c] = Diamond.bottom := by decide

/-- Math Workspace anchor: h-a3c98bf0c63f816f diamond_dual_majority_value. -/
theorem diamond_dual_majority_value :
    dualMajorityTerm.realize ![Diamond.a,Diamond.b,Diamond.c] = Diamond.top := by decide

/-- Math Workspace anchor: h-a3c98bf0c63f816f lattice_majorities_not_identical. -/
theorem lattice_majorities_not_identical :
    ¬ ∀ (A : Type) [Lattice A], ∀ x y z : A,
      primalMajorityTerm.realize ![x,y,z] = dualMajorityTerm.realize ![x,y,z] := by
  intro h
  have he := h Diamond Diamond.a Diamond.b Diamond.c
  rw [diamond_primal_majority_value,diamond_dual_majority_value] at he
  cases he

/-- Math Workspace anchor: h-a3c98bf0c63f816f primal_dual_agree_in_distributive_lattice. -/
theorem primal_dual_agree_in_distributive_lattice {A : Type} [DistribLattice A] (x y z : A) :
    primalMajorityTerm.realize ![x,y,z] = dualMajorityTerm.realize ![x,y,z] := by
  rw [primal_majority_realize,dual_majority_realize,← sup_inf_left]
  rw [inf_sup_right,inf_sup_left]
  rw [inf_eq_left.mpr (show y ⊓ z ≤ y ⊔ z from inf_le_left.trans le_sup_left)]

end MathLibrary.UniversalAlgebra.LatticeDualMajority
