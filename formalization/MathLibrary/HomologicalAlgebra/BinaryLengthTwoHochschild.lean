import MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildOne
import Mathlib.Tactic

/-! # Two-letter length-two Hochschild homology

The actual normalized bar homology of the tensor algebra on two generators,
which is algebra-isomorphic to the free algebra. Reindex its previously
verified geometric word-orbit bases by the three explicit necklaces. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
open Module Finsupp
namespace MathLibrary.HomologicalAlgebra.BinaryLengthTwoHochschild
open TensorAlgebraHochschildZero TensorAlgebraHochschildOne

noncomputable section
abbrev X := false
abbrev Y := true
abbrev C := {c : Cycle Bool // c.length = 2}
abbrev Cplus := {c : PositiveCycle Bool // c.1.length = 2}

def xx : C := ⟨([X,X] : List Bool),rfl⟩
def xy : C := ⟨([X,Y] : List Bool),rfl⟩
def yy : C := ⟨([Y,Y] : List Bool),rfl⟩

theorem xy_yx : (([Y,X] : List Bool) : Cycle Bool) = ([X,Y] : List Bool) := by decide

theorem cycles_distinct : xx ≠ xy ∧ xx ≠ yy ∧ xy ≠ yy := by decide

def cycleEnum (i : Fin 3) : C :=
  if i.val = 0 then xx else if i.val = 1 then xy else yy

theorem cycleEnum_injective : Function.Injective cycleEnum := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by
    revert h
    decide)

theorem cycleEnum_surjective : Function.Surjective cycleEnum := by
  rintro ⟨c,hc⟩
  obtain ⟨l⟩ := c
  change l.length = 2 at hc
  rcases l with _ | ⟨a,l⟩
  · simp at hc
  rcases l with _ | ⟨b,l⟩
  · simp at hc
  have hnil : l = [] := List.length_eq_zero_iff.mp (by
    simp only [List.length_cons] at hc
    omega)
  subst l
  cases a <;> cases b
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨1,Subtype.ext xy_yx.symm⟩
  · exact ⟨2,rfl⟩

def cycleEquiv : Fin 3 ≃ C :=
  Equiv.ofBijective cycleEnum ⟨cycleEnum_injective,cycleEnum_surjective⟩

/-- All length-two cycles are strictly positive. -/
def positiveEquiv : C ≃ Cplus where
  toFun c := ⟨⟨c.val,by
    intro h
    have hc := c.property
    rw [h] at hc
    simp at hc⟩,c.property⟩
  invFun c := ⟨c.val.val,c.property⟩
  left_inv c := rfl
  right_inv c := by apply Subtype.ext; apply Subtype.ext; rfl

def positiveCycleEquiv : Fin 3 ≃ Cplus := cycleEquiv.trans positiveEquiv

variable (k : Type*) [Field k]
abbrev V := Bool →₀ k
abbrev A := TensorAlgebra k (V k)

def letters : Basis Bool k (V k) := Finsupp.basisSingleOne
def freeAlgebraEquiv : A k ≃ₐ[k] FreeAlgebra k Bool :=
  TensorAlgebra.equivFreeAlgebra (letters k)

abbrev words := tensor_word_basis k Bool (V k) (letters k)

/-- The chosen tensor algebra isomorphism identifies actual word basis
elements with the same words in the free algebra. -/
theorem freeAlgebraEquiv_word (l : List Bool) :
    freeAlgebraEquiv k (words k l) =
      FreeAlgebraWordCutResolution.algebra_word_basis k Bool l := by
  change (freeAlgebraEquiv k) ((freeAlgebraEquiv k).symm
    (FreeAlgebraWordCutResolution.algebra_word_basis k Bool l)) = _
  exact (freeAlgebraEquiv k).apply_symm_apply _

abbrev H0 := hh0_degree k Bool (A k) (words k) 2
abbrev H1 := tensor_hh1_degree k Bool (V k) (letters k) 2

/-- An actual three-element basis of the length-two zero-th homology. -/
def basis0 : Basis (Fin 3) k (H0 k) :=
  (tensor_hh0_degree_basis k Bool (V k) (letters k) 2).reindex cycleEquiv.symm

/-- An actual three-element basis of the length-two first homology. -/
def basis1 : Basis (Fin 3) k (H1 k) :=
  (tensor_hh1_degree_basis k Bool (V k) (letters k) 2).reindex positiveCycleEquiv.symm

theorem basis0_class (i : Fin 3) :
    (basis0 k i).val = bar_class k (A k) (words k
      (if i.val = 0 then [X,X] else if i.val = 1 then [X,Y] else [Y,Y])) := by
  rw [basis0,Basis.reindex_apply,Equiv.symm_symm]
  fin_cases i
  · exact congrArg Subtype.val (tensor_hh0_degree_basis_class k Bool (V k) (letters k) ⟨[X,X],rfl⟩)
  · exact congrArg Subtype.val (tensor_hh0_degree_basis_class k Bool (V k) (letters k) ⟨[X,Y],rfl⟩)
  · exact congrArg Subtype.val (tensor_hh0_degree_basis_class k Bool (V k) (letters k) ⟨[Y,Y],rfl⟩)

theorem yx_class_eq_xy :
    bar_class k (A k) (words k [Y,X]) = bar_class k (A k) (words k [X,Y]) := by
  apply (tensor_hh0_cycle_equiv k Bool (V k) (letters k)).injective
  rw [tensor_hh0_cycle_equiv_class,tensor_hh0_cycle_equiv_class,xy_yx]

abbrev markCoords := tensor_hh1_mark_equiv k Bool (V k) (letters k)

def explicitMarked (i : Fin 3) : Marked k Bool :=
  if i.val = 0 then marked k Bool [X] X else
    if i.val = 1 then marked k Bool [X] Y + marked k Bool [Y] X else
      marked k Bool [Y] Y

/-- The three actual first-homology basis vectors have exactly the
specified marked-letter chain coordinates; the mixed orbit is a sum of
both words, not a selected representative. -/
theorem basis1_marked (i : Fin 3) :
    (markCoords k (basis1 k i).val).val = explicitMarked k i := by
  classical
  apply Finsupp.ext
  rintro p
  have h := tensor_hh1_degree_basis_coeff k Bool (V k) (letters k) 2
    (positiveCycleEquiv i) p
  have hb : basis1 k i = tensor_hh1_degree_basis k Bool (V k) (letters k) 2 (positiveCycleEquiv i) := by
    rw [basis1,Basis.reindex_apply,Equiv.symm_symm]
  rw [hb]
  change (tensor_hh1_mark_equiv k Bool (V k) (letters k) (tensor_hh1_degree_basis k Bool (V k) (letters k) 2 (positiveCycleEquiv i)).val).val p = _
  rw [h]
  rcases p with ⟨l,a⟩
  have hl : (mark_orbit Bool (l,a)).val.length = l.length+1 := rfl
  by_cases hlen : l.length = 1
  · obtain ⟨b,l',rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] from by
      intro hnil; simp [hnil] at hlen)
    have hz : l' = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst l'
    cases a <;> cases b <;> fin_cases i <;>
      simp [explicitMarked,marked,Finsupp.single_apply,positiveCycleEquiv,
        cycleEquiv,positiveEquiv,cycleEnum,mark_orbit,first_word,xx,xy,yy,
        Subtype.ext_iff] <;> try decide
  · have hne : (mark_orbit Bool (l,a)) ≠ (positiveCycleEquiv i).val := by
      intro he
      have heq := congrArg (fun c : PositiveCycle Bool => c.val.length) he
      change (mark_orbit Bool (l,a)).val.length = (positiveCycleEquiv i).val.val.length at heq
      rw [hl,(positiveCycleEquiv i).property] at heq
      omega
    rw [Finsupp.single_apply,if_neg hne.symm]
    have hx : l ≠ [X] := by intro he; exact hlen (he ▸ rfl)
    have hy : l ≠ [Y] := by intro he; exact hlen (he ▸ rfl)
    fin_cases i <;>
      simp [explicitMarked,marked,Prod.ext_iff,hx,hy]

/-- Both dimensions are exactly three by the genuine, explicit bases. -/
theorem hh0_dim : Module.finrank k (H0 k) = 3 := by
  rw [Module.finrank_eq_card_basis (basis0 k),Fintype.card_fin]

theorem hh1_dim : Module.finrank k (H1 k) = 3 := by
  rw [Module.finrank_eq_card_basis (basis1 k),Fintype.card_fin]

end
end MathLibrary.HomologicalAlgebra.BinaryLengthTwoHochschild
