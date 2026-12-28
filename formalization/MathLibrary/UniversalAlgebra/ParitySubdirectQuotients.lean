import MathLibrary.UniversalAlgebra.BirkhoffSubdirect
import MathLibrary.UniversalAlgebra.LeftCancelMonoids
import MathLibrary.UniversalAlgebra.SemanticFreeQuotient
import Mathlib.Data.ZMod.Basic

namespace MathLibrary.UniversalAlgebra.ParitySubdirectQuotients

open FirstOrder BoolJoinIdentities LeftCancelMonoids SemanticFreeQuotient
attribute [local instance] additiveMonoidStructure coordinate_structure languageQuotientStructure

/-- Math Workspace anchor: h-66fcd35780559724 D. -/
abbrev D := ZMod 2
/-- Math Workspace anchor: h-66fcd35780559724 A. -/
abbrev A := D × D

/-- Math Workspace anchor: h-66fcd35780559724 readValue. -/
def readValue (i : Fin 3) (z : A) : D := ![z.1,z.2,z.1+z.2] i

/-- Math Workspace anchor: h-66fcd35780559724 readingHom. -/
def readingHom (i : Fin 3) : A →[joinLanguage] D where
  toFun := readValue i
  map_fun' := by
    intro n f xs
    cases f with
    | zero =>
      change readValue i (0,0) = 0
      fin_cases i <;> rfl
    | join =>
      change readValue i (xs 0 + xs 1) = readValue i (xs 0) + readValue i (xs 1)
      fin_cases i
      · rfl
      · rfl
      · change (xs 0).1 + (xs 1).1 + ((xs 0).2 + (xs 1).2) =
          (xs 0).1 + (xs 0).2 + ((xs 1).1 + (xs 1).2)
        exact add_add_add_comm _ _ _ _
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-66fcd35780559724 first_reading. -/
theorem first_reading (z : A) : readingHom 0 z = z.1 := rfl

/-- Math Workspace anchor: h-66fcd35780559724 second_reading. -/
theorem second_reading (z : A) : readingHom 1 z = z.2 := rfl

/-- Math Workspace anchor: h-66fcd35780559724 third_reading. -/
theorem third_reading (z : A) : readingHom 2 z = z.1+z.2 := rfl

/-- Math Workspace anchor: h-66fcd35780559724 reading_surjective. -/
theorem reading_surjective (i : Fin 3) : Function.Surjective (readingHom i) := by
  intro d
  fin_cases i
  · exact ⟨(d,0),rfl⟩
  · exact ⟨(0,d),rfl⟩
  · exact ⟨(d,0),by change d+0=d; exact add_zero d⟩

/-- Math Workspace anchor: h-66fcd35780559724 readingCongruence. -/
def readingCongruence (i : Fin 3) : AlgebraCongruence (interpretedFinitaryOperations joinLanguage A) :=
  languageHomKernel (readingHom i)

/-- Math Workspace anchor: h-66fcd35780559724 reading_congruence_rel. -/
theorem reading_congruence_rel (i : Fin 3) (z w : A) :
    (readingCongruence i).val.r z w ↔ readingHom i z = readingHom i w := Iff.rfl

/-- Math Workspace anchor: h-66fcd35780559724 reading_congruences_separate. -/
theorem reading_congruences_separate (z w : A) (h : z ≠ w) :
    ∃ i : Fin 3, ¬ (readingCongruence i).val.r z w := by
  by_contra! hf
  apply h
  exact Prod.ext ((reading_congruence_rel 0 z w).1 (hf 0))
    ((reading_congruence_rel 1 z w).1 (hf 1))

/-- Math Workspace anchor: h-66fcd35780559724 reading_congruences_intersection. -/
theorem reading_congruences_intersection :
    sInf (Set.range readingCongruence) = ⊥ :=
  quotient_family_inf_eq_bot readingCongruence reading_congruences_separate

/-- Math Workspace anchor: h-66fcd35780559724 parity_language_algebraic. -/
theorem parity_language_algebraic : joinLanguage.IsAlgebraic :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Math Workspace anchor: h-66fcd35780559724 ReadingQuotient. -/
abbrev ReadingQuotient (i : Fin 3) := Quotient (readingCongruence i).val

/-- Math Workspace anchor: h-66fcd35780559724 quotientDiagonal. -/
noncomputable def quotientDiagonal : A →[joinLanguage] (∀ i : Fin 3,ReadingQuotient i) :=
  quotientFamilyMap parity_language_algebraic readingCongruence

/-- Math Workspace anchor: h-66fcd35780559724 quotient_diagonal_injective. -/
theorem quotient_diagonal_injective : Function.Injective quotientDiagonal :=
  quotient_family_injective_of_separates parity_language_algebraic readingCongruence reading_congruences_separate

/-- Math Workspace anchor: h-66fcd35780559724 quotient_diagonal_coordinate_surjective. -/
theorem quotient_diagonal_coordinate_surjective (i : Fin 3) :
    Function.Surjective (productCoordinateHom quotientDiagonal i) :=
  quotient_family_surjective_coordinate parity_language_algebraic readingCongruence i

/-- Math Workspace anchor: h-66fcd35780559724 readQuotientHom. -/
noncomputable def readQuotientHom (i : Fin 3) : ReadingQuotient i →[joinLanguage] D :=
  quotientFactorHom (readingCongruence i) (readingHom i) le_rfl

/-- Math Workspace anchor: h-66fcd35780559724 read_quotient_hom_apply. -/
theorem read_quotient_hom_apply (i : Fin 3) (a : A) :
    readQuotientHom i (Quotient.mk _ a) = readingHom i a := rfl

/-- Math Workspace anchor: h-66fcd35780559724 read_quotient_hom_bijective. -/
theorem read_quotient_hom_bijective (i : Fin 3) : Function.Bijective (readQuotientHom i) := by
  constructor
  · intro x y h
    obtain ⟨z,rfl⟩ := Quotient.exists_rep x
    obtain ⟨w,rfl⟩ := Quotient.exists_rep y
    exact Quotient.sound ((reading_congruence_rel i z w).2 h)
  · intro d
    obtain ⟨x,hx⟩ := reading_surjective i d
    exact ⟨Quotient.mk _ x,hx⟩

/-- Math Workspace anchor: h-66fcd35780559724 readingQuotientEquiv. -/
noncomputable def readingQuotientEquiv (i : Fin 3) : ReadingQuotient i ≃[joinLanguage] D :=
  algebraHomEquivOfBijective parity_language_algebraic (readQuotientHom i) (read_quotient_hom_bijective i)

/-- Math Workspace anchor: h-66fcd35780559724 quotient_diagonal_read_values. -/
theorem quotient_diagonal_read_values (i : Fin 3) (z : A) :
    readingQuotientEquiv i (quotientDiagonal z i) = readValue i z := rfl

/-- Math Workspace anchor: h-66fcd35780559724 mod_two_self_add. -/
theorem mod_two_self_add (a : D) : a+a=0 := by decide +revert

/-- Math Workspace anchor: h-66fcd35780559724 parity_read_pairs. -/
theorem parity_read_pairs (i j : Fin 3) (hij : i≠j) (a b : D) :
    ∃ z : A,readingHom i z = a ∧ readingHom j z = b := by
  have recover (a b : D) : a+(a+b)=b := by rw [← add_assoc,mod_two_self_add,zero_add]
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact ⟨(a,b),rfl,rfl⟩
  · exact ⟨(a,a+b),rfl,recover a b⟩
  · exact ⟨(b,a),rfl,rfl⟩
  · exact False.elim (hij rfl)
  · exact ⟨(a+b,a),rfl,by change (a+b)+a=b; rw [add_comm, recover]⟩
  · exact ⟨(b,b+a),recover b a,rfl⟩
  · exact ⟨(b+a,b),by change (b+a)+b=a; rw [add_comm,recover],rfl⟩
  · exact False.elim (hij rfl)

/-- Math Workspace anchor: h-66fcd35780559724 two_quotient_coordinates_surjective. -/
theorem two_quotient_coordinates_surjective (i j : Fin 3) (hij : i≠j) :
    Function.Surjective (fun z => (quotientDiagonal z i,quotientDiagonal z j)) := by
  rintro ⟨x,y⟩
  obtain ⟨z,hz,hw⟩ := parity_read_pairs i j hij (readingQuotientEquiv i x) (readingQuotientEquiv j y)
  use z
  apply Prod.ext
  · apply (readingQuotientEquiv i).injective
    rw [quotient_diagonal_read_values]
    exact hz
  · apply (readingQuotientEquiv j).injective
    rw [quotient_diagonal_read_values]
    exact hw

/-- Math Workspace anchor: h-66fcd35780559724 missingQuotientTuple. -/
noncomputable def missingQuotientTuple : ∀ i : Fin 3,ReadingQuotient i :=
  fun i => (readingQuotientEquiv i).symm (![0,0,1] i)

/-- Math Workspace anchor: h-66fcd35780559724 quotient_diagonal_missing_tuple. -/
theorem quotient_diagonal_missing_tuple :
    ∀ z : A,quotientDiagonal z ≠ missingQuotientTuple := by
  intro z hz
  have h (i : Fin 3) : readValue i z = (![0,0,1] : Fin 3 → D) i := by
    rw [← quotient_diagonal_read_values,congrFun hz i,missingQuotientTuple]
    exact (readingQuotientEquiv i).toEquiv.apply_symm_apply _
  have hp : z.1=0 := h 0
  have hq : z.2=0 := h 1
  have hr : z.1+z.2=1 := h 2
  rw [hp,hq,zero_add] at hr
  exact zero_ne_one hr

/-- Math Workspace anchor: h-66fcd35780559724 quotient_diagonal_not_surjective. -/
theorem quotient_diagonal_not_surjective : ¬ Function.Surjective quotientDiagonal := by
  intro hs
  obtain ⟨z,hz⟩ := hs missingQuotientTuple
  exact quotient_diagonal_missing_tuple z hz

end MathLibrary.UniversalAlgebra.ParitySubdirectQuotients
