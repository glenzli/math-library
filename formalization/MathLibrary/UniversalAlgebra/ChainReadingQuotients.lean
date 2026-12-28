import MathLibrary.UniversalAlgebra.FiniteChainCongruence
import MathLibrary.UniversalAlgebra.SubdirectKernelRecognition

namespace MathLibrary.UniversalAlgebra.ChainReadingQuotients

open FirstOrder CongruenceCounterexamples FiniteChainCongruence SubdirectKernelRecognition
attribute [local instance] latticeStructure coordinate_structure languageQuotientStructure

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 readingCut. -/
def readingCut (n : ℕ) (i : Bool) : Fin (n+2) :=
  if i then 0 else Fin.last (n+1)

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 outerReading. -/
def outerReading (n : ℕ) (i : Bool) : Fin (n+3) →[latticeLanguage] Fin 2 :=
  cutHom (readingCut n i)

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 outer_reading_surjective. -/
theorem outer_reading_surjective (n : ℕ) (i : Bool) :
    Function.Surjective (outerReading n i) :=
  cut_hom_surjective _

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 outerReadingKernel. -/
def outerReadingKernel (n : ℕ) (i : Bool) :
    AlgebraCongruence (interpretedFinitaryOperations latticeLanguage (Fin (n+3))) :=
  languageHomKernel (outerReading n i)

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 outer_reading_kernel_rel. -/
theorem outer_reading_kernel_rel (n : ℕ) (i : Bool) (x y : Fin (n+3)) :
    (outerReadingKernel n i).val.r x y ↔ outerReading n i x = outerReading n i y := Iff.rfl

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 chain_language_algebraic. -/
theorem chain_language_algebraic : latticeLanguage.IsAlgebraic :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 OuterReadingQuotient. -/
abbrev OuterReadingQuotient (n : ℕ) (i : Bool) := Quotient (outerReadingKernel n i).val

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 outerReadingDiagonal. -/
noncomputable def outerReadingDiagonal (n : ℕ) :
    Fin (n+3) →[latticeLanguage] (∀ i : Bool, OuterReadingQuotient n i) :=
  quotientFamilyMap chain_language_algebraic (outerReadingKernel n)

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 outer_reading_diagonal_coordinate_surjective. -/
theorem outer_reading_diagonal_coordinate_surjective (n : ℕ) (i : Bool) :
    Function.Surjective (productCoordinateHom (outerReadingDiagonal n) i) :=
  quotient_family_surjective_coordinate chain_language_algebraic _ i

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 outerReadingEquiv. -/
noncomputable def outerReadingEquiv (n : ℕ) (i : Bool) :
    OuterReadingQuotient n i ≃[latticeLanguage] Fin 2 :=
  surjectiveKernelEquiv chain_language_algebraic (outerReading n i) (outer_reading_surjective n i)

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 outer_reading_diagonal_values. -/
theorem outer_reading_diagonal_values (n : ℕ) (x : Fin (n+3)) (i : Bool) :
    outerReadingEquiv n i (outerReadingDiagonal n x i) = outerReading n i x := rfl

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 outerReadPair. -/
def outerReadPair (n : ℕ) (x : Fin (n+3)) : Fin 2 × Fin 2 :=
  (outerReading n false x,outerReading n true x)

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 outer_diagonal_eq_iff_read_pair_eq. -/
theorem outer_diagonal_eq_iff_read_pair_eq (n : ℕ) (x y : Fin (n+3)) :
    outerReadingDiagonal n x = outerReadingDiagonal n y ↔
      outerReadPair n x = outerReadPair n y := by
  constructor
  · intro h
    apply Prod.ext
    · exact congrArg (outerReadingEquiv n false) (congrFun h false)
    · exact congrArg (outerReadingEquiv n true) (congrFun h true)
  · intro h
    funext i
    apply (outerReadingEquiv n i).injective
    rw [outer_reading_diagonal_values,outer_reading_diagonal_values]
    cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 three_chain_first_kernel_classes. -/
theorem three_chain_first_kernel_classes (x y : Fin 3) :
    (outerReadingKernel 0 false).val.r x y ↔
      (x≠2 ∧ y≠2) ∨ (x=2 ∧ y=2) := by
  change cutMap (readingCut 0 false) x = cutMap (readingCut 0 false) y ↔ _
  decide +revert

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 three_chain_second_kernel_classes. -/
theorem three_chain_second_kernel_classes (x y : Fin 3) :
    (outerReadingKernel 0 true).val.r x y ↔
      (x=0 ∧ y=0) ∨ (x≠0 ∧ y≠0) := by
  change cutMap (readingCut 0 true) x = cutMap (readingCut 0 true) y ↔ _
  decide +revert

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 three_chain_read_pairs. -/
theorem three_chain_read_pairs :
    outerReadPair 0 0 = (0,0) ∧ outerReadPair 0 1 = (0,1) ∧
      outerReadPair 0 2 = (1,1) := by decide

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 three_chain_read_pair_injective. -/
theorem three_chain_read_pair_injective : Function.Injective (outerReadPair 0) := by decide

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 three_chain_reading_diagonal_injective. -/
theorem three_chain_reading_diagonal_injective : Function.Injective (outerReadingDiagonal 0) := by
  intro x y h
  exact three_chain_read_pair_injective ((outer_diagonal_eq_iff_read_pair_eq 0 x y).1 h)

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 three_chain_outer_kernels_intersection. -/
theorem three_chain_outer_kernels_intersection : sInf (Set.range (outerReadingKernel 0)) = ⊥ := by
  apply quotient_family_inf_eq_bot
  intro x y h
  by_contra! hh
  apply h
  apply three_chain_reading_diagonal_injective
  funext i
  exact Quotient.sound (hh i)

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 threeChainMissingReading. -/
noncomputable def threeChainMissingReading : ∀ i : Bool, OuterReadingQuotient 0 i :=
  fun i => (outerReadingEquiv 0 i).symm (if i then 0 else 1)

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 three_chain_read_pair_not_missing. -/
theorem three_chain_read_pair_not_missing (x : Fin 3) :
    outerReadPair 0 x ≠ (1,0) := by decide +revert

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 three_chain_missing_reading_unrealized. -/
theorem three_chain_missing_reading_unrealized (x : Fin 3) :
    outerReadingDiagonal 0 x ≠ threeChainMissingReading := by
  intro h
  apply three_chain_read_pair_not_missing x
  apply Prod.ext
  · have h' := congrArg (outerReadingEquiv 0 false) (congrFun h false)
    simpa [threeChainMissingReading,outer_reading_diagonal_values,outerReadPair] using h'
  · have h' := congrArg (outerReadingEquiv 0 true) (congrFun h true)
    simpa [threeChainMissingReading,outer_reading_diagonal_values,outerReadPair] using h'

/-- Math Workspace anchor: h-57fa2a9ef1f247f6 three_chain_reading_diagonal_not_surjective. -/
theorem three_chain_reading_diagonal_not_surjective :
    ¬ Function.Surjective (outerReadingDiagonal 0) := by
  intro h
  obtain ⟨x,hx⟩ := h threeChainMissingReading
  exact three_chain_missing_reading_unrealized x hx

/-- Math Workspace anchor: h-65c046a5c585a157 four_chain_first_kernel_classes. -/
theorem four_chain_first_kernel_classes (x y : Fin 4) :
    (outerReadingKernel 1 false).val.r x y ↔
      (x≠3 ∧ y≠3) ∨ (x=3 ∧ y=3) := by
  change cutMap (readingCut 1 false) x = cutMap (readingCut 1 false) y ↔ _
  decide +revert

/-- Math Workspace anchor: h-65c046a5c585a157 four_chain_second_kernel_classes. -/
theorem four_chain_second_kernel_classes (x y : Fin 4) :
    (outerReadingKernel 1 true).val.r x y ↔
      (x=0 ∧ y=0) ∨ (x≠0 ∧ y≠0) := by
  change cutMap (readingCut 1 true) x = cutMap (readingCut 1 true) y ↔ _
  decide +revert

/-- Math Workspace anchor: h-65c046a5c585a157 four_chain_read_pairs. -/
theorem four_chain_read_pairs :
    outerReadPair 1 0 = (0,0) ∧ outerReadPair 1 1 = (0,1) ∧
      outerReadPair 1 2 = (0,1) ∧ outerReadPair 1 3 = (1,1) := by decide

/-- Math Workspace anchor: h-65c046a5c585a157 four_chain_diagonal_middle_equal. -/
theorem four_chain_diagonal_middle_equal :
    outerReadingDiagonal 1 1 = outerReadingDiagonal 1 2 :=
  (outer_diagonal_eq_iff_read_pair_eq 1 1 2).2
    (four_chain_read_pairs.2.1.trans four_chain_read_pairs.2.2.1.symm)

/-- Math Workspace anchor: h-65c046a5c585a157 four_chain_diagonal_not_injective. -/
theorem four_chain_diagonal_not_injective : ¬ Function.Injective (outerReadingDiagonal 1) :=
  fun h => (by decide : (1 : Fin 4) ≠ 2) (h four_chain_diagonal_middle_equal)

/-- Math Workspace anchor: h-65c046a5c585a157 four_chain_reading_diagonal_coordinate_surjective. -/
theorem four_chain_reading_diagonal_coordinate_surjective (i : Bool) :
    Function.Surjective (productCoordinateHom (outerReadingDiagonal 1) i) :=
  outer_reading_diagonal_coordinate_surjective 1 i

/-- Math Workspace anchor: h-65c046a5c585a157 three_four_chain_read_images_equal. -/
theorem three_four_chain_read_images_equal :
    Set.range (outerReadPair 0) = Set.range (outerReadPair 1) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    fin_cases x
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩
  · rintro ⟨x,rfl⟩
    fin_cases x
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

end MathLibrary.UniversalAlgebra.ChainReadingQuotients
