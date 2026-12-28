import MathLibrary.UniversalAlgebra.WholeQuotientCRT

namespace MathLibrary.UniversalAlgebra.IntegerCRTCompatibility

open FirstOrder PrimePowerCongruences WholeQuotientCRT
attribute [local instance] additiveStructure languageQuotientStructure coordinate_structure

local notation "ConZ" => AlgebraCongruence (interpretedFinitaryOperations additiveLanguage (ZMod 0))

/-- Math Workspace anchor: h-72604de7489d955b intCongruence. -/
def intCongruence (d : ℕ) : ConZ := cyclicCongruence 0 d (dvd_zero d)

/-- Math Workspace anchor: h-72604de7489d955b integer_congruence_rel. -/
theorem integer_congruence_rel (d : ℕ) (a b : ℤ) :
    (intCongruence d).val.r (a : ZMod 0) (b : ZMod 0) ↔ (d : ℤ) ∣ a-b :=
  cyclic_congruence_rel 0 d (dvd_zero d) a b

/-- Math Workspace anchor: h-72604de7489d955b integer_congruence_join. -/
theorem integer_congruence_join (d e : ℕ) :
    intCongruence d ⊔ intCongruence e = intCongruence (Nat.gcd d e) :=
  cyclic_congruence_sup (dvd_zero d) (dvd_zero e)

/-- Math Workspace anchor: h-72604de7489d955b integerResidueQuotientEquiv. -/
noncomputable def integerResidueQuotientEquiv (d : ℕ) :
    Quotient (intCongruence d).val ≃[additiveLanguage] ZMod d :=
  cyclicResidueQuotientEquiv 0 d (dvd_zero d)

/-- Math Workspace anchor: h-72604de7489d955b integer_residue_equiv_apply. -/
theorem integer_residue_equiv_apply (d : ℕ) (a : ℤ) :
    integerResidueQuotientEquiv d (Quotient.mk (intCongruence d).val (a : ZMod 0)) =
      (a : ZMod d) := by
  change ZMod.castHom (dvd_zero d) (ZMod d) (a : ZMod 0) = (a : ZMod d)
  exact map_intCast _ a

/-- Math Workspace anchor: h-72604de7489d955b noncoprimeModuli. -/
def noncoprimeModuli : Fin 3 → ℕ := ![8,12,18]

/-- Math Workspace anchor: h-72604de7489d955b noncoprimeCongruences. -/
def noncoprimeCongruences (i : Fin 3) : ConZ := intCongruence (noncoprimeModuli i)

/-- Math Workspace anchor: h-72604de7489d955b noncoprime_join_eight_twelve. -/
theorem noncoprime_join_eight_twelve :
    noncoprimeCongruences 0 ⊔ noncoprimeCongruences 1 = intCongruence 4 := by
  change intCongruence 8 ⊔ intCongruence 12 = intCongruence 4
  rw [integer_congruence_join]
  rfl

/-- Math Workspace anchor: h-72604de7489d955b noncoprime_join_eight_eighteen. -/
theorem noncoprime_join_eight_eighteen :
    noncoprimeCongruences 0 ⊔ noncoprimeCongruences 2 = intCongruence 2 := by
  change intCongruence 8 ⊔ intCongruence 18 = intCongruence 2
  rw [integer_congruence_join]
  rfl

/-- Math Workspace anchor: h-72604de7489d955b noncoprime_join_twelve_eighteen. -/
theorem noncoprime_join_twelve_eighteen :
    noncoprimeCongruences 1 ⊔ noncoprimeCongruences 2 = intCongruence 6 := by
  change intCongruence 12 ⊔ intCongruence 18 = intCongruence 6
  rw [integer_congruence_join]
  rfl

/-- Math Workspace anchor: h-72604de7489d955b noncoprimeRepresentatives. -/
def noncoprimeRepresentatives : Fin 3 → ℤ := ![5,1,7]

/-- Math Workspace anchor: h-72604de7489d955b alteredRepresentatives. -/
def alteredRepresentatives : Fin 3 → ℤ := ![5,1,3]

/-- Math Workspace anchor: h-72604de7489d955b integerQuotientTuple. -/
def integerQuotientTuple (a : Fin 3 → ℤ) (i : Fin 3) :
    Quotient (noncoprimeCongruences i).val :=
  Quotient.mk (noncoprimeCongruences i).val (a i : ZMod 0)

/-- Math Workspace anchor: h-72604de7489d955b common_quotient_residue_iff. -/
theorem common_quotient_residue_iff (a : Fin 3 → ℤ) (i j : Fin 3) :
    (noncoprimeCongruences i ⊔ noncoprimeCongruences j).val.r
      (a i : ZMod 0) (a j : ZMod 0) ↔
      (Nat.gcd (noncoprimeModuli i) (noncoprimeModuli j) : ℤ) ∣ a i-a j := by
  change (intCongruence (noncoprimeModuli i) ⊔ intCongruence (noncoprimeModuli j)).val.r
    (a i : ZMod 0) (a j : ZMod 0) ↔ _
  rw [integer_congruence_join,integer_congruence_rel]

/-- Math Workspace anchor: h-72604de7489d955b noncoprime_representatives_compatible. -/
theorem noncoprime_representatives_compatible :
    RepresentativeCompatibility noncoprimeCongruences
      (fun i => (noncoprimeRepresentatives i : ZMod 0)) := by
  intro i j
  rw [common_quotient_residue_iff]
  fin_cases i <;> fin_cases j <;>
    norm_num [noncoprimeModuli,noncoprimeRepresentatives,Nat.gcd]

/-- Math Workspace anchor: h-72604de7489d955b noncoprime_quotient_tuple_compatible. -/
theorem noncoprime_quotient_tuple_compatible :
    integerQuotientTuple noncoprimeRepresentatives ∈
      compatibleCongruenceSubstructure noncoprimeCongruences :=
  (compatible_congruence_tuple_iff _ _).2 noncoprime_representatives_compatible

/-- Math Workspace anchor: h-72604de7489d955b altered_pair_compatible_iff. -/
theorem altered_pair_compatible_iff (i j : Fin 3) :
    (noncoprimeCongruences i ⊔ noncoprimeCongruences j).val.r
      (alteredRepresentatives i : ZMod 0) (alteredRepresentatives j : ZMod 0) ↔
      ¬ ((i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) := by
  rw [common_quotient_residue_iff]
  fin_cases i <;> fin_cases j <;>
    norm_num [noncoprimeModuli,alteredRepresentatives,Nat.gcd] <;> decide

/-- Math Workspace anchor: h-72604de7489d955b altered_quotient_tuple_incompatible. -/
theorem altered_quotient_tuple_incompatible :
    integerQuotientTuple alteredRepresentatives ∉
      compatibleCongruenceSubstructure noncoprimeCongruences := by
  intro h
  have h' := (compatible_congruence_tuple_iff noncoprimeCongruences
    (fun i => (alteredRepresentatives i : ZMod 0))).1 h 1 2
  exact ((altered_pair_compatible_iff 1 2).1 h') (Or.inl ⟨rfl,rfl⟩)

/-- Math Workspace anchor: h-72604de7489d955b quotient_representative_iff. -/
theorem quotient_representative_iff (a : Fin 3 → ℤ) (x : ℤ) :
    (∀ i, Quotient.mk (noncoprimeCongruences i).val (x : ZMod 0) =
      integerQuotientTuple a i) ↔
      ∀ i, (noncoprimeModuli i : ℤ) ∣ x-a i := by
  constructor
  · intro h i
    apply (integer_congruence_rel (noncoprimeModuli i) x (a i)).1
    exact Quotient.exact (h i)
  · intro h i
    apply Quotient.sound
    exact (integer_congruence_rel (noncoprimeModuli i) x (a i)).2 (h i)

/-- Math Workspace anchor: h-72604de7489d955b first_two_residues_iff. -/
theorem first_two_residues_iff (x : ℤ) :
    (8:ℤ) ∣ x-5 ∧ (12:ℤ) ∣ x-1 ↔ (24:ℤ) ∣ x-13 := by omega

/-- Math Workspace anchor: h-72604de7489d955b third_residue_on_first_progression. -/
theorem third_residue_on_first_progression (k : ℤ) :
    (18:ℤ) ∣ 13+24*k-7 ↔ (3:ℤ) ∣ k+1 := by omega

/-- Math Workspace anchor: h-72604de7489d955b all_three_residues_iff. -/
theorem all_three_residues_iff (x : ℤ) :
    (8:ℤ) ∣ x-5 ∧ (12:ℤ) ∣ x-1 ∧ (18:ℤ) ∣ x-7 ↔
      (72:ℤ) ∣ x-61 := by omega

/-- Math Workspace anchor: h-72604de7489d955b original_quotient_representatives. -/
theorem original_quotient_representatives (x : ℤ) :
    (∀ i, Quotient.mk (noncoprimeCongruences i).val (x : ZMod 0) =
      integerQuotientTuple noncoprimeRepresentatives i) ↔
      ∃ k : ℤ, x = 61 + 72*k := by
  rw [quotient_representative_iff]
  have h : (∀ i, (noncoprimeModuli i : ℤ) ∣ x-noncoprimeRepresentatives i) ↔
      (8:ℤ) ∣ x-5 ∧ (12:ℤ) ∣ x-1 ∧ (18:ℤ) ∣ x-7 := by
    constructor
    · intro h
      exact ⟨h 0,h 1,h 2⟩
    · rintro ⟨h0,h1,h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
  rw [h,all_three_residues_iff]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,by omega⟩
  · rintro ⟨k,hk⟩
    exact ⟨k,by omega⟩

/-- Math Workspace anchor: h-72604de7489d955b original_quotient_tuple_realized. -/
theorem original_quotient_tuple_realized :
    ∀ i, Quotient.mk (noncoprimeCongruences i).val (61 : ZMod 0) =
      integerQuotientTuple noncoprimeRepresentatives i :=
  (original_quotient_representatives 61).2 ⟨0,by norm_num⟩

/-- Math Workspace anchor: h-72604de7489d955b altered_quotient_tuple_unrealizable. -/
theorem altered_quotient_tuple_unrealizable :
    ¬ ∃ x : ℤ, ∀ i, Quotient.mk (noncoprimeCongruences i).val (x : ZMod 0) =
      integerQuotientTuple alteredRepresentatives i := by
  rintro ⟨x,h⟩
  have hr := (quotient_representative_iff _ x).1 h
  have h1 : (12:ℤ) ∣ x-1 := hr 1
  have h2 : (18:ℤ) ∣ x-3 := hr 2
  omega

end MathLibrary.UniversalAlgebra.IntegerCRTCompatibility
