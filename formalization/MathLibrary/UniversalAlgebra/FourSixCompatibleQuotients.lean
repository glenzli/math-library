import MathLibrary.UniversalAlgebra.IntegerCRTCompatibility

namespace MathLibrary.UniversalAlgebra.FourSixCompatibleQuotients

open FirstOrder PrimePowerCongruences WholeQuotientCRT IntegerCRTCompatibility
attribute [local instance] additiveStructure languageQuotientStructure algebraProductStructure

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_congruence_meet. -/
theorem four_six_congruence_meet :
    intCongruence 4 ⊓ intCongruence 6 = intCongruence 12 := by
  unfold intCongruence
  rw [cyclic_congruence_inf]
  rfl

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_congruence_join. -/
theorem four_six_congruence_join :
    intCongruence 4 ⊔ intCongruence 6 = intCongruence 2 := by
  rw [integer_congruence_join]
  rfl

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_meet_setoid. -/
theorem four_six_meet_setoid :
    (intCongruence 4).val ⊓ (intCongruence 6).val = (intCongruence 12).val := by
  rw [← congruence_inf_val,four_six_congruence_meet]

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_join_setoid. -/
theorem four_six_join_setoid :
    (intCongruence 4).val ⊔ (intCongruence 6).val = (intCongruence 2).val := by
  rw [← congruence_sup_val,four_six_congruence_join]

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_actual_congruences_permute. -/
theorem four_six_actual_congruences_permute :
    SetoidPermutes (intCongruence 4).val (intCongruence 6).val :=
  additive_congruences_permute (ZMod 0) _ _ (intCongruence 4).property (intCongruence 6).property

/-- Math Workspace anchor: h-f18cbfeca17d4989 fourSixCompatibleStructure. -/
noncomputable def fourSixCompatibleStructure :
    additiveLanguage.Substructure (Quotient (intCongruence 4).val × Quotient (intCongruence 6).val) :=
  compatibleQuotientSubstructure (intCongruence 4).property (intCongruence 6).property

/-- Math Workspace anchor: h-f18cbfeca17d4989 fourSixCompatibleEquiv. -/
noncomputable def fourSixCompatibleEquiv :
    Quotient ((intCongruence 4).val ⊓ (intCongruence 6).val) ≃[additiveLanguage]
      fourSixCompatibleStructure :=
  compatibleQuotientEquiv (intCongruence 4).property (intCongruence 6).property
    four_six_actual_congruences_permute

/-- Math Workspace anchor: h-f18cbfeca17d4989 fourSixData. -/
def fourSixData (a b : ℤ) :
    Quotient (intCongruence 4).val × Quotient (intCongruence 6).val :=
  (Quotient.mk (intCongruence 4).val (a:ZMod 0),
    Quotient.mk (intCongruence 6).val (b:ZMod 0))

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_equiv_apply. -/
theorem four_six_equiv_apply (x : ℤ) :
    (fourSixCompatibleEquiv (Quotient.mk
      ((intCongruence 4).val ⊓ (intCongruence 6).val) (x:ZMod 0))).val = fourSixData x x := rfl

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_pair_compatible_iff. -/
theorem four_six_pair_compatible_iff (a b : ℤ) :
    fourSixData a b ∈ fourSixCompatibleStructure ↔ (2:ℤ) ∣ a-b := by
  change (Quotient.mk (intCongruence 4).val (a:ZMod 0),
    Quotient.mk (intCongruence 6).val (b:ZMod 0)) ∈
    compatibleQuotientSubstructure (intCongruence 4).property (intCongruence 6).property ↔ _
  rw [compatible_quotient_pair_iff,four_six_join_setoid,integer_congruence_rel]
  rfl

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_data_residue_values. -/
theorem four_six_data_residue_values (a b : ℤ) :
    (integerResidueQuotientEquiv 4 (fourSixData a b).1,
      integerResidueQuotientEquiv 6 (fourSixData a b).2) =
    ((a:ZMod 4),(b:ZMod 6)) := by
  change (integerResidueQuotientEquiv 4
      (Quotient.mk (intCongruence 4).val (a:ZMod 0)),
      integerResidueQuotientEquiv 6 (Quotient.mk (intCongruence 6).val (b:ZMod 0))) = _
  rw [integer_residue_equiv_apply,integer_residue_equiv_apply]

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_realization_iff. -/
theorem four_six_realization_iff (a b x : ℤ) :
    fourSixData x x = fourSixData a b ↔ (4:ℤ) ∣ x-a ∧ (6:ℤ) ∣ x-b := by
  constructor
  · intro h
    exact ⟨(integer_congruence_rel 4 x a).1 (Quotient.exact (congrArg Prod.fst h)),
      (integer_congruence_rel 6 x b).1 (Quotient.exact (congrArg Prod.snd h))⟩
  · rintro ⟨h4,h6⟩
    exact Prod.ext (Quotient.sound ((integer_congruence_rel 4 x a).2 h4))
      (Quotient.sound ((integer_congruence_rel 6 x b).2 h6))

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_same_pair_iff. -/
theorem four_six_same_pair_iff (x y : ℤ) :
    fourSixData x x = fourSixData y y ↔ (12:ℤ) ∣ x-y := by
  rw [four_six_realization_iff]
  omega

/-- Math Workspace anchor: h-f18cbfeca17d4989 first_residue_parameter_iff. -/
theorem first_residue_parameter_iff (a x : ℤ) :
    (4:ℤ) ∣ x-a ↔ ∃ t : ℤ, x=a+4*t := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,by omega⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,by omega⟩

/-- Math Workspace anchor: h-f18cbfeca17d4989 second_residue_parameter_iff. -/
theorem second_residue_parameter_iff (a b t : ℤ) (h : (2:ℤ) ∣ a-b) :
    (6:ℤ) ∣ a+4*t-b ↔ (3:ℤ) ∣ t-(b-a) := by omega

/-- Math Workspace anchor: h-f18cbfeca17d4989 fourSixLift. -/
def fourSixLift (a b : ℤ) : ℤ := a+4*(b-a)

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_compatible_lift. -/
theorem four_six_compatible_lift (a b : ℤ) (h : (2:ℤ) ∣ a-b) :
    fourSixData (fourSixLift a b) (fourSixLift a b) = fourSixData a b := by
  rw [four_six_realization_iff]
  unfold fourSixLift
  constructor <;> omega

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_all_compatible_representatives. -/
theorem four_six_all_compatible_representatives (a b x : ℤ) (h : (2:ℤ) ∣ a-b) :
    fourSixData x x = fourSixData a b ↔ ∃ k : ℤ, x=fourSixLift a b+12*k := by
  rw [← four_six_compatible_lift a b h,four_six_same_pair_iff]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,by omega⟩
  · rintro ⟨k,hk⟩
    exact ⟨k,by omega⟩

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_incompatible_no_lift. -/
theorem four_six_incompatible_no_lift (a b : ℤ) (h : ¬ (2:ℤ) ∣ a-b) :
    ¬ ∃ x : ℤ, fourSixData x x = fourSixData a b := by
  rintro ⟨x,hx⟩
  rw [four_six_realization_iff] at hx
  omega

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_nine_realizes. -/
theorem four_six_nine_realizes : fourSixData 9 9 = fourSixData 1 3 := by
  exact four_six_compatible_lift 1 3 (by norm_num)

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_nine_all_representatives. -/
theorem four_six_nine_all_representatives (x : ℤ) :
    fourSixData x x = fourSixData 1 3 ↔ ∃ k : ℤ, x=9+12*k :=
  four_six_all_compatible_representatives 1 3 x (by norm_num)

/-- Math Workspace anchor: h-f18cbfeca17d4989 four_six_natural_iso_nine. -/
theorem four_six_natural_iso_nine :
    (fourSixCompatibleEquiv (Quotient.mk
      ((intCongruence 4).val ⊓ (intCongruence 6).val) (9:ZMod 0))).val =
      fourSixData 1 3 := by
  rw [four_six_equiv_apply]
  exact four_six_nine_realizes

end MathLibrary.UniversalAlgebra.FourSixCompatibleQuotients
