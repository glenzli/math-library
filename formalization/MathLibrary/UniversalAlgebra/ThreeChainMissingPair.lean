import MathLibrary.UniversalAlgebra.CongruenceCounterexamples

namespace MathLibrary.UniversalAlgebra.ThreeChainMissingPair

open FirstOrder CongruenceCounterexamples
attribute [local instance] latticeStructure languageQuotientStructure algebraProductStructure

local notation "ChainCon" => AlgebraCongruence
  (interpretedFinitaryOperations latticeLanguage (Fin 3))

/-- Math Workspace anchor: h-08faeee4d61eca29 lowerBlockCongruence. -/
noncomputable def lowerBlockCongruence : ChainCon := chainCutCongruence 2

/-- Math Workspace anchor: h-08faeee4d61eca29 upperBlockCongruence. -/
noncomputable def upperBlockCongruence : ChainCon := chainCutCongruence 1

/-- Math Workspace anchor: h-08faeee4d61eca29 lower_block_congruence_rel. -/
theorem lower_block_congruence_rel (x y : Fin 3) :
    lowerBlockCongruence.val.r x y ↔ (x=2 ↔ y=2) := by
  change chainThreshold 2 x = chainThreshold 2 y ↔ _
  fin_cases x <;> fin_cases y <;> decide

/-- Math Workspace anchor: h-08faeee4d61eca29 upper_block_congruence_rel. -/
theorem upper_block_congruence_rel (x y : Fin 3) :
    upperBlockCongruence.val.r x y ↔ (x=0 ↔ y=0) := by
  change chainThreshold 1 x = chainThreshold 1 y ↔ _
  fin_cases x <;> fin_cases y <;> decide

/-- Math Workspace anchor: h-08faeee4d61eca29 lower_block_relation_01. -/
theorem lower_block_relation_01 : lowerBlockCongruence.val.r 0 1 :=
  (lower_block_congruence_rel 0 1).2 (by decide)

/-- Math Workspace anchor: h-08faeee4d61eca29 upper_block_relation_12. -/
theorem upper_block_relation_12 : upperBlockCongruence.val.r 1 2 :=
  (upper_block_congruence_rel 1 2).2 (by decide)

/-- Math Workspace anchor: h-08faeee4d61eca29 three_chain_partition_meet. -/
theorem three_chain_partition_meet :
    lowerBlockCongruence ⊓ upperBlockCongruence = ⊥ := by
  apply le_antisymm _ bot_le
  apply (AlgebraCongruence.le_iff _).2
  intro x y h
  rw [congruence_inf_val] at h
  rw [AlgebraCongruence.bot_rel_iff]
  have h' : ∀ x y : Fin 3, (x=2 ↔ y=2) → (x=0 ↔ y=0) → x=y := by decide
  exact h' x y ((lower_block_congruence_rel x y).1 h.1)
    ((upper_block_congruence_rel x y).1 h.2)

/-- Math Workspace anchor: h-08faeee4d61eca29 three_chain_partition_join. -/
theorem three_chain_partition_join :
    lowerBlockCongruence ⊔ upperBlockCongruence = ⊤ := by
  apply le_antisymm le_top
  apply (AlgebraCongruence.le_iff _).2
  intro x y _
  let C := lowerBlockCongruence ⊔ upperBlockCongruence
  have h01 : C.val.r 0 1 :=
    (AlgebraCongruence.le_iff _).1 le_sup_left 0 1 lower_block_relation_01
  have h12 : C.val.r 1 2 :=
    (AlgebraCongruence.le_iff _).1 le_sup_right 1 2 upper_block_relation_12
  have h02 := C.val.trans' h01 h12
  change C.val.r x y
  fin_cases x <;> fin_cases y
  · exact C.val.refl' _
  · exact h01
  · exact h02
  · exact C.val.symm' h01
  · exact C.val.refl' _
  · exact h12
  · exact C.val.symm' h02
  · exact C.val.symm' h12
  · exact C.val.refl' _

/-- Math Workspace anchor: h-08faeee4d61eca29 lower_upper_comp_zero_two. -/
theorem lower_upper_comp_zero_two :
    Relation.Comp lowerBlockCongruence.val.r upperBlockCongruence.val.r 0 2 :=
  ⟨1,lower_block_relation_01,upper_block_relation_12⟩

/-- Math Workspace anchor: h-08faeee4d61eca29 upper_lower_comp_zero_two_fails. -/
theorem upper_lower_comp_zero_two_fails :
    ¬ Relation.Comp upperBlockCongruence.val.r lowerBlockCongruence.val.r 0 2 := by
  rintro ⟨x,hx,hy⟩
  have h0 := ((upper_block_congruence_rel 0 x).1 hx).1 rfl
  have h2 := ((lower_block_congruence_rel x 2).1 hy).2 rfl
  exact (by decide : (0:Fin 3) ≠ 2) (h0.symm.trans h2)

/-- Math Workspace anchor: h-08faeee4d61eca29 lower_upper_comp_two_zero_fails. -/
theorem lower_upper_comp_two_zero_fails :
    ¬ Relation.Comp lowerBlockCongruence.val.r upperBlockCongruence.val.r 2 0 := by
  rintro ⟨x,hx,hy⟩
  exact upper_lower_comp_zero_two_fails
    ⟨x,upperBlockCongruence.val.symm' hy,lowerBlockCongruence.val.symm' hx⟩

/-- Math Workspace anchor: h-08faeee4d61eca29 partitions_not_permutable. -/
theorem partitions_not_permutable :
    ¬ SetoidPermutes lowerBlockCongruence.val upperBlockCongruence.val := by
  intro h
  exact upper_lower_comp_zero_two_fails (h ▸ lower_upper_comp_zero_two)

/-- Math Workspace anchor: h-08faeee4d61eca29 threeChainCompatiblePairs. -/
noncomputable def threeChainCompatiblePairs :
    latticeLanguage.Substructure
      (Quotient lowerBlockCongruence.val × Quotient upperBlockCongruence.val) :=
  compatibleQuotientSubstructure lowerBlockCongruence.property upperBlockCongruence.property

/-- Math Workspace anchor: h-08faeee4d61eca29 three_chain_every_pair_compatible. -/
theorem three_chain_every_pair_compatible
    (a : Quotient lowerBlockCongruence.val) (b : Quotient upperBlockCongruence.val) :
    (a,b) ∈ threeChainCompatiblePairs := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  apply (compatible_quotient_pair_iff lowerBlockCongruence.property
    upperBlockCongruence.property x y).2
  rw [← congruence_sup_val,three_chain_partition_join]
  exact congruence_top_rel _ _

/-- Math Workspace anchor: h-08faeee4d61eca29 missingPair. -/
noncomputable def missingPair : threeChainCompatiblePairs :=
  ⟨(Quotient.mk lowerBlockCongruence.val 2,Quotient.mk upperBlockCongruence.val 0),
    three_chain_every_pair_compatible _ _⟩

/-- Math Workspace anchor: h-08faeee4d61eca29 missing_pair_no_common_representative. -/
theorem missing_pair_no_common_representative (x : Fin 3) :
    (Quotient.mk lowerBlockCongruence.val x,Quotient.mk upperBlockCongruence.val x) ≠
      missingPair.val := by
  intro h
  have h1 : lowerBlockCongruence.val.r x 2 := Quotient.exact (congrArg Prod.fst h)
  have h2 : upperBlockCongruence.val.r x 0 := Quotient.exact (congrArg Prod.snd h)
  exact lower_upper_comp_two_zero_fails ⟨x,lowerBlockCongruence.val.symm' h1,h2⟩

/-- Math Workspace anchor: h-08faeee4d61eca29 threeChainNaturalHom. -/
noncomputable def threeChainNaturalHom :
    Quotient (lowerBlockCongruence.val ⊓ upperBlockCongruence.val) →[latticeLanguage]
      threeChainCompatiblePairs :=
  compatibleQuotientHom lowerBlockCongruence.property upperBlockCongruence.property

/-- Math Workspace anchor: h-08faeee4d61eca29 three_chain_natural_hom_injective. -/
theorem three_chain_natural_hom_injective :
    Function.Injective threeChainNaturalHom :=
  compatible_quotient_map_injective lowerBlockCongruence.property upperBlockCongruence.property

/-- Math Workspace anchor: h-08faeee4d61eca29 missing_pair_not_in_natural_range. -/
theorem missing_pair_not_in_natural_range :
    missingPair ∉ Set.range threeChainNaturalHom := by
  rintro ⟨q,hq⟩
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  have h := congrArg Subtype.val hq
  change (Quotient.mk lowerBlockCongruence.val x,
    Quotient.mk upperBlockCongruence.val x) = missingPair.val at h
  exact missing_pair_no_common_representative x h

/-- Math Workspace anchor: h-08faeee4d61eca29 three_chain_natural_hom_not_surjective. -/
theorem three_chain_natural_hom_not_surjective :
    ¬ Function.Surjective threeChainNaturalHom := by
  intro h
  exact missing_pair_not_in_natural_range (h missingPair)

end MathLibrary.UniversalAlgebra.ThreeChainMissingPair
