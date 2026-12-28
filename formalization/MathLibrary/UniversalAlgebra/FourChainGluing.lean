import MathLibrary.UniversalAlgebra.FiniteChainCongruence

namespace MathLibrary.UniversalAlgebra.FourChainGluing

open FirstOrder CongruenceCounterexamples FiniteChainCongruence
attribute [local instance] latticeStructure

local notation "Con" => AlgebraCongruence (interpretedFinitaryOperations latticeLanguage (Fin 4))

/-- Math Workspace anchor: h-ebe64ab353aa4f7e four_chain_congruence_distributive. -/
theorem four_chain_congruence_distributive : CongruenceDistributive latticeLanguage (Fin 4) := by
  intro C D E
  apply (finiteChainCongruenceCuts (n:=3)).le_iff_le.mp
  rw [map_inf,map_sup,map_sup,map_sup,map_inf]
  exact le_sup_inf

/-- Math Workspace anchor: h-ebe64ab353aa4f7e alpha. -/
def alpha : Con := cutCongruence ({0,2} : Set (Fin 3))

/-- Math Workspace anchor: h-ebe64ab353aa4f7e beta. -/
def beta : Con := cutCongruence ({1} : Set (Fin 3))

/-- Math Workspace anchor: h-ebe64ab353aa4f7e gamma. -/
def gamma : Con := cutCongruence ({0,1} : Set (Fin 3))

/-- Math Workspace anchor: h-ebe64ab353aa4f7e alpha_rel. -/
theorem alpha_rel (x y : Fin 4) :
    alpha.val.r x y ↔ (x ≤ 1 ∧ y ≤ 1) ∨ (2 ≤ x ∧ 2 ≤ y) := by
  unfold alpha
  rw [cut_congruence_rel]
  fin_cases x <;> fin_cases y <;>
    simp [Fin.forall_fin_succ,cutMap,Set.mem_insert_iff,Set.mem_singleton_iff]

/-- Math Workspace anchor: h-ebe64ab353aa4f7e beta_rel. -/
theorem beta_rel (x y : Fin 4) :
    beta.val.r x y ↔ x = y ∨ (1 ≤ x ∧ x ≤ 2 ∧ 1 ≤ y ∧ y ≤ 2) := by
  unfold beta
  rw [cut_congruence_rel]
  fin_cases x <;> fin_cases y <;>
    simp [Fin.forall_fin_succ,cutMap,Set.mem_singleton_iff]

/-- Math Workspace anchor: h-ebe64ab353aa4f7e gamma_rel. -/
theorem gamma_rel (x y : Fin 4) :
    gamma.val.r x y ↔ (x ≤ 2 ∧ y ≤ 2) ∨ (x = 3 ∧ y = 3) := by
  unfold gamma
  rw [cut_congruence_rel]
  fin_cases x <;> fin_cases y <;>
    simp [Fin.forall_fin_succ,cutMap,Set.mem_insert_iff,Set.mem_singleton_iff]

/-- Math Workspace anchor: h-ebe64ab353aa4f7e alpha_sup_beta. -/
theorem alpha_sup_beta : alpha ⊔ beta = ⊤ := by
  apply (finiteChainCongruenceCuts (n:=3)).injective
  rw [map_sup, map_top]
  change mergedCuts alpha ∪ mergedCuts beta = Set.univ
  rw [alpha,beta,merged_cuts_cut_congruence,merged_cuts_cut_congruence]
  ext j
  fin_cases j <;> simp

/-- Math Workspace anchor: h-ebe64ab353aa4f7e alpha_sup_gamma. -/
theorem alpha_sup_gamma : alpha ⊔ gamma = ⊤ := by
  apply (finiteChainCongruenceCuts (n:=3)).injective
  rw [map_sup, map_top]
  change mergedCuts alpha ∪ mergedCuts gamma = Set.univ
  rw [alpha,gamma,merged_cuts_cut_congruence,merged_cuts_cut_congruence]
  ext j
  fin_cases j <;> simp

/-- Math Workspace anchor: h-ebe64ab353aa4f7e beta_sup_gamma. -/
theorem beta_sup_gamma : beta ⊔ gamma = gamma := by
  apply (finiteChainCongruenceCuts (n:=3)).injective
  rw [map_sup]
  change mergedCuts beta ∪ mergedCuts gamma = mergedCuts gamma
  rw [beta,gamma,merged_cuts_cut_congruence,merged_cuts_cut_congruence]
  ext j
  fin_cases j <;> simp

/-- Math Workspace anchor: h-ebe64ab353aa4f7e chainCongruences. -/
def chainCongruences : Fin 3 → Con := ![alpha,beta,gamma]

/-- Math Workspace anchor: h-ebe64ab353aa4f7e chainRepresentatives. -/
def chainRepresentatives : Fin 3 → Fin 4 := ![2,0,0]

/-- Math Workspace anchor: h-ebe64ab353aa4f7e four_chain_pairwise_compatible. -/
theorem four_chain_pairwise_compatible :
    RepresentativeCompatibility chainCongruences chainRepresentatives := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact (alpha ⊔ alpha).val.refl' 2
  · change (alpha ⊔ beta).val.r 2 0
    rw [alpha_sup_beta]
    exact congruence_top_rel _ _
  · change (alpha ⊔ gamma).val.r 2 0
    rw [alpha_sup_gamma]
    exact congruence_top_rel _ _
  · change (beta ⊔ alpha).val.r 0 2
    rw [sup_comm,alpha_sup_beta]
    exact congruence_top_rel _ _
  · exact (beta ⊔ beta).val.refl' 0
  · exact (beta ⊔ gamma).val.refl' 0
  · change (gamma ⊔ alpha).val.r 0 2
    rw [sup_comm,alpha_sup_gamma]
    exact congruence_top_rel _ _
  · exact (gamma ⊔ beta).val.refl' 0
  · exact (gamma ⊔ gamma).val.refl' 0

/-- Math Workspace anchor: h-ebe64ab353aa4f7e four_chain_no_common_representative. -/
theorem four_chain_no_common_representative :
    ¬ ∃ x : Fin 4, ∀ i, (chainCongruences i).val.r x (chainRepresentatives i) := by
  rintro ⟨x,hx⟩
  have ha := hx (0 : Fin 3)
  have hb := hx (1 : Fin 3)
  change alpha.val.r x 2 at ha
  change beta.val.r x 0 at hb
  rw [alpha_rel] at ha
  rw [beta_rel] at hb
  fin_cases x <;> simp_all

/-- Math Workspace anchor: h-ebe64ab353aa4f7e chainQuotientData. -/
def chainQuotientData : ∀ i : Fin 3, Quotient (chainCongruences i).val :=
  fun i => Quotient.mk _ (chainRepresentatives i)

/-- Math Workspace anchor: h-ebe64ab353aa4f7e four_chain_quotient_data_compatible. -/
theorem four_chain_quotient_data_compatible :
    chainQuotientData ∈ compatibleCongruenceSubstructure chainCongruences :=
  (compatible_congruence_tuple_iff chainCongruences chainRepresentatives).2
    four_chain_pairwise_compatible

/-- Math Workspace anchor: h-ebe64ab353aa4f7e four_chain_quotient_data_not_glued. -/
theorem four_chain_quotient_data_not_glued :
    ¬ ∃ x : Fin 4, ∀ i, Quotient.mk (chainCongruences i).val x = chainQuotientData i := by
  rintro ⟨x,hx⟩
  apply four_chain_no_common_representative
  exact ⟨x,fun i => Quotient.exact (hx i)⟩

/-- Math Workspace anchor: h-ebe64ab353aa4f7e four_chain_no_quotient_gluing. -/
theorem four_chain_no_quotient_gluing : ¬ QuotientGluing latticeLanguage (Fin 4) 3 := by
  intro h
  exact four_chain_quotient_data_not_glued
    (h chainCongruences chainQuotientData four_chain_quotient_data_compatible)

/-- Math Workspace anchor: h-ebe64ab353aa4f7e four_chain_not_congruence_permutable. -/
theorem four_chain_not_congruence_permutable :
    ¬ PairwiseLanguageCongruencePermutes latticeLanguage (Fin 4) := by
  intro h
  exact four_chain_no_quotient_gluing
    ((three_quotient_gluing_criterion (L:=latticeLanguage) (A:=Fin 4)).2
      ⟨h,four_chain_congruence_distributive⟩)

end MathLibrary.UniversalAlgebra.FourChainGluing
