import MathLibrary.InformationTheory.FiniteEntropyTables

/-! Attaining the first marginal entropy and a strictly larger observed entropy. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal

noncomputable section

variable {α β : Type*}

/-- The mutual information reaches the first marginal entropy exactly when the first label
can be recovered as a function of the second with probability one. -/
theorem mutualInformation_eq_fst_entropy_iff_recoverable [Fintype α] [Fintype β] (p : PMF (α × β)) :
    mutualInformation p = entropy (p.map Prod.fst) ↔ ∃ f : β → α,
      p.toOuterMeasure {ab | ab.1 = f ab.2} = 1 := by
  have graph (f : β → α) : (p.map Prod.swap).toOuterMeasure {ba | ba.2 = f ba.1} =
      p.toOuterMeasure {ab | ab.1 = f ab.2} := PMF.toOuterMeasure_map_apply _ _ _
  rw [(mutualInformation_conditional_entropy p).1]
  constructor
  · intro h
    have hzero : conditionalEntropy (p.map Prod.swap) = 0 := by linarith only [h]
    obtain ⟨f, hf⟩ := (conditionalEntropy_eq_zero_iff_function _).mp hzero
    exact ⟨f, (graph f) ▸ hf⟩
  · rintro ⟨f, hf⟩
    have he : conditionalEntropy (p.map Prod.swap) = 0 :=
      (conditionalEntropy_eq_zero_iff_function _).mpr ⟨f, (graph f).symm ▸ hf⟩
    rw [he, sub_zero]

/-- The joint law of the first of two independent fair bits and the complete pair. -/
def completeFairRecord : PMF (Bool × (Bool × Bool)) :=
  (productLaw fairCoin fairCoin).map fun z => (z.1, z)

/-- One observed pair recovers its first bit but has more entropy: one bit of mutual information,
one bit for the first marginal and two bits for the observed marginal. -/
theorem completeFairRecord_information :
    mutualInformation completeFairRecord = 1 ∧ entropy (completeFairRecord.map Prod.fst) = 1 ∧
      entropy (completeFairRecord.map Prod.snd) = 2 ∧
      mutualInformation completeFairRecord < entropy (completeFairRecord.map Prod.snd) := by
  have hf : completeFairRecord.map Prod.fst = fairCoin := by
    rw [completeFairRecord, PMF.map_comp]
    exact productLaw_fst _ _
  have hs : completeFairRecord.map Prod.snd = productLaw fairCoin fairCoin := by
    rw [completeFairRecord, PMF.map_comp]
    exact PMF.map_id _
  have graph : completeFairRecord.toOuterMeasure {ab | ab.1 = ab.2.1} = 1 := by
    apply (completeFairRecord.toOuterMeasure_apply_eq_one_iff _).mpr
    rw [completeFairRecord, PMF.support_map]
    rintro _ ⟨z, _, rfl⟩
    rfl
  have hX : entropy (completeFairRecord.map Prod.fst) = 1 := by rw [hf, fairCoin_entropy]
  have hY : entropy (completeFairRecord.map Prod.snd) = 2 := by
    rw [hs, entropy_productLaw, fairCoin_entropy]
    norm_num
  have hI := (mutualInformation_eq_fst_entropy_iff_recoverable _).mpr ⟨Prod.fst, graph⟩
  refine ⟨hI.trans hX, hX, hY, ?_⟩
  rw [hI, hX, hY]
  norm_num

end

end MathLibrary.InformationTheory
