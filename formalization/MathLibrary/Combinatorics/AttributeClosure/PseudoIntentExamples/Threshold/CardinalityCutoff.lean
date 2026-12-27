import MathLibrary.Combinatorics.AttributeClosure.PseudoIntents.MinimumBasis.RuleCount

/-! # Threshold closure and its minimum implication basis -/

namespace MathLibrary.Combinatorics.AttributeClosure.PseudoIntentExamples.Threshold

open Forward PseudoIntents

variable {α : Type*} [Fintype α]

/-- Sets below the threshold stay unchanged, and all other sets close to the universe. -/
def thresholdClosure (k : ℕ) : ClosureOperator (Finset α) where
  toFun A := if k ≤ A.card then Finset.univ else A
  monotone' := by
    intro A B includes
    by_cases largeA : k ≤ A.card
    · have largeB := largeA.trans (Finset.card_le_card includes)
      simp [largeA, largeB]
    · by_cases largeB : k ≤ B.card
      · simp [largeA, largeB]
      · simpa only [if_neg largeA, if_neg largeB] using includes
  le_closure' A := by
    by_cases large : k ≤ A.card <;> simp [large]
  idempotent' A := by
    by_cases large : k ≤ A.card <;> simp [large]

theorem thresholdClosure_apply (k : ℕ) (A : Finset α) :
    thresholdClosure k A = if k ≤ A.card then Finset.univ else A := rfl

private theorem layer_is_pseudoIntent (k : ℕ) (belowTotal : k < Fintype.card α)
    {P : Finset α} (cardP : P.card = k) : IsPseudoIntent (thresholdClosure k) P := by
  have nonfull : P ≠ Finset.univ := fun equal =>
    belowTotal.ne (cardP.symm.trans ((Finset.card_eq_iff_eq_univ P).mpr equal))
  refine (isPseudoIntent_iff _ _).mpr ⟨?_, ?_⟩
  · simpa [thresholdClosure_apply, cardP] using nonfull
  · intro Q strict pseudoQ
    have smallQ := (Finset.card_lt_card strict).trans_eq cardP
    exact (((isPseudoIntent_iff _ _).mp pseudoQ).1
      (by rw [thresholdClosure_apply, if_neg (Nat.not_le_of_lt smallQ)])).elim

/-- For a threshold below the total number of attributes, precisely the threshold layer is pseudo-intent. -/
theorem pseudoIntent_iff_card (k : ℕ) (belowTotal : k < Fintype.card α) (P : Finset α) :
    IsPseudoIntent (thresholdClosure k) P ↔ P.card = k := by
  refine ⟨?_, layer_is_pseudoIntent k belowTotal⟩
  intro pseudo
  obtain ⟨notFixed, condition⟩ := (isPseudoIntent_iff _ _).mp pseudo
  have large : k ≤ P.card := by
    by_contra small
    exact notFixed (by rw [thresholdClosure_apply, if_neg small])
  apply le_antisymm _ large
  refine le_of_not_gt (fun tooLarge => ?_)
  obtain ⟨Q, inside, cardQ⟩ := Finset.exists_subset_card_eq large
  have strict : Q ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨inside, fun equal =>
    (ne_of_lt tooLarge) (cardQ.symm.trans (congrArg Finset.card equal))⟩
  have fullP := condition Q strict (layer_is_pseudoIntent k belowTotal cardQ)
  have closedQ : thresholdClosure k Q = Finset.univ := by simp [thresholdClosure_apply, cardQ]
  rw [closedQ] at fullP
  have equal : P = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ P) fullP
  exact notFixed (by rw [thresholdClosure_apply, if_pos large, equal])

theorem pseudoIntentFamily_card (k : ℕ) (belowTotal : k < Fintype.card α) :
    (pseudoIntentFamily (α := α) (thresholdClosure k)).card = Nat.choose (Fintype.card α) k := by
  have family : pseudoIntentFamily (thresholdClosure (α := α) k) = Finset.univ.powersetCard k := by
    ext S
    rw [mem_pseudoIntentFamily, pseudoIntent_iff_card k belowTotal, Finset.mem_powersetCard]
    exact ⟨fun count => ⟨Finset.subset_univ S, count⟩, fun h => h.2⟩
  rw [family, Finset.card_powersetCard, Finset.card_univ]

variable [DecidableEq α]

/-- Use each size-`k` premise with the remaining attributes as conclusion. -/
def thresholdRules (k : ℕ) : Finset (Rule α) :=
  ((Finset.univ : Finset α).powersetCard k).image (fun P => ⟨P, Finset.univ \ P⟩)

theorem thresholdRules_card (k : ℕ) :
    (thresholdRules (α := α) k).card = Nat.choose (Fintype.card α) k := by
  rw [thresholdRules, Finset.card_image_of_injective _ (fun _ _ same => congrArg Rule.premise same),
    Finset.card_powersetCard, Finset.card_univ]

/-- Actual finite saturation with the size-`k` implications gives the threshold closure. -/
theorem thresholdRules_forward (k : ℕ) (A : Finset α) :
    saturate (thresholdRules k) A = thresholdClosure k A := by
  rw [thresholdClosure_apply]
  by_cases large : k ≤ A.card
  · rw [if_pos large]
    obtain ⟨P, inside, count⟩ := Finset.exists_subset_card_eq large
    have present : (⟨P, Finset.univ \ P⟩ : Rule α) ∈ thresholdRules k :=
      Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ P, count⟩, rfl⟩
    have containP := inside.trans (subset_saturate (thresholdRules k) A)
    have containRest := saturate_model (thresholdRules k) A _ present containP
    refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
    intro x member
    by_cases inP : x ∈ P
    · exact containP inP
    · exact containRest (Finset.mem_sdiff.mpr ⟨member, inP⟩)
  · rw [if_neg large]
    apply (saturate_eq_iff_model _ _).mpr
    intro rule member inside
    obtain ⟨P, source, rfl⟩ := Finset.mem_image.mp member
    have count := (Finset.mem_powersetCard.mp source).2
    exact (large (count ▸ Finset.card_le_card inside)).elim

/-- The displayed basis attains the lower bound among all equivalent finite rule systems. -/
theorem thresholdRules_minimum (k : ℕ) (belowTotal : k < Fintype.card α)
    (rules : Finset (Rule α)) (same : ∀ A, saturate rules A = thresholdClosure k A) :
    (thresholdRules (α := α) k).card ≤ rules.card := by
  rw [thresholdRules_card, ← pseudoIntentFamily_card k belowTotal]
  exact pseudoIntent_count_le _ _ same

end MathLibrary.Combinatorics.AttributeClosure.PseudoIntentExamples.Threshold
