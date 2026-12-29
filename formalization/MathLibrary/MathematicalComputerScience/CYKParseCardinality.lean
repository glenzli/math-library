import MathLibrary.MathematicalComputerScience.CYKTreeDecomposition
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma

/-! The finite cardinality of the real ordered parses and its CYK recurrence. -/

set_option autoImplicit false

open scoped BigOperators

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

noncomputable def parseCount (g : ContextFreeGrammar T) (a : g.NT) (word : List T) : ℕ :=
  Nat.card (CompleteParses g a word)

private theorem card_lifted_rule (p : Prop) [Decidable p] :
    Nat.card (PLift p) = if p then 1 else 0 := by
  by_cases present : p
  · rw [if_pos present]
    exact Nat.card_of_subsingleton ⟨present⟩
  · letI : IsEmpty (PLift p) := ⟨fun h => present h.down⟩
    simp [present]

section
variable [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T]

omit [Fintype g.NT] in
theorem cnf_parse_count_empty (normal : InChomskyNormalForm g) (a : g.NT) :
    parseCount g a [] = if emptyProduction g a ∈ g.rules then 1 else 0 := by
  rw [parseCount,Nat.card_congr (emptyParseEquiv normal a),card_lifted_rule]

omit [Fintype g.NT] in
theorem cnf_parse_count_singleton (normal : InChomskyNormalForm g) (a : g.NT) (letter : T) :
    parseCount g a [letter] = if lexicalProduction g a letter ∈ g.rules then 1 else 0 := by
  rw [parseCount,Nat.card_congr (singletonParseEquiv normal a letter),card_lifted_rule]

/-- Math Workspace anchor: h-ee4dce619dd27252 (finite_cnf_parses). -/
theorem finite_cnf_parses (normal : InChomskyNormalForm g) (a : g.NT) (word : List T) :
    Finite (CompleteParses g a word) := by
  have byLength (size : ℕ) : ∀ (a : g.NT) (w : List T), w.length = size → Finite (CompleteParses g a w) := by
    induction size using Nat.strong_induction_on with
    | h size smaller =>
      intro a w measure
      cases w with
      | nil => exact Finite.of_equiv _ (emptyParseEquiv normal a).symm
      | cons x rest =>
        cases rest with
        | nil => exact Finite.of_equiv _ (singletonParseEquiv normal a x).symm
        | cons y tail =>
          let w := x :: y :: tail
          have wSize : w.length = size := measure
          have long : 2 ≤ w.length := by simp [w]
          letI fibers : ∀ (pair : {bc // bc ∈ binaryChoices g a}) (cut : {k // k ∈ cykCutSet w.length}),
              Finite (CompleteParses g pair.val.1 (w.take cut.val) × CompleteParses g pair.val.2 (w.drop cut.val)) := by
            intro pair cut
            have bounds := mem_cykCutSet.mp cut.property
            have leftLess : (w.take cut.val).length < size := by rw [List.length_take,← wSize]; omega
            have rightLess : (w.drop cut.val).length < size := by rw [List.length_drop,← wSize]; omega
            letI := smaller _ leftLess pair.val.1 _ rfl
            letI := smaller _ rightLess pair.val.2 _ rfl
            infer_instance
          letI rows : ∀ pair : {bc // bc ∈ binaryChoices g a}, Finite
              (Σ cut : {k // k ∈ cykCutSet w.length},
                CompleteParses g pair.val.1 (w.take cut.val) × CompleteParses g pair.val.2 (w.drop cut.val)) :=
            fun _ => inferInstance
          exact Finite.of_equiv (ParseSplitPieces a w) (cnfParseSplitEquiv normal a w long).symm
  exact byLength word.length a word rfl

/-- Math Workspace anchor: h-ee4dce619dd27252 (cnf_parse_count_split). -/
theorem cnf_parse_count_split (normal : InChomskyNormalForm g) (a : g.NT) (word : List T)
    (long : 2 ≤ word.length) :
    parseCount g a word =
      ∑ pair ∈ binaryChoices g a, ∑ cut ∈ cykCutSet word.length,
        parseCount g pair.1 (word.take cut) * parseCount g pair.2 (word.drop cut) := by
  letI fibers : ∀ (pair : {bc // bc ∈ binaryChoices g a}) (cut : {k // k ∈ cykCutSet word.length}),
      Finite (CompleteParses g pair.val.1 (word.take cut.val) × CompleteParses g pair.val.2 (word.drop cut.val)) := by
    intro pair cut
    letI := finite_cnf_parses normal pair.val.1 (word.take cut.val)
    letI := finite_cnf_parses normal pair.val.2 (word.drop cut.val)
    infer_instance
  letI rows : ∀ pair : {bc // bc ∈ binaryChoices g a}, Finite
      (Σ cut : {k // k ∈ cykCutSet word.length},
        CompleteParses g pair.val.1 (word.take cut.val) × CompleteParses g pair.val.2 (word.drop cut.val)) :=
    fun _ => inferInstance
  calc
    _ = Nat.card (ParseSplitPieces a word) := Nat.card_congr (cnfParseSplitEquiv normal a word long)
    _ = ∑ pair : {bc // bc ∈ binaryChoices g a}, ∑ cut : {k // k ∈ cykCutSet word.length},
        parseCount g pair.val.1 (word.take cut.val) * parseCount g pair.val.2 (word.drop cut.val) := by
      simp only [ParseSplitPieces,Nat.card_sigma,Nat.card_prod,parseCount]
    _ = _ := by
      rw [Finset.sum_subtype (binaryChoices g a) (fun _ => Iff.rfl)]
      apply Finset.sum_congr rfl
      intro pair _
      rw [Finset.sum_subtype (cykCutSet word.length) (fun _ => Iff.rfl)]

end
end MathLibrary.MathematicalComputerScience.ContextFree
