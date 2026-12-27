import MathLibrary.UniversalAlgebra.SubdirectIrreducible
import MathLibrary.UniversalAlgebra.QuotientCongruenceCorrespondence
import Mathlib.Order.Zorn

namespace MathLibrary.UniversalAlgebra
open FirstOrder
universe u v w
variable {L : Language.{u,v}} {A : Type w} [L.Structure A]
attribute [local instance] languageQuotientStructure
local notation "Con(" M ")" => AlgebraCongruence (interpretedFinitaryOperations L M)

/-- Math Workspace anchor: h-5853244608c2a68e MaximalSeparatingCongruence. -/
def MaximalSeparatingCongruence (a b : A) (C : Con(A)) : Prop :=
  ¬ C.val.r a b ∧ ∀ D : Con(A), C < D → D.val.r a b

/-- Math Workspace anchor: h-5853244608c2a68e exists_maximal_separating_congruence. -/
theorem exists_maximal_separating_congruence {a b : A} (hne : a ≠ b) :
    ∃ C : Con(A), MaximalSeparatingCongruence a b C := by
  classical
  let s : Set (Con(A)) := {C | ¬ C.val.r a b}
  have hbot : (⊥ : Con(A)) ∈ s := fun h => hne ((AlgebraCongruence.bot_rel_iff _ a b).1 h)
  obtain ⟨C,hC⟩ := zorn_le₀ s (by
    intro c hcs hc
    by_cases hnc : c.Nonempty
    · refine ⟨sSup c,?_,fun D hD => le_sSup hD⟩
      intro h
      obtain ⟨D,hD,hr⟩ := (AlgebraCongruence.directed_sSup_rel_iff _ c hnc hc.directedOn a b).1 h
      exact hcs hD hr
    · exact ⟨⊥,hbot,fun D hD => False.elim (hnc ⟨D,hD⟩)⟩)
  refine ⟨C,hC.prop,?_⟩
  intro D hCD
  by_contra hn
  exact hCD.not_ge (hC.le_of_ge hn hCD.le)

/-- Math Workspace anchor: h-5853244608c2a68e separating_quotient_nontrivial. -/
theorem separating_quotient_nontrivial {a b : A} {C : Con(A)}
    (hC : MaximalSeparatingCongruence a b C) :
    Nontrivial (Quotient C.val) :=
  ⟨⟨Quotient.mk C.val a,Quotient.mk C.val b,fun h => hC.1 (Quotient.exact h)⟩⟩

/-- Math Workspace anchor: h-5853244608c2a68e nonzero_quotient_congruences_identify_separated_pair. -/
theorem nonzero_quotient_congruences_identify_separated_pair {a b : A} {C : Con(A)}
    (hC : MaximalSeparatingCongruence a b C) (D : Con(Quotient C.val)) (hD : ⊥ < D) :
    D.val.r (Quotient.mk C.val a) (Quotient.mk C.val b) := by
  let e := quotientCongruenceCorrespondence (L:=L) C.property
  have hlt := e.strictMono hD
  have hb : (e ⊥).val = C := Subtype.ext (quotient_congruence_correspondence_bottom C.property)
  change (e ⊥).val < (e D).val at hlt
  rw [hb] at hlt
  exact (quotient_congruence_ascend_rel C.property D a b).1 (hC.2 _ hlt)

/-- Math Workspace anchor: h-5853244608c2a68e maximal_separating_quotient_subdirectly_irreducible. -/
theorem maximal_separating_quotient_subdirectly_irreducible (hL : L.IsAlgebraic)
    {a b : A} {C : Con(A)} (hC : MaximalSeparatingCongruence a b C) :
    IsLanguageSubdirectlyIrreducible L (Quotient C.val) := by
  letI := separating_quotient_nontrivial hC
  apply subdirect_irreducible_from_nonzero_inf hL
  apply bot_lt_iff_ne_bot.2
  intro heq
  have hrel : (sInf (NonzeroLanguageCongruences L (Quotient C.val))).val.r
      (Quotient.mk C.val a) (Quotient.mk C.val b) := by
    apply (AlgebraCongruence.sInf_rel_iff _ _ _ _).2
    intro D hD
    exact nonzero_quotient_congruences_identify_separated_pair hC D hD
  rw [heq] at hrel
  exact hC.1 (Quotient.exact ((AlgebraCongruence.bot_rel_iff _ _ _).1 hrel))

/-- Math Workspace anchor: h-5853244608c2a68e exists_subdirectly_irreducible_separating_quotient. -/
theorem exists_subdirectly_irreducible_separating_quotient (hL : L.IsAlgebraic)
    {a b : A} (hne : a ≠ b) :
    ∃ C : Con(A), Quotient.mk C.val a ≠ Quotient.mk C.val b ∧
      IsLanguageSubdirectlyIrreducible L (Quotient C.val) := by
  obtain ⟨C,hC⟩ := exists_maximal_separating_congruence (L:=L) hne
  exact ⟨C,fun h => hC.1 (Quotient.exact h),
    maximal_separating_quotient_subdirectly_irreducible hL hC⟩

end MathLibrary.UniversalAlgebra
