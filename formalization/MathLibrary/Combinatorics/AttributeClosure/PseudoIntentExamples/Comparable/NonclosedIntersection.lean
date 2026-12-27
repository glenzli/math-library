import MathLibrary.Combinatorics.AttributeClosure.PseudoIntents.CanonicalBasis.Definitions

/-!
# Comparable pseudo-intents with a nonclosed intersection

The positions `0, 1, 2, 3` denote `a, b, c, d`. The two rules are applied
by the actual forward closure; pseudo-intents use the recursive definition.
-/

namespace MathLibrary.Combinatorics.AttributeClosure.PseudoIntentExamples.Comparable

open PseudoIntents

/-- The rules `a ⇒ b` and `{a,b,c} ⇒ d`. -/
def rules : Finset (Forward.Rule (Fin 4)) := {⟨{0}, {1}⟩, ⟨{0, 1, 2}, {3}⟩}

def ruleClosure : ClosureOperator (Finset (Fin 4)) := Forward.closureOperator rules

def singletonA : Finset (Fin 4) := {0}
def ac : Finset (Fin 4) := {0, 2}
def abc : Finset (Fin 4) := {0, 1, 2}

theorem empty_closed : ruleClosure ∅ = ∅ := by decide

theorem singleton_closure : ruleClosure singletonA = {0, 1} := by decide

theorem abc_closure : ruleClosure abc = {0, 1, 2, 3} := by decide

theorem singleton_isPseudoIntent : IsPseudoIntent ruleClosure singletonA := by
  apply (isPseudoIntent_iff ruleClosure singletonA).mpr
  refine ⟨by decide, ?_⟩
  intro Q hQ hPseudo
  have hcard : Q.card < 1 := by simpa [singletonA] using Finset.card_lt_card hQ
  have hempty : Q = ∅ := Finset.card_eq_zero.mp (by omega)
  subst Q
  exact (((empty_pseudoIntent_iff ruleClosure).mp hPseudo) empty_closed.symm).elim

theorem ac_not_pseudoIntent : ¬ IsPseudoIntent ruleClosure ac := by
  intro h
  have hsub := ((isPseudoIntent_iff ruleClosure ac).mp h).2 singletonA (by decide) singleton_isPseudoIntent
  exact (by decide : ¬ ruleClosure singletonA ⊆ ac) hsub

/-- Exactly `a` and `ac` are nonclosed proper subsets of `abc`. -/
theorem nonclosed_proper_abc :
    (abc.powerset.filter fun Q => Q ≠ abc ∧ Q ≠ ruleClosure Q) = {singletonA, ac} := by decide

theorem abc_isPseudoIntent : IsPseudoIntent ruleClosure abc := by
  apply (isPseudoIntent_iff ruleClosure abc).mpr
  refine ⟨by decide, ?_⟩
  intro Q hQ hPseudo
  have hnonclosed := ((isPseudoIntent_iff ruleClosure Q).mp hPseudo).1
  have member : Q ∈ abc.powerset.filter (fun T => T ≠ abc ∧ T ≠ ruleClosure T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ.subset, hQ.ne, hnonclosed⟩
  rw [nonclosed_proper_abc, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · decide
  · exact (ac_not_pseudoIntent hPseudo).elim

theorem witnesses_strictly_comparable : singletonA ⊂ abc := by decide

theorem intersection_eq_singleton : singletonA ∩ abc = singletonA := by decide

theorem nonclosed_intersection : ¬ ruleClosure.IsClosed (singletonA ∩ abc) := by
  rw [ruleClosure.isClosed_iff, intersection_eq_singleton]
  exact Ne.symm ((isPseudoIntent_iff ruleClosure singletonA).mp singleton_isPseudoIntent).1

/-- Both witnesses are pseudo-intents, they are comparable, and their intersection is not closed. -/
theorem comparable_pseudoIntents_nonclosed_intersection :
    IsPseudoIntent ruleClosure singletonA ∧ IsPseudoIntent ruleClosure abc ∧
      singletonA ⊂ abc ∧ ¬ ruleClosure.IsClosed (singletonA ∩ abc) :=
  ⟨singleton_isPseudoIntent, abc_isPseudoIntent, witnesses_strictly_comparable, nonclosed_intersection⟩

end MathLibrary.Combinatorics.AttributeClosure.PseudoIntentExamples.Comparable
