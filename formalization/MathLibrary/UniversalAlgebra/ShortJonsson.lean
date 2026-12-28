import MathLibrary.UniversalAlgebra.JonssonConverse

namespace MathLibrary.UniversalAlgebra.ShortJonsson

open FirstOrder

universe u v w
variable {L : Language.{u,v}} {A : Type w} [L.Structure A]

/-- Math Workspace anchor: h-06d0bb720e4ee37b MajorityIdentities. -/
def MajorityIdentities (m : L.Term (Fin 3)) : Prop :=
  (∀ x z : A, m.realize ![x,x,z] = x) ∧
  (∀ x y : A, m.realize ![x,y,x] = x) ∧
  (∀ x z : A, m.realize ![x,z,z] = z)

/-- Math Workspace anchor: h-06d0bb720e4ee37b jonsson_single_entry_impossible. -/
theorem jonsson_single_entry_impossible [Nontrivial A]
    (t : Fin (0+1) → L.Term (Fin 3)) : ¬ JonssonIdentities (A:=A) t := by
  intro h
  obtain ⟨x,z,hxz⟩ := exists_pair_ne A
  have hx := h.1 x x z
  have hz := h.2.1 x x z
  change (t 0).realize ![x,x,z] = z at hz
  exact hxz (hx.symm.trans hz)

/-- Math Workspace anchor: h-06d0bb720e4ee37b jonsson_two_entries_impossible. -/
theorem jonsson_two_entries_impossible [Nontrivial A]
    (t : Fin (1+1) → L.Term (Fin 3)) : ¬ JonssonIdentities (A:=A) t := by
  intro h
  obtain ⟨x,z,hxz⟩ := exists_pair_ne A
  have hx := h.1 x x z
  have hz := h.2.1 x x z
  have hpair := h.2.2.2.1 (0 : Fin 1) rfl x z
  change (t 0).realize ![x,x,z] = (t (Fin.last 1)).realize ![x,x,z] at hpair
  exact hxz (hx.symm.trans (hpair.trans hz))

/-- Math Workspace anchor: h-06d0bb720e4ee37b jonsson_at_least_three_entries. -/
theorem jonsson_at_least_three_entries [Nontrivial A] {N : ℕ}
    (t : Fin (N+1) → L.Term (Fin 3)) (ht : JonssonIdentities (A:=A) t) : 2 ≤ N := by
  by_contra hn
  have hc : N=0 ∨ N=1 := by omega
  rcases hc with rfl|rfl
  · exact jonsson_single_entry_impossible t ht
  · exact jonsson_two_entries_impossible t ht

/-- Math Workspace anchor: h-06d0bb720e4ee37b jonsson_three_entries_middle_majority. -/
theorem jonsson_three_entries_middle_majority
    (t : Fin (2+1) → L.Term (Fin 3)) (h : JonssonIdentities (A:=A) t) :
    MajorityIdentities (A:=A) (t 1) := by
  refine ⟨?_,?_,?_⟩
  · intro x z
    have he := h.2.2.2.1 (0 : Fin 2) rfl x z
    change (t 0).realize ![x,x,z] = (t 1).realize ![x,x,z] at he
    exact he.symm.trans (h.1 x x z)
  · exact h.2.2.1 1
  · intro x z
    have he := h.2.2.2.2 (1 : Fin 2) rfl x z
    change (t 1).realize ![x,z,z] = (t (Fin.last 2)).realize ![x,z,z] at he
    exact he.trans (h.2.1 x z z)

/-- Math Workspace anchor: h-06d0bb720e4ee37b majorityJonssonList. -/
def majorityJonssonList (m : L.Term (Fin 3)) : Fin (2+1) → L.Term (Fin 3) :=
  ![Language.Term.var 0,m,Language.Term.var 2]

/-- Math Workspace anchor: h-06d0bb720e4ee37b majority_jonsson_list. -/
theorem majority_jonsson_list (m : L.Term (Fin 3)) (hm : MajorityIdentities (A:=A) m) :
    JonssonIdentities (A:=A) (majorityJonssonList m) := by
  refine ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,?_,?_,?_⟩
  · intro i x y
    fin_cases i
    · rfl
    · exact hm.2.1 x y
    · rfl
  · intro i hi x z
    fin_cases i
    · exact (hm.1 x z).symm
    · contradiction
  · intro i hi x z
    fin_cases i
    · contradiction
    · exact hm.2.2 x z

/-- Math Workspace anchor: h-06d0bb720e4ee37b majority_iff_three_entries. -/
theorem majority_iff_three_entries :
    (∃ m : L.Term (Fin 3), MajorityIdentities (A:=A) m) ↔
      ∃ t : Fin (2+1) → L.Term (Fin 3), JonssonIdentities (A:=A) t := by
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨majorityJonssonList m,majority_jonsson_list m hm⟩
  · rintro ⟨t,ht⟩
    exact ⟨t 1,jonsson_three_entries_middle_majority t ht⟩

/-- Math Workspace anchor: h-06d0bb720e4ee37b EquationalJonssonLength. -/
def EquationalJonssonLength (E : EquationalTheory L) (N : ℕ) : Prop :=
  ∃ t : Fin (N+1) → L.Term (Fin 3),
    ∀ (M : Type u) [L.Structure M], Nonempty M → SatisfiesEquations E M →
      JonssonIdentities (A:=M) t

/-- Math Workspace anchor: h-06d0bb720e4ee37b EquationalMajorityTerm. -/
def EquationalMajorityTerm (E : EquationalTheory L) : Prop :=
  ∃ m : L.Term (Fin 3),
    ∀ (M : Type u) [L.Structure M], Nonempty M → SatisfiesEquations E M →
      MajorityIdentities (A:=M) m

/-- Math Workspace anchor: h-06d0bb720e4ee37b equational_jonsson_lengths_at_least_three. -/
theorem equational_jonsson_lengths_at_least_three (E : EquationalTheory L) {M : Type u}
    [L.Structure M] [Nontrivial M] (hm : SatisfiesEquations E M)
    {N : ℕ} (h : EquationalJonssonLength E N) : 2 ≤ N := by
  obtain ⟨t,ht⟩ := h
  exact jonsson_at_least_three_entries t (ht M inferInstance hm)

/-- Math Workspace anchor: h-06d0bb720e4ee37b equational_no_one_or_two_jonsson_entries. -/
theorem equational_no_one_or_two_jonsson_entries (E : EquationalTheory L) {M : Type u}
    [L.Structure M] [Nontrivial M] (hm : SatisfiesEquations E M) :
    ¬ EquationalJonssonLength E 0 ∧ ¬ EquationalJonssonLength E 1 := by
  exact ⟨fun h => (by decide : ¬ 2 ≤ 0) (equational_jonsson_lengths_at_least_three E hm h),
    fun h => (by decide : ¬ 2 ≤ 1) (equational_jonsson_lengths_at_least_three E hm h)⟩

/-- Math Workspace anchor: h-06d0bb720e4ee37b equational_majority_iff_three_jonsson_entries. -/
theorem equational_majority_iff_three_jonsson_entries (E : EquationalTheory L) :
    EquationalMajorityTerm E ↔ EquationalJonssonLength E 2 := by
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨majorityJonssonList m,fun M _ hn hM => majority_jonsson_list m (hm M hn hM)⟩
  · rintro ⟨t,ht⟩
    exact ⟨t 1,fun M _ hn hM => jonsson_three_entries_middle_majority t (ht M hn hM)⟩

/-- Math Workspace anchor: h-06d0bb720e4ee37b equational_majority_implies_congruence_distributive. -/
theorem equational_majority_implies_congruence_distributive (E : EquationalTheory L)
    (h : EquationalMajorityTerm E) : EquationalCongruenceDistributive E := by
  obtain ⟨t,ht⟩ := (equational_majority_iff_three_jonsson_entries E).1 h
  exact equational_congruence_distributive_from_jonsson ⟨2,t,ht⟩

end MathLibrary.UniversalAlgebra.ShortJonsson
