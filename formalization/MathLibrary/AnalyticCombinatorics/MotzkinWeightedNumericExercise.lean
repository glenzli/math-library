import MathLibrary.AnalyticCombinatorics.MotzkinUniformFormula

namespace MathLibrary.AnalyticCombinatorics
open Finset MotzkinStep
open scoped BigOperators

/-- The actual constant horizontal weight two and down weight three. Math Workspace anchor: h-a369edc309dbf2b2 -/
def motzkinTwoThreeMoment (n:ℕ) : ℕ :=
  motzkinMoment (fun _=>2) (fun _=>3) 0 n

/-- Math Workspace anchor: h-a369edc309dbf2b2 -/
def motzkinTwoThreeTerm (n j:ℕ) : ℕ :=
  n.choose (2*j)*catalan j*2^(n-2*j)*3^j

/-- Math Workspace anchor: h-a369edc309dbf2b2 -/
theorem motzkinTwoThree_formula (n:ℕ) :
    motzkinTwoThreeMoment n=∑ j∈range (n/2+1),motzkinTwoThreeTerm n j := by
  rw [motzkinTwoThreeMoment,motzkinUniformMoment_formula]; rfl

/-- All five values obtained from the actual proven (30.3) formula. Math Workspace anchor: h-a369edc309dbf2b2 -/
theorem motzkinTwoThree_zero : motzkinTwoThreeMoment 0=1 := by
  rw [motzkinTwoThree_formula]
  norm_num [motzkinTwoThreeTerm,Finset.sum_range_succ,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
/-- Math Workspace anchor: h-a369edc309dbf2b2 -/
theorem motzkinTwoThree_one : motzkinTwoThreeMoment 1=2 := by
  rw [motzkinTwoThree_formula]
  norm_num [motzkinTwoThreeTerm,Finset.sum_range_succ,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
/-- Math Workspace anchor: h-a369edc309dbf2b2 -/
theorem motzkinTwoThree_two : motzkinTwoThreeMoment 2=7 := by
  rw [motzkinTwoThree_formula]
  norm_num [motzkinTwoThreeTerm,Finset.sum_range_succ,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
/-- Math Workspace anchor: h-a369edc309dbf2b2 -/
theorem motzkinTwoThree_three : motzkinTwoThreeMoment 3=26 := by
  rw [motzkinTwoThree_formula]
  norm_num [motzkinTwoThreeTerm,Finset.sum_range_succ,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
/-- Math Workspace anchor: h-a369edc309dbf2b2 -/
theorem motzkinTwoThree_four : motzkinTwoThreeMoment 4=106 := by
  rw [motzkinTwoThree_formula]
  norm_num [motzkinTwoThreeTerm,Finset.sum_range_succ,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]

/-- Math Workspace anchor: h-a369edc309dbf2b2 -/
theorem motzkinTwoThree_four_terms :
    motzkinTwoThreeTerm 4 0=16 ∧ motzkinTwoThreeTerm 4 1=72 ∧
      motzkinTwoThreeTerm 4 2=18 := by
  norm_num [motzkinTwoThreeTerm,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]

/-- Actual weight contribution grouped by the number of genuine
nonhorizontal (Dyck) steps in a length-four excursion. Math Workspace anchor: h-a369edc309dbf2b2 -/
def motzkinTwoThreeFourPart (k:ℕ) : ℕ :=
  ∑ w∈(motzkinExcursions 4).filter (fun w=>(motzkinDeleteFlat w).length=k),
    motzkinWordWeight (fun _=>2) (fun _=>3) 0 w

/-- Math Workspace anchor: h-a369edc309dbf2b2 -/
theorem motzkinFourNonflat_zero :
    (motzkinExcursions 4).filter (fun w=>(motzkinDeleteFlat w).length=0)=
      {[flat,flat,flat,flat]} := by
  rw [motzkinExcursions_four]
  decide

/-- Math Workspace anchor: h-a369edc309dbf2b2 -/
theorem motzkinFourNonflat_two :
    (motzkinExcursions 4).filter (fun w=>(motzkinDeleteFlat w).length=2)=
      {[flat,flat,up,down],[flat,up,flat,down],[flat,up,down,flat],
        [up,flat,flat,down],[up,flat,down,flat],[up,down,flat,flat]} := by
  rw [motzkinExcursions_four]
  decide

/-- Math Workspace anchor: h-a369edc309dbf2b2 -/
theorem motzkinFourNonflat_four :
    (motzkinExcursions 4).filter (fun w=>(motzkinDeleteFlat w).length=4)=
      {[up,down,up,down],[up,up,down,down]} := by
  rw [motzkinExcursions_four]
  decide

/-- Math Workspace anchor: h-a369edc309dbf2b2 -/
theorem motzkinTwoThreeFourPart_zero : motzkinTwoThreeFourPart 0=16 := by
  rw [motzkinTwoThreeFourPart,motzkinFourNonflat_zero]
  norm_num [motzkinWordWeight]

/-- Math Workspace anchor: h-a369edc309dbf2b2 -/
theorem motzkinTwoThreeFourPart_two : motzkinTwoThreeFourPart 2=72 := by
  rw [motzkinTwoThreeFourPart,motzkinFourNonflat_two]
  simp [Finset.sum_insert,motzkinWordWeight]

/-- Math Workspace anchor: h-a369edc309dbf2b2 -/
theorem motzkinTwoThreeFourPart_four : motzkinTwoThreeFourPart 4=18 := by
  rw [motzkinTwoThreeFourPart,motzkinFourNonflat_four]
  simp [Finset.sum_insert,motzkinWordWeight]

/-- The computed summands are the weights of the actual path groups, not
only the arithmetic values of a polynomial expression. Math Workspace anchor: h-a369edc309dbf2b2 -/
theorem motzkinTwoThreeFourPart_formula :
    motzkinTwoThreeFourPart 0=motzkinTwoThreeTerm 4 0 ∧
      motzkinTwoThreeFourPart 2=motzkinTwoThreeTerm 4 1 ∧
      motzkinTwoThreeFourPart 4=motzkinTwoThreeTerm 4 2 ∧
      motzkinTwoThreeMoment 4=motzkinTwoThreeFourPart 0+
        motzkinTwoThreeFourPart 2+motzkinTwoThreeFourPart 4 := by
  rcases motzkinTwoThree_four_terms with ⟨h0,h1,h2⟩
  rw [motzkinTwoThreeFourPart_zero,motzkinTwoThreeFourPart_two,
    motzkinTwoThreeFourPart_four,motzkinTwoThree_four,h0,h1,h2]
  decide

end MathLibrary.AnalyticCombinatorics
