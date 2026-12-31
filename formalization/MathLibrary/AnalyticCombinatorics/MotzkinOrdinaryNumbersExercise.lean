import MathLibrary.AnalyticCombinatorics.MotzkinUniformFormula

namespace MathLibrary.AnalyticCombinatorics
open Finset MotzkinStep
open scoped BigOperators

/-- Ordinary Motzkin numbers are the real finite excursion counts, by
giving each actual step weight one. Math Workspace anchor: h-0dedb2f851726cc7 -/
def motzkinNumber (n:ℕ) : ℕ :=
  motzkinMoment (fun _=>1) (fun _=>1) 0 n

/-- Math Workspace anchor: h-0dedb2f851726cc7 -/
theorem motzkinNumber_card (n:ℕ) : motzkinNumber n=(motzkinExcursions n).card := by
  simp [motzkinNumber,motzkinMoment,motzkinWordWeight_const]

/-- Math Workspace anchor: h-0dedb2f851726cc7 -/
theorem motzkinNumber_formula (n:ℕ) :
    motzkinNumber n=∑ j∈range (n/2+1),n.choose (2*j)*catalan j := by
  simp [motzkinNumber,motzkinUniformMoment_formula]

/-- The exact calculations from (30.3), rather than a guessed numeric list. Math Workspace anchor: h-0dedb2f851726cc7 -/
theorem motzkinNumber_zero : motzkinNumber 0=1 := by rw [motzkinNumber_formula]; norm_num [Finset.sum_range_succ,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
/-- Math Workspace anchor: h-0dedb2f851726cc7 -/
theorem motzkinNumber_one : motzkinNumber 1=1 := by rw [motzkinNumber_formula]; norm_num [Finset.sum_range_succ,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
/-- Math Workspace anchor: h-0dedb2f851726cc7 -/
theorem motzkinNumber_two : motzkinNumber 2=2 := by rw [motzkinNumber_formula]; norm_num [Finset.sum_range_succ,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
/-- Math Workspace anchor: h-0dedb2f851726cc7 -/
theorem motzkinNumber_three : motzkinNumber 3=4 := by rw [motzkinNumber_formula]; norm_num [Finset.sum_range_succ,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
/-- Math Workspace anchor: h-0dedb2f851726cc7 -/
theorem motzkinNumber_four : motzkinNumber 4=9 := by rw [motzkinNumber_formula]; norm_num [Finset.sum_range_succ,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
/-- Math Workspace anchor: h-0dedb2f851726cc7 -/
theorem motzkinNumber_five : motzkinNumber 5=21 := by rw [motzkinNumber_formula]; norm_num [Finset.sum_range_succ,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]

/-- Math Workspace anchor: h-0dedb2f851726cc7 -/
theorem motzkinNumber_five_terms :
    motzkinNumber 5=1+(5:ℕ).choose 2+(5:ℕ).choose 4*2 := by
  rw [motzkinNumber_formula]
  norm_num [Finset.sum_range_succ,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]

/-- A particular actual path with a horizontal step has zero weight; a
path with no horizontal steps has weight one. Math Workspace anchor: h-0dedb2f851726cc7 -/
theorem motzkinNoHorizontal_word {R:Type*} [CommSemiring R]
    (h:ℕ) (w:List MotzkinStep) :
    motzkinWordWeight (fun _=>(0:R)) (fun _=>1) h w=
      if flat∈w then 0 else 1 := by
  rw [motzkinWordWeight_const]
  by_cases hw:flat∈w
  · have hn:w.count flat≠0:=Nat.ne_of_gt (List.count_pos_iff.mpr hw)
    simp [hw,zero_pow hn]
  · have hz:w.count flat=0:=List.count_eq_zero_of_not_mem hw
    simp [hw,hz]

/-- Math Workspace anchor: h-0dedb2f851726cc7 -/
theorem motzkinNoHorizontal_even {R:Type*} [CommSemiring R] (h j:ℕ) :
    motzkinMoment (fun _=>(0:R)) (fun _=>1) h (2*j)=(catalan j:R) := by
  rw [motzkinUniformMoment_formula]
  rw [show (2*j)/2+1=j+1 by omega]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k hk hne
    have hk':k<j+1:=Finset.mem_range.mp hk
    have hn:2*j-2*k≠0:=by omega
    simp [zero_pow hn]
  · simp

/-- Math Workspace anchor: h-0dedb2f851726cc7 -/
theorem motzkinNoHorizontal_even_choose {R:Type*} [CommSemiring R] (h j:ℕ) :
    motzkinMoment (fun _=>(0:R)) (fun _=>1) h (2*j)=
      (((2*j).choose j/(j+1):ℕ):R) := by
  rw [motzkinNoHorizontal_even,catalan_eq_centralBinom_div,Nat.centralBinom]

/-- Math Workspace anchor: h-0dedb2f851726cc7 -/
theorem motzkinNoHorizontal_odd {R:Type*} [CommSemiring R] (h j:ℕ) :
    motzkinMoment (fun _=>(0:R)) (fun _=>1) h (2*j+1)=0 := by
  rw [motzkinUniformMoment_formula]
  rw [show (2*j+1)/2+1=j+1 by omega]
  apply Finset.sum_eq_zero
  intro k hk
  have hk':k<j+1:=Finset.mem_range.mp hk
  have hn:2*j+1-2*k≠0:=by omega
  simp [zero_pow hn]

/-- Math Workspace anchor: h-0dedb2f851726cc7 -/
theorem motzkinNoHorizontal_empty {R:Type*} [CommSemiring R] (h:ℕ) :
    motzkinMoment (fun _=>(0:R)) (fun _=>1) h 0=1 :=
  motzkinMoment_zero _ _ h

end MathLibrary.AnalyticCombinatorics
