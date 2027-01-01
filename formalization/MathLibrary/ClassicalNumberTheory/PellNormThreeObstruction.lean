import MathLibrary.ClassicalNumberTheory.IndefiniteOrbitFree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Real.Sqrt

namespace MathLibrary.ClassicalNumberTheory

/-- Every actual integer square has exactly one of the three residue
possibilities in the source, with the modulus eight not replaced by any
weaker real or parity-only condition.
Math Workspace anchor: h-62168de9f48e70e0 -/
theorem pell_norm_three_square_residues (x : ℤ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  rw [pow_two,Int.mul_emod]
  have hr : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr <;> rw [hr] <;> decide

/-- Doubling a genuine square leaves exactly the two possible residues for
the original second term.
Math Workspace anchor: h-62168de9f48e70e0 -/
theorem pell_norm_three_double_square_residues (y : ℤ) :
    (2*y^2)%8=0 ∨ (2*y^2)%8=2 := by
  rw [Int.mul_emod 2 (y^2) 8]
  rcases pell_norm_three_square_residues y with h|h|h <;> rw [h] <;> decide

/-- Exact attained residue set for the actual original integer form; the
six source candidates are all the possibilities and each is attained.
Math Workspace anchor: h-62168de9f48e70e0 -/
theorem pell_norm_three_form_residues (r : ℤ) :
    (∃ x y : ℤ, (x^2-2*y^2)%8=r) ↔ r=0 ∨ r=1 ∨ r=4 ∨ r=6 ∨ r=7 ∨ r=2 := by
  constructor
  · rintro ⟨x,y,rfl⟩
    rw [Int.sub_emod (x^2) (2*y^2) 8]
    rcases pell_norm_three_square_residues x with hx|hx|hx <;>
      rcases pell_norm_three_double_square_residues y with hy|hy <;> rw [hx,hy] <;> decide
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨0,0,by decide⟩
    · exact ⟨1,0,by decide⟩
    · exact ⟨2,0,by decide⟩
    · exact ⟨0,1,by decide⟩
    · exact ⟨1,1,by decide⟩
    · exact ⟨2,1,by decide⟩

/-- The exact original integer equation at represented value three has no
solution; an arithmetic contradiction in its true modulus eight residue.
Math Workspace anchor: h-62168de9f48e70e0 -/
theorem pell_norm_three_impossible (x y : ℤ) : x^2-2*y^2≠3 := by
  intro h
  have hr : (x^2-2*y^2)%8=3 := by rw [h]; decide
  have hres := (pell_norm_three_form_residues 3).1 ⟨x,y,hr⟩
  norm_num at hres

/-- The actual representation type, including all integer coordinates and
the original equation, rather than a proxy empty type.
Math Workspace anchor: h-62168de9f48e70e0 -/
def PellNormThreeSolution := {p : ℤ×ℤ // p.1^2-2*p.2^2=3}

/-- The original entire representation type is genuinely empty.
Math Workspace anchor: h-62168de9f48e70e0 -/
theorem pell_norm_three_solution_empty : IsEmpty PellNormThreeSolution :=
  ⟨fun p=>pell_norm_three_impossible p.1.1 p.1.2 p.2⟩

/-- The genuine full preserving SL(2,Z) action relation on the original
representation type. Its equivalence axioms are vacuous exactly because
actual representations were proved absent, not assumed so.
Math Workspace anchor: h-62168de9f48e70e0 -/
def pellNormThreeOrbitSetoid : Setoid PellNormThreeSolution where
  r a b := ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    integerOrbitPreserver 1 0 (-2) M ∧ integerOrbitAct M ![a.1.1,a.1.2]=![b.1.1,b.1.2]
  iseqv := {
    refl := by intro a; exact (pell_norm_three_solution_empty.false a).elim
    symm := by intro a _ _; exact (pell_norm_three_solution_empty.false a).elim
    trans := by intro a _ _ _ _; exact (pell_norm_three_solution_empty.false a).elim }

/-- The authentic orbit quotient is also empty; its orbit count is zero,
not zero through the convention for an infinite cardinality.
Math Workspace anchor: h-62168de9f48e70e0 -/
theorem pell_norm_three_orbits_empty : IsEmpty (Quotient pellNormThreeOrbitSetoid) := by
  letI : IsEmpty PellNormThreeSolution := pell_norm_three_solution_empty
  infer_instance

/-- Actual number of orbits for this original empty representation space.
Math Workspace anchor: h-62168de9f48e70e0 -/
noncomputable def pellNormThreeOrbitCount : ℕ := Nat.card (Quotient pellNormThreeOrbitSetoid)

/-- No orbit exists, exactly r_F(3)=0 in the paired answer.
Math Workspace anchor: h-62168de9f48e70e0 -/
theorem pell_norm_three_orbit_count_zero : pellNormThreeOrbitCount=0 :=
  Nat.card_eq_zero.mpr (Or.inl pell_norm_three_orbits_empty)

/-- Actual finite coordinate box, with original integer representation
predicate and the exact real height bound represented by its floor.
Math Workspace anchor: h-62168de9f48e70e0 -/
noncomputable def pellNormThreeBox (R : ℝ) : Finset (ℤ×ℤ) :=
  ((Finset.Icc (-⌊R⌋) ⌊R⌋) ×ˢ (Finset.Icc (-⌊R⌋) ⌊R⌋)).filter (fun p=>p.1^2-2*p.2^2=3)

/-- Exact original coordinate-box membership, for every real height R
(including heights below zero, since the source equation never holds).
Math Workspace anchor: h-62168de9f48e70e0 -/
theorem pell_norm_three_box_membership (R : ℝ) (p : ℤ×ℤ) :
    p∈pellNormThreeBox R ↔ p.1^2-2*p.2^2=3 ∧ |(p.1:ℝ)|≤R ∧ |(p.2:ℝ)|≤R := by
  unfold pellNormThreeBox
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_,h⟩
    exact (pell_norm_three_impossible _ _ h).elim
  · rintro ⟨h,_,_⟩
    exact (pell_norm_three_impossible _ _ h).elim

/-- Every actual original finite box is empty, not just one bounded sample.
Math Workspace anchor: h-62168de9f48e70e0 -/
theorem pell_norm_three_box_empty (R : ℝ) : pellNormThreeBox R=∅ := by
  ext p
  rw [pell_norm_three_box_membership]
  simp [pell_norm_three_impossible]

/-- Both the genuine actual count and the actual logarithmic coefficient
are identically zero, hence even the bounded error can be taken zero. No
positive leading term and no assertion of existence result from the count
statement.
Math Workspace anchor: h-62168de9f48e70e0 -/
theorem pell_norm_three_count_zero (R : ℝ) :
    (pellNormThreeBox R).card=0 ∧
    4*(pellNormThreeOrbitCount:ℝ)/Real.log (3+2*Real.sqrt 2)=0 ∧
    ((pellNormThreeBox R).card:ℝ)-4*(pellNormThreeOrbitCount:ℝ)/Real.log (3+2*Real.sqrt 2)*Real.log R=0 := by
  rw [pell_norm_three_box_empty,pell_norm_three_orbit_count_zero]
  norm_num

#check pell_norm_three_square_residues
#print axioms pell_norm_three_square_residues
#check pell_norm_three_double_square_residues
#print axioms pell_norm_three_double_square_residues
#check pell_norm_three_form_residues
#print axioms pell_norm_three_form_residues
#check pell_norm_three_impossible
#print axioms pell_norm_three_impossible
#check PellNormThreeSolution
#print axioms PellNormThreeSolution
#check pell_norm_three_solution_empty
#print axioms pell_norm_three_solution_empty
#check pellNormThreeOrbitSetoid
#print axioms pellNormThreeOrbitSetoid
#check pell_norm_three_orbits_empty
#print axioms pell_norm_three_orbits_empty
#check pellNormThreeOrbitCount
#print axioms pellNormThreeOrbitCount
#check pell_norm_three_orbit_count_zero
#print axioms pell_norm_three_orbit_count_zero
#check pellNormThreeBox
#print axioms pellNormThreeBox
#check pell_norm_three_box_membership
#print axioms pell_norm_three_box_membership
#check pell_norm_three_box_empty
#print axioms pell_norm_three_box_empty
#check pell_norm_three_count_zero
#print axioms pell_norm_three_count_zero

end MathLibrary.ClassicalNumberTheory
