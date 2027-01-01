import MathLibrary.ClassicalNumberTheory.GoldenBasicStabilizer
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Ring.Parity


namespace MathLibrary.ClassicalNumberTheory

/-- The actual natural powers of the original discriminant-five basic
integer matrix, not a detached recurrence sequence.
Math Workspace anchor: h-51021df5b1c40351 -/
def pellGoldenPower (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (pellGoldenMatrix 0 1)^n

/-- The actual parameter t is the true trace of the matrix power.
Math Workspace anchor: h-51021df5b1c40351 -/
def pellGoldenPowerTrace (n : ℕ) : ℤ := Matrix.trace (pellGoldenPower n)

/-- The actual parameter u is the lower-left entry, since A=1.
Math Workspace anchor: h-51021df5b1c40351 -/
def pellGoldenPowerU (n : ℕ) : ℤ := (pellGoldenPower n) 1 0

/-- Direct actual Cayley--Hamilton relation for this specific matrix.
Math Workspace anchor: h-51021df5b1c40351 -/
theorem pell_golden_actual_cayley_hamilton :
    (pellGoldenMatrix 0 1)^2=pellGoldenMatrix 0 1+1 := by
  rw [pow_two,pell_golden_basic_matrices.2.2.2.1]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pellGoldenMatrix,Matrix.one_apply]

/-- The matrix identity propagates to the actual natural powers.
Math Workspace anchor: h-51021df5b1c40351 -/
theorem pell_golden_power_recurrence (n : ℕ) :
    pellGoldenPower (n+2)=pellGoldenPower (n+1)+pellGoldenPower n := by
  unfold pellGoldenPower
  calc
    _ = (pellGoldenMatrix 0 1)^n*(pellGoldenMatrix 0 1)^2 := by rw [pow_add]
    _ = (pellGoldenMatrix 0 1)^n*(pellGoldenMatrix 0 1+1) := by rw [pell_golden_actual_cayley_hamilton]
    _ = _ := by rw [mul_add,mul_one,pow_succ]

/-- Consequently the textbook recurrence is a verified recurrence of
actual trace and lower-left parameter, for all natural powers.
Math Workspace anchor: h-51021df5b1c40351 -/
theorem pell_golden_parameter_recurrences (n : ℕ) :
    pellGoldenPowerTrace (n+2)=pellGoldenPowerTrace (n+1)+pellGoldenPowerTrace n ∧
    pellGoldenPowerU (n+2)=pellGoldenPowerU (n+1)+pellGoldenPowerU n := by
  unfold pellGoldenPowerTrace pellGoldenPowerU
  rw [pell_golden_power_recurrence,Matrix.trace_add,Matrix.add_apply]
  exact ⟨rfl,rfl⟩

/-- Initial values are computed from the actual identity matrix and the
actual source's base matrix.
Math Workspace anchor: h-51021df5b1c40351 -/
theorem pell_golden_power_initial :
    pellGoldenPowerTrace 0=2 ∧ pellGoldenPowerTrace 1=1 ∧
    pellGoldenPowerU 0=0 ∧ pellGoldenPowerU 1=1 := by
  norm_num [pellGoldenPowerTrace,pellGoldenPowerU,pellGoldenPower,pellGoldenMatrix,
    Matrix.trace_fin_two,Matrix.one_apply]

/-- Every actual natural power remains in the true golden-integer
matrix family; this follows by direct multiplication.
Math Workspace anchor: h-51021df5b1c40351 -/
theorem pell_golden_power_shape (n : ℕ) :
    ∃ p q : ℤ, pellGoldenPower n=pellGoldenMatrix p q := by
  induction n with
  | zero =>
    refine ⟨1,0,?_⟩
    unfold pellGoldenPower
    rw [pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pellGoldenMatrix,Matrix.one_apply]
  | succ n ih =>
    obtain ⟨p,q,h⟩ := ih
    refine ⟨q,p+q,?_⟩
    unfold pellGoldenPower at h ⊢
    rw [pow_succ,h]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pellGoldenMatrix,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals ring

/-- Actual determinant of every natural power carries exactly the
signed norm (-1)^n.
Math Workspace anchor: h-51021df5b1c40351 -/
theorem pell_golden_power_det (n : ℕ) : (pellGoldenPower n).det=(-1:ℤ)^n := by
  unfold pellGoldenPower
  rw [Matrix.det_pow,pell_golden_basic_matrices.2.2.2.2.1]

/-- The trace and lower-left parameter reconstitute the actual whole
matrix via the original discriminant-five formula; the genuine signed
Pell identity follows for all natural powers.
Math Workspace anchor: h-51021df5b1c40351 -/
theorem pell_golden_power_exact_parameters (n : ℕ) :
    pellGoldenPower n=pellStabilizerMatrix 1 (-1) (-1) (pellGoldenPowerTrace n) (pellGoldenPowerU n) ∧
    (pellGoldenPowerTrace n)^2-5*(pellGoldenPowerU n)^2=4*(-1:ℤ)^n := by
  obtain ⟨p,q,hm⟩ := pell_golden_power_shape n
  have ht : pellGoldenPowerTrace n=2*p+q := by
    unfold pellGoldenPowerTrace
    rw [hm,pellGoldenMatrix,Matrix.trace_fin_two_of]
    ring
  have hu : pellGoldenPowerU n=q := by
    simp [pellGoldenPowerU,hm,pellGoldenMatrix]
  have hd := pell_golden_power_det n
  rw [hm,(pell_golden_matrix_action p q 0 0).2] at hd
  rw [ht,hu]
  constructor
  · rw [hm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pellGoldenMatrix,pellStabilizerMatrix]
    all_goals omega
  · calc
      _ = 4*(p^2+p*q-q^2) := by ring
      _ = _ := by rw [hd]

/-- Exact recurrence-derived second, third and fourth parameters,
together with their genuine signed discriminant Pell identities.
Math Workspace anchor: h-51021df5b1c40351 -/
theorem pell_golden_power_explicit :
    pellGoldenPowerTrace 2=3 ∧ pellGoldenPowerU 2=1 ∧
    pellGoldenPowerTrace 3=4 ∧ pellGoldenPowerU 3=2 ∧
    pellGoldenPowerTrace 4=7 ∧ pellGoldenPowerU 4=3 ∧
    (pellGoldenPowerTrace 2)^2-5*(pellGoldenPowerU 2)^2=4 ∧
    (pellGoldenPowerTrace 3)^2-5*(pellGoldenPowerU 3)^2= -4 ∧
    (pellGoldenPowerTrace 4)^2-5*(pellGoldenPowerU 4)^2=4 := by
  obtain ⟨ht0,ht1,hu0,hu1⟩ := pell_golden_power_initial
  have h2 := pell_golden_parameter_recurrences 0
  norm_num [ht0,ht1,hu0,hu1] at h2
  have h3 := pell_golden_parameter_recurrences 1
  norm_num [ht1,hu1,h2.1,h2.2] at h3
  have h4 := pell_golden_parameter_recurrences 2
  norm_num [h2.1,h2.2,h3.1,h3.2] at h4
  refine ⟨h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,?_,?_,?_⟩
  · simpa using (pell_golden_power_exact_parameters 2).2
  · simpa using (pell_golden_power_exact_parameters 3).2
  · simpa using (pell_golden_power_exact_parameters 4).2

/-- For the true natural matrix powers, the entire original form is
multiplied by the actual sign (-1)^n on every real coordinate vector.
Math Workspace anchor: h-51021df5b1c40351 -/
theorem pell_golden_power_form_change (n : ℕ) (x y : ℝ) :
    let v := ((pellGoldenPower n).map (fun a : ℤ => (a:ℝ))).mulVec ![x,y]
    pellQuadraticForm 1 (-1) (-1) (v 0) (v 1)=
      (-1:ℝ)^n*pellQuadraticForm 1 (-1) (-1) x y := by
  obtain ⟨p,q,hm⟩ := pell_golden_power_shape n
  have hd := pell_golden_power_det n
  rw [hm,(pell_golden_matrix_action p q 0 0).2] at hd
  have hnorm : (p:ℝ)^2+(p:ℝ)*(q:ℝ)-(q:ℝ)^2=(-1:ℝ)^n := by exact_mod_cast hd
  dsimp only
  rw [hm,pell_golden_form_transform,hnorm]

/-- In the exact original natural powers, preservation of the entire
quadratic form is equivalent to the power index being even.
Math Workspace anchor: h-51021df5b1c40351 -/
theorem pell_golden_power_preserves_iff_even (n : ℕ) :
    (∀ x y : ℝ, let v := ((pellGoldenPower n).map (fun a : ℤ => (a:ℝ))).mulVec ![x,y];
      pellQuadraticForm 1 (-1) (-1) (v 0) (v 1)=pellQuadraticForm 1 (-1) (-1) x y) ↔ Even n := by
  constructor
  · intro hp
    have hh := hp 1 0
    dsimp only at hh
    rw [pell_golden_power_form_change] at hh
    have hs : (-1:ℝ)^n=1 := by simpa [pellQuadraticForm] using hh
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ)≠1)).1 hs
  · intro he x y
    have hs : (-1:ℝ)^n=1 := (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ)≠1)).2 he
    simpa only [hs,one_mul] using pell_golden_power_form_change n x y

#check pellGoldenPower
#print axioms pellGoldenPower
#check pellGoldenPowerTrace
#print axioms pellGoldenPowerTrace
#check pellGoldenPowerU
#print axioms pellGoldenPowerU
#check pell_golden_actual_cayley_hamilton
#print axioms pell_golden_actual_cayley_hamilton
#check pell_golden_power_recurrence
#print axioms pell_golden_power_recurrence
#check pell_golden_parameter_recurrences
#print axioms pell_golden_parameter_recurrences
#check pell_golden_power_initial
#print axioms pell_golden_power_initial
#check pell_golden_power_shape
#print axioms pell_golden_power_shape
#check pell_golden_power_det
#print axioms pell_golden_power_det
#check pell_golden_power_exact_parameters
#print axioms pell_golden_power_exact_parameters
#check pell_golden_power_explicit
#print axioms pell_golden_power_explicit
#check pell_golden_power_form_change
#print axioms pell_golden_power_form_change
#check pell_golden_power_preserves_iff_even
#print axioms pell_golden_power_preserves_iff_even

end MathLibrary.ClassicalNumberTheory
