import MathLibrary.ClassicalNumberTheory.EisensteinPrincipalIndex
import MathLibrary.ClassicalNumberTheory.EisensteinUnitsExample
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathLibrary.ClassicalNumberTheory
open scoped Matrix QuadraticAlgebra

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def z7 : EisensteinInteger := ⟨3,2⟩
private def eval2 : EisensteinInteger →ₐ[ℤ] ZMod 7 :=
  QuadraticAlgebra.lift ⟨2,by decide⟩

private theorem eval2_apply (w : EisensteinInteger) :
    eval2 w=(w.re : ZMod 7)+(w.im : ZMod 7)*2 := by
  change w.re • (1:ZMod 7)+w.im • (2:ZMod 7)=_
  simp [zsmul_eq_mul]

private theorem z7_nonzero : z7≠0 := by
  intro h
  have he := congrArg QuadraticAlgebra.re h
  norm_num [z7] at he

private theorem z7_norm : QuadraticAlgebra.norm z7=7 := by
  norm_num [QuadraticAlgebra.norm_def,z7]

private theorem z7_divides_iff (w : EisensteinInteger) :
    z7∣w ↔ eval2 w=0 := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [map_mul]
    have hz : eval2 z7=0 := by rw [eval2_apply]; decide
    rw [hz,zero_mul]
  · intro h
    rcases w with ⟨a,b⟩
    rw [eval2_apply] at h
    change (a : ZMod 7)+(b : ZMod 7)*2=0 at h
    have h' : ((a+2*b:ℤ):ZMod 7)=0 := by push_cast; simpa [mul_comm] using h
    obtain ⟨s,hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h'
    norm_num at hs
    refine ⟨⟨s,b-2*s⟩,?_⟩
    ext <;> simp [z7] <;> linarith

/-- Actual norm, coordinate matrix and index of the source element, with
primality obtained independently by the mod-seven field evaluation
criterion. Its conjugate product is 7 and its conjugate is not associate
because the evaluation distinguishes the actual principal ideals.
Math Workspace anchor: h-2d491933c416b979 -/
theorem eisenstein_prime_seven_example :
    let z : EisensteinInteger := 3+2*eisensteinOmega
    (∀ w : EisensteinInteger, ![(z*w).re,(z*w).im] =
      (!![3,-2;2,1] : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![w.re,w.im]) ∧
    (!![3,-2;2,1] : Matrix (Fin 2) (Fin 2) ℤ).det=7 ∧
    QuadraticAlgebra.norm z=7 ∧
    Nat.card (EisensteinInteger ⧸ Ideal.span ({z} : Set EisensteinInteger))=7 ∧
    Prime z ∧ z*star z=7 ∧ ¬Associated z (star z) := by
  have he : (3+2*eisensteinOmega : EisensteinInteger)=z7 := by
    ext <;> norm_num [eisensteinOmega,z7]
  dsimp only
  rw [he]
  refine ⟨?_,by norm_num [Matrix.det_fin_two_of],z7_norm,?_,?_,?_,?_⟩
  · simpa [z7] using (eisenstein_multiplication_matrix z7).1
  · have hi := (eisenstein_principal_ideal_index z7 z7_nonzero).2
    rw [z7_norm] at hi
    exact_mod_cast hi
  · refine ⟨z7_nonzero,?_,?_⟩
    · intro h
      have hn := (eisenstein_isUnit_iff_norm_one z7).1.mp h
      rw [z7_norm] at hn
      norm_num at hn
    · intro a b h
      have hz := (z7_divides_iff (a*b)).mp h
      rw [map_mul] at hz
      exact (mul_eq_zero.mp hz).imp (z7_divides_iff a).mpr (z7_divides_iff b).mpr
  · ext <;> norm_num [z7]
  · intro ha
    have hz := (z7_divides_iff (star z7)).mp ha.dvd
    rw [eval2_apply] at hz
    have hz' : eval2 (star z7)≠0 := by rw [eval2_apply]; decide
    exact hz' ((eval2_apply _).trans hz)

end MathLibrary.ClassicalNumberTheory
