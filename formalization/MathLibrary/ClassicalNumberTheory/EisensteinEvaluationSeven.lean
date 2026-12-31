import MathLibrary.ClassicalNumberTheory.EisensteinPrimeSeven
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathLibrary.ClassicalNumberTheory
open scoped QuadraticAlgebra

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Actual evaluation into the prime field at either root of the relation.
Math Workspace anchor: h-f7d68b0ff71a54df -/
def eisensteinEvalSeven (u : ZMod 7) (hu : u*u=(-1:ℤ)•(1:ZMod 7)+(-1:ℤ)•u) :
    EisensteinInteger →ₐ[ℤ] ZMod 7 :=
  QuadraticAlgebra.lift ⟨u,hu⟩

private def f2 : EisensteinInteger →ₐ[ℤ] ZMod 7 := eisensteinEvalSeven 2 (by decide)
private def f4 : EisensteinInteger →ₐ[ℤ] ZMod 7 := eisensteinEvalSeven 4 (by decide)
private def z : EisensteinInteger := ⟨3,2⟩

private theorem eval_formula (u : ZMod 7) (hu : u*u=(-1:ℤ)•(1:ZMod 7)+(-1:ℤ)•u)
    (w : EisensteinInteger) :
    eisensteinEvalSeven u hu w = (w.re : ZMod 7)+(w.im : ZMod 7)*u := by
  change w.re • (1:ZMod 7)+w.im • u=_
  simp [zsmul_eq_mul]

private theorem f2_formula (w : EisensteinInteger) :
    f2 w=(w.re : ZMod 7)+(w.im : ZMod 7)*2 := eval_formula _ _ _
private theorem f4_formula (w : EisensteinInteger) :
    f4 w=(w.re : ZMod 7)+(w.im : ZMod 7)*4 := eval_formula _ _ _

private theorem star_z : star z=(⟨1,-2⟩ : EisensteinInteger) := by
  ext <;> norm_num [z]

private theorem f2_dvd (w : EisensteinInteger) : z∣w ↔ f2 w=0 := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [map_mul]
    have hz : f2 z=0 := by rw [f2_formula]; decide
    rw [hz,zero_mul]
  · intro h
    rcases w with ⟨a,b⟩
    rw [f2_formula] at h
    change (a:ZMod 7)+(b:ZMod 7)*2=0 at h
    have h' : ((a+2*b:ℤ):ZMod 7)=0 := by push_cast; simpa [mul_comm] using h
    obtain ⟨s,hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h'
    norm_num at hs
    refine ⟨⟨s,b-2*s⟩,?_⟩
    ext <;> simp [z] <;> linarith

private theorem f4_dvd (w : EisensteinInteger) : star z∣w ↔ f4 w=0 := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [map_mul]
    have hz : f4 (star z)=0 := by rw [star_z,f4_formula]; decide
    rw [hz,zero_mul]
  · intro h
    rcases w with ⟨a,b⟩
    rw [f4_formula] at h
    change (a:ZMod 7)+(b:ZMod 7)*4=0 at h
    have h' : ((a+4*b:ℤ):ZMod 7)=0 := by push_cast; simpa [mul_comm] using h
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h'
    norm_num at hk
    let t : ℤ := 2*k-b
    let s : ℤ := a-2*t
    refine ⟨⟨s,t⟩,?_⟩
    rw [star_z]
    ext <;> simp [s,t]
    all_goals linarith

/-- Exactly the two roots 2 and 4 in the actual finite field.
Math Workspace anchor: h-f7d68b0ff71a54df -/
theorem eisenstein_seven_roots :
    ∀ x : ZMod 7, x^2+x+1=0 ↔ x=2 ∨ x=4 := by decide

/-- Both actual evaluation kernels are the corresponding principal ideals,
distinguished by the element omega−2. The actual prime generators form
a conjugate nonassociate pair of norm seven.
Math Workspace anchor: h-f7d68b0ff71a54df -/
theorem eisenstein_seven_evaluation_kernels :
    let g2 := eisensteinEvalSeven 2 (by decide)
    let g4 := eisensteinEvalSeven 4 (by decide)
    let p : EisensteinInteger := 3+2*eisensteinOmega
    g2 (eisensteinOmega-2)=0 ∧ g4 (eisensteinOmega-2)=2 ∧
    RingHom.ker g2.toRingHom = Ideal.span ({p}:Set EisensteinInteger) ∧
    RingHom.ker g4.toRingHom = Ideal.span ({star p}:Set EisensteinInteger) ∧
    RingHom.ker g2.toRingHom ≠ RingHom.ker g4.toRingHom ∧
    Prime p ∧ Prime (star p) ∧
    QuadraticAlgebra.norm p=7 ∧ QuadraticAlgebra.norm (star p)=7 ∧
    p*star p=7 ∧ ¬Associated p (star p) := by
  have hp : (3+2*eisensteinOmega : EisensteinInteger)=z := by
    ext <;> norm_num [eisensteinOmega,z]
  have hpre := eisenstein_prime_seven_example
  dsimp only at hpre
  rw [hp] at hpre
  obtain ⟨_,_,hn,_,hprime,hprod,hnassoc⟩ := hpre
  have hstar : Prime (star z) := by
    refine ⟨?_,?_,?_⟩
    · intro h
      rw [← QuadraticAlgebra.norm_star z,h] at hn
      norm_num at hn
    · intro hu
      have h := (eisenstein_isUnit_iff_norm_one (star z)).1.mp hu
      rw [QuadraticAlgebra.norm_star,hn] at h
      norm_num at h
    · intro a b h
      have hz := (f4_dvd (a*b)).mp h
      rw [map_mul] at hz
      exact (mul_eq_zero.mp hz).imp (f4_dvd a).mpr (f4_dvd b).mpr
  dsimp only
  rw [hp]
  change f2 (eisensteinOmega-2)=0 ∧ f4 (eisensteinOmega-2)=2 ∧
    RingHom.ker f2.toRingHom = Ideal.span ({z}:Set EisensteinInteger) ∧
    RingHom.ker f4.toRingHom = Ideal.span ({star z}:Set EisensteinInteger) ∧
    RingHom.ker f2.toRingHom ≠ RingHom.ker f4.toRingHom ∧
    Prime z ∧ Prime (star z) ∧ QuadraticAlgebra.norm z=7 ∧
    QuadraticAlgebra.norm (star z)=7 ∧ z*star z=7 ∧ ¬Associated z (star z)
  have h2 : f2 (eisensteinOmega-2)=0 := by rw [f2_formula]; decide
  have h4 : f4 (eisensteinOmega-2)=2 := by rw [f4_formula]; decide
  refine ⟨h2,h4,?_,?_,?_,hprime,hstar,hn,by rw [QuadraticAlgebra.norm_star,hn],hprod,hnassoc⟩
  · ext w
    change f2 w=0 ↔ w∈Ideal.span ({z}:Set EisensteinInteger)
    rw [Ideal.mem_span_singleton,f2_dvd]
  · ext w
    change f4 w=0 ↔ w∈Ideal.span ({star z}:Set EisensteinInteger)
    rw [Ideal.mem_span_singleton,f4_dvd]
  · intro he
    have hz : eisensteinOmega-2∈RingHom.ker f2.toRingHom := h2
    rw [he] at hz
    change f4 (eisensteinOmega-2)=0 at hz
    rw [h4] at hz
    exact (show (2:ZMod 7)≠0 by decide) hz

end MathLibrary.ClassicalNumberTheory
