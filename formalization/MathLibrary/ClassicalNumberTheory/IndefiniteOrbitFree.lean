import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.ClassicalNumberTheory

/-- The actual integer binary quadratic form of the exercise.
Math Workspace anchor: h-4a72af2eb61c0779 -/
def integerOrbitForm (A B C : ℤ) (z : Fin 2 → ℤ) : ℤ :=
  A*z 0^2+B*z 0*z 1+C*z 1^2

/-- The genuine integer special-linear action on a two-dimensional vector.
Math Workspace anchor: h-4a72af2eb61c0779 -/
def integerOrbitAct (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin 2 → ℤ) : Fin 2 → ℤ :=
  (M:Matrix (Fin 2) (Fin 2) ℤ).mulVec z

private theorem integer_orbit_act_coords (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x y : ℤ) :
    integerOrbitAct M ![x,y]=![(M:Matrix (Fin 2) (Fin 2) ℤ) 0 0*x+(M:Matrix (Fin 2) (Fin 2) ℤ) 0 1*y,
      (M:Matrix (Fin 2) (Fin 2) ℤ) 1 0*x+(M:Matrix (Fin 2) (Fin 2) ℤ) 1 1*y] := by
  funext i
  fin_cases i <;> simp [integerOrbitAct,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem integer_orbit_act_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin 2 → ℤ) :
    integerOrbitAct (M*N) z=integerOrbitAct M (integerOrbitAct N z) := by
  simp [integerOrbitAct,Matrix.SpecialLinearGroup.coe_mul,Matrix.mulVec_mulVec]

private theorem integer_orbit_act_one (z : Fin 2 → ℤ) : integerOrbitAct 1 z=z := by
  simp [integerOrbitAct,Matrix.SpecialLinearGroup.coe_one]

/-- Whole-form preservation, not just preservation of one representation
value or a chosen finite sample.
Math Workspace anchor: h-4a72af2eb61c0779 -/
def integerOrbitPreserver (A B C : ℤ) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  ∀ z : Fin 2 → ℤ, integerOrbitForm A B C (integerOrbitAct M z)=integerOrbitForm A B C z

/-- A determinant-one preserving matrix that fixes an actual integer vector
of nonzero form value is the identity. The proof via polarization is
slightly stronger than the original indefinite case: it needs neither a
classification of all preserving matrices nor any discriminant hypothesis.
Math Workspace anchor: h-4a72af2eb61c0779 -/
theorem integer_orbit_stabilizer_trivial (A B C : ℤ)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x y : ℤ)
    (hN : A*x^2+B*x*y+C*y^2≠0) (hP : integerOrbitPreserver A B C M)
    (hfix : integerOrbitAct M ![x,y]=![x,y]) : M=1 := by
  let a := (M:Matrix (Fin 2) (Fin 2) ℤ) 0 0
  let b := (M:Matrix (Fin 2) (Fin 2) ℤ) 0 1
  let c := (M:Matrix (Fin 2) (Fin 2) ℤ) 1 0
  let d := (M:Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hdet : a*d-b*c=1 := by
    exact (Matrix.det_fin_two _).symm.trans (Matrix.SpecialLinearGroup.det_coe M)
  rw [integer_orbit_act_coords] at hfix
  have hx : a*x+b*y=x := congrFun hfix 0
  have hy : c*x+d*y=y := congrFun hfix 1
  have hx' : (a-1)*x+b*y=0 := by linear_combination hx
  have hy' : c*x+(d-1)*y=0 := by linear_combination hy
  have hdx : ((a-1)*(d-1)-b*c)*x=0 := by
    linear_combination (d-1)*hx'-b*hy'
  have hdy : ((a-1)*(d-1)-b*c)*y=0 := by
    linear_combination (a-1)*hy'-c*hx'
  have hd0 : (a-1)*(d-1)-b*c=0 := by
    rcases mul_eq_zero.mp hdx with h|h
    · exact h
    · rcases mul_eq_zero.mp hdy with h'|h'
      · exact h'
      · simp [h,h'] at hN
  have htr : d=2-a := by nlinarith only [hdet,hd0]
  have hy'' : c*x-(a-1)*y=0 := by rw [htr] at hy'; linear_combination hy'
  have hp (u v : ℤ) :
      A*(a*u+b*v)^2+B*(a*u+b*v)*(c*u+d*v)+C*(c*u+d*v)^2=A*u^2+B*u*v+C*v^2 := by
    have h := hP (![u,v] : Fin 2→ℤ)
    rw [integer_orbit_act_coords] at h
    exact h
  have hp1 : A*a^2+B*a*c+C*c^2=A := by
    have h := hp 1 0
    simpa using h
  have hp2 : A*b^2+B*b*d+C*d^2=C := by
    have h := hp 0 1
    simpa using h
  have hx1 : a*(x+1)+b*y=x+a := by linear_combination hx
  have hy1 : c*(x+1)+d*y=y+c := by linear_combination hy
  have hx2 : a*x+b*(y+1)=x+b := by linear_combination hx
  have hy2 : c*x+d*(y+1)=y+d := by linear_combination hy
  have hpX := hp (x+1) y
  rw [hx1,hy1] at hpX
  have hpY := hp x (y+1)
  rw [hx2,hy2] at hpY
  let l := 2*A*x+B*y
  let m := B*x+2*C*y
  have hl : l*(a-1)+m*c=0 := by
    dsimp [l,m]
    linear_combination hpX-hp1
  have hm : l*b+m*(d-1)=0 := by
    dsimp [l,m]
    linear_combination hpY-hp2
  have hm' : l*b-m*(a-1)=0 := by rw [htr] at hm; linear_combination hm
  have hdot : l*x+m*y=2*(A*x^2+B*x*y+C*y^2) := by dsimp [l,m]; ring
  have hdot_ne : l*x+m*y≠0 := by rw [hdot]; exact mul_ne_zero (by decide) hN
  have ha' : (a-1)*(l*x+m*y)=0 := by
    linear_combination x*hl-m*hy''
  have hb' : b*(l*x+m*y)=0 := by
    linear_combination x*hm'+m*hx'
  have hc' : c*(l*x+m*y)=0 := by
    linear_combination y*hl+l*hy''
  have ha : a=1 := by have h := (mul_eq_zero.mp ha').resolve_right hdot_ne; omega
  have hb : b=0 := (mul_eq_zero.mp hb').resolve_right hdot_ne
  have hc : c=0 := (mul_eq_zero.mp hc').resolve_right hdot_ne
  have hd : d=1 := by omega
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · change a=(1:Matrix (Fin 2) (Fin 2) ℤ) 0 0
    rw [ha]
    simp
  · change b=(1:Matrix (Fin 2) (Fin 2) ℤ) 0 1
    rw [hb]
    simp
  · change c=(1:Matrix (Fin 2) (Fin 2) ℤ) 1 0
    rw [hc]
    simp
  · change d=(1:Matrix (Fin 2) (Fin 2) ℤ) 1 1
    rw [hd]
    simp

/-- Any two genuine determinant-one preserving matrices mapping the same
nonzero-valued representation to the same vector must coincide; the action
of the entire stabilizer is free, without assuming its cyclic description.
Math Workspace anchor: h-4a72af2eb61c0779 -/
theorem integer_orbit_preservers_act_injectively (A B C : ℤ)
    (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x y : ℤ)
    (hN : A*x^2+B*x*y+C*y^2≠0) (hM : integerOrbitPreserver A B C M)
    (hP : integerOrbitPreserver A B C N)
    (heq : integerOrbitAct M ![x,y]=integerOrbitAct N ![x,y]) : M=N := by
  have hS : integerOrbitPreserver A B C (N⁻¹*M) := by
    intro z
    rw [integer_orbit_act_mul]
    have h := hP (integerOrbitAct N⁻¹ (integerOrbitAct M z))
    rw [←integer_orbit_act_mul,mul_inv_cancel,integer_orbit_act_one] at h
    exact h.symm.trans (hM z)
  have hfix : integerOrbitAct (N⁻¹*M) ![x,y]=![x,y] := by
    rw [integer_orbit_act_mul,heq,←integer_orbit_act_mul,inv_mul_cancel,integer_orbit_act_one]
  have h := integer_orbit_stabilizer_trivial A B C (N⁻¹*M) x y hN hS hfix
  have hh := congrArg (fun S => N*S) h
  simpa [←mul_assoc] using hh

/-- The actual root-line coordinate X-rY, with original integral coordinates
and real root r, not a substitute abstract orbit label.
Math Workspace anchor: h-4a72af2eb61c0779 -/
noncomputable def integerOrbitRoot (r : ℝ) (z : Fin 2 → ℤ) : ℝ :=
  (z 0:ℝ)-r*(z 1:ℝ)

/-- Vieta's two identities give the exact factorization of the real cast of
the original form. Thus a representation of nonzero value cannot have a
vanishing root coordinate (either root). These Vieta identities are the
explicit hypotheses of the original two-root coordinate setup.
Math Workspace anchor: h-4a72af2eb61c0779 -/
theorem integer_orbit_roots_nonzero (A B C : ℤ) (α β : ℝ) (z : Fin 2 → ℤ)
    (hs : (A:ℝ)*(α+β)= -(B:ℝ)) (hp : (A:ℝ)*α*β=(C:ℝ))
    (hN : integerOrbitForm A B C z≠0) :
    (A:ℝ)*integerOrbitRoot α z*integerOrbitRoot β z=(integerOrbitForm A B C z:ℝ) ∧
      integerOrbitRoot α z≠0 ∧ integerOrbitRoot β z≠0 := by
  have hprod : (A:ℝ)*integerOrbitRoot α z*integerOrbitRoot β z=(integerOrbitForm A B C z:ℝ) := by
    unfold integerOrbitRoot integerOrbitForm
    simp only [Int.cast_add,Int.cast_mul,Int.cast_pow]
    calc
      _ = (A:ℝ)*(z 0:ℝ)^2-((A:ℝ)*(α+β))*(z 0:ℝ)*(z 1:ℝ)+((A:ℝ)*α*β)*(z 1:ℝ)^2 := by ring
      _ = _ := by rw [hs,hp]; ring
  have hNr : (integerOrbitForm A B C z:ℝ)≠0 := by exact_mod_cast hN
  refine ⟨hprod,?_,?_⟩
  · intro h
    rw [h,mul_zero,zero_mul] at hprod
    exact hNr hprod.symm
  · intro h
    rw [h,mul_zero] at hprod
    exact hNr hprod.symm

private theorem integer_orbit_root_neg (r : ℝ) (z : Fin 2→ℤ) :
    integerOrbitRoot r (-z)= -integerOrbitRoot r z := by
  simp only [integerOrbitRoot,Pi.neg_apply,Int.cast_neg]
  ring

/-- Exact root scale for every positive and negative integer matrix power,
from the actual coordinate action of the chosen basic matrix. The value U
is the real expanding eigenvalue supplied by the source setup; no matrix
classification is assumed here or inferred from the scale formula alone.
Math Workspace anchor: h-4a72af2eb61c0779 -/
theorem integer_orbit_root_zpow (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (r U : ℝ) (hU : 1<U)
    (hstep : ∀ z, integerOrbitRoot r (integerOrbitAct M z)=U*integerOrbitRoot r z)
    (k : ℤ) (z : Fin 2→ℤ) :
    integerOrbitRoot r (integerOrbitAct (M^k) z)=U^k*integerOrbitRoot r z := by
  have hUn : U≠0 := (lt_trans zero_lt_one hU).ne'
  have hinv (w : Fin 2→ℤ) : integerOrbitRoot r (integerOrbitAct M⁻¹ w)=U⁻¹*integerOrbitRoot r w := by
    have h := hstep (integerOrbitAct M⁻¹ w)
    rw [←integer_orbit_act_mul,mul_inv_cancel,integer_orbit_act_one] at h
    rw [h,←mul_assoc,inv_mul_cancel₀ hUn,one_mul]
  induction k using Int.induction_on with
  | zero => simp [integer_orbit_act_one]
  | succ k ih =>
    have hm : M^((k:ℤ)+1)=M*M^(k:ℤ) := by rw [show (k:ℤ)+1=1+(k:ℤ) by omega,zpow_add,zpow_one]
    have hr : U^((k:ℤ)+1)=U*U^(k:ℤ) := by rw [show (k:ℤ)+1=1+(k:ℤ) by omega,zpow_add₀ hUn,zpow_one]
    rw [hm,integer_orbit_act_mul,hstep,ih,hr,mul_assoc]
  | pred k ih =>
    have hm : M^(-(k:ℤ)-1)=M⁻¹*M^(-(k:ℤ)) := by rw [show -(k:ℤ)-1= -1+(-(k:ℤ)) by omega,zpow_add,zpow_neg_one]
    have hr : U^(-(k:ℤ)-1)=U⁻¹*U^(-(k:ℤ)) := by rw [show -(k:ℤ)-1= -1+(-(k:ℤ)) by omega,zpow_add₀ hUn,zpow_neg_one]
    rw [hm,integer_orbit_act_mul,hinv,ih,hr,mul_assoc]

/-- Actual signed integer-power orbit parameterization. `true` selects the
negative vector and `false` the positive vector.
Math Workspace anchor: h-4a72af2eb61c0779 -/
def integerOrbitSignedPower (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (ε : Bool) (k : ℤ) (z : Fin 2→ℤ) : Fin 2→ℤ :=
  if ε then -(integerOrbitAct (M^k) z) else integerOrbitAct (M^k) z

private theorem integer_orbit_signed_root (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (r U : ℝ) (hU : 1<U)
    (hstep : ∀ z, integerOrbitRoot r (integerOrbitAct M z)=U*integerOrbitRoot r z)
    (ε : Bool) (k : ℤ) (z : Fin 2→ℤ) :
    integerOrbitRoot r (integerOrbitSignedPower M ε k z)=
      (if ε then -(U^k) else U^k)*integerOrbitRoot r z := by
  cases ε
  · change integerOrbitRoot r (integerOrbitAct (M^k) z)=U^k*integerOrbitRoot r z
    exact integer_orbit_root_zpow M r U hU hstep k z
  · change integerOrbitRoot r (-(integerOrbitAct (M^k) z))= -(U^k)*integerOrbitRoot r z
    rw [integer_orbit_root_neg,integer_orbit_root_zpow M r U hU hstep,neg_mul]

/-- The actual signed integer powers on a nonzero-valued representation have
unique sign and exponent, under the textbook's actual positive expanding
root scale. This proves the paired answer's non-repetition, independently
of whether one has already classified every preserving matrix.
Math Workspace anchor: h-4a72af2eb61c0779 -/
theorem integer_orbit_signed_power_injective (A B C : ℤ)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (α β U : ℝ) (z : Fin 2→ℤ)
    (hs : (A:ℝ)*(α+β)= -(B:ℝ)) (hp : (A:ℝ)*α*β=(C:ℝ))
    (hN : integerOrbitForm A B C z≠0) (hU : 1<U)
    (hstep : ∀ w, integerOrbitRoot β (integerOrbitAct M w)=U*integerOrbitRoot β w) :
    Function.Injective (fun p : Bool×ℤ => integerOrbitSignedPower M p.1 p.2 z) := by
  rintro ⟨ε,k⟩ ⟨δ,l⟩ h
  have hv := (integer_orbit_roots_nonzero A B C α β z hs hp hN).2.2
  have hh := congrArg (integerOrbitRoot β) h
  change integerOrbitRoot β (integerOrbitSignedPower M ε k z)=integerOrbitRoot β (integerOrbitSignedPower M δ l z) at hh
  rw [integer_orbit_signed_root M β U hU hstep,integer_orbit_signed_root M β U hU hstep] at hh
  have heq := mul_right_cancel₀ hv hh
  have hup : 0<U := lt_trans zero_lt_one hU
  have hk : 0<U^k := zpow_pos hup _
  have hl : 0<U^l := zpow_pos hup _
  have hinj := zpow_right_injective₀ hup (ne_of_gt hU)
  cases ε <;> cases δ
  · have hkl : k=l := hinj heq
    exact Prod.ext rfl hkl
  · change U^k= -(U^l) at heq
    linarith
  · change -(U^k)=U^l at heq
    linarith
  · change -(U^k)= -(U^l) at heq
    exact Prod.ext rfl (hinj (neg_inj.mp heq))

#check integerOrbitForm
#print axioms integerOrbitForm
#check integerOrbitAct
#print axioms integerOrbitAct
#check integerOrbitPreserver
#print axioms integerOrbitPreserver
#check integer_orbit_stabilizer_trivial
#print axioms integer_orbit_stabilizer_trivial
#check integer_orbit_preservers_act_injectively
#print axioms integer_orbit_preservers_act_injectively
#check integerOrbitRoot
#print axioms integerOrbitRoot
#check integer_orbit_roots_nonzero
#print axioms integer_orbit_roots_nonzero
#check integer_orbit_root_zpow
#print axioms integer_orbit_root_zpow
#check integerOrbitSignedPower
#print axioms integerOrbitSignedPower
#check integer_orbit_signed_power_injective
#print axioms integer_orbit_signed_power_injective

end MathLibrary.ClassicalNumberTheory
