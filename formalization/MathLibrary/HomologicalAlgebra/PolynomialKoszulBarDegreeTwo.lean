import MathLibrary.HomologicalAlgebra.RawBarLowContraction
import MathLibrary.HomologicalAlgebra.FreeAlgebraBimoduleProjectivity
import Mathlib.Algebra.MvPolynomial.Eval

/-! Actual degree-two Koszul-to-bar generator identity for two variables,
including the distinction between the two outer polynomial actions. -/
set_option autoImplicit false
open scoped TensorProduct
open MulOpposite
namespace MathLibrary.HomologicalAlgebra.PolynomialKoszulBarDegreeTwo
open scoped FreeAlgebraBimoduleProjectivity
open FreeAlgebraBimoduleProjectivity

section General
variable (k : Type*) [Field k] (A : Type*) [CommRing A] [Algebra k A]

abbrev E := Envelop k A
abbrev B1 := RawBarLowContraction.B1 k A
abbrev B2 := RawBarLowContraction.B2 k A

def leftVariable (a : A) : E k A := a ⊗ₜ[k] op (1 : A)
def rightVariable (a : A) : E k A := (1 : A) ⊗ₜ[k] op a
def delta (a : A) : E k A := leftVariable k A a - rightVariable k A a

def barGenerator (a : A) : B1 k A := (1 : A) ⊗ₜ[k] (a ⊗ₜ[k] (1 : A))
def barPair (a b : A) : B2 k A := (1 : A) ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (1 : A)))
def phi2 (u v : A) : B2 k A := barPair k A u v - barPair k A v u

@[simp] theorem left_action (a b : A) :
    leftVariable k A a • barGenerator k A b = a ⊗ₜ[k] (b ⊗ₜ[k] (1 : A)) := by
  change (a ⊗ₜ[k] op (1 : A) : E k A) • ((1 : A) ⊗ₜ[k] (b ⊗ₜ[k] (1 : A))) = _
  rw [mark_smul_tmul]
  simp

@[simp] theorem right_action (a b : A) :
    rightVariable k A a • barGenerator k A b = (1 : A) ⊗ₜ[k] (b ⊗ₜ[k] a) := by
  change ((1 : A) ⊗ₜ[k] op a : E k A) • ((1 : A) ⊗ₜ[k] (b ⊗ₜ[k] (1 : A))) = _
  rw [mark_smul_tmul]
  simp

/-- Coordinates in the rank-two Koszul term, with ordered basis e_u,e_v. -/
def boundary2 (u v : A) : E k A × E k A :=
  (- delta k A v, delta k A u)

/-- Degree-one comparison extended linearly from both basis vectors. -/
noncomputable def phi1 (u v : A) :
    E k A × E k A →ₗ[E k A] B1 k A where
  toFun z := z.1 • barGenerator k A u + z.2 • barGenerator k A v
  map_add' x y := by
    change (x.1+y.1) • barGenerator k A u + (x.2+y.2) • barGenerator k A v = _
    rw [add_smul, add_smul]
    abel
  map_smul' r z := by
    change (r*z.1) • barGenerator k A u + (r*z.2) • barGenerator k A v =
      r • (z.1 • barGenerator k A u + z.2 • barGenerator k A v)
    rw [smul_add, mul_smul, mul_smul]

@[simp] theorem phi1_eu (u v : A) :
    phi1 k A u v (1,0) = barGenerator k A u := by
  change (1 : E k A) • barGenerator k A u + (0 : E k A) • barGenerator k A v = _
  rw [(markModule k A A).zero_smul, one_smul, add_zero]

@[simp] theorem phi1_ev (u v : A) :
    phi1 k A u v (0,1) = barGenerator k A v := by
  change (0 : E k A) • barGenerator k A u + (1 : E k A) • barGenerator k A v = _
  rw [(markModule k A A).zero_smul, one_smul, zero_add]

theorem six_terms (u v : A) :
    RawBarLowContraction.d2 k A (phi2 k A u v) =
      u ⊗ₜ[k] (v ⊗ₜ[k] (1 : A)) - (1 : A) ⊗ₜ[k] ((u*v) ⊗ₜ[k] (1 : A)) +
      (1 : A) ⊗ₜ[k] (u ⊗ₜ[k] v) -
      v ⊗ₜ[k] (u ⊗ₜ[k] (1 : A)) + (1 : A) ⊗ₜ[k] ((v*u) ⊗ₜ[k] (1 : A)) -
      (1 : A) ⊗ₜ[k] (v ⊗ₜ[k] u) := by
  simp only [phi2, barPair, map_sub, RawBarLowContraction.d2_tmul, one_mul, mul_one]
  abel

theorem four_terms (u v : A) :
    RawBarLowContraction.d2 k A (phi2 k A u v) =
      delta k A u • barGenerator k A v - delta k A v • barGenerator k A u := by
  rw [six_terms]
  rw [mul_comm v u]
  simp only [delta, sub_smul, left_action, right_action]
  abel

theorem generator_chain_identity (u v : A) :
    RawBarLowContraction.d2 k A (phi2 k A u v) = phi1 k A u v (boundary2 k A u v) := by
  rw [four_terms]
  change _ = (- delta k A v) • barGenerator k A u + delta k A u • barGenerator k A v
  rw [neg_smul]
  abel

theorem same_diagonal_action (u a : A) :
    leftVariable k A u • a = rightVariable k A u • a := by
  change (u ⊗ₜ[k] op (1 : A) : E k A) • a = ((1 : A) ⊗ₜ[k] op u : E k A) • a
  rw [regular_bimodule_smul_tmul, regular_bimodule_smul_tmul, mul_one, one_mul, mul_comm u a]
end General

section Polynomial
variable (k : Type*) [Field k]
abbrev P := MvPolynomial (Fin 2) k
noncomputable def u : P k := MvPolynomial.X 0
noncomputable def v : P k := MvPolynomial.X 1

noncomputable def eval0 : P k →ₗ[k] k :=
  (MvPolynomial.aeval (fun _ : Fin 2 => (0 : k))).toLinearMap
noncomputable def evalU : P k →ₗ[k] k :=
  (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (1 : k) else 0)).toLinearMap
noncomputable def evalV : P k →ₗ[k] k :=
  (MvPolynomial.aeval (fun i : Fin 2 => if i = 1 then (1 : k) else 0)).toLinearMap

/-- Evaluation functional distinguishing the two placements of u on (1|v|1). -/
noncomputable def probe : B1 k (P k) →ₗ[k] k :=
  TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (evalU k)
    (TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (evalV k) (eval0 k))))

@[simp] theorem probe_tmul (a b c : P k) :
    probe k (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = evalU k a * (evalV k b * eval0 k c) := by
  simp [probe]

theorem distinct_outer_actions :
    leftVariable k (P k) (u k) • barGenerator k (P k) (v k) ≠
      rightVariable k (P k) (u k) • barGenerator k (P k) (v k) := by
  intro h
  have he := congrArg (probe k) h
  rw [left_action, right_action, probe_tmul, probe_tmul] at he
  simp [evalU, evalV, eval0, u, v] at he

theorem distinct_outer_variables :
    leftVariable k (P k) (u k) ≠ rightVariable k (P k) (u k) := by
  intro h
  exact distinct_outer_actions k (congrArg (fun r : E k (P k) =>
    r • barGenerator k (P k) (v k)) h)

theorem polynomial_chain_identity :
    RawBarLowContraction.d2 k (P k) (phi2 k (P k) (u k) (v k)) =
      phi1 k (P k) (u k) (v k) (boundary2 k (P k) (u k) (v k)) :=
  generator_chain_identity k (P k) (u k) (v k)

end Polynomial
end MathLibrary.HomologicalAlgebra.PolynomialKoszulBarDegreeTwo
