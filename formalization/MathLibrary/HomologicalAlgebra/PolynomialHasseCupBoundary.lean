import MathLibrary.HomologicalAlgebra.HochschildBinaryInsertion
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.CharP.Two

/-! The derivative cup-square is a genuine nonzero Hochschild cochain,
but its primitive is minus the second Hasse derivative. No division
by 2 is needed, including in characteristic two. -/
set_option autoImplicit false
open Polynomial
namespace MathLibrary.HomologicalAlgebra.PolynomialHasseCupBoundary
open HochschildBinaryInsertion

variable (k : Type*) [Field k]

abbrev A := k[X]
abbrev C1 := A k →ₗ[k] A k
abbrev C2 := Binary k (A k)

/-- In the outer variable t, this is f(x+t) with coefficient ring k[x]. -/
noncomputable def shifted (f : A k) : (A k)[X] :=
  Polynomial.taylor (Polynomial.X : A k) (f.map Polynomial.C)

theorem hasse_map_eval (n : ℕ) (f : A k) :
    (Polynomial.hasseDeriv n (f.map (Polynomial.C : k →+* A k))).eval
      (Polynomial.X : A k) = Polynomial.hasseDeriv n f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial m r =>
    simp only [Polynomial.map_monomial, Polynomial.hasseDeriv_monomial,
      Polynomial.eval_monomial, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial]

theorem shifted_coeff (n : ℕ) (f : A k) :
    (shifted k f).coeff n = Polynomial.hasseDeriv n f := by
  rw [shifted, Polynomial.taylor_coeff, hasse_map_eval]

noncomputable def D : C1 k := Polynomial.derivative
noncomputable def H : C1 k := Polynomial.hasseDeriv 2
noncomputable def primitive : C1 k := -(H k)

theorem D_coeff (f : A k) : (shifted k f).coeff 1 = D k f := by
  rw [shifted_coeff, Polynomial.hasseDeriv_one', D]

theorem H_coeff (f : A k) : (shifted k f).coeff 2 = H k f :=
  shifted_coeff k 2 f

theorem H_product (f g : A k) :
    H k (f*g) = f * H k g + D k f * D k g + H k f * g := by
  change Polynomial.hasseDeriv 2 (f*g) = _
  rw [Polynomial.hasseDeriv_mul]
  simp [Finset.Nat.sum_antidiagonal_succ, H, D]
  abel

noncomputable def cup (u v : C1 k) : C2 k :=
  (LinearMap.mul k (A k)).compl₁₂ u v

@[simp] theorem cup_apply (u v : C1 k) (f g : A k) :
    cup k u v f g = u f * v g := rfl

theorem primitive_boundary :
    ordinaryDifferentialOne k (A k) (primitive k) = cup k (D k) (D k) := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro g
  rw [ordinaryDifferentialOne_apply, cup_apply]
  simp only [primitive, LinearMap.neg_apply, mul_neg, neg_mul, sub_neg_eq_add, H_product]
  abel

theorem cup_on_X :
    cup k (D k) (D k) (Polynomial.X : A k) Polynomial.X = 1 := by
  simp [D]

theorem cup_nonzero : cup k (D k) (D k) ≠ 0 := by
  intro h
  have h' := LinearMap.congr_fun (LinearMap.congr_fun h (Polynomial.X : A k)) Polynomial.X
  rw [cup_on_X] at h'
  exact one_ne_zero h'

theorem cup_closed :
    ordinaryDifferential k (A k) (cup k (D k) (D k)) = 0 := by
  rw [← primitive_boundary]
  exact ordinaryDifferential_comp_one_eq_zero _ _ _

theorem primitive_charTwo [CharP k 2] : primitive k = H k := by
  apply LinearMap.ext
  intro f
  change -(H k f) = H k f
  exact CharTwo.neg_eq _

theorem charTwo_boundary [CharP k 2] :
    ordinaryDifferentialOne k (A k) (H k) = cup k (D k) (D k) := by
  rw [← primitive_charTwo, primitive_boundary]

end MathLibrary.HomologicalAlgebra.PolynomialHasseCupBoundary
