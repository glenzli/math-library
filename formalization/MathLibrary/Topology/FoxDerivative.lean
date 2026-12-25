import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.AddAut
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Topology

noncomputable section

variable {ι : Type*}

local notation "F" => FreeGroup ι
local notation "R" => MonoidAlgebra ℤ (FreeGroup ι)

private def left_action : F →* MulAut (Multiplicative R) where
  toFun w := AddEquiv.toMultiplicative
    (AddAut.mulLeft ((MonoidAlgebra.of ℤ F).toHomUnits w))
  map_one' := by
    apply MulEquiv.ext
    intro a
    change MonoidAlgebra.of ℤ F 1 * a.toAdd = a.toAdd
    rw [map_one, one_mul]
  map_mul' u v := by
    apply MulEquiv.ext
    intro a
    change MonoidAlgebra.of ℤ F (u * v) * a.toAdd =
      MonoidAlgebra.of ℤ F u * (MonoidAlgebra.of ℤ F v * a.toAdd)
    rw [map_mul, mul_assoc]

section GroupRingDerivative

variable [DecidableEq ι]

private def fox_lift (j : ι) :
    F →* SemidirectProduct (Multiplicative R) F left_action :=
  FreeGroup.lift fun i =>
    ⟨Multiplicative.ofAdd (if i = j then 1 else 0), FreeGroup.of i⟩

private theorem fox_lift_right (j : ι) (w : F) :
    (fox_lift j w).right = w := by
  have h : SemidirectProduct.rightHom.comp (fox_lift j) = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro i
    simp [fox_lift]
  exact DFunLike.congr_fun h w

/-- The Fox derivative in the fixed generator j, valued in the integral group ring. -/
def fox_derivative (j : ι) (w : F) : R :=
  (fox_lift j w).left.toAdd

@[simp] theorem fox_derivative_one (j : ι) :
    fox_derivative j (1 : F) = 0 := by
  simp [fox_derivative]

@[simp] theorem fox_derivative_of (i j : ι) :
    fox_derivative j (FreeGroup.of i) = if i = j then 1 else 0 := by
  simp [fox_derivative, fox_lift]

theorem fox_derivative_mul (j : ι) (u v : F) :
    fox_derivative j (u * v) =
      fox_derivative j u + MonoidAlgebra.of ℤ F u * fox_derivative j v := by
  unfold fox_derivative
  rw [map_mul, SemidirectProduct.mul_left, fox_lift_right]
  rfl

theorem fox_derivative_inv (j : ι) (w : F) :
    fox_derivative j w⁻¹ = -(MonoidAlgebra.of ℤ F w⁻¹ * fox_derivative j w) := by
  unfold fox_derivative
  rw [map_inv, SemidirectProduct.inv_left, fox_lift_right]
  change MonoidAlgebra.of ℤ F w⁻¹ * (-((fox_lift j w).left.toAdd)) =
    -(MonoidAlgebra.of ℤ F w⁻¹ * (fox_lift j w).left.toAdd)
  rw [mul_neg]

/-- Reducing a signed word by one cancellation leaves its derivative unchanged. -/
theorem fox_derivative_word_step (j : ι) {u v : List (ι × Bool)}
    (h : FreeGroup.Red.Step u v) :
    fox_derivative j (FreeGroup.mk u) = fox_derivative j (FreeGroup.mk v) :=
  congrArg (fox_derivative j) (Quot.sound h)

/-- The generator and product rules characterize the derivative on the free group. -/
theorem fox_derivative_unique (j : ι) (D : F → R) (h_one : D 1 = 0)
    (h_of : ∀ i, D (FreeGroup.of i) = if i = j then 1 else 0)
    (h_mul : ∀ u v, D (u * v) = D u + MonoidAlgebra.of ℤ F u * D v) :
    D = fox_derivative j := by
  let f : F →* SemidirectProduct (Multiplicative R) F left_action :=
    { toFun := fun w => ⟨Multiplicative.ofAdd (D w), w⟩
      map_one' := by
        apply SemidirectProduct.ext
        · exact h_one
        · rfl
      map_mul' u v := by
        apply SemidirectProduct.ext
        · exact h_mul u v
        · rfl }
  have hf : f = fox_lift j := by
    apply FreeGroup.ext_hom
    intro i
    rw [fox_lift, FreeGroup.lift_apply_of]
    exact SemidirectProduct.ext (h_of i) rfl
  funext w
  exact congrArg (fun p => p.left.toAdd) (DFunLike.congr_fun hf w)

/-- Integral-linear extension of the derivative to arbitrary group-ring elements. -/
def fox_linear (j : ι) : R →ₗ[ℤ] R :=
  (MonoidAlgebra.liftNC (Int.castAddHom R) (fox_derivative j)).toIntLinearMap

@[simp] theorem fox_linear_single (j : ι) (w : F) (n : ℤ) :
    fox_linear j (MonoidAlgebra.single w n) = n • fox_derivative j w := by
  change MonoidAlgebra.liftNC (Int.castAddHom R) (fox_derivative j)
    (MonoidAlgebra.single w n) = _
  rw [MonoidAlgebra.liftNC_single]
  exact Int.cast_smul_eq_zsmul R n (fox_derivative j w)

end GroupRingDerivative

/-- The exponent homomorphism sending every positive generator to one in the additive integers. -/
def exponent_hom : F →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)

def exponent_sum (w : F) : ℤ :=
  (exponent_hom w).toAdd

@[simp] theorem exponent_sum_one :
    exponent_sum (1 : F) = 0 :=
  congrArg Multiplicative.toAdd (map_one exponent_hom)

@[simp] theorem exponent_sum_of (i : ι) :
    exponent_sum (FreeGroup.of i) = 1 := by
  simp [exponent_sum, exponent_hom]

@[simp] theorem exponent_sum_mul (u v : F) :
    exponent_sum (u * v) = exponent_sum u + exponent_sum v :=
  congrArg Multiplicative.toAdd (map_mul exponent_hom u v)

@[simp] theorem exponent_sum_inv (u : F) :
    exponent_sum u⁻¹ = -exponent_sum u :=
  congrArg Multiplicative.toAdd (map_inv exponent_hom u)

local notation "L" => LaurentPolynomial ℤ

/-- A word maps to the Laurent monomial whose exponent is its total signed exponent. -/
def word_monomial : F →* L :=
  (AddMonoidAlgebra.of ℤ ℤ).comp exponent_hom

theorem word_monomial_eq (w : F) :
    word_monomial w = LaurentPolynomial.T (exponent_sum w) := rfl

/-- The group-ring homomorphism induced by the integer exponent map. -/
def laurent_projection : R →ₐ[ℤ] L :=
  MonoidAlgebra.lift ℤ L F word_monomial

@[simp] theorem laurent_projection_of (w : F) :
    laurent_projection (MonoidAlgebra.of ℤ F w) = word_monomial w := by
  rw [laurent_projection, MonoidAlgebra.of_apply, MonoidAlgebra.lift_single]
  exact one_smul ℤ _

section ProjectedDerivative

variable [DecidableEq ι]

def projected_fox (j : ι) (w : F) : L :=
  laurent_projection (fox_derivative j w)

@[simp] theorem projected_fox_one (j : ι) :
    projected_fox j (1 : F) = 0 := by
  simp [projected_fox]

@[simp] theorem projected_fox_of (i j : ι) :
    projected_fox j (FreeGroup.of i) = if i = j then 1 else 0 := by
  unfold projected_fox
  rw [fox_derivative_of]
  split <;> simp

theorem projected_fox_mul (j : ι) (u v : F) :
    projected_fox j (u * v) =
      projected_fox j u + word_monomial u * projected_fox j v := by
  simp only [projected_fox, fox_derivative_mul, map_add, map_mul, laurent_projection_of]

theorem projected_fox_inv (j : ι) (w : F) :
    projected_fox j w⁻¹ = -(word_monomial w⁻¹ * projected_fox j w) := by
  simp only [projected_fox, fox_derivative_inv, map_neg, map_mul, laurent_projection_of]

/-- Appending one positive edge adds its prefix level in the matching coordinate. -/
theorem projected_fox_append_of (i j : ι) (w : F) :
    projected_fox j (w * FreeGroup.of i) =
      projected_fox j w + LaurentPolynomial.T (exponent_sum w) * (if i = j then 1 else 0) := by
  rw [projected_fox_mul, projected_fox_of, word_monomial_eq]

/-- Appending a negative edge subtracts the monomial for the level reached by the step. -/
theorem projected_fox_append_inv_of (i j : ι) (w : F) :
    projected_fox j (w * (FreeGroup.of i)⁻¹) =
      projected_fox j w -
        LaurentPolynomial.T (exponent_sum w - 1) * (if i = j then 1 else 0) := by
  rw [projected_fox_mul, projected_fox_inv, projected_fox_of]
  simp only [word_monomial_eq, exponent_sum_inv, exponent_sum_of, mul_neg, ← mul_assoc,
    ← LaurentPolynomial.T_sub, ← sub_eq_add_neg]

/-- Summing the coordinate edge chains and applying their endpoint boundary telescopes. -/
theorem projected_fox_endpoint [Fintype ι] (w : F) :
    (LaurentPolynomial.T 1 - 1) * ∑ j, projected_fox j w = word_monomial w - 1 := by
  induction w using FreeGroup.induction_on with
  | C1 =>
      simp
  | of i =>
      simp [word_monomial_eq]
  | inv_of i ih =>
      simp only [projected_fox_inv, Finset.sum_neg_distrib, ← Finset.mul_sum]
      have h : word_monomial (FreeGroup.of i)⁻¹ * word_monomial (FreeGroup.of i) = 1 := by
        rw [← map_mul, inv_mul_cancel, map_one]
      calc
        _ = -(word_monomial (FreeGroup.of i)⁻¹ *
          ((LaurentPolynomial.T 1 - 1) * ∑ j, projected_fox j (FreeGroup.of i))) := by ring
        _ = word_monomial (FreeGroup.of i)⁻¹ - 1 := by
          rw [ih, mul_sub, h]
          ring
  | mul u v hu hv =>
      simp only [projected_fox_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ = (LaurentPolynomial.T 1 - 1) * (∑ j, projected_fox j u) +
          word_monomial u * ((LaurentPolynomial.T 1 - 1) * ∑ j, projected_fox j v) := by ring
        _ = word_monomial (u * v) - 1 := by
          rw [hu, hv, map_mul]
          ring

/-- Conjugating a word of total exponent zero multiplies every projected coordinate by one unit. -/
theorem projected_fox_conjugate_closed (j : ι) (u r : F) (hr : exponent_sum r = 0) :
    projected_fox j (u * r * u⁻¹) = word_monomial u * projected_fox j r := by
  have hr' : word_monomial r = 1 := by
    rw [word_monomial_eq, hr, LaurentPolynomial.T_zero]
  have hu : word_monomial u * word_monomial u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  simp only [projected_fox_mul, map_mul, hr', mul_one, projected_fox_inv, mul_neg,
    ← mul_assoc, hu, one_mul]
  ring

/-- Inverting a word of total exponent zero negates the projected column. -/
theorem projected_fox_inv_closed (j : ι) (r : F) (hr : exponent_sum r = 0) :
    projected_fox j r⁻¹ = -projected_fox j r := by
  rw [projected_fox_inv, word_monomial_eq, exponent_sum_inv, hr, neg_zero,
    LaurentPolynomial.T_zero, one_mul]

theorem projected_fox_conjugate_span (u r : F) (hr : exponent_sum r = 0) :
    Submodule.span L {fun j : ι => projected_fox j (u * r * u⁻¹)} =
      Submodule.span L {fun j : ι => projected_fox j r} := by
  have h : (fun j : ι => projected_fox j (u * r * u⁻¹)) =
      word_monomial u • (fun j : ι => projected_fox j r) := by
    funext j
    exact projected_fox_conjugate_closed j u r hr
  rw [h]
  apply Submodule.span_singleton_smul_eq
  rw [word_monomial_eq]
  exact LaurentPolynomial.isUnit_T _

theorem projected_fox_inv_span (r : F) (hr : exponent_sum r = 0) :
    Submodule.span L {fun j : ι => projected_fox j r⁻¹} =
      Submodule.span L {fun j : ι => projected_fox j r} := by
  have h : (fun j : ι => projected_fox j r⁻¹) =
      (-1 : L) • (fun j : ι => projected_fox j r) := by
    funext j
    simpa only [Pi.smul_apply, neg_one_smul] using projected_fox_inv_closed j r hr
  rw [h]
  exact Submodule.span_singleton_smul_eq (isUnit_one.neg) _

omit [DecidableEq ι] in
/-- The three successive heights of the signed word x⁻¹ y x. -/
theorem inverse_y_x_levels (x y : ι) :
    exponent_sum ((FreeGroup.of x)⁻¹) = -1 ∧
      exponent_sum ((FreeGroup.of x)⁻¹ * FreeGroup.of y) = 0 ∧
      exponent_sum ((FreeGroup.of x)⁻¹ * FreeGroup.of y * FreeGroup.of x) = 1 := by
  simp

/-- Append the two positive edges after the negative step of x⁻¹ y x. -/
theorem projected_inverse_y_x (x y : ι) (h : x ≠ y) :
    projected_fox x ((FreeGroup.of x)⁻¹ * FreeGroup.of y * FreeGroup.of x) =
      1 - LaurentPolynomial.T (-1) ∧
    projected_fox y ((FreeGroup.of x)⁻¹ * FreeGroup.of y * FreeGroup.of x) =
      LaurentPolynomial.T (-1) := by
  constructor
  <;> rw [projected_fox_append_of, projected_fox_append_of, projected_fox_inv, word_monomial_eq]
  <;> simp [h, Ne.symm h, LaurentPolynomial.T_zero, sub_eq_add_neg, add_comm]

/-- The positive crossing relation has signed contributions at levels zero and one. -/
theorem projected_crossing_positive (u v w j : ι) :
    projected_fox j
        (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of w)⁻¹) =
      (1 - LaurentPolynomial.T 1) * (if u = j then 1 else 0) +
        LaurentPolynomial.T 1 * (if v = j then 1 else 0) - (if w = j then 1 else 0) := by
  rw [projected_fox_append_inv_of, projected_fox_append_inv_of, projected_fox_append_of,
    projected_fox_of]
  norm_num [exponent_sum_mul, exponent_sum_inv, exponent_sum_of, LaurentPolynomial.T_zero]
  by_cases h : u = j <;> simp [h]
  all_goals ring

/-- The negative crossing relation has signed contributions at levels minus one and zero. -/
theorem projected_crossing_negative (u v w j : ι) :
    projected_fox j
        ((FreeGroup.of u)⁻¹ * FreeGroup.of v * FreeGroup.of u * (FreeGroup.of w)⁻¹) =
      (1 - LaurentPolynomial.T (-1)) * (if u = j then 1 else 0) +
        LaurentPolynomial.T (-1) * (if v = j then 1 else 0) - (if w = j then 1 else 0) := by
  rw [projected_fox_append_inv_of, projected_fox_append_of, projected_fox_append_of,
    projected_fox_inv, projected_fox_of, word_monomial_eq]
  norm_num [exponent_sum_mul, exponent_sum_inv, exponent_sum_of, LaurentPolynomial.T_zero]
  by_cases h : u = j <;> simp [h]
  all_goals ring

/-- The free-group word for a signed crossing with upper label u and lower labels v and w. -/
def wirtinger_word (u v w : ι) (sign : ℤ) : F :=
  (FreeGroup.of u) ^ sign * FreeGroup.of v * (FreeGroup.of u) ^ (-sign) * (FreeGroup.of w)⁻¹

/-- The three projected entries and their zero sum for a crossing of either sign. -/
theorem projected_wirtinger_entries (u v w : ι) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (sign : ℤ) (hs : sign = 1 ∨ sign = -1) :
    let r := wirtinger_word u v w sign
    let monomial : L := LaurentPolynomial.T sign
    projected_fox u r = 1 - monomial ∧ projected_fox v r = monomial ∧
      projected_fox w r = -1 ∧
      projected_fox u r + projected_fox v r + projected_fox w r = 0 := by
  rcases hs with rfl | rfl
  <;> simp [wirtinger_word, projected_crossing_positive, projected_crossing_negative,
    huv, huw, hvw, Ne.symm huv, Ne.symm huw, Ne.symm hvw]

theorem projected_relation_boundary_zero [Fintype ι] (w : F) (h : exponent_sum w = 0) :
    (LaurentPolynomial.T 1 - 1) * ∑ j, projected_fox j w = 0 := by
  rw [projected_fox_endpoint, word_monomial_eq, h, LaurentPolynomial.T_zero, sub_self]

theorem projected_inverse_y_x_sum (x y : ι) (h : x ≠ y) :
    projected_fox x ((FreeGroup.of x)⁻¹ * FreeGroup.of y * FreeGroup.of x) +
    projected_fox y ((FreeGroup.of x)⁻¹ * FreeGroup.of y * FreeGroup.of x) = 1 := by
  rw [(projected_inverse_y_x x y h).1, (projected_inverse_y_x x y h).2]
  ring

end ProjectedDerivative

/-- The three positive relations from the chosen three-arc trefoil presentation. -/
def trefoil_relator : Fin 3 → FreeGroup (Fin 3) :=
  ![wirtinger_word 0 1 2 1, wirtinger_word 1 2 0 1, wirtinger_word 2 0 1 1]

theorem trefoil_fox_matrix :
    (fun i j : Fin 3 => projected_fox i (trefoil_relator j)) =
      !![1 - (LaurentPolynomial.T 1 : L), -1, LaurentPolynomial.T 1;
         LaurentPolynomial.T 1, 1 - LaurentPolynomial.T 1, -1;
         -1, LaurentPolynomial.T 1, 1 - LaurentPolynomial.T 1] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [trefoil_relator, wirtinger_word, projected_crossing_positive, Fin.ext_iff]

theorem trefoil_fox_column_sum (i : Fin 3) :
    (∑ j : Fin 3, projected_fox i (trefoil_relator j)) = 0 := by
  change (∑ j : Fin 3, (fun i j : Fin 3 => projected_fox i (trefoil_relator j)) i j) = 0
  rw [trefoil_fox_matrix]
  fin_cases i <;> norm_num [Fin.sum_univ_succ]
  all_goals ring

/-- Determinant of the first two rows and columns of the projected relation matrix. -/
theorem trefoil_fox_minor :
    Matrix.det !![projected_fox 0 (trefoil_relator 0), projected_fox 0 (trefoil_relator 1);
                 projected_fox 1 (trefoil_relator 0), projected_fox 1 (trefoil_relator 1)] =
      (1 - LaurentPolynomial.T 1 + LaurentPolynomial.T 2 : L) := by
  have h00 : projected_fox 0 (trefoil_relator 0) = 1 - LaurentPolynomial.T 1 :=
    congrFun (congrFun trefoil_fox_matrix 0) 0
  have h01 : projected_fox 0 (trefoil_relator 1) = -1 :=
    congrFun (congrFun trefoil_fox_matrix 0) 1
  have h10 : projected_fox 1 (trefoil_relator 0) = LaurentPolynomial.T 1 :=
    congrFun (congrFun trefoil_fox_matrix 1) 0
  have h11 : projected_fox 1 (trefoil_relator 1) = 1 - LaurentPolynomial.T 1 :=
    congrFun (congrFun trefoil_fox_matrix 1) 1
  have h : (LaurentPolynomial.T 2 : L) =
      LaurentPolynomial.T 1 * LaurentPolynomial.T 1 := LaurentPolynomial.T_add 1 1
  rw [Matrix.det_fin_two_of, h00, h01, h10, h11, h]
  ring

end

end MathLibrary.Topology
