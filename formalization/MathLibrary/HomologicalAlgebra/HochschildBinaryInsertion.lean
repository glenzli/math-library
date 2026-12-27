import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Tactic

/-!
# The suspended Hochschild differential on binary cochains (Exercise 32.2)

For an ungraded associative algebra the suspension has input degree -1 and a
binary cochain has degree 1. We use the actual curried spaces of multilinear
maps; the two insertions are genuine trilinear maps, not unrestricted functions.
-/

namespace MathLibrary.HomologicalAlgebra.HochschildBinaryInsertion

variable (k A : Type*) [Field k] [Ring A] [Algebra k A]

local instance : AddCommGroup (A →ₗ[k] A) := LinearMap.addCommGroup
local instance : Module k (A →ₗ[k] A) := LinearMap.module
local instance : AddCommGroup (A →ₗ[k] A →ₗ[k] A) := LinearMap.addCommGroup
local instance : Module k (A →ₗ[k] A →ₗ[k] A) := LinearMap.module

abbrev Binary := A →ₗ[k] A →ₗ[k] A
abbrev Ternary := A →ₗ[k] A →ₗ[k] A →ₗ[k] A

/-- Insert the binary cochain `p` into the first argument of `q`. -/
def insertLeft (q p : Binary k A) : Ternary k A where
  toFun a := q.comp (p a)
  map_add' a b := by ext x y; simp
  map_smul' r a := by ext x y; simp

/-- Insert the binary cochain `p` into the second argument of `q`. -/
def insertRight (q p : Binary k A) : Ternary k A where
  toFun a :=
    { toFun := fun b => (q a).comp (p b)
      map_add' := by intro b c; ext x; simp
      map_smul' := by intro r b; ext x; simp }
  map_add' a b := by ext x y; simp
  map_smul' r a := by ext x y; simp

theorem insertLeft_apply (q p : Binary k A) (a b c : A) :
    insertLeft k A q p a b c = q (p a b) c := rfl

theorem insertRight_apply (q p : Binary k A) (a b c : A) :
    insertRight k A q p a b c = q a (p b c) := rfl

/-- A binary suspension cochain crosses one suspended input of degree -1. -/
def secondSlotSign : k := (-1 : k) ^ (1 * (-1) : ℤ)

theorem secondSlotSign_eq : secondSlotSign k = -1 := by
  simp [secondSlotSign, zpow_neg]

/-- Both suspended binary cochains have degree one. -/
def exchangeSign : k := (-1 : k) ^ (1 * 1 : ℤ)

theorem exchangeSign_eq : exchangeSign k = -1 := by
  simp [exchangeSign]

def shiftedInsert (q p : Binary k A) : Ternary k A :=
  insertLeft k A q p + secondSlotSign k • insertRight k A q p

def shiftedBracket (q p : Binary k A) : Ternary k A :=
  shiftedInsert k A q p - exchangeSign k • shiftedInsert k A p q

def mulCochain : Binary k A := LinearMap.mul k A

theorem mulCochain_apply (a b : A) : mulCochain k A a b = a*b := rfl

/-- The suspended differential `[b₂,q]` in arity two. -/
def shiftedDifferential (q : Binary k A) : Ternary k A :=
  shiftedBracket k A (mulCochain k A) q

/-- The ordinary Hochschild differential, with the ordinary alternating signs. -/
def ordinaryDifferential (q : Binary k A) : Ternary k A :=
  insertRight k A (mulCochain k A) q - insertLeft k A q (mulCochain k A) +
    insertRight k A q (mulCochain k A) - insertLeft k A (mulCochain k A) q

theorem shiftedDifferential_apply (q : Binary k A) (a b c : A) :
    shiftedDifferential k A q a b c =
      q a b * c - a * q b c + q (a*b) c - q a (b*c) := by
  simp [shiftedDifferential, shiftedBracket, shiftedInsert, exchangeSign_eq, secondSlotSign_eq,
    insertLeft_apply, insertRight_apply, mulCochain_apply, sub_eq_add_neg]
  abel

theorem ordinaryDifferential_apply (q : Binary k A) (a b c : A) :
    ordinaryDifferential k A q a b c =
      a * q b c - q (a*b) c + q a (b*c) - q a b * c := by
  simp [ordinaryDifferential, insertLeft_apply, insertRight_apply, mulCochain_apply]

theorem shiftedDifferential_eq_neg_ordinary (q : Binary k A) :
    shiftedDifferential k A q = -ordinaryDifferential k A q := by
  ext a b c
  simp only [shiftedDifferential_apply, LinearMap.neg_apply, ordinaryDifferential_apply]
  abel

theorem multiply_is_closed_shifted :
    shiftedDifferential k A (mulCochain k A) = 0 := by
  ext a b c
  simp [shiftedDifferential_apply, mulCochain_apply, mul_assoc]

theorem multiply_is_closed_ordinary :
    ordinaryDifferential k A (mulCochain k A) = 0 := by
  ext a b c
  simp [ordinaryDifferential_apply, mulCochain_apply, mul_assoc]

/-- The usual degree-one differential, also on genuine multilinear cochains. -/
def ordinaryDifferentialOne (f : A →ₗ[k] A) : Binary k A where
  toFun a := ((mulCochain k A a).comp f) - f.comp (mulCochain k A a) +
    mulCochain k A (f a)
  map_add' a b := by
    ext x
    simp [mulCochain_apply]
    abel
  map_smul' r a := by
    ext x
    simp [mulCochain_apply, smul_sub, smul_add]

theorem ordinaryDifferentialOne_apply (f : A →ₗ[k] A) (a b : A) :
    ordinaryDifferentialOne k A f a b = a * f b - f (a*b) + f a * b := rfl

/-- The ordinary arity-one to arity-three part really squares to zero,
without a characteristic restriction. -/
theorem ordinaryDifferential_comp_one_eq_zero (f : A →ₗ[k] A) :
    ordinaryDifferential k A (ordinaryDifferentialOne k A f) = 0 := by
  ext a b c
  simp [ordinaryDifferential_apply, ordinaryDifferentialOne_apply, mul_add, add_mul,
    mul_sub, sub_mul, mul_assoc]
  abel

/-- The signed Hochschild formula gives a genuine linear operator on cochains. -/
def ordinaryDifferentialLinear : Binary k A →ₗ[k] Ternary k A where
  toFun := ordinaryDifferential k A
  map_add' q p := by
    ext a b c
    simp [ordinaryDifferential_apply, mul_add, add_mul]
    abel
  map_smul' r q := by
    ext a b c
    simp [ordinaryDifferential_apply, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_sub, smul_add]

/-- Sign comparison identifies the same cocycles, not merely pointwise formulas. -/
theorem shifted_closed_iff_ordinary_closed (q : Binary k A) :
    shiftedDifferential k A q = 0 ↔ ordinaryDifferential k A q = 0 := by
  rw [shiftedDifferential_eq_neg_ordinary, neg_eq_zero]

end MathLibrary.HomologicalAlgebra.HochschildBinaryInsertion
