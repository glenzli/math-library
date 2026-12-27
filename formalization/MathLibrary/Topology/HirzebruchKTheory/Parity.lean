import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped Polynomial
open Polynomial

namespace MathLibrary.Topology.HirzebruchKTheory

noncomputable section

/-- The monic relation used for the second generator over the coefficient ring. -/
def quadratic_relation {A : Type*} [CommRing A] (b : A) : A[X] :=
  X ^ 2 - C b * X

/-- The leading coefficient is one even if the coefficient ring has zero divisors. -/
theorem quadratic_relation_monic {A : Type*} [CommRing A] (b : A) :
    (quadratic_relation b).Monic :=
  monic_X_pow_sub ((degree_C_mul_X_le b).trans_lt (by norm_num))

private theorem root_mul_root {A : Type*} [CommRing A] (b : A) :
    AdjoinRoot.root (quadratic_relation b) * AdjoinRoot.root (quadratic_relation b) =
      algebraMap A (AdjoinRoot (quadratic_relation b)) b *
        AdjoinRoot.root (quadratic_relation b) := by
  let z := AdjoinRoot.root (quadratic_relation b)
  have h : aeval z (quadratic_relation b) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  change aeval z (X ^ 2 - C b * X) = 0 at h
  have h_eq : z ^ 2 - algebraMap A _ b * z = 0 := by
    simpa only [map_sub, map_pow, aeval_X, map_mul, aeval_C] using h
  exact sub_eq_zero.mp (by simpa only [pow_two] using h_eq)

private def quotient_to_coordinates {A : Type*} [CommRing A] (b : A) :
    AdjoinRoot (quadratic_relation b) →ₐ[A] QuadraticAlgebra A 0 b :=
  AdjoinRoot.liftAlgHom (quadratic_relation b) (Algebra.ofId A _) QuadraticAlgebra.omega (by
    let z : QuadraticAlgebra A 0 b := QuadraticAlgebra.omega
    change aeval z (X ^ 2 - C b * X) = 0
    simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C]
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_add, zero_smul, zero_add,
      Algebra.smul_def, sub_self])

private def coordinates_to_quotient {A : Type*} [CommRing A] (b : A) :
    QuadraticAlgebra A 0 b →ₐ[A] AdjoinRoot (quadratic_relation b) :=
  QuadraticAlgebra.lift ⟨AdjoinRoot.root (quadratic_relation b), by
    rw [zero_smul, zero_add, Algebra.smul_def]
    exact root_mul_root b⟩

/-- A monic quadratic quotient and its two-coordinate algebra model agree. -/
def quadratic_quotient_equiv {A : Type*} [CommRing A] (b : A) :
    AdjoinRoot (quadratic_relation b) ≃ₐ[A] QuadraticAlgebra A 0 b :=
  AlgEquiv.ofAlgHom (quotient_to_coordinates b) (coordinates_to_quotient b)
    (by
      apply QuadraticAlgebra.algHom_ext
      simp [AlgHom.comp_apply, coordinates_to_quotient, quotient_to_coordinates])
    (by
      apply AdjoinRoot.algHom_ext
      simp [AlgHom.comp_apply, coordinates_to_quotient, quotient_to_coordinates])

/-- The dual numbers over the integers, in Mathlib's quadratic algebra model. -/
abbrev SquareZeroBase := QuadraticAlgebra ℤ 0 0

/-- Math Workspace anchor: h-9d2fbf54336e1d38 实际二次商及整数基.
The coefficient ring is the polynomial quotient by the square. -/
def square_zero_base_equiv : AdjoinRoot ((X : ℤ[X]) ^ 2) ≃ₐ[ℤ] SquareZeroBase :=
  (AdjoinRoot.algEquivOfEq ℤ _ _ (show (X : ℤ[X]) ^ 2 = quadratic_relation 0 by
    simp [quadratic_relation])).trans (quadratic_quotient_equiv 0)

private def twisting_coefficient (n : ℤ) : SquareZeroBase := ⟨0, n⟩

/-- The Hirzebruch ring as a monic polynomial quotient over the square-zero coefficient ring. -/
abbrev HirzebruchRing (n : ℤ) := AdjoinRoot (quadratic_relation (twisting_coefficient n))

private abbrev Coordinates (n : ℤ) := QuadraticAlgebra SquareZeroBase 0 (twisting_coefficient n)

private def coordinate_equiv (n : ℤ) : HirzebruchRing n ≃ₐ[SquareZeroBase] Coordinates n :=
  quadratic_quotient_equiv (twisting_coefficient n)

/-- The pullback of the square-zero generator in the coefficient ring. -/
def x (n : ℤ) : HirzebruchRing n := algebraMap SquareZeroBase (HirzebruchRing n) QuadraticAlgebra.omega

/-- The second generator, the class of the indeterminate of the monic quotient. -/
def y (n : ℤ) : HirzebruchRing n := AdjoinRoot.root (quadratic_relation (twisting_coefficient n))

@[simp] private theorem coordinate_x (n : ℤ) :
    coordinate_equiv n (x n) = ⟨⟨0, 1⟩, 0⟩ :=
  (coordinate_equiv n).commutes _

@[simp] private theorem coordinate_y (n : ℤ) :
    coordinate_equiv n (y n) = ⟨0, 1⟩ := by
  simp [coordinate_equiv, quadratic_quotient_equiv, y, quotient_to_coordinates,
    QuadraticAlgebra.omega]

private theorem twisting_coefficient_eq (n : ℤ) :
    twisting_coefficient n = (n : SquareZeroBase) * QuadraticAlgebra.omega := by
  ext <;> simp [twisting_coefficient]

/-- Math Workspace anchor: h-9d2fbf54336e1d38 实际二次商及整数基.
The two relations on the generators in the integral presentation. -/
theorem generator_relations (n : ℤ) :
    x n ^ 2 = 0 ∧ y n ^ 2 = (n : HirzebruchRing n) * x n * y n := by
  constructor
  · have h : (QuadraticAlgebra.omega : SquareZeroBase) ^ 2 = 0 := by
      rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
      rfl
    rw [x, ← map_pow, h, map_zero]
  · simpa only [y, x, twisting_coefficient_eq, map_mul, map_intCast, pow_two] using
      root_mul_root (twisting_coefficient n)

/-- Math Workspace anchor: h-9d2fbf54336e1d38 实际二次商及整数基.
The four integral coefficients of `1, x, y, xy` exist and are independent. -/
theorem normal_form_bijective (n : ℤ) :
    Function.Bijective (fun c : (ℤ × ℤ) × (ℤ × ℤ) =>
      (c.1.1 : HirzebruchRing n) + (c.1.2 : HirzebruchRing n) * x n +
        (c.2.1 : HirzebruchRing n) * y n + (c.2.2 : HirzebruchRing n) * (x n * y n)) := by
  let e := ((Equiv.prodCongr (QuadraticAlgebra.equivProd (0 : ℤ) 0).symm
    (QuadraticAlgebra.equivProd (0 : ℤ) 0).symm).trans
      (QuadraticAlgebra.equivProd 0 (twisting_coefficient n)).symm).trans
      (coordinate_equiv n).symm.toEquiv
  convert e.bijective using 1
  funext c
  apply (coordinate_equiv n).injective
  simp only [map_add, map_mul, map_intCast, coordinate_x, coordinate_y]
  rw [show coordinate_equiv n (e c) = ⟨⟨c.1.1, c.1.2⟩, ⟨c.2.1, c.2.2⟩⟩ by
    exact (coordinate_equiv n).apply_symm_apply _]
  have h_xy : (⟨⟨0, 1⟩, 0⟩ : Coordinates n) * ⟨0, 1⟩ = ⟨0, ⟨0, 1⟩⟩ := by
    rw [QuadraticAlgebra.mk_mul_mk]
    simp
  rw [h_xy]
  ext <;> simp [twisting_coefficient]

private theorem shifted_square (n k : ℤ) :
    (y n + (k : HirzebruchRing n) * x n) ^ 2 =
      ((n + 2 * k : ℤ) : HirzebruchRing n) * x n * (y n + (k : HirzebruchRing n) * x n) := by
  obtain ⟨h_x, h_y⟩ := generator_relations n
  push_cast
  have h_zero : ((n : HirzebruchRing n) + 2 * k) * x n * ((k : HirzebruchRing n) * x n) = 0 := by
    calc
      _ = (((n : HirzebruchRing n) + 2 * k) * k) * x n ^ 2 := by ring
      _ = 0 := by rw [h_x, mul_zero]
  rw [mul_add, h_zero, add_zero]
  calc
    _ = y n ^ 2 + 2 * (k : HirzebruchRing n) * x n * y n + (k : HirzebruchRing n) ^ 2 * x n ^ 2 := by ring
    _ = _ := by rw [h_y, h_x]; ring

private def shear_hom (m n k : ℤ) (h : m = n + 2 * k) :
    HirzebruchRing m →ₐ[SquareZeroBase] HirzebruchRing n :=
  AdjoinRoot.liftAlgHom (quadratic_relation (twisting_coefficient m)) (Algebra.ofId _ _)
    (y n + (k : HirzebruchRing n) * x n) (by
      let z := y n + (k : HirzebruchRing n) * x n
      change aeval z (X ^ 2 - C (twisting_coefficient m) * X) = 0
      simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C, twisting_coefficient_eq, map_intCast]
      exact sub_eq_zero.mpr (h.symm ▸ shifted_square n k))

@[simp] private theorem shear_hom_x (m n k : ℤ) (h : m = n + 2 * k) :
    shear_hom m n k h (x m) = x n :=
  (shear_hom m n k h).commutes _

@[simp] private theorem shear_hom_y (m n k : ℤ) (h : m = n + 2 * k) :
    shear_hom m n k h (y m) = y n + (k : HirzebruchRing n) * x n := by
  simp only [shear_hom, y, AdjoinRoot.liftAlgHom_root]

/-- Math Workspace anchor: h-7dcff5c88e83c7a9 保持第一生成元的换元同构.
Replacing the second generator by its shear gives an isomorphism over the base. -/
def shear_equiv (m n k : ℤ) (h : m = n + 2 * k) :
    HirzebruchRing m ≃ₐ[SquareZeroBase] HirzebruchRing n := by
  have h_reverse : n = m + 2 * (-k) := by omega
  refine AlgEquiv.ofAlgHom (shear_hom m n k h) (shear_hom n m (-k) h_reverse) ?_ ?_
  · apply AdjoinRoot.algHom_ext
    change shear_hom m n k h (shear_hom n m (-k) h_reverse (y n)) = y n
    simp only [shear_hom_y, map_add, map_mul, map_neg, map_intCast, shear_hom_x, Int.cast_neg]
    ring
  · apply AdjoinRoot.algHom_ext
    change shear_hom n m (-k) h_reverse (shear_hom m n k h (y m)) = y m
    simp only [shear_hom_y, map_add, map_mul, map_intCast, shear_hom_x, Int.cast_neg]
    ring

/-- Math Workspace anchor: h-7dcff5c88e83c7a9 保持第一生成元的换元同构.
The shear fixes the first generator and translates the second one by the indicated amount. -/
theorem shear_equiv_generators (m n k : ℤ) (h : m = n + 2 * k) :
    shear_equiv m n k h (x m) = x n ∧
    shear_equiv m n k h (y m) = y n + (k : HirzebruchRing n) * x n :=
  ⟨shear_hom_x m n k h, shear_hom_y m n k h⟩

private def constant_projection {A : Type*} [CommRing A] (b : A) :
    QuadraticAlgebra A 0 b →+* A where
  toFun := QuadraticAlgebra.re
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := by simp

private theorem coordinate_square (n b c d : ℤ) :
    (⟨⟨0, b⟩, ⟨c, d⟩⟩ : Coordinates n) ^ 2 = ⟨0, ⟨0, 2 * b * c + n * c ^ 2⟩⟩ := by
  rw [pow_two, QuadraticAlgebra.mk_mul_mk]
  ext <;> simp [twisting_coefficient]
  ring

private theorem coordinate_cube (n b c d : ℤ) :
    (⟨⟨0, b⟩, ⟨c, d⟩⟩ : Coordinates n) ^ 3 = 0 := by
  rw [pow_succ, coordinate_square, QuadraticAlgebra.mk_mul_mk]
  ext <;> simp [twisting_coefficient]

private theorem coordinate_nilpotent_iff (n : ℤ) (z : Coordinates n) :
    IsNilpotent z ↔ z.re.re = 0 := by
  constructor
  · intro h
    exact isNilpotent_iff_eq_zero.mp
      (h.map ((constant_projection (0 : ℤ)).comp (constant_projection (twisting_coefficient n))))
  · rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    change a = 0 → _
    rintro rfl
    exact ⟨3, coordinate_cube n b c d⟩

/-- An intrinsic modulo two property: squares of nilpotents vanish modulo twice the ring. -/
def EvenNilpotentSquares (S : Type*) [CommRing S] : Prop :=
  ∀ a : S, IsNilpotent a → ∃ b : S, a ^ 2 = b + b

private theorem preserves_even_nilpotent_squares {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (h : EvenNilpotentSquares A) : EvenNilpotentSquares B := by
  intro a ha
  obtain ⟨b, hb⟩ := h (e.symm a) (ha.map e.symm)
  exact ⟨e b, by simpa only [map_pow, map_add, e.apply_symm_apply] using congrArg e hb⟩

/-- Math Workspace anchor: h-07055059b74a7914 幂零元平方的模二判据.
An arbitrary ring equivalence preserves the condition on squares of nilpotents. -/
theorem even_nilpotent_squares_congr {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) : EvenNilpotentSquares A ↔ EvenNilpotentSquares B :=
  ⟨preserves_even_nilpotent_squares e, preserves_even_nilpotent_squares e.symm⟩

private theorem coordinate_even_squares_iff (n : ℤ) :
    EvenNilpotentSquares (Coordinates n) ↔ n % 2 = 0 := by
  constructor
  · intro h
    let z : Coordinates n := ⟨⟨0, 0⟩, ⟨1, 0⟩⟩
    obtain ⟨u, hu⟩ := h z ((coordinate_nilpotent_iff n z).mpr rfl)
    have h_im := congrArg (fun r : Coordinates n => r.im.im) hu
    have h_even : n = u.im.im + u.im.im := by
      simpa [z, coordinate_square] using h_im
    omega
  · intro h_even
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = 2 * k := ⟨n / 2, by omega⟩
    intro z hz
    have h_zero := (coordinate_nilpotent_iff _ z).mp hz
    rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    change a = 0 at h_zero
    subst a
    refine ⟨⟨0, ⟨0, b * c + k * c ^ 2⟩⟩, ?_⟩
    rw [coordinate_square]
    ext <;> simp
    ring

/-- Math Workspace anchor: h-07055059b74a7914 幂零元平方的模二判据.
The condition on squares of nilpotents characterizes even parameters. -/
theorem even_nilpotent_squares_iff (n : ℤ) :
    EvenNilpotentSquares (HirzebruchRing n) ↔ n % 2 = 0 :=
  (even_nilpotent_squares_congr (coordinate_equiv n).toRingEquiv).trans
    (coordinate_even_squares_iff n)

/-- Math Workspace anchor: h-629586eab9614683 抽象整系数环的奇偶分类.
Two integral Hirzebruch presentations are isomorphic exactly in the same parity. -/
theorem ring_equiv_iff_parity (n m : ℤ) :
    Nonempty (HirzebruchRing n ≃+* HirzebruchRing m) ↔ n % 2 = m % 2 := by
  constructor
  · rintro ⟨e⟩
    have h := (even_nilpotent_squares_iff n).symm.trans
      ((even_nilpotent_squares_congr e).trans (even_nilpotent_squares_iff m))
    omega
  · intro h
    obtain ⟨k, hk⟩ : ∃ k : ℤ, n = m + 2 * k := ⟨(n - m) / 2, by omega⟩
    exact ⟨(shear_equiv n m k hk).toRingEquiv⟩

end

end MathLibrary.Topology.HirzebruchKTheory
