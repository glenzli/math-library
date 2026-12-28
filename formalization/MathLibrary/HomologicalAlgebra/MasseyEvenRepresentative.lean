import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-! # Changing the last representative in an even-first-degree Massey product

The grading is a genuine internal Mathlib graded algebra over any field.
The only differential laws are the degree-one Leibniz rule and square-zero.
Multiplication is associative, not assumed graded-commutative. -/
set_option autoImplicit false
open Module
namespace MathLibrary.HomologicalAlgebra.MasseyEvenRepresentative

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- A degree-one differential with the signed Leibniz rule on homogeneous elements. -/
structure Differential (𝒜 : ℤ → Submodule k A) where
  toLinearMap : A →ₗ[k] A
  degree : ∀ (i : ℤ) (x : A), x ∈ 𝒜 i → toLinearMap x ∈ 𝒜 (i + 1)
  square_zero : ∀ x, toLinearMap (toLinearMap x) = 0
  leibniz : ∀ (i j : ℤ) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
    toLinearMap (x * y) = toLinearMap x * y + ((-1 : k) ^ i) • (x * toLinearMap y)

variable {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

abbrev d (D : Differential 𝒜) := D.toLinearMap

omit [GradedAlgebra 𝒜] in
theorem leibniz_degree_two (D : Differential 𝒜) {j : ℤ} {x y : A}
    (hx : x ∈ 𝒜 2) (hy : y ∈ 𝒜 j) :
    d D (x * y) = d D x * y + x * d D y := by
  rw [D.leibniz 2 j x y hx hy]
  norm_num

omit [GradedAlgebra 𝒜] in
theorem leibniz_degree_one (D : Differential 𝒜) {j : ℤ} {x y : A}
    (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 j) :
    d D (x * y) = d D x * y - x * d D y := by
  rw [D.leibniz 1 j x y hx hy]
  simp [sub_eq_add_neg]

/-- Closed homogeneous degree-four elements, as a genuine kernel submodule. -/
def cyclesFour (D : Differential 𝒜) : Submodule k A :=
  𝒜 4 ⊓ LinearMap.ker (d D)

/-- Images of homogeneous degree-three elements. -/
def boundariesFour (D : Differential 𝒜) : Submodule k A :=
  (𝒜 3).map (d D)

omit [GradedAlgebra 𝒜] in
theorem boundaries_cycles (D : Differential 𝒜) :
    boundariesFour D ≤ cyclesFour D := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨?_, ?_⟩
  · simpa using D.degree 3 y hy
  · exact D.square_zero y

/-- The actual degree-four cohomology quotient. -/
abbrev Hfour (D : Differential 𝒜) :=
  cyclesFour D ⧸ (boundariesFour D).comap (cyclesFour D).subtype

/-- Formula (38.1) with p=r=2 and q=1. -/
def value (a u v c : A) : A := u * c - a * v

theorem two_terms_degree_four {a u v c : A}
    (ha : a ∈ 𝒜 2) (hu : u ∈ 𝒜 2) (hv : v ∈ 𝒜 2) (hc : c ∈ 𝒜 2) :
    u * c ∈ 𝒜 4 ∧ a * v ∈ 𝒜 4 := by
  exact ⟨by simpa using SetLike.mul_mem_graded hu hc,
    by simpa using SetLike.mul_mem_graded ha hv⟩

omit [GradedAlgebra 𝒜] in
theorem two_terms_differential (D : Differential 𝒜) {a b c u v : A}
    (ha : a ∈ 𝒜 2) (hc : c ∈ 𝒜 2) (hu : u ∈ 𝒜 2) (hv : v ∈ 𝒜 2)
    (hda : d D a = 0) (hdc : d D c = 0)
    (hdu : d D u = a * b) (hdv : d D v = b * c) :
    d D (u * c) = (a * b) * c ∧ d D (a * v) = (a * b) * c := by
  constructor
  · simp [leibniz_degree_two D hu hc, hdc, hdu]
  · simp [leibniz_degree_two D ha hv, hda, hdv, mul_assoc]

theorem value_cycle (D : Differential 𝒜) {a b c u v : A}
    (ha : a ∈ 𝒜 2) (hc : c ∈ 𝒜 2) (hu : u ∈ 𝒜 2) (hv : v ∈ 𝒜 2)
    (hda : d D a = 0) (hdc : d D c = 0)
    (hdu : d D u = a * b) (hdv : d D v = b * c) :
    value a u v c ∈ cyclesFour D := by
  obtain ⟨hm1, hm2⟩ := two_terms_degree_four ha hu hv hc
  obtain ⟨hd1, hd2⟩ := two_terms_differential D ha hc hu hv hda hdc hdu hdv
  exact ⟨(𝒜 4).sub_mem hm1 hm2, by simp [value, hd1, hd2]⟩

def newLast (D : Differential 𝒜) (c z : A) : A := c + d D z

def newPrimitive (v b z : A) : A := v - b * z

omit [GradedAlgebra 𝒜] in
theorem new_last_correct (D : Differential 𝒜) {c z : A}
    (hc : c ∈ 𝒜 2) (hz : z ∈ 𝒜 1) (hcd : d D c = 0) :
    newLast D c z ∈ 𝒜 2 ∧ d D (newLast D c z) = 0 := by
  exact ⟨(𝒜 2).add_mem hc (by simpa using D.degree 1 z hz),
    by simp [newLast, hcd, D.square_zero]⟩

omit [GradedAlgebra 𝒜] in
theorem odd_product_differential (D : Differential 𝒜) {b z : A}
    (hb : b ∈ 𝒜 1) (hz : z ∈ 𝒜 1) (hdb : d D b = 0) :
    d D (b * z) = -(b * d D z) := by
  simp [leibniz_degree_one D hb hz, hdb]

theorem new_primitive_correct (D : Differential 𝒜) {b c v z : A}
    (hb : b ∈ 𝒜 1) (hv : v ∈ 𝒜 2) (hz : z ∈ 𝒜 1)
    (hdb : d D b = 0) (hdv : d D v = b * c) :
    newPrimitive v b z ∈ 𝒜 2 ∧
      d D (newPrimitive v b z) = b * newLast D c z := by
  constructor
  · exact (𝒜 2).sub_mem hv (by simpa using SetLike.mul_mem_graded hb hz)
  · simp [newPrimitive, newLast, odd_product_differential D hb hz hdb, hdv, mul_add]

omit [GradedAlgebra 𝒜] in
theorem value_change_formula (D : Differential 𝒜) (a b c u v z : A) :
    value a u (newPrimitive v b z) (newLast D c z) - value a u v c =
      u * d D z + (a * b) * z := by
  unfold value newPrimitive newLast
  rw [mul_add, mul_sub, mul_assoc a b z]
  abel

theorem boundary_formula (D : Differential 𝒜) {a b u z : A}
    (hu : u ∈ 𝒜 2) (hz : z ∈ 𝒜 1) (hdu : d D u = a * b) :
    u * z ∈ 𝒜 3 ∧ d D (u * z) = u * d D z + (a * b) * z := by
  exact ⟨by simpa using SetLike.mul_mem_graded hu hz,
    by rw [leibniz_degree_two D hu hz, hdu, add_comm]⟩

/-- A closed last representative may be shifted by dz. The adjusted
definition system is legal, both values are cycles, and their actual
difference is the degree-three boundary d(uz). -/
theorem representative_change (D : Differential 𝒜) {a b c u v z : A}
    (ha : a ∈ 𝒜 2) (hb : b ∈ 𝒜 1) (hc : c ∈ 𝒜 2)
    (hu : u ∈ 𝒜 2) (hv : v ∈ 𝒜 2) (hz : z ∈ 𝒜 1)
    (hda : d D a = 0) (hdb : d D b = 0) (hdc : d D c = 0)
    (hdu : d D u = a * b) (hdv : d D v = b * c) :
    d D (newPrimitive v b z) = b * newLast D c z ∧
    value a u v c ∈ cyclesFour D ∧
    value a u (newPrimitive v b z) (newLast D c z) ∈ cyclesFour D ∧
    value a u (newPrimitive v b z) (newLast D c z) - value a u v c = d D (u * z) ∧
    value a u (newPrimitive v b z) (newLast D c z) - value a u v c ∈ boundariesFour D := by
  obtain ⟨hc', hdc'⟩ := new_last_correct D hc hz hdc
  obtain ⟨hv', hdv'⟩ := new_primitive_correct D hb hv hz hdb hdv
  obtain ⟨hw, hdw⟩ := boundary_formula D hu hz hdu
  have heq := (value_change_formula D a b c u v z).trans hdw.symm
  refine ⟨hdv', value_cycle D ha hc hu hv hda hdc hdu hdv,
    value_cycle D ha hc' hu hv' hda hdc' hdu hdv', heq, ?_⟩
  rw [heq]
  exact ⟨u * z, hw, rfl⟩

omit [GradedAlgebra 𝒜] in
/-- The two representatives have the same class in the actual quotient
of degree-four cycles by degree-four boundaries. -/
theorem same_cohomology_class (D : Differential 𝒜)
    (x y : cyclesFour D) (h : (x : A) - (y : A) ∈ boundariesFour D) :
    (Submodule.Quotient.mk x : Hfour D) = Submodule.Quotient.mk y := by
  rw [Submodule.Quotient.eq]
  exact h

/-- Apply equality in the actual quotient directly to the old and new Massey cycles. -/
theorem representative_change_cohomology (D : Differential 𝒜) {a b c u v z : A}
    (ha : a ∈ 𝒜 2) (hb : b ∈ 𝒜 1) (hc : c ∈ 𝒜 2)
    (hu : u ∈ 𝒜 2) (hv : v ∈ 𝒜 2) (hz : z ∈ 𝒜 1)
    (hda : d D a = 0) (hdb : d D b = 0) (hdc : d D c = 0)
    (hdu : d D u = a * b) (hdv : d D v = b * c) :
    let h := representative_change D ha hb hc hu hv hz hda hdb hdc hdu hdv
    (Submodule.Quotient.mk
      (⟨value a u (newPrimitive v b z) (newLast D c z), h.2.2.1⟩ :
        cyclesFour D) : Hfour D) =
    Submodule.Quotient.mk (⟨value a u v c, h.2.1⟩ : cyclesFour D) := by
  dsimp only
  exact same_cohomology_class D _ _
    (representative_change D ha hb hc hu hv hz hda hdb hdc hdu hdv).2.2.2.2

end MathLibrary.HomologicalAlgebra.MasseyEvenRepresentative
