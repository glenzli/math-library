import MathLibrary.HomologicalAlgebra.HochschildMarkedLetterExample
import Mathlib.Tactic

/-! # The four cuts and three marks of xyx

Compute the actual tensor-complex elements, boundaries, and unique
coefficients by evaluating at the actual successive cut coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
open Module Finsupp
open scoped TensorProduct
namespace MathLibrary.HomologicalAlgebra.XYXWordCuts
open FreeAlgebraWordCutResolution

noncomputable section
variable (k : Type*) [Field k]
abbrev A := FreeAlgebra k Bool
abbrev V := Bool →₀ k
abbrev Cut := A k ⊗[k] A k
abbrev Mark := A k ⊗[k] (V k ⊗[k] A k)
abbrev x := false
abbrev y := true
abbrev w := ([x,y,x] : List Bool)
abbrev B := algebra_word_basis k Bool
abbrev BC := algebra_cut_basis k Bool
abbrev BM := algebra_mark_basis k Bool

/-- The four cuts as actual tensor basis elements. -/
def c0 : Cut k := BC k ([],[x,y,x])
def c1 : Cut k := BC k ([x],[y,x])
def c2 : Cut k := BC k ([x,y],[x])
def c3 : Cut k := BC k ([x,y,x],[])

theorem cut_values :
    c0 k = (1 : A k) ⊗ₜ[k] B k w ∧
    c1 k = B k [x] ⊗ₜ[k] B k [y,x] ∧
    c2 k = B k [x,y] ⊗ₜ[k] B k [x] ∧
    c3 k = B k w ⊗ₜ[k] (1 : A k) := by
  simp [c0,c1,c2,c3,algebra_cut_basis_tmul,HochschildMarkedLetterExample.empty_word]

/-- The three marks select the first, middle, and final letter. -/
def m1 : Mark k := BM k ([],x,[y,x])
def m2 : Mark k := BM k ([x],y,[x])
def m3 : Mark k := BM k ([x,y],x,[])

theorem marked_values :
    m1 k = (1 : A k) ⊗ₜ[k] (letter_basis k Bool x ⊗ₜ[k] B k [y,x]) ∧
    m2 k = B k [x] ⊗ₜ[k] (letter_basis k Bool y ⊗ₜ[k] B k [x]) ∧
    m3 k = B k [x,y] ⊗ₜ[k] (letter_basis k Bool x ⊗ₜ[k] (1 : A k)) := by
  simp [m1,m2,m3,algebra_mark_basis_tmul,HochschildMarkedLetterExample.empty_word]

abbrev boundary := tensor_boundary k Bool
abbrev mu := tensor_multiplication k Bool

/-- The genuine tensor boundary produces precisely the three
successive oriented differences. -/
theorem boundary_m1 : boundary k (m1 k) = c1 k - c0 k := by
  rw [m1,algebra_mark_basis_tmul,tensor_boundary_basis,c1,c0,
    algebra_cut_basis_tmul,algebra_cut_basis_tmul]
  rfl

theorem boundary_m2 : boundary k (m2 k) = c2 k - c1 k := by
  rw [m2,algebra_mark_basis_tmul,tensor_boundary_basis,c2,c1,
    algebra_cut_basis_tmul,algebra_cut_basis_tmul]
  rfl

theorem boundary_m3 : boundary k (m3 k) = c3 k - c2 k := by
  rw [m3,algebra_mark_basis_tmul,tensor_boundary_basis,c3,c2,
    algebra_cut_basis_tmul,algebra_cut_basis_tmul]
  rfl

/-- All three coefficients 1 telescope to the required end-cut
difference. -/
theorem boundary_sum :
    boundary k (m1 k) + boundary k (m2 k) + boundary k (m3 k) = c3 k - c0 k := by
  rw [boundary_m1,boundary_m2,boundary_m3]
  abel

/-- Evaluate the actual cut coordinates from right to left. This proves
not just a representation but uniqueness of the three coefficients. -/
theorem coefficients_unique (a b c : k)
    (h : a • boundary k (m1 k) + b • boundary k (m2 k) +
      c • boundary k (m3 k) = c3 k - c0 k) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  rw [boundary_m1,boundary_m2,boundary_m3] at h
  have hc := congrArg (fun z : Cut k => (BC k).repr z ([x,y,x],[])) h
  simp [c0,c1,c2,c3,Basis.repr_self] at hc
  have hb := congrArg (fun z : Cut k => (BC k).repr z ([x,y],[x])) h
  simp [c0,c1,c2,c3,Basis.repr_self,hc] at hb
  have hb1 : b = 1 := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hb)
  have ha := congrArg (fun z : Cut k => (BC k).repr z ([x],[y,x])) h
  simp [c0,c1,c2,c3,Basis.repr_self,hb1,hc] at ha
  exact ⟨sub_eq_zero.mp (by simpa [sub_eq_add_neg] using ha),hb1,hc⟩

/-- The exact coefficient equation holds if and only if each coefficient
is one. -/
theorem coefficients_iff (a b c : k) :
    a • boundary k (m1 k) + b • boundary k (m2 k) + c • boundary k (m3 k)
      = c3 k - c0 k ↔ a = 1 ∧ b = 1 ∧ c = 1 := by
  constructor
  · exact coefficients_unique k a b c
  · rintro ⟨rfl,rfl,rfl⟩
    simpa using boundary_sum k

/-- It is the genuine multiplication augmentation mu, not the
differential, which identifies all four cuts. -/
theorem augmentation_values :
    mu k (c0 k) = B k w ∧ mu k (c1 k) = B k w ∧
    mu k (c2 k) = B k w ∧ mu k (c3 k) = B k w := by
  simp [c0,c1,c2,c3,algebra_cut_basis_tmul,tensor_multiplication_basis,
    algebra_word_basis_mul]

end
end MathLibrary.HomologicalAlgebra.XYXWordCuts
