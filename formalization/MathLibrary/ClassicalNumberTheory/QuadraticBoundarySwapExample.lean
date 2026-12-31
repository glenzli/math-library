import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MathLibrary.ClassicalNumberTheory
open scoped Matrix BigOperators

/-- The literal orientation-preserving coordinate exchange in the answer.
Math Workspace anchor: h-3f62ef4081a5d0be -/
def quadraticBoundarySwap : Matrix (Fin 2) (Fin 2) ℤ := !![0,-1;1,0]

/-- The source's actual reduction inequalities with the boundary sign condition.
Math Workspace anchor: h-3f62ef4081a5d0be -/
def quadraticReducedBoundary (a b c : ℤ) : Prop :=
  0<a ∧ |b|≤a ∧ a≤c ∧ ((|b|=a ∨ a=c) → 0≤b)

/-- Actual integer unimodular matrix, integer inverse, coordinate action,
and real polynomial substitution.
Math Workspace anchor: h-3f62ef4081a5d0be -/
theorem quadratic_boundary_swap_matrix :
    quadraticBoundarySwap.det=1 ∧
    quadraticBoundarySwap * (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℤ)=1 ∧
    (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℤ)*quadraticBoundarySwap=1 ∧
    (∀ u v : ℤ, quadraticBoundarySwap.mulVec ![u,v]=![-v,u]) ∧
    (∀ u v : ℝ, 2*(-v)^2+(-v)*u+2*u^2=2*u^2-u*v+2*v^2) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [quadraticBoundarySwap,Matrix.det_fin_two_of]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [quadraticBoundarySwap,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [quadraticBoundarySwap,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.one_apply]
  · intro u v
    funext i
    fin_cases i <;> simp [quadraticBoundarySwap,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · intro u v
    ring

/-- Both forms have discriminant minus fifteen and the basic inequalities.
Only the positive sign is a reduced boundary form.
Math Workspace anchor: h-3f62ef4081a5d0be -/
theorem quadratic_boundary_swap_reduced :
    (1:ℤ)^2-4*2*2= -15 ∧
    (-1:ℤ)^2-4*2*2= -15 ∧
    |(1:ℤ)|≤2 ∧ |(-1:ℤ)|≤2 ∧ (2:ℤ)≤2 ∧
    quadraticReducedBoundary 2 1 2 ∧ ¬quadraticReducedBoundary 2 (-1) 2 := by
  norm_num [quadraticReducedBoundary]

/-- Actual positive definiteness and equality of represented integers, via
the coordinate swap and inverse. This is one class, not two.
Math Workspace anchor: h-3f62ef4081a5d0be -/
theorem quadratic_boundary_swap_values :
    (∀ x y : ℝ, (x≠0 ∨ y≠0) →
      0<2*x^2+x*y+2*y^2 ∧ 0<2*x^2-x*y+2*y^2) ∧
    (∀ n : ℤ, (∃ x y : ℤ, n=2*x^2+x*y+2*y^2) ↔
      (∃ u v : ℤ, n=2*u^2-u*v+2*v^2)) := by
  constructor
  · intro x y h
    have hs : 0<x^2+y^2 := by
      rcases h with hx|hy
      · nlinarith [sq_pos_of_ne_zero hx,sq_nonneg y]
      · nlinarith [sq_pos_of_ne_zero hy,sq_nonneg x]
    constructor <;> nlinarith [sq_nonneg (x+y),sq_nonneg (x-y)]
  · intro n
    constructor
    · rintro ⟨x,y,rfl⟩
      exact ⟨y,-x,by ring⟩
    · rintro ⟨u,v,rfl⟩
      exact ⟨-v,u,by ring⟩

end MathLibrary.ClassicalNumberTheory
