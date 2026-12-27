import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Tactic

/-!
# Inverse tensor-coalgebra coordinate projections through arity three

Exercise 32.1 of the homological algebra text. The degree-zero projections
have no additional Koszul signs. We work with actual curried multilinear maps
on a graded vector space and compute the composition projections from the
ordered consecutive partitions of the words of lengths two and three.
-/

namespace MathLibrary.HomologicalAlgebra.LowArityCoalgebraCoordinates

variable (k W : Type*) [Field k] [AddCommGroup W] [Module k W]

local instance : AddCommGroup (W →ₗ[k] W) := LinearMap.addCommGroup
local instance : Module k (W →ₗ[k] W) := LinearMap.module
local instance : AddCommGroup (W →ₗ[k] W →ₗ[k] W) := LinearMap.addCommGroup
local instance : Module k (W →ₗ[k] W →ₗ[k] W) := LinearMap.module

abbrev Binary := W →ₗ[k] W →ₗ[k] W
abbrev Ternary := W →ₗ[k] W →ₗ[k] W →ₗ[k] W

/-- Compose binary projections on the (2,1) partition. -/
def composeLeft (f g : Binary k W) : Ternary k W where
  toFun a := f.comp (g a)
  map_add' a b := by ext x y; simp
  map_smul' r a := by ext x y; simp

/-- Compose binary projections on the (1,2) partition. -/
def composeRight (f g : Binary k W) : Ternary k W where
  toFun a :=
    { toFun := fun b => (f a).comp (g b)
      map_add' := by intro b c; ext x; simp
      map_smul' := by intro r b; ext x; simp }
  map_add' a b := by ext x y; simp
  map_smul' r a := by ext x y; simp

theorem composeLeft_apply (f g : Binary k W) (a b c : W) :
    composeLeft k W f g a b c = f (g a b) c := rfl

theorem composeRight_apply (f g : Binary k W) (a b c : W) :
    composeRight k W f g a b c = f a (g b c) := rfl

/-- Linear terms of both coordinate systems are the identity: partitions
(2) and (1,1) contribute just `g₂` and `f₂`. -/
def compTwo (f₂ g₂ : Binary k W) : Binary k W := f₂ + g₂

/-- Partitions (1,1,1), (2,1), (1,2), and (3) give the four actual
ternary contributions to the projection of the composite. -/
def compThree (f₂ g₂ : Binary k W) (f₃ g₃ : Ternary k W) : Ternary k W :=
  f₃ + composeLeft k W f₂ g₂ + composeRight k W f₂ g₂ + g₃

theorem compTwo_apply (f₂ g₂ : Binary k W) (a b : W) :
    compTwo k W f₂ g₂ a b = f₂ a b + g₂ a b := rfl

theorem compThree_apply (f₂ g₂ : Binary k W) (f₃ g₃ : Ternary k W) (a b c : W) :
    compThree k W f₂ g₂ f₃ g₃ a b c =
      f₃ a b c + f₂ (g₂ a b) c + f₂ a (g₂ b c) + g₃ a b c := rfl

def inverseTwo (f₂ : Binary k W) : Binary k W := -f₂

def inverseThree (f₂ : Binary k W) (f₃ : Ternary k W) : Ternary k W :=
  -f₃ + composeLeft k W f₂ f₂ + composeRight k W f₂ f₂

theorem inverseTwo_apply (f₂ : Binary k W) (a b : W) :
    inverseTwo k W f₂ a b = -f₂ a b := rfl

theorem inverseThree_apply (f₂ : Binary k W) (f₃ : Ternary k W) (a b c : W) :
    inverseThree k W f₂ f₃ a b c =
      -f₃ a b c + f₂ (f₂ a b) c + f₂ a (f₂ b c) := rfl

/-- The computed inverse is a right inverse in the actual arity-two projection. -/
theorem comp_two_right (f₂ : Binary k W) :
    compTwo k W f₂ (inverseTwo k W f₂) = 0 := by
  simp [compTwo, inverseTwo]

/-- It is also a left inverse in the actual arity-two projection. -/
theorem comp_two_left (f₂ : Binary k W) :
    compTwo k W (inverseTwo k W f₂) f₂ = 0 := by
  simp [compTwo, inverseTwo]

/-- The computed inverse cancels the actual arity-three projection on the right. -/
theorem comp_three_right (f₂ : Binary k W) (f₃ : Ternary k W) :
    compThree k W f₂ (inverseTwo k W f₂) f₃ (inverseThree k W f₂ f₃) = 0 := by
  ext a b c
  simp [compThree_apply, inverseTwo_apply, inverseThree_apply]
  abel

/-- It cancels the actual arity-three projection on the left too. -/
theorem comp_three_left (f₂ : Binary k W) (f₃ : Ternary k W) :
    compThree k W (inverseTwo k W f₂) f₂ (inverseThree k W f₂ f₃) f₃ = 0 := by
  ext a b c
  simp [compThree_apply, inverseTwo_apply, inverseThree_apply]
  abel

/-- Conversely the vanishing projections uniquely force these formulas. -/
theorem inverse_components_unique (f₂ g₂ : Binary k W) (f₃ g₃ : Ternary k W)
    (h₂ : compTwo k W f₂ g₂ = 0) (h₃ : compThree k W f₂ g₂ f₃ g₃ = 0) :
    g₂ = inverseTwo k W f₂ ∧ g₃ = inverseThree k W f₂ f₃ := by
  have h₂' : g₂ = inverseTwo k W f₂ := by
    unfold compTwo at h₂
    exact eq_neg_of_add_eq_zero_right h₂
  subst g₂
  refine ⟨rfl, ?_⟩
  ext a b c
  have h := congrArg (fun (z : Ternary k W) => z a b c) h₃
  simp [compThree_apply, inverseTwo_apply] at h
  rw [inverseThree_apply]
  apply eq_of_sub_eq_zero
  rw [← h]
  abel

/-- Degree-zero means the binary map adds the two input degrees. -/
def BinaryDegreeZero (grading : ℤ → Submodule k W) (f : Binary k W) : Prop :=
  ∀ (i j : ℤ) (a b : W), a ∈ grading i → b ∈ grading j → f a b ∈ grading (i+j)

/-- Likewise for a ternary map. The grading may in particular be the
homogeneous subspaces of a directly graded vector space. -/
def TernaryDegreeZero (grading : ℤ → Submodule k W) (f : Ternary k W) : Prop :=
  ∀ (i j l : ℤ) (a b c : W), a ∈ grading i → b ∈ grading j → c ∈ grading l →
    f a b c ∈ grading (i+j+l)

theorem inverseTwo_degreeZero (grading : ℤ → Submodule k W) (f₂ : Binary k W)
    (h₂ : BinaryDegreeZero k W grading f₂) :
    BinaryDegreeZero k W grading (inverseTwo k W f₂) := by
  intro i j a b ha hb
  rw [inverseTwo_apply]
  exact (grading (i+j)).neg_mem (h₂ i j a b ha hb)

theorem inverseThree_degreeZero (grading : ℤ → Submodule k W)
    (f₂ : Binary k W) (f₃ : Ternary k W)
    (h₂ : BinaryDegreeZero k W grading f₂) (h₃ : TernaryDegreeZero k W grading f₃) :
    TernaryDegreeZero k W grading (inverseThree k W f₂ f₃) := by
  intro i j l a b c ha hb hc
  rw [inverseThree_apply]
  have hL := h₂ (i+j) l (f₂ a b) c (h₂ i j a b ha hb) hc
  have hR := h₂ i (j+l) a (f₂ b c) ha (h₂ j l b c hb hc)
  rw [← add_assoc] at hR
  exact (grading (i+j+l)).add_mem ((grading (i+j+l)).add_mem
    ((grading (i+j+l)).neg_mem (h₃ i j l a b c ha hb hc)) hL) hR

end MathLibrary.HomologicalAlgebra.LowArityCoalgebraCoordinates
