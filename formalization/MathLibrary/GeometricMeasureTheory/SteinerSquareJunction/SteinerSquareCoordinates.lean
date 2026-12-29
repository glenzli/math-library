import Mathlib.Analysis.InnerProductSpace.PiL2

namespace MathLibrary.GeometricMeasureTheory.SteinerSquare

open WithLp

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

noncomputable def p₁ : Plane := toLp 2 ![1, 0]
noncomputable def p₂ : Plane := toLp 2 ![0, 1]
noncomputable def p₃ : Plane := -p₁
noncomputable def p₄ : Plane := -p₂

@[simp] theorem p₁_zero : p₁ 0 = 1 := rfl
@[simp] theorem p₁_one : p₁ 1 = 0 := rfl
@[simp] theorem p₂_zero : p₂ 0 = 0 := rfl
@[simp] theorem p₂_one : p₂ 1 = 1 := rfl
@[simp] theorem p₃_zero : p₃ 0 = -1 := by simp [p₃]
@[simp] theorem p₃_one : p₃ 1 = 0 := by simp [p₃]
@[simp] theorem p₄_zero : p₄ 0 = 0 := by simp [p₄]
@[simp] theorem p₄_one : p₄ 1 = -1 := by simp [p₄]

/-- The four actual terminals in the order used in the square construction. -/
noncomputable def vertices : Fin 4 → Plane := ![p₁, p₂, p₃, p₄]

@[simp] theorem vertices_zero : vertices 0 = p₁ := rfl
@[simp] theorem vertices_one : vertices 1 = p₂ := rfl
@[simp] theorem vertices_two : vertices 2 = p₃ := rfl
@[simp] theorem vertices_three : vertices 3 = p₄ := rfl

/-- The two unit directions on the square's diagonals. -/
noncomputable def d : Plane := toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
noncomputable def b : Plane := toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]

@[simp] theorem d_zero : d 0 = 1 / Real.sqrt 2 := rfl
@[simp] theorem d_one : d 1 = 1 / Real.sqrt 2 := rfl
@[simp] theorem b_zero : b 0 = 1 / Real.sqrt 2 := rfl
@[simp] theorem b_one : b 1 = -(1 / Real.sqrt 2) := rfl

noncomputable def t : ℝ := 1 / Real.sqrt 2 - 1 / Real.sqrt 6
noncomputable def q : Plane := t • d
noncomputable def s : Plane := -q

/-- The total length of the five actual straight edges of the construction. -/
noncomputable def constructionLength : ℝ :=
  dist p₁ q + dist p₂ q + dist q s + dist p₃ s + dist p₄ s

end MathLibrary.GeometricMeasureTheory.SteinerSquare
