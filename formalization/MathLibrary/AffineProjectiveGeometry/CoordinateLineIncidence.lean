import MathLibrary.AffineProjectiveGeometry.AffineLinesAndPlanes
import MathLibrary.AffineProjectiveGeometry.AffineCombinationFibers
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace MathLibrary.AffineProjectiveGeometry.CoordinateLineIncidence

open AffineSubspace
open AffineLinesAndPlanes (Space3)
open AffineCombinationFibers (Plane)

noncomputable section

section EquationPlane

/-- The homogeneous form underlying the plane `x + 2y - z = 4`. -/
def equationForm : Space3 →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (2 : ℝ) • (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)) -
    (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp]
theorem equationForm_apply (p : Space3) : equationForm p = p.1 + 2 * p.2.1 - p.2.2 := rfl

/-- The affine plane based at `(4,0,0)` with the kernel of the homogeneous form as direction. -/
def equationPlane : AffineSubspace ℝ Space3 := mk' (4, 0, 0) equationForm.ker

/-- Membership in this affine plane agrees with the stated inhomogeneous equation. -/
theorem mem_equationPlane (p : Space3) : p ∈ equationPlane ↔ p.1 + 2 * p.2.1 - p.2.2 = 4 := by
  rw [equationPlane, mem_mk', LinearMap.mem_ker, equationForm_apply, vsub_eq_sub]
  change p.1 - 4 + 2 * (p.2.1 - 0) - (p.2.2 - 0) = 0 ↔ _
  constructor <;> intro h <;> linarith

/-- The two independent direction vectors of the example. -/
def directionVectors : Fin 2 → Space3 := ![(-2, 1, 0), (1, 0, 1)]

/-- Math Workspace anchor: h-5595bd690675f8da. The two free coordinates give every point of the plane. -/
theorem equation_parameterization (p : Space3) :
    p ∈ equationPlane ↔ p = (4, 0, 0) + p.2.1 • directionVectors 0 + p.2.2 • directionVectors 1 := by
  rw [mem_equationPlane]
  constructor
  · intro h
    ext <;> simp [directionVectors, smul_eq_mul]
    linarith
  · intro h
    have h₁ := congrArg (fun q : Space3 => q.1) h
    simp [directionVectors, smul_eq_mul] at h₁
    linarith

/-- The direction is the span of the two displayed vectors. -/
theorem equation_direction : equationPlane.direction = Submodule.span ℝ (Set.range directionVectors) := by
  rw [equationPlane, direction_mk']
  apply le_antisymm
  · intro p hp
    rw [LinearMap.mem_ker, equationForm_apply] at hp
    have h₀ : directionVectors 0 ∈ Submodule.span ℝ (Set.range directionVectors) :=
      Submodule.subset_span (Set.mem_range_self 0)
    have h₁ : directionVectors 1 ∈ Submodule.span ℝ (Set.range directionVectors) :=
      Submodule.subset_span (Set.mem_range_self 1)
    have he : p = p.2.1 • directionVectors 0 + p.2.2 • directionVectors 1 := by
      ext <;> simp [directionVectors, smul_eq_mul]
      linarith
    exact he.symm ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ h₀) (Submodule.smul_mem _ _ h₁)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change directionVectors i ∈ equationForm.ker
    rw [LinearMap.mem_ker, equationForm_apply]
    fin_cases i <;> norm_num [directionVectors]

/-- Reading the second and third coordinates proves that the direction vectors are independent. -/
theorem equation_vectors_independent : LinearIndependent ℝ directionVectors := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro a b h
  simp only [Fintype.linearCombination_apply, Fin.sum_univ_two] at h
  have hy := congrArg (fun q : Space3 => q.2.1) h
  have hz := congrArg (fun q : Space3 => q.2.2) h
  change a 0 * 1 + a 1 * 0 = b 0 * 1 + b 1 * 0 at hy
  change a 0 * 0 + a 1 * 1 = b 0 * 0 + b 1 * 1 at hz
  norm_num at hy hz
  funext i
  fin_cases i
  · exact hy
  · exact hz

/-- The affine plane has dimension two. -/
theorem equation_finrank : Module.finrank ℝ equationPlane.direction = 2 := by
  rw [equation_direction, finrank_span_eq_card equation_vectors_independent, Fintype.card_fin]

/-- The same plane can be written with the other stated base point. -/
theorem equation_rebase : equationPlane = mk' (2, 1, 0) (Submodule.span ℝ (Set.range directionVectors)) := by
  have hq : ((2, 1, 0) : Space3) ∈ equationPlane := (mem_equationPlane (2, 1, 0)).mpr (by norm_num)
  rw [← equation_direction]
  exact (mk'_eq hq).symm

end EquationPlane

section PlanarLines

/-- Math Workspace anchor: h-a524cb47f73dcac9. Nonparallel nonempty affine lines in the real
plane meet in exactly one point. -/
theorem planar_lines_unique_intersection {A B : AffineSubspace ℝ Plane}
    (hA : (A : Set Plane).Nonempty) (hB : (B : Set Plane).Nonempty)
    (h₁ : Module.finrank ℝ A.direction = 1) (h₂ : Module.finrank ℝ B.direction = 1)
    (hne : A.direction ≠ B.direction) : ∃! x, x ∈ A ∧ x ∈ B := by
  have hinf : A.direction ⊓ B.direction = ⊥ := by
    by_contra h
    have hp := Submodule.one_le_finrank_iff.mpr h
    have ha : A.direction ⊓ B.direction = A.direction :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [h₁]; exact hp)
    have hb : A.direction ⊓ B.direction = B.direction :=
      Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [h₂]; exact hp)
    exact hne (ha.symm.trans hb)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A.direction B.direction
  rw [hinf, finrank_bot, add_zero, h₁, h₂] at hdim
  have hsup : A.direction ⊔ B.direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [Plane, Module.finrank_prod] using hdim)
  obtain ⟨x, hx⟩ := inter_eq_singleton_of_nonempty_of_isCompl hA hB (IsCompl.of_eq hinf hsup)
  have hchar (y : Plane) : y ∈ A ∧ y ∈ B ↔ y = x := by
    change y ∈ (A : Set Plane) ∩ (B : Set Plane) ↔ y = x
    rw [hx, Set.mem_singleton_iff]
  exact ⟨x, (hchar x).mpr rfl, fun y hy => (hchar y).mp hy⟩

/-- Two disjoint nonempty affine lines in the real plane have equal directions. -/
theorem disjoint_planar_lines_direction_eq {A B : AffineSubspace ℝ Plane}
    (hA : (A : Set Plane).Nonempty) (hB : (B : Set Plane).Nonempty)
    (h₁ : Module.finrank ℝ A.direction = 1) (h₂ : Module.finrank ℝ B.direction = 1)
    (hd : Disjoint (A : Set Plane) (B : Set Plane)) : A.direction = B.direction := by
  by_contra h
  obtain ⟨x, hx, _⟩ := planar_lines_unique_intersection hA hB h₁ h₂ h
  exact Set.disjoint_left.mp hd hx.1 hx.2

end PlanarLines

section SkewLines

/-- The first spatial line is the first coordinate axis. -/
def skewFirst : AffineSubspace ℝ Space3 := mk' (0, 0, 0) (ℝ ∙ ((1, 0, 0) : Space3))

/-- The second spatial line has second-axis direction and third coordinate one. -/
def skewSecond : AffineSubspace ℝ Space3 := mk' (0, 0, 1) (ℝ ∙ ((0, 1, 0) : Space3))

/-- The first spatial line agrees with its coordinate parameterization. -/
theorem skewFirst_parameters (p : Space3) : p ∈ skewFirst ↔ ∃ s : ℝ, p = (s, 0, 0) := by
  rw [skewFirst, mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
  change (∃ s : ℝ, s • ((1, 0, 0) : Space3) = p - 0) ↔ _
  simp only [sub_zero]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s, by ext <;> simp [smul_eq_mul]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, by ext <;> simp [smul_eq_mul]⟩

/-- The second spatial line agrees with its coordinate parameterization. -/
theorem skewSecond_parameters (p : Space3) : p ∈ skewSecond ↔ ∃ t : ℝ, p = (0, t, 1) := by
  rw [skewSecond, mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    calc
      p = t • (0, 1, 0) + (0, 0, 1) := by rw [ht, sub_add_cancel]
      _ = _ := by ext <;> simp [smul_eq_mul]
  · rintro ⟨t, rfl⟩
    exact ⟨t, by ext <;> simp [smul_eq_mul]⟩

/-- Math Workspace anchor: h-e0a372dc9f0dbf93. The spatial lines are disjoint because their
third coordinates differ. -/
theorem skew_disjoint : Disjoint (skewFirst : Set Space3) (skewSecond : Set Space3) := by
  apply Set.disjoint_left.mpr
  intro p h₁ h₂
  obtain ⟨s, rfl⟩ := (skewFirst_parameters p).mp h₁
  obtain ⟨t, ht⟩ := (skewSecond_parameters (s, 0, 0)).mp h₂
  have hz := congrArg (fun q : Space3 => q.2.2) ht
  norm_num at hz

/-- The first coordinate direction lies in only the first direction subspace. -/
theorem skew_direction_ne : skewFirst.direction ≠ skewSecond.direction := by
  rw [skewFirst, skewSecond, direction_mk', direction_mk']
  intro h
  have h₁ : ((1, 0, 0) : Space3) ∈ ℝ ∙ ((1, 0, 0) : Space3) := Submodule.mem_span_singleton_self _
  rw [h, Submodule.mem_span_singleton] at h₁
  obtain ⟨t, ht⟩ := h₁
  have hx := congrArg (fun q : Space3 => q.1) ht
  change t * 0 = 1 at hx
  norm_num at hx

end SkewLines

end

end MathLibrary.AffineProjectiveGeometry.CoordinateLineIncidence
