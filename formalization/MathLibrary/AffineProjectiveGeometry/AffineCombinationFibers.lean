import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace MathLibrary.AffineProjectiveGeometry.AffineCombinationFibers

open scoped BigOperators

noncomputable section

section General

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]

/-- The ordered coefficient families summing to one and representing the point `x`. -/
def coefficients (p : ι → E) (x : E) : Set (ι → ℝ) :=
  {w | (∑ i, w i) = 1 ∧ (∑ i, w i • p i) = x}

omit [Fintype ι] in
/-- Math Workspace anchor: h-54adaa0110f41a95. The affine span is a translate of the span of
the non-base-point differences. -/
theorem affineSpan_as_translate (p : ι → E) (i₀ : ι) :
    affineSpan ℝ (Set.range p) = AffineSubspace.mk' (p i₀)
      (Submodule.span ℝ (Set.range fun i : {i // i ≠ i₀} => p i -ᵥ p i₀)) := by
  have hp : p i₀ ∈ affineSpan ℝ (Set.range p) := mem_affineSpan ℝ (Set.mem_range_self i₀)
  have he := (AffineSubspace.mk'_eq hp).symm
  simpa only [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right_ne ℝ p i₀] using he

/-- The affine span is precisely the set of points with at least one coefficient family. -/
theorem mem_affineSpan_iff_nonempty_coefficients (p : ι → E) (x : E) :
    x ∈ affineSpan ℝ (Set.range p) ↔ (coefficients p x).Nonempty := by
  constructor
  · intro hx
    obtain ⟨w, hw, he⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at he
    exact ⟨w, hw, he.symm⟩
  · rintro ⟨w, hw, he⟩
    rw [← he, ← Finset.affineCombination_eq_linear_combination _ _ _ hw]
    exact affineCombination_mem_affineSpan hw p

/-- An affinely independent family gives unique coefficients at every point of its affine span. -/
theorem unique_coefficients {p : ι → E} (hp : AffineIndependent ℝ p) {x : E}
    (hx : x ∈ affineSpan ℝ (Set.range p)) : ∃! w, w ∈ coefficients p x := by
  obtain ⟨w, hw⟩ := (mem_affineSpan_iff_nonempty_coefficients p x).mp hx
  refine ⟨w, hw, fun w' hw' => funext fun i => ?_⟩
  exact hp.eq_of_sum_eq_sum (hw'.1.trans hw.1.symm) (hw'.2.trans hw.2.symm) i (Finset.mem_univ i)

/-- In the dependent case the same point has a distinct coefficient family for every real parameter. -/
theorem infinite_coefficients {p : ι → E} (hp : ¬AffineIndependent ℝ p) {x : E}
    (hx : x ∈ affineSpan ℝ (Set.range p)) : (coefficients p x).Infinite := by
  obtain ⟨w, hw₀, hwx⟩ := (mem_affineSpan_iff_nonempty_coefficients p x).mp hx
  rw [affineIndependent_iff_of_fintype] at hp
  push Not at hp
  obtain ⟨a, ha₀, hax, i, hi⟩ := hp
  rw [Finset.weightedVSub_eq_linear_combination _ ha₀] at hax
  let vary (t : ℝ) (j : ι) := w j + t * a j
  have hinj : Function.Injective vary := by
    intro s t h
    have he := congrFun h i
    change w i + s * a i = w i + t * a i at he
    exact mul_right_cancel₀ hi (add_left_cancel he)
  letI : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨t, rfl⟩
  change (∑ j, (w j + t * a j)) = 1 ∧ (∑ j, (w j + t * a j) • p j) = x
  constructor
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₀, ha₀, mul_zero, add_zero]
  · simp_rw [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hax, smul_zero, add_zero, hwx]

end General

section SquareExample

/-- The coordinate plane of exercise 1.3. -/
abbrev Plane := ℝ × ℝ

/-- The first three points of the square. -/
def triangle : Fin 3 → Plane := ![(0, 0), (2, 0), (0, 2)]

/-- The four square vertices in the specified order. -/
def square : Fin 4 → Plane := ![(0, 0), (2, 0), (0, 2), (2, 2)]

/-- The midpoint of either square diagonal. -/
def center : Plane := (1, 1)

/-- The solution relative to the first three points. -/
def triangleWeights : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]

/-- The one-parameter solution relative to all four points. -/
def squareWeights (s : ℝ) : Fin 4 → ℝ := ![s, 1 / 2 - s, 1 / 2 - s, s]

private theorem triangle_sum (w : Fin 3 → ℝ) : (∑ i, w i • triangle i) = (2 * w 1, 2 * w 2) := by
  rw [Fin.sum_univ_three]
  ext <;> simp [triangle, smul_eq_mul] <;> ring

private theorem square_sum (w : Fin 4 → ℝ) :
    (∑ i, w i • square i) = (2 * w 1 + 2 * w 3, 2 * w 2 + 2 * w 3) := by
  rw [Fin.sum_univ_four]
  ext <;> simp [square, smul_eq_mul] <;> ring

/-- The first three vertices are affinely independent. -/
theorem triangle_independent : AffineIndependent ℝ triangle := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw he i
  rw [Finset.weightedVSub_eq_linear_combination _ hw, triangle_sum] at he
  have h₁ := congrArg (fun x : Plane => x.1) he
  have h₂ := congrArg (fun x : Plane => x.2) he
  change 2 * w 1 = 0 at h₁
  change 2 * w 2 = 0 at h₂
  rw [Fin.sum_univ_three] at hw
  fin_cases i
  · change w 0 = 0
    linarith
  · change w 1 = 0
    linarith
  · change w 2 = 0
    linarith

/-- Math Workspace anchor: h-0109a2e6d60b4451. The coefficients of the square's center relative
to the first three vertices are unique and equal the stated values. -/
theorem triangle_coefficients : coefficients triangle center = {triangleWeights} := by
  ext w
  change ((∑ i, w i) = 1 ∧ (∑ i, w i • triangle i) = center) ↔ w = triangleWeights
  rw [triangle_sum, Fin.sum_univ_three]
  constructor
  · rintro ⟨hs, he⟩
    have h₁ := congrArg (fun x : Plane => x.1) he
    have h₂ := congrArg (fun x : Plane => x.2) he
    change 2 * w 1 = 1 at h₁
    change 2 * w 2 = 1 at h₂
    funext i
    fin_cases i
    · change w 0 = 0
      linarith
    · change w 1 = 1 / 2
      linarith
    · change w 2 = 1 / 2
      linarith
  · rintro rfl
    change (0 : ℝ) + 1 / 2 + 1 / 2 = 1 ∧ ((2 * (1 / 2), 2 * (1 / 2)) : Plane) = (1, 1)
    norm_num

/-- The coefficients of the center relative to the square are exactly the given real family. -/
theorem square_coefficients : coefficients square center = Set.range squareWeights := by
  ext w
  change ((∑ i, w i) = 1 ∧ (∑ i, w i • square i) = center) ↔ ∃ s, squareWeights s = w
  rw [square_sum, Fin.sum_univ_four]
  constructor
  · rintro ⟨hs, he⟩
    have h₁ := congrArg (fun x : Plane => x.1) he
    have h₂ := congrArg (fun x : Plane => x.2) he
    change 2 * w 1 + 2 * w 3 = 1 at h₁
    change 2 * w 2 + 2 * w 3 = 1 at h₂
    refine ⟨w 3, funext fun i => ?_⟩
    fin_cases i
    · change w 3 = w 0
      linarith
    · change 1 / 2 - w 3 = w 1
      linarith
    · change 1 / 2 - w 3 = w 2
      linarith
    · rfl
  · rintro ⟨s, rfl⟩
    change s + (1 / 2 - s) + (1 / 2 - s) + s = 1 ∧
      ((2 * (1 / 2 - s) + 2 * s, 2 * (1 / 2 - s) + 2 * s) : Plane) = (1, 1)
    constructor
    · ring
    · ext <;> simp <;> ring

/-- The fourth displacement is the sum of the second and the third displacements. -/
theorem square_displacement_relation :
    square 3 - square 0 = (square 1 - square 0) + (square 2 - square 0) := by
  change ((2, 2) : Plane) - (0, 0) = ((2, 0) : Plane) - (0, 0) + (((0, 2) : Plane) - (0, 0))
  ext <;> norm_num

/-- Distinct choices of the real parameter give distinct coefficients, so the square is affinely dependent. -/
theorem square_dependent : ¬AffineIndependent ℝ square := by
  intro h
  have ha : squareWeights 0 ∈ coefficients square center := by
    rw [square_coefficients]
    exact ⟨0, rfl⟩
  have hb : squareWeights 1 ∈ coefficients square center := by
    rw [square_coefficients]
    exact ⟨1, rfl⟩
  have he := h.eq_of_sum_eq_sum (ha.1.trans hb.1.symm) (ha.2.trans hb.2.symm) 3 (Finset.mem_univ 3)
  change (0 : ℝ) = 1 at he
  norm_num at he

end SquareExample

end

end MathLibrary.AffineProjectiveGeometry.AffineCombinationFibers
