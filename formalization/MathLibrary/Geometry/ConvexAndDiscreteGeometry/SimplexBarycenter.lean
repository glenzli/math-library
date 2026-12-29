import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators

noncomputable section

/--
The origin and the standard coordinate vectors, indexed by `none` and `some i`.
Math Workspace anchor: h-aca5e9aba9913858
-/
def simplexVertex (d : ℕ) : Option (Fin d) → Fin d → ℝ
  | none => 0
  | some i => Pi.single i 1

/--
The barycenter of the origin and the coordinate vectors has the same value in every coordinate.
Math Workspace anchor: h-aca5e9aba9913858
-/
def simplexBarycenter (d : ℕ) : Fin d → ℝ := fun _ => ((d : ℝ) + 1)⁻¹

private theorem simplex_vertex_apply {d : ℕ} (j : Option (Fin d)) (i : Fin d) :
    simplexVertex d j i = if j = some i then 1 else 0 := by
  cases j <;> simp [simplexVertex, Pi.single_apply, eq_comm]

private theorem simplex_vertex_injective (d : ℕ) : Function.Injective (simplexVertex d) := by
  intro i j h
  cases i with
  | none =>
      cases j with
      | none => rfl
      | some j =>
          have hj := congrFun h j
          simp [simplex_vertex_apply] at hj
  | some i =>
      by_contra hne
      have hi := congrFun h i
      simp [simplex_vertex_apply, Ne.symm hne] at hi

private theorem simplex_inv_pos (d : ℕ) : 0 < ((d : ℝ) + 1)⁻¹ := by positivity

/--
The point in the exercise is the sum of the standard basis vectors divided by `d + 1`.
Math Workspace anchor: h-aca5e9aba9913858
-/
theorem simplex_barycenter_formula (d : ℕ) :
    simplexBarycenter d = ((d : ℝ) + 1)⁻¹ • (∑ i : Fin d, simplexVertex d (some i)) := by
  funext i
  simp [simplexBarycenter, simplex_vertex_apply]

/--
The convex combination assigning the same weight to every vertex gives the barycenter.
Math Workspace anchor: h-aca5e9aba9913858
-/
theorem simplex_barycenter_mem_hull (d : ℕ) : simplexBarycenter d ∈
    convexHull ℝ (range (simplexVertex d)) := by
  let w : ℝ := ((d : ℝ) + 1)⁻¹
  refine mem_convexHull_of_exists_fintype (fun _ => w) (simplexVertex d)
    (fun _ => (simplex_inv_pos d).le) ?_ mem_range_self ?_
  · simp [w, nsmul_eq_mul, Nat.cast_add, mul_inv_cancel₀ (show (d : ℝ) + 1 ≠ 0 by positivity)]
  · rw [Fintype.sum_option, ← Finset.smul_sum]
    simp [simplexVertex, w, simplex_barycenter_formula]

/--
Grouping repeated vertices gives the weight `1/(d+1)` at each vertex, including the origin.
Math Workspace anchor: h-aca5e9aba9913858
-/
theorem simplex_barycenter_weights {d : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Option (Fin d)) (w : ι → ℝ) (hsum : ∑ i, w i = 1)
    (hpoint : (∑ i, w i • simplexVertex d (v i)) = simplexBarycenter d) (j : Option (Fin d)) :
    (∑ i, if v i = j then w i else 0) = ((d : ℝ) + 1)⁻¹ := by
  let weight (j : Option (Fin d)) := ∑ i, if v i = j then w i else 0
  have hsome (k : Fin d) : weight (some k) = ((d : ℝ) + 1)⁻¹ := by
    simpa [weight, simplexBarycenter, simplex_vertex_apply, smul_eq_mul, mul_ite] using
      congrFun hpoint k
  have htotal : ∑ k, weight k = 1 := by
    dsimp only [weight]
    rw [Finset.sum_comm]
    simp [hsum]
  cases j with
  | some k => exact hsome k
  | none =>
      have heq : weight none + (d : ℝ) * ((d : ℝ) + 1)⁻¹ = 1 := by
        simpa [Fintype.sum_option, hsome, nsmul_eq_mul] using htotal
      have hc : ((d : ℝ) + 1) * ((d : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      change weight none = ((d : ℝ) + 1)⁻¹
      linarith

open scoped Classical in
/--
The total weight at every vertex is `1/(d+1)` and every finite convex representation has at
least `d + 1` terms, allowing a repeated vertex in the input family.
Math Workspace anchor: h-aca5e9aba9913858
-/
theorem simplex_barycenter_requires_all {d : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Fin d → ℝ) (w : ι → ℝ) (hv : ∀ i, v i ∈ range (simplexVertex d))
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hpoint : (∑ i, w i • v i) = simplexBarycenter d) :
    (∀ j, (∑ i, if v i = simplexVertex d j then w i else 0) = ((d : ℝ) + 1)⁻¹) ∧
    (∀ j, ∃ i, v i = simplexVertex d j ∧ 0 < w i) ∧ d + 1 ≤ Fintype.card ι := by
  classical
  let label (i : ι) := Classical.choose (hv i)
  have hlabel (i) : simplexVertex d (label i) = v i := Classical.choose_spec (hv i)
  have hrep : (∑ i, w i • simplexVertex d (label i)) = simplexBarycenter d := by
    simpa only [hlabel] using hpoint
  have hall (j : Option (Fin d)) : ∃ i, label i = j ∧ 0 < w i := by
    by_contra h
    have hz : (∑ i, if label i = j then w i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : label i = j
      · have hn : ¬ 0 < w i := fun hp => h ⟨i, hi, hp⟩
        simp [hi, le_antisymm (le_of_not_gt hn) (hw i)]
      · simp [hi]
    exact (simplex_inv_pos d).ne' ((simplex_barycenter_weights label w hsum hrep j).symm.trans hz)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hlabel_iff (i) : v i = simplexVertex d j ↔ label i = j := by
      rw [← hlabel i]
      exact (simplex_vertex_injective d).eq_iff
    simpa only [hlabel_iff] using simplex_barycenter_weights label w hsum hrep j
  · intro j
    obtain ⟨i, hi, hpos⟩ := hall j
    exact ⟨i, (hlabel i).symm.trans (congrArg (simplexVertex d) hi), hpos⟩
  · have hcard := Fintype.card_le_of_surjective label (fun j => (hall j).imp fun _ h => h.1)
    simpa using hcard

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
