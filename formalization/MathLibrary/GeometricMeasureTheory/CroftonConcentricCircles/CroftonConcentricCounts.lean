import MathLibrary.GeometricMeasureTheory.CroftonConcentricCircles.CroftonCircleFibers
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MathLibrary.GeometricMeasureTheory

open Metric Set
open scoped ENNReal InnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The union of the two physical concentric circles in the Euclidean plane. -/
def crofton_concentric_circles (c : Plane) (R r : ℝ) : Set Plane := sphere c R ∪ sphere c r

theorem crofton_distinct_circles_disjoint (c : Plane) {R r : ℝ} (hne : r ≠ R) :
    Disjoint (sphere c R) (sphere c r) := by
  refine Set.disjoint_left.2 fun _ hR hr => ?_
  exact hne ((mem_sphere.1 hr).symm.trans (mem_sphere.1 hR))

/-- A line meeting the disjoint union counts each geometric point once. -/
theorem crofton_concentric_count_add (c u : Plane) {R r : ℝ} (hne : r ≠ R) (t : ℝ) :
    crofton_count (crofton_concentric_circles c R r) u t =
      crofton_count (sphere c R) u t + crofton_count (sphere c r) u t := by
  have hFibers : crofton_line_fiber (crofton_concentric_circles c R r) u t =
      crofton_line_fiber (sphere c R) u t ∪ crofton_line_fiber (sphere c r) u t := by
    ext x
    simp only [crofton_line_fiber, crofton_concentric_circles, mem_setOf_eq, mem_union, or_and_right]
  have hDisj : Disjoint (crofton_line_fiber (sphere c R) u t)
      (crofton_line_fiber (sphere c r) u t) :=
    (crofton_distinct_circles_disjoint c hne).mono (fun _ h => h.1) (fun _ h => h.1)
  simp only [crofton_count, hFibers, encard_union_eq hDisj, ENat.toENNReal_add]

/-- The full pointwise count, including both pairs of tangent offsets.
The original centered offsets are obtained by taking the common center to zero.

Math Workspace anchor: h-93ffde1ad0c4d24c
-/
theorem crofton_concentric_count (c : Plane) {r R : ℝ} (hr : 0 < r) (hR : r < R) (θ t : ℝ) :
    crofton_count (crofton_concentric_circles c R r) (crofton_normal θ) t =
      let ρ := |t - crofton_projection (crofton_normal θ) c|
      if ρ < r then 4 else if ρ = r then 3 else if ρ < R then 2 else if ρ = R then 1 else 0 := by
  have hu : ‖crofton_normal θ‖ = 1 := norm_planeUnitDirection θ
  let ρ := |t - crofton_projection (crofton_normal θ) c|
  rw [crofton_concentric_count_add c _ hR.ne, crofton_circle_count hu c (hr.trans hR).le,
    crofton_circle_count hu c hr.le]
  change ((if ρ < R then 2 else if ρ = R then 1 else 0) +
      (if ρ < r then 2 else if ρ = r then 1 else 0) : ℝ≥0∞) =
      (if ρ < r then 4 else if ρ = r then 3 else if ρ < R then 2 else if ρ = R then 1 else 0)
  by_cases hir : ρ < r
  · rw [if_pos (hir.trans hR), if_pos hir, if_pos hir]
    norm_num
  · rw [if_neg hir, if_neg hir]
    by_cases htr : ρ = r
    · have hr' : ρ < R := by simpa only [htr] using hR
      rw [if_pos hr', if_pos htr, if_pos htr]
      norm_num
    · rw [if_neg htr, if_neg htr, add_zero]

/-- Both inner tangent offsets give three points, and both outer tangent
offsets give one point. -/
theorem crofton_concentric_tangent_counts (c : Plane) {r R : ℝ} (hr : 0 < r) (hR : r < R) (θ : ℝ) :
    let E := crofton_concentric_circles c R r
    let u := crofton_normal θ
    let s := crofton_projection u c
    crofton_count E u (s - r) = 3 ∧ crofton_count E u (s + r) = 3 ∧
    crofton_count E u (s - R) = 1 ∧ crofton_count E u (s + R) = 1 := by
  dsimp only
  let s := crofton_projection (crofton_normal θ) c
  have hCount (t : ℝ) : crofton_count (crofton_concentric_circles c R r) (crofton_normal θ) t =
      if |t - s| < r then 4 else if |t - s| = r then 3
      else if |t - s| < R then 2 else if |t - s| = R then 1 else 0 :=
    crofton_concentric_count c hr hR θ t
  have hrMinus : |s - r - s| = r := by rw [show s - r - s = -r by ring, abs_neg, abs_of_pos hr]
  have hrPlus : |s + r - s| = r := by rw [add_sub_cancel_left, abs_of_pos hr]
  have hRMinus : |s - R - s| = R := by
    rw [show s - R - s = -R by ring, abs_neg, abs_of_pos (hr.trans hR)]
  have hRPlus : |s + R - s| = R := by rw [add_sub_cancel_left, abs_of_pos (hr.trans hR)]
  change crofton_count _ _ (s - r) = _ ∧ crofton_count _ _ (s + r) = _ ∧
    crofton_count _ _ (s - R) = _ ∧ crofton_count _ _ (s + R) = _
  rw [hCount (s - r), hCount (s + r), hCount (s - R), hCount (s + R)]
  simp only [hrMinus, hrPlus, hRMinus, hRPlus, lt_irrefl, if_false, if_true, hR.not_gt, hR.ne',
    and_self]

/-- The projection of one entire physical circle is the full closed interval
between its two supporting lines.

Math Workspace anchor: h-93ffde1ad0c4d24c
-/
theorem crofton_circle_projection (c : Plane) {u : Plane} (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    crofton_projection u '' sphere c a =
      Icc (crofton_projection u c - a) (crofton_projection u c + a) := by
  ext t
  let s := crofton_projection u c
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hd : ‖x - c‖ = a := by simpa only [mem_sphere, dist_eq_norm] using hx
    have hBound : |crofton_projection u x - s| ≤ a := by
      change |inner ℝ u x - inner ℝ u c| ≤ a
      rw [← inner_sub_right]
      simpa only [hu, one_mul, hd] using abs_real_inner_le_norm u (x - c)
    obtain ⟨h₁, h₂⟩ := abs_le.1 hBound
    change s - a ≤ crofton_projection u x ∧ crofton_projection u x ≤ s + a
    exact ⟨by linarith, by linarith⟩
  · intro ht
    have hAbs : |t - s| ≤ a := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hSq : (t - s) ^ 2 ≤ a ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg (t - s)) ha).2 hAbs
      rwa [sq_abs] at h
    let v := Real.sqrt (a ^ 2 - (t - s) ^ 2)
    have hFibre : crofton_circle_line c u t v ∈ crofton_line_fiber (sphere c a) u t := by
      rw [crofton_circle_fiber_eq hu c ha]
      refine ⟨v, ?_, rfl⟩
      exact Real.sq_sqrt (sub_nonneg.2 hSq)
    exact ⟨_, hFibre.1, hFibre.2⟩

/-- The projection interval of the union equals that of the outer circle. -/
theorem crofton_concentric_projection (c : Plane) {u : Plane} (hu : ‖u‖ = 1)
    {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    crofton_projection u '' crofton_concentric_circles c R r =
      Icc (crofton_projection u c - R) (crofton_projection u c + R) := by
  rw [crofton_concentric_circles, image_union, crofton_circle_projection c hu (hr.trans hR).le,
    crofton_circle_projection c hu hr.le]
  exact union_eq_left.2 (Icc_subset_Icc (by linarith) (by linarith))

/-- The full width of the projection interval of the union at every angle. -/
theorem crofton_concentric_width (c : Plane) {r R : ℝ} (hr : 0 < r) (hR : r < R) (θ : ℝ) :
    let s := crofton_projection (crofton_normal θ) '' crofton_concentric_circles c R r
    sSup s - sInf s = 2 * R := by
  have hu : ‖crofton_normal θ‖ = 1 := norm_planeUnitDirection θ
  dsimp only
  rw [crofton_concentric_projection c hu hr hR,
    csSup_Icc (by linarith [hr.trans hR]), csInf_Icc (by linarith [hr.trans hR])]
  ring

end MathLibrary.GeometricMeasureTheory
