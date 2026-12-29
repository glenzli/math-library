import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SeparationExamples
import Mathlib.Analysis.Convex.Combination

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/--
The four indexed points A, B, C, P in the order of exercise 6.1.
Math Workspace anchor: h-1de779d2b9f54046
-/
def radonExercisePoints : Fin 4 → Plane :=
  ![planePoint 0 0, planePoint 4 0, planePoint 0 4, planePoint 1 1]

private theorem radonExercisePoints_injective : Function.Injective radonExercisePoints := by
  intro i j h
  have h₀ := congrArg (fun x : Plane => x 0) h
  have h₁ := congrArg (fun x : Plane => x 1) h
  fin_cases i <;> fin_cases j <;>
    first | rfl | (norm_num [radonExercisePoints, planePoint] at h₀ <;>
      norm_num [radonExercisePoints, planePoint] at h₁)

private theorem radonExercise_exists_weights {I : Set (Fin 4)} {x : Plane}
    (hx : x ∈ convexHull ℝ (radonExercisePoints '' I)) :
    ∃ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i ∉ I, w i = 0) ∧
      (∑ i, w i • radonExercisePoints i) = x := by
  classical
  let T := (Set.toFinite I).toFinset
  have hT (i : Fin 4) : i ∈ T ↔ i ∈ I := by simp [T]
  have hU : ((T.image radonExercisePoints : Finset Plane) : Set Plane) = radonExercisePoints '' I := by
    simp [T, Finset.coe_image]
  have hx' : x ∈ convexHull ℝ (↑(T.image radonExercisePoints) : Set Plane) := by
    rw [hU]
    exact hx
  obtain ⟨v, hv₀, hvsum, hvx⟩ := Finset.mem_convexHull'.mp hx'
  let w (i : Fin 4) := if i ∈ T then v (radonExercisePoints i) else 0
  have hzero (i : Fin 4) (hi : i ∉ T) : w i = 0 := if_neg hi
  have hw (i : Fin 4) (hi : i ∈ T) : w i = v (radonExercisePoints i) := if_pos hi
  have hsum : (∑ i, w i) = 1 := calc
    _ = ∑ i ∈ T, w i := (Finset.sum_subset (Finset.subset_univ T) fun i _ hi => hzero i hi).symm
    _ = ∑ i ∈ T, v (radonExercisePoints i) := Finset.sum_congr rfl hw
    _ = ∑ y ∈ T.image radonExercisePoints, v y :=
      (Finset.sum_image fun _ _ _ _ h => radonExercisePoints_injective h).symm
    _ = 1 := hvsum
  have hpoint : (∑ i, w i • radonExercisePoints i) = x := calc
    _ = ∑ i ∈ T, w i • radonExercisePoints i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) ?_
      intro i _ hi
      rw [hzero i hi, zero_smul]
    _ = ∑ i ∈ T, v (radonExercisePoints i) • radonExercisePoints i := by
      exact Finset.sum_congr rfl fun i hi => by rw [hw i hi]
    _ = ∑ y ∈ T.image radonExercisePoints, v y • y := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => radonExercisePoints_injective h
    _ = x := hvx
  refine ⟨w, ?_, hsum, fun i hi => hzero i (mt (hT i).mp hi), hpoint⟩
  intro i
  by_cases hi : i ∈ T
  · rw [hw i hi]
    exact hv₀ _ (Finset.mem_image_of_mem _ hi)
  · rw [hzero i hi]

/--
The affine relation space of the four labeled points consists exactly of the
multiples of the coefficient vector (2,1,1,-4).
Math Workspace anchor: h-1de779d2b9f54046
-/
theorem radonExercise_affine_relations (w : Fin 4 → ℝ) :
    (∑ i, w i) = 0 ∧ (∑ i, w i • radonExercisePoints i) = 0 ↔
      ∃ c : ℝ, w = ![2 * c, c, c, -4 * c] := by
  constructor
  · rintro ⟨hSum, hPoint⟩
    have hx := congrArg (fun z : Plane => z 0) hPoint
    have hy := congrArg (fun z : Plane => z 1) hPoint
    simp [Fin.sum_univ_succ] at hSum
    simp [Fin.sum_univ_succ, radonExercisePoints, planePoint] at hx hy
    refine ⟨w 1, ?_⟩
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro ⟨c, rfl⟩
    constructor
    · simp [Fin.sum_univ_succ]
      ring
    · apply PiLp.ext
      intro i
      fin_cases i <;> simp [Fin.sum_univ_succ, radonExercisePoints, planePoint] <;> ring

/--
The stated barycentric combination of the three vertices is P.
Math Workspace anchor: h-1de779d2b9f54046
-/
theorem radonExercise_point_weighted_sum :
    (1 / 2 : ℝ) • radonExercisePoints 0 + (1 / 4 : ℝ) • radonExercisePoints 1 +
      (1 / 4 : ℝ) • radonExercisePoints 2 = planePoint 1 1 := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change (1 / 2 : ℝ) * 0 + (1 / 4) * 4 + (1 / 4) * 0 = 1
    norm_num
  · change (1 / 2 : ℝ) * 0 + (1 / 4) * 0 + (1 / 4) * 4 = 1
    norm_num

/--
The convex hull of A, B, C contains P, using the stated weights 1/2, 1/4, 1/4.
Math Workspace anchor: h-1de779d2b9f54046
-/
theorem radonExercise_point_in_triangle :
    planePoint 1 1 ∈ convexHull ℝ (radonExercisePoints '' ({3} : Set (Fin 4))ᶜ) := by
  let w : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let p (i : Fin 3) := radonExercisePoints (Fin.castLE (by decide : 3 ≤ 4) i)
  refine mem_convexHull_of_exists_fintype w p ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> norm_num [w]
  · norm_num [Fin.sum_univ_succ, w]
  · intro i
    exact ⟨Fin.castLE (by decide : 3 ≤ 4) i, by fin_cases i <;> decide, rfl⟩
  · simpa [Fin.sum_univ_succ, w, p, radonExercisePoints, add_assoc] using radonExercise_point_weighted_sum

/--
The complementary parts containing P alone and A, B, C meet at exactly P.
Math Workspace anchor: h-1de779d2b9f54046
-/
theorem radonExercise_intersection :
    convexHull ℝ (radonExercisePoints '' ({3} : Set (Fin 4))) ∩
      convexHull ℝ (radonExercisePoints '' ({3} : Set (Fin 4))ᶜ) = {planePoint 1 1} := by
  rw [image_singleton, convexHull_singleton]
  exact singleton_inter_of_mem radonExercise_point_in_triangle

/--
Even allowing two arbitrary disjoint groups, the only way their hulls intersect is to
put P in one part and all three vertices in the other.
Math Workspace anchor: h-1de779d2b9f54046
-/
theorem radonExercise_unique_partition {I J : Set (Fin 4)} (hdisj : Disjoint I J)
    (h : (convexHull ℝ (radonExercisePoints '' I) ∩ convexHull ℝ (radonExercisePoints '' J)).Nonempty) :
    (I = ({3} : Set (Fin 4)) ∧ J = ({3} : Set (Fin 4))ᶜ) ∨
      (I = ({3} : Set (Fin 4))ᶜ ∧ J = ({3} : Set (Fin 4))) := by
  obtain ⟨x, hI, hJ⟩ := h
  obtain ⟨u, hu₀, huSum, huZero, huX⟩ := radonExercise_exists_weights hI
  obtain ⟨v, hv₀, hvSum, hvZero, hvX⟩ := radonExercise_exists_weights hJ
  let w (i : Fin 4) := u i - v i
  have hwSum : (∑ i, w i) = 0 := by simp [w, Finset.sum_sub_distrib, huSum, hvSum]
  have hwX : (∑ i, w i • radonExercisePoints i) = 0 := by
    simp [w, sub_smul, Finset.sum_sub_distrib, huX, hvX]
  obtain ⟨c, hw⟩ := (radonExercise_affine_relations w).mp ⟨hwSum, hwX⟩
  have hc : c ≠ 0 := by
    intro hc
    have huEvery (i : Fin 4) : u i = 0 := by
      by_cases hi : i ∈ I
      · have hvi : v i = 0 := hvZero _ (disjoint_left.mp hdisj hi)
        have hwi : w i = 0 := by rw [hw, hc]; fin_cases i <;> norm_num
        change u i - v i = 0 at hwi
        simpa only [hvi, sub_zero] using hwi
      · exact huZero i hi
    simp [huEvery] at huSum
  have hwNonzero (i : Fin 4) : w i ≠ 0 := by
    rw [hw]
    fin_cases i <;> norm_num [hc]
  have hPositive (i : Fin 4) : i ∈ I ↔ 0 < w i := by
    constructor
    · intro hi
      have hvi : v i = 0 := hvZero _ (disjoint_left.mp hdisj hi)
      have hwi : 0 ≤ w i := by simpa only [w, hvi, sub_zero] using hu₀ i
      exact lt_of_le_of_ne hwi (hwNonzero i).symm
    · intro hi
      by_contra hni
      have hwi : w i ≤ 0 := by simpa only [w, huZero i hni, zero_sub] using neg_nonpos.mpr (hv₀ i)
      exact hi.not_ge hwi
  have hNegative (i : Fin 4) : i ∈ J ↔ w i < 0 := by
    constructor
    · intro hi
      have hui : u i = 0 := huZero _ (disjoint_left.mp hdisj.symm hi)
      have hwi : w i ≤ 0 := by simpa only [w, hui, zero_sub] using neg_nonpos.mpr (hv₀ i)
      exact lt_of_le_of_ne hwi (hwNonzero i)
    · intro hi
      by_contra hni
      have hwi : 0 ≤ w i := by simpa only [w, hvZero i hni, sub_zero] using hu₀ i
      exact hi.not_ge hwi
  rcases lt_or_gt_of_ne hc with hc | hc
  · have h₂ : 2 * c < 0 := by linarith
    have h₄ : 0 < -4 * c := by linarith
    have hnc := hc.not_gt
    have hn₂ := h₂.not_gt
    have hn₄ := h₄.not_gt
    left
    constructor
    · ext i
      rw [hPositive, hw]
      fin_cases i <;> simp [*]
      linarith only [hc]
    · ext i
      rw [hNegative, hw]
      fin_cases i <;> simp [*]
  · have h₂ : 0 < 2 * c := by linarith
    have h₄ : -4 * c < 0 := by linarith
    have hnc := hc.not_gt
    have hn₂ := h₂.not_gt
    have hn₄ := h₄.not_gt
    right
    constructor
    · ext i
      rw [hPositive, hw]
      fin_cases i <;> simp [*]
      linarith only [hc]
    · ext i
      rw [hNegative, hw]
      fin_cases i <;> simp [*]

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
