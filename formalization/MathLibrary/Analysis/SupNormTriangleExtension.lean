import MathLibrary.Analysis.HilbertBarycenter
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# Adding the origin to three corners in the maximum norm

Three specified corners of the square have mutual distance two in the
finite product metric and distance one from the origin. If their images
are an equilateral triangle of side two, the equal-weight squared
barycenter identity gives the optimal extension constant to the origin.
-/

namespace MathLibrary.Analysis.SupNormTriangleExtension

open Set
open scoped BigOperators NNReal
open MathLibrary.Analysis.HilbertBarycenter

/-- The input points carry the actual maximum metric of the finite product. -/
def squareCorner : Fin 3 → Fin 2 → ℝ :=
  ![![1, 1], ![-1, 1], ![1, -1]]

theorem squareCorner_dist {i j : Fin 3} (hij : i ≠ j) :
    dist (squareCorner i) (squareCorner j) = 2 := by
  apply (dist_pi_eq_iff (by norm_num : (0 : ℝ) < 2)).mpr
  constructor
  · refine ⟨if i.val = 2 ∨ j.val = 2 then 1 else 0, ?_⟩
    fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | norm_num [squareCorner, Real.dist_eq]
  · intro k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [squareCorner, Real.dist_eq]

theorem squareCorner_dist_zero (i : Fin 3) :
    dist (0 : Fin 2 → ℝ) (squareCorner i) = 1 := by
  apply (dist_pi_eq_iff (by norm_num : (0 : ℝ) < 1)).mpr
  refine ⟨⟨0, ?_⟩, ?_⟩
  · fin_cases i <;> norm_num [squareCorner, Real.dist_eq]
  · intro k
    fin_cases i <;> fin_cases k <;> norm_num [squareCorner, Real.dist_eq]

private theorem squareCorner_injective : Function.Injective squareCorner := by
  intro i j h
  by_contra hij
  have hDist := squareCorner_dist hij
  rw [h, dist_self] at hDist
  norm_num at hDist

variable {E : Type*}

section Geometry

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The centroid of three equally weighted target points. -/
noncomputable def triangleCenter (y : Fin 3 → E) : E :=
  ∑ i, (1 / 3 : ℝ) • y i

private theorem sum_over_other_two (i : Fin 3) (f : Fin 3 → ℝ) (a : ℝ)
    (hSelf : f i = 0) (hOther : ∀ j, j ≠ i → f j = a) :
    (∑ j, f j) = 2 * a := by
  calc
    (∑ j, f j) = (∑ j ∈ Finset.univ.erase i, f j) + f i :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    _ = (∑ _j ∈ Finset.univ.erase i, a) + 0 := by
      rw [Finset.sum_congr rfl (fun j hj => hOther j (Finset.ne_of_mem_erase hj)), hSelf]
    _ = 2 * a := by
      norm_num [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul]

/-- The mean squared distance to the vertices equals the squared
distance to their centroid plus the exact variance. -/
theorem triangle_mean_sq_dist {y : Fin 3 → E}
    (hy : ∀ i j, i ≠ j → dist (y i) (y j) = 2) (p : E) :
    (∑ i, (1 / 3 : ℝ) * dist p (y i) ^ 2) = dist p (triangleCenter y) ^ 2 + 4 / 3 := by
  have hRow (i : Fin 3) :
      (∑ j, (1 / 3 : ℝ) * (1 / 3 : ℝ) * dist (y i) (y j) ^ 2) = 8 / 9 := by
    rw [sum_over_other_two i _ (4 / 9) (by simp) (fun j hij => by rw [hy i j hij.symm]; norm_num)]
    norm_num
  have h :=
    weighted_norm_sub_sq_eq_barycenter_pairwise Finset.univ (fun _ : Fin 3 => 1 / 3) y
      (by norm_num [Finset.sum_const]) p
  change (∑ i, (1 / 3 : ℝ) * ‖y i - p‖ ^ 2) =
    ‖triangleCenter y - p‖ ^ 2 +
      1 / 2 * ∑ i, ∑ j, (1 / 3 : ℝ) * (1 / 3 : ℝ) * ‖y i - y j‖ ^ 2 at h
  simp_rw [← dist_eq_norm, hRow, dist_comm (triangleCenter y) p,
    show ∀ i, dist (y i) p = dist p (y i) from fun _ => dist_comm _ _] at h
  norm_num [Finset.sum_const, nsmul_eq_mul] at h
  exact h

private theorem optimal_radius_sq : (2 / Real.sqrt 3 : ℝ) ^ 2 = 4 / 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private theorem one_le_optimal_radius : (1 : ℝ) ≤ 2 / Real.sqrt 3 := by
  apply (sq_le_sq₀ zero_le_one (by positivity)).mp
  rw [optimal_radius_sq]
  norm_num

theorem triangle_center_dist {y : Fin 3 → E}
    (hy : ∀ i j, i ≠ j → dist (y i) (y j) = 2) (i : Fin 3) :
    dist (triangleCenter y) (y i) = 2 / Real.sqrt 3 := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [optimal_radius_sq, dist_comm]
  have h := triangle_mean_sq_dist hy (y i)
  rw [sum_over_other_two i _ (4 / 3) (by simp) (fun j hij => by rw [hy i j hij.symm]; norm_num)] at h
  linarith only [h]

private theorem triangle_sq_bound {y : Fin 3 → E}
    (hy : ∀ i j, i ≠ j → dist (y i) (y j) = 2)
    {p : E} {r : ℝ} (hp : ∀ i, dist p (y i) ≤ r) :
    dist p (triangleCenter y) ^ 2 + 4 / 3 ≤ r ^ 2 := by
  have hr := dist_nonneg.trans (hp 0)
  rw [← triangle_mean_sq_dist hy p]
  calc
    _ ≤ ∑ _i : Fin 3, (1 / 3 : ℝ) * r ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ dist_nonneg hr).mpr (hp i)) (by norm_num)
    _ = r ^ 2 := by
      rw [← Finset.sum_mul, show (∑ _i : Fin 3, (1 / 3 : ℝ)) = 1 by norm_num, one_mul]

end Geometry

/-- Assign the prescribed values on the corners and a value at the origin. -/
noncomputable def fillOrigin (y : Fin 3 → E) (p : E) : (Fin 2 → ℝ) → E :=
  Function.extend squareCorner y (fun _ => p)

@[simp] theorem fillOrigin_corner (y : Fin 3 → E) (p : E) (i : Fin 3) :
    fillOrigin y p (squareCorner i) = y i :=
  squareCorner_injective.extend_apply _ _ i

@[simp] theorem fillOrigin_zero (y : Fin 3 → E) (p : E) :
    fillOrigin y p 0 = p := by
  apply Function.extend_apply'
  rintro ⟨i, hi⟩
  have h := squareCorner_dist_zero i
  rw [hi, dist_self] at h
  norm_num at h

section Metric

variable [MetricSpace E] {y : Fin 3 → E} {F : (Fin 2 → ℝ) → E} {L : ℝ≥0}

theorem triangle_old_data_lipschitz_iff (hy : ∀ i j, i ≠ j → dist (y i) (y j) = 2)
    (hData : ∀ i, F (squareCorner i) = y i) :
    LipschitzOnWith L F (range squareCorner) ↔ (1 : ℝ) ≤ L := by
  constructor
  · intro h
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hDist := h.dist_le_mul (squareCorner 0) (mem_range_self 0) (squareCorner 1) (mem_range_self 1)
    rw [hData, hData, hy 0 1 h01, squareCorner_dist h01] at hDist
    linarith only [hDist]
  · intro hL
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    by_cases hij : i = j
    · rw [hij, dist_self, dist_self, mul_zero]
    · rw [hData, hData, hy i j hij, squareCorner_dist hij]
      linarith only [hL]

/-- Adding the origin adds exactly the three inequalities for its prescribed value. -/
theorem triangle_added_origin_lipschitz_iff (hy : ∀ i j, i ≠ j → dist (y i) (y j) = 2)
    (hData : ∀ i, F (squareCorner i) = y i) :
    LipschitzOnWith L F (insert 0 (range squareCorner)) ↔
      (1 : ℝ) ≤ L ∧ ∀ i, dist (F 0) (y i) ≤ L := by
  constructor
  · intro h
    have hOld := h.mono (subset_insert 0 (range squareCorner))
    refine ⟨(triangle_old_data_lipschitz_iff hy hData).mp hOld, fun i => ?_⟩
    have hDist := h.dist_le_mul 0 (mem_insert 0 (range squareCorner))
      (squareCorner i) (mem_insert_of_mem _ (mem_range_self i))
    simpa only [hData, squareCorner_dist_zero, mul_one] using hDist
  · rintro ⟨hL, hOrigin⟩
    have hOld := (triangle_old_data_lipschitz_iff hy hData).mpr hL
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz
    rcases mem_insert_iff.mp hx with rfl | hx
    · rcases mem_insert_iff.mp hz with rfl | ⟨i, rfl⟩
      · rw [dist_self, dist_self, mul_zero]
      · rw [hData, squareCorner_dist_zero, mul_one]
        exact hOrigin i
    · rcases mem_insert_iff.mp hz with rfl | hz
      · obtain ⟨i, rfl⟩ := hx
        rw [dist_comm (F _) (F 0), dist_comm (squareCorner i) 0, hData, squareCorner_dist_zero, mul_one]
        exact hOrigin i
      · exact hOld.dist_le_mul x hx z hz

end Metric

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {y : Fin 3 → E} {F : (Fin 2 → ℝ) → E} {L : ℝ≥0}

/-- There is an extension on the four-point domain exactly at or above
the optimal constant. At the optimum the centroid gives a witness.

Math Workspace anchor: h-98e29aca3860ad97 等边三角形的最小补点常数
-/
theorem triangle_origin_extension_iff (hy : ∀ i j, i ≠ j → dist (y i) (y j) = 2) :
    (∃ G : (Fin 2 → ℝ) → E, LipschitzOnWith L G (insert 0 (range squareCorner)) ∧
      ∀ i, G (squareCorner i) = y i) ↔ (2 / Real.sqrt 3 : ℝ) ≤ L := by
  constructor
  · rintro ⟨G, hG, hData⟩
    have hBound := triangle_sq_bound hy ((triangle_added_origin_lipschitz_iff hy hData).mp hG).2
    apply (sq_le_sq₀ (by positivity) L.2).mp
    rw [optimal_radius_sq]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hBound
  · intro hL
    refine ⟨fillOrigin y (triangleCenter y), ?_, fillOrigin_corner y (triangleCenter y)⟩
    apply (triangle_added_origin_lipschitz_iff hy (fillOrigin_corner _ _)).mpr
    refine ⟨one_le_optimal_radius.trans hL, fun i => ?_⟩
    rw [fillOrigin_zero, triangle_center_dist hy]
    exact hL

theorem triangle_optimal_origin_eq_center
    (hy : ∀ i j, i ≠ j → dist (y i) (y j) = 2)
    (hData : ∀ i, F (squareCorner i) = y i)
    (hLip : LipschitzOnWith L F (insert 0 (range squareCorner)))
    (hL : (L : ℝ) = 2 / Real.sqrt 3) :
    F 0 = triangleCenter y := by
  have h := triangle_sq_bound hy ((triangle_added_origin_lipschitz_iff hy hData).mp hLip).2
  rw [hL, optimal_radius_sq] at h
  apply dist_eq_zero.mp
  nlinarith only [h, dist_nonneg (x := F 0) (y := triangleCenter y)]

/-- An actual Euclidean triangle with vertices `(0,0), (2,0), (1,√3)`. -/
noncomputable def planeTriangle (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (![![0, 0], ![2, 0], ![1, Real.sqrt 3]] i)

theorem planeTriangle_dist (i j : Fin 3) (hij : i ≠ j) :
    dist (planeTriangle i) (planeTriangle j) = 2 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | norm_num [planeTriangle, PiLp.sub_apply]

end MathLibrary.Analysis.SupNormTriangleExtension
