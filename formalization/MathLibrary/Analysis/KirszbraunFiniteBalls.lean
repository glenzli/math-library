import MathLibrary.Analysis.HilbertBarycenter
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Lattice

/-!
# Finite intersections of the balls in Kirszbraun's lemma

Projecting onto the compact convex hull of the centers cannot increase the
maximum squared violation. A minimizer therefore exists in the whole space.
The active centers have a convex combination equal to that minimizer.
-/

open Filter InnerProductSpace Metric Set
open scoped BigOperators RealInnerProductSpace Topology

namespace MathLibrary.Analysis.Kirszbraun

variable {K ι : Type*} [NormedAddCommGroup K]

/-- The signed squared violation of the `i`-th ball. -/
noncomputable def squaredBallViolation (y : ι → K) (r : ι → ℝ) (z : K) (i : ι) : ℝ :=
  ‖z - y i‖ ^ 2 - (r i) ^ 2

/-- The maximum squared violation of a nonempty finite family. -/
noncomputable def maxBallViolation (s : Finset ι) (hs : s.Nonempty)
    (y : ι → K) (r : ι → ℝ) (z : K) : ℝ := s.sup' hs (squaredBallViolation y r z)

/-- The indices attaining the maximum at `z`. -/
noncomputable def activeBallCenters (s : Finset ι) (hs : s.Nonempty)
    (y : ι → K) (r : ι → ℝ) (z : K) : Finset ι := by
  classical
  exact s.filter fun i => squaredBallViolation y r z i = maxBallViolation s hs y r z

theorem mem_activeBallCenters {s : Finset ι} {hs : s.Nonempty} {y : ι → K} {r : ι → ℝ}
    {z : K} {i : ι} : i ∈ activeBallCenters s hs y r z ↔
      i ∈ s ∧ squaredBallViolation y r z i = maxBallViolation s hs y r z := by
  classical
  exact Finset.mem_filter

theorem squaredBallViolation_le_max {s : Finset ι} (hs : s.Nonempty) (y : ι → K) (r : ι → ℝ)
    (z : K) {i : ι} (hi : i ∈ s) : squaredBallViolation y r z i ≤ maxBallViolation s hs y r z :=
  Finset.le_sup' _ hi

theorem activeBallCenters_nonempty (s : Finset ι) (hs : s.Nonempty)
    (y : ι → K) (r : ι → ℝ) (z : K) : (activeBallCenters s hs y r z).Nonempty := by
  obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_sup' hs (squaredBallViolation y r z)
  exact ⟨i, mem_activeBallCenters.mpr ⟨hi, hEq.symm⟩⟩

private theorem continuous_squaredBallViolation (y : ι → K) (r : ι → ℝ) (i : ι) :
    Continuous (fun z => squaredBallViolation y r z i) :=
  ((continuous_id.sub continuous_const).norm.pow 2).sub continuous_const

theorem continuous_maxBallViolation (s : Finset ι) (hs : s.Nonempty)
    (y : ι → K) (r : ι → ℝ) : Continuous (maxBallViolation s hs y r) :=
  Continuous.finset_sup'_apply hs fun i _ => continuous_squaredBallViolation y r i

variable [InnerProductSpace ℝ K]

private theorem compact_convex_projection {C : Set K} (hC : IsCompact C) (hne : C.Nonempty)
    (hConvex : Convex ℝ C) (z : K) :
    ∃ p ∈ C, ∀ v ∈ C, ⟪z - p, v - p⟫_ℝ ≤ 0 := by
  obtain ⟨p, hp, hDist⟩ := hC.exists_infDist_eq_dist hne z
  refine ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero hConvex hp).mp ?_⟩
  simpa only [infDist_eq_iInf, dist_eq_norm] using hDist.symm

private theorem projection_direction_inner {z p v : K} (h : ⟪z - p, v - p⟫_ℝ ≤ 0) :
    ⟪z - v, p - z⟫_ℝ ≤ -‖p - z‖ ^ 2 := by
  rw [show z - v = (z - p) - (v - p) by abel, show p - z = -(z - p) by abel,
    inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, norm_neg]
  rw [real_inner_comm] at h
  linarith only [h]

private theorem norm_sub_sq_along (z p v : K) (t : ℝ) :
    ‖z + t • (p - z) - v‖ ^ 2 = ‖z - v‖ ^ 2 + 2 * t * ⟪z - v, p - z⟫_ℝ + t ^ 2 * ‖p - z‖ ^ 2 := by
  rw [show z + t • (p - z) - v = (z - v) + t • (p - z) by abel,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The compact convex hull of all centers contains a global minimizer. Projection
onto that hull does not increase any squared distance to one of the centers. -/
theorem exists_maxBallViolation_minimizer (s : Finset ι) (hs : s.Nonempty)
    (y : ι → K) (r : ι → ℝ) :
    ∃ p ∈ convexHull ℝ (y '' (s : Set ι)), ∀ z, maxBallViolation s hs y r p ≤ maxBallViolation s hs y r z := by
  let C := convexHull ℝ (y '' (s : Set ι))
  have hC : IsCompact C := (s.finite_toSet.image y).isCompact_convexHull ℝ
  have hne : C.Nonempty := by
    obtain ⟨i, hi⟩ := hs
    exact ⟨y i, subset_convexHull ℝ _ (mem_image_of_mem y hi)⟩
  obtain ⟨p, hp, hP⟩ := hC.exists_isMinOn hne (continuous_maxBallViolation s hs y r).continuousOn
  refine ⟨p, hp, fun z => ?_⟩
  obtain ⟨q, hq, hProj⟩ := compact_convex_projection hC hne (convex_convexHull ℝ _) z
  refine (hP hq).trans ((Finset.sup'_le_iff hs _).mpr fun i hi => ?_)
  have hInner := projection_direction_inner (hProj (y i) (subset_convexHull ℝ _ (mem_image_of_mem y hi)))
  have hMove := norm_sub_sq_along z q (y i) 1
  have hzq : z + (q - z) = q := by abel
  simp only [one_smul, hzq, mul_one, one_mul, one_pow] at hMove
  have hLe : ‖q - y i‖ ^ 2 ≤ ‖z - y i‖ ^ 2 := by
    linarith only [hInner, hMove, sq_nonneg ‖q - z‖]
  exact (sub_le_sub_right hLe _).trans (squaredBallViolation_le_max hs y r z hi)

/-- A minimizer lies in the convex hull of its active centers. From outside that
hull the projection gives a direction strictly decreasing every active term.
The remaining finitely many terms stay below the old maximum for a small step. -/
theorem minimizer_mem_active_convexHull {s : Finset ι} {hs : s.Nonempty}
    {y : ι → K} {r : ι → ℝ} {z : K}
    (hMin : ∀ w, maxBallViolation s hs y r z ≤ maxBallViolation s hs y r w) :
    z ∈ convexHull ℝ (y '' (activeBallCenters s hs y r z : Set ι)) := by
  let J := activeBallCenters s hs y r z
  let C := convexHull ℝ (y '' (J : Set ι))
  change z ∈ C
  by_contra hz
  have hC : IsCompact C := (J.finite_toSet.image y).isCompact_convexHull ℝ
  have hne : C.Nonempty := by
    obtain ⟨i, hi⟩ := activeBallCenters_nonempty s hs y r z
    exact ⟨y i, subset_convexHull ℝ _ (mem_image_of_mem y hi)⟩
  obtain ⟨p, hp, hProj⟩ := compact_convex_projection hC hne (convex_convexHull ℝ _) z
  have hNe : p ≠ z := fun h => hz (h ▸ hp)
  have hPos : 0 < ‖p - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hNe))
  let move := fun t : ℝ => z + t • (p - z)
  have hMove : Continuous move := continuous_const.add (continuous_id.smul continuous_const)
  have hInactiveNear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ s, i ∉ J →
      squaredBallViolation y r (move t) i < maxBallViolation s hs y r z := by
    apply (eventually_all_finset s).mpr
    intro i hi
    by_cases hJ : i ∈ J
    · exact Eventually.of_forall fun _ h => (h hJ).elim
    · have hStrict : squaredBallViolation y r z i < maxBallViolation s hs y r z :=
        (squaredBallViolation_le_max hs y r z hi).lt_of_ne fun he =>
          hJ (mem_activeBallCenters.mpr ⟨hi, he⟩)
      have hCont : Tendsto (fun t => squaredBallViolation y r (move t) i) (𝓝 0)
          (𝓝 (squaredBallViolation y r z i)) := by
        simpa only [Function.comp_apply, move, zero_smul, add_zero] using
          (((continuous_squaredBallViolation y r i).comp hMove).continuousAt (x := (0 : ℝ))).tendsto
      exact (hCont.eventually (Iio_mem_nhds hStrict)).mono fun _ h _ => h
  have hStepPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hStepSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := by
    have h : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := Iio_mem_nhds (by norm_num)
    exact h.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht₀, ht₁, htInactive⟩ :=
    (hStepPos.and (hStepSmall.and (hInactiveNear.filter_mono nhdsWithin_le_nhds))).exists
  have hStrict : maxBallViolation s hs y r (move t) < maxBallViolation s hs y r z := by
    apply (Finset.sup'_lt_iff hs).mpr
    intro i hi
    by_cases hJ : i ∈ J
    · have hEq := (mem_activeBallCenters.mp hJ).2
      have hInner := projection_direction_inner (hProj (y i) (subset_convexHull ℝ _ (mem_image_of_mem y hJ)))
      have hMul := mul_le_mul_of_nonneg_left hInner (show 0 ≤ 2 * t by positivity)
      have hDecrease : 0 < t * (2 - t) * ‖p - z‖ ^ 2 :=
        mul_pos (mul_pos ht₀ (by linarith only [ht₁])) hPos
      have hSq : ‖move t - y i‖ ^ 2 < ‖z - y i‖ ^ 2 := by
        change ‖z + t • (p - z) - y i‖ ^ 2 < ‖z - y i‖ ^ 2
        rw [norm_sub_sq_along]
        nlinarith only [hMul, hDecrease]
      exact (sub_lt_sub_right hSq _).trans_eq hEq
    · exact htInactive i hi hJ
  exact hStrict.not_ge (hMin (move t))

/-- Express the minimizer using weights on the original indices. If several
active indices have the same center, a single representative carries its weight. -/
theorem minimizer_has_active_weights {s : Finset ι} {hs : s.Nonempty}
    {y : ι → K} {r : ι → ℝ} {z : K}
    (hMin : ∀ v, maxBallViolation s hs y r z ≤ maxBallViolation s hs y r v) :
    ∃ w : ι → ℝ, (∀ i ∈ s, 0 ≤ w i) ∧ (∀ i ∉ activeBallCenters s hs y r z, w i = 0) ∧
      (∑ i ∈ s, w i) = 1 ∧ (∑ i ∈ s, w i • y i) = z := by
  classical
  let J := activeBallCenters s hs y r z
  let Y := J.image y
  have hz := minimizer_mem_active_convexHull hMin
  have hz' : z ∈ convexHull ℝ (Y : Set K) := by simpa only [Y, Finset.coe_image] using hz
  obtain ⟨α, hα, hαsum, hαbary⟩ := Finset.mem_convexHull'.mp hz'
  have hY (v : K) (hv : v ∈ Y) : ∃ i ∈ J, y i = v := Finset.mem_image.mp hv
  let rep := fun v : K => if hv : v ∈ Y then (hY v hv).choose else hs.choose
  have hRep (v : K) (hv : v ∈ Y) : rep v ∈ J ∧ y (rep v) = v := by
    simpa only [rep, dif_pos hv] using (hY v hv).choose_spec
  have hInj : Set.InjOn rep (Y : Set K) := by
    intro v hv u hu h
    exact (hRep v hv).2.symm.trans ((congrArg y h).trans (hRep u hu).2)
  let T := Y.image rep
  have hTJ : T ⊆ J := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    exact (hRep v hv).1
  have hTs : T ⊆ s := hTJ.trans (Finset.filter_subset _ _)
  let w := fun i : ι => if i ∈ T then α (y i) else 0
  have hWrep (v : K) (hv : v ∈ Y) : w (rep v) = α v := by
    change (if rep v ∈ T then α (y (rep v)) else 0) = α v
    rw [if_pos (Finset.mem_image_of_mem rep hv), (hRep v hv).2]
  have hOutside (i : ι) (hi : i ∉ T) : w i = 0 := if_neg hi
  refine ⟨w, ?_, fun i hi => hOutside i (fun h => hi (hTJ h)), ?_, ?_⟩
  · intro i _
    by_cases hi : i ∈ T
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      rw [hWrep v hv]
      exact hα v hv
    · rw [hOutside i hi]
  · rw [← Finset.sum_subset hTs (fun i _ hi => hOutside i hi)]
    change ∑ i ∈ Y.image rep, w i = 1
    rw [Finset.sum_image hInj, ← hαsum]
    exact Finset.sum_congr rfl hWrep
  · rw [← Finset.sum_subset hTs (fun i _ hi => by rw [hOutside i hi, zero_smul])]
    change ∑ i ∈ Y.image rep, w i • y i = z
    rw [Finset.sum_image hInj, ← hαbary]
    exact Finset.sum_congr rfl fun v hv => by rw [hWrep v hv, (hRep v hv).2]

section CompatibleInputs

open MathLibrary.Analysis.HilbertBarycenter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The minimax value has the explicit nonpositive upper bound from (27.2). -/
theorem maxBallViolation_le_neg_barycenter_sq {s : Finset ι} (hs : s.Nonempty)
    (x : ι → H) (x₀ : H) (y : ι → K) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ i ∈ s, ∀ j ∈ s, ‖y i - y j‖ ≤ L * ‖x i - x j‖)
    {z : K} (hMin : ∀ v, maxBallViolation s hs y (fun i => L * ‖x i - x₀‖) z ≤
      maxBallViolation s hs y (fun i => L * ‖x i - x₀‖) v) :
    ∃ w : ι → ℝ,
      (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i) = 1 ∧
      (∑ i ∈ s, w i • y i) = z ∧
      (∀ i ∉ activeBallCenters s hs y (fun i => L * ‖x i - x₀‖) z, w i = 0) ∧
      maxBallViolation s hs y (fun i => L * ‖x i - x₀‖) z ≤
        -(L ^ 2 * ‖(∑ i ∈ s, w i • x i) - x₀‖ ^ 2) := by
  let r := fun i => L * ‖x i - x₀‖
  let P := maxBallViolation s hs y r z
  obtain ⟨w, hw₀, hwOff, hwSum, hwBary⟩ := minimizer_has_active_weights hMin
  refine ⟨w, hw₀, hwSum, hwBary, hwOff, ?_⟩
  change P ≤ -(L ^ 2 * ‖(∑ i ∈ s, w i • x i) - x₀‖ ^ 2)
  have hAvg : P = ∑ i ∈ s, w i * squaredBallViolation y r z i := by
    calc
      P = (∑ i ∈ s, w i) * P := by rw [hwSum, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hActive : i ∈ activeBallCenters s hs y r z
        · rw [(mem_activeBallCenters.mp hActive).2]
        · rw [hwOff i hActive, zero_mul, zero_mul]
  have hY := weighted_norm_sub_sq_eq_barycenter_pairwise s w y hwSum z
  rw [hwBary, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hY
  have hX := weighted_norm_sub_sq_eq_barycenter_pairwise s w x hwSum x₀
  have hPair : (∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖y i - y j‖ ^ 2) ≤
      L ^ 2 * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖x i - x j‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hSq : ‖y i - y j‖ ^ 2 ≤ L ^ 2 * ‖x i - x j‖ ^ 2 := by
      simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mpr
        (hLip i hi j hj)
    calc
      _ ≤ w i * w j * (L ^ 2 * ‖x i - x j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hSq (mul_nonneg (hw₀ i hi) (hw₀ j hj))
      _ = _ := by ring
  have hRadius : (∑ i ∈ s, w i * r i ^ 2) = L ^ 2 * ∑ i ∈ s, w i * ‖x i - x₀‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [r, mul_pow]
    ring
  calc
    P = (∑ i ∈ s, w i * ‖y i - z‖ ^ 2) - L ^ 2 * ∑ i ∈ s, w i * ‖x i - x₀‖ ^ 2 := by
      rw [hAvg]
      simp only [squaredBallViolation, mul_sub, Finset.sum_sub_distrib, hRadius]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
    _ = (1 / 2 * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖y i - y j‖ ^ 2) -
        L ^ 2 * ∑ i ∈ s, w i * ‖x i - x₀‖ ^ 2 := by rw [hY]
    _ ≤ 1 / 2 * (L ^ 2 * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖x i - x j‖ ^ 2) -
        L ^ 2 * ∑ i ∈ s, w i * ‖x i - x₀‖ ^ 2 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hPair (by norm_num)) _
    _ = _ := by rw [hX]; ring

/-- The finite ball intersection with the actual radii `L ‖xᵢ - x₀‖`. The empty family and zero
Lipschitz constant are included.

Math Workspace anchor: h-6d5b6d0e259d7deb 有限球交
-/
theorem finite_hilbert_ball_intersection (s : Finset ι) (x : ι → H) (x₀ : H) (y : ι → K)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ i ∈ s, ∀ j ∈ s, ‖y i - y j‖ ≤ L * ‖x i - x j‖) :
    (⋂ i ∈ s, closedBall (y i) (L * ‖x i - x₀‖)).Nonempty := by
  by_cases hs : s.Nonempty
  · let r := fun i => L * ‖x i - x₀‖
    obtain ⟨z, _, hMin⟩ := exists_maxBallViolation_minimizer s hs y r
    obtain ⟨w, _, _, _, _, hBound⟩ := maxBallViolation_le_neg_barycenter_sq hs x x₀ y hL hLip hMin
    have hP : maxBallViolation s hs y r z ≤ 0 :=
      hBound.trans (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine ⟨z, ?_⟩
    simp only [mem_iInter, mem_closedBall, dist_eq_norm]
    intro i hi
    have hViolation := (squaredBallViolation_le_max hs y r z hi).trans hP
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp (sub_nonpos.mp hViolation)
  · have hEmpty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    refine ⟨0, ?_⟩
    simp [hEmpty]

end CompatibleInputs

end MathLibrary.Analysis.Kirszbraun
