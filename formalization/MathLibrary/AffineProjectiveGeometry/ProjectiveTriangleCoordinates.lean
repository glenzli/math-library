import MathLibrary.AffineProjectiveGeometry.ProjectiveInfinity
import MathLibrary.AffineProjectiveGeometry.TriangleCoordinates

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveTriangleCoordinates

open AffineLinesAndPlanes (Space3)
open AffineCombinationFibers (Plane)
open ProjectiveIncidence ProjectiveAffineChart ProjectiveExtensions ProjectiveInfinity
open TriangleCoordinates (triangleBasis)
open scoped BigOperators

noncomputable section

/-- The linear combination of the three lifts with third coordinate one. -/
def liftCombination (p : Fin 3 → Plane) : (Fin 3 → ℝ) →ₗ[ℝ] Space3 :=
  ∑ i : Fin 3, (LinearMap.proj i).smulRight (chartVector (p i).1 (p i).2)

@[simp] theorem liftCombination_apply (p : Fin 3 → Plane) (w : Fin 3 → ℝ) :
    liftCombination p w = ∑ i, w i • chartVector (p i).1 (p i).2 := by
  simp [liftCombination, LinearMap.sum_apply]

/-- The third coordinate of a lifted combination is the sum of its coefficients. -/
theorem liftCombination_third (p : Fin 3 → Plane) (w : Fin 3 → ℝ) :
    (liftCombination p w).2.2 = w 0 + w 1 + w 2 := by
  simp [Fin.sum_univ_three, chartVector, smul_eq_mul]

private theorem liftCombination_plane (p : Fin 3 → Plane) (w : Fin 3 → ℝ) :
    ((liftCombination p w).1, (liftCombination p w).2.1) = ∑ i, w i • p i := by
  ext <;> simp [Fin.sum_univ_three, chartVector, smul_eq_mul]

/-- Noncollinearity makes the three lifted vectors linearly independent. -/
theorem liftCombination_injective {p : Fin 3 → Plane} (hp : ¬ Collinear ℝ (Set.range p)) :
    Function.Injective (liftCombination p) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro w hw
  change liftCombination p w = 0 at hw
  have hz := congrArg (fun v : Space3 => v.2.2) hw
  change (liftCombination p w).2.2 = 0 at hz
  rw [liftCombination_third, ← Fin.sum_univ_three] at hz
  have hxy := congrArg (fun v : Space3 => (v.1, v.2.1)) hw
  change ((liftCombination p w).1, (liftCombination p w).2.1) = (0 : Plane) at hxy
  rw [liftCombination_plane] at hxy
  have hind := (affineIndependent_iff_of_fintype ℝ p).mp (triangleBasis p hp).ind
  have hsub : Finset.univ.weightedVSub p w = (0 : Plane) := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hz (0 : Plane),
      Finset.weightedVSubOfPoint_apply]
    simpa [vsub_eq_sub] using hxy
  exact funext (hind w hz hsub)

/-- The lifts of a noncollinear triangle give linear coordinates throughout homogeneous space. -/
def homogeneousEquiv (p : Fin 3 → Plane) (hp : ¬ Collinear ℝ (Set.range p)) : (Fin 3 → ℝ) ≃ₗ[ℝ] Space3 :=
  LinearEquiv.ofBijective (liftCombination p) ⟨liftCombination_injective hp,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [homogeneous_finrank]
      norm_num [Module.finrank_pi])).mp (liftCombination_injective hp)⟩

private theorem liftCombination_ne_zero {p : Fin 3 → Plane} (hp : ¬ Collinear ℝ (Set.range p))
    {w : Fin 3 → ℝ} (hw : w ≠ 0) : liftCombination p w ≠ 0 := by
  intro hz
  apply hw
  apply liftCombination_injective hp
  simpa using hz

/-- The projective point with the specified nonzero homogeneous coefficients. -/
def coefficientPoint {p : Fin 3 → Plane} (hp : ¬ Collinear ℝ (Set.range p))
    (w : Fin 3 → ℝ) (hw : w ≠ 0) : Point :=
  Projectivization.mk ℝ (liftCombination p w) (liftCombination_ne_zero hp hw)

/-- Math Workspace anchor: h-15cdf9cd942b09b7. Every point has homogeneous triangle coefficients. -/
theorem exists_coefficientPoint {p : Fin 3 → Plane} (hp : ¬ Collinear ℝ (Set.range p)) (P : Point) :
    ∃ (w : Fin 3 → ℝ) (hw : w ≠ 0), coefficientPoint hp w hw = P := by
  obtain ⟨w, hw⟩ := (homogeneousEquiv p hp).surjective P.rep
  change liftCombination p w = P.rep at hw
  have hn : w ≠ 0 := by
    intro h
    apply P.rep_nonzero
    rw [h, map_zero] at hw
    exact hw.symm
  exact ⟨w, hn, by unfold coefficientPoint; simpa only [hw] using Projectivization.mk_rep P⟩

/-- Homogeneous triangle coefficients of the same point differ by a nonzero common factor. -/
theorem coefficientPoint_eq_iff {p : Fin 3 → Plane} (hp : ¬ Collinear ℝ (Set.range p))
    {w v : Fin 3 → ℝ} (hw : w ≠ 0) (hv : v ≠ 0) :
    coefficientPoint hp w hw = coefficientPoint hp v hv ↔ ∃ k : ℝ, k ≠ 0 ∧ w = k • v := by
  unfold coefficientPoint
  rw [Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨k, hk⟩
    change (k : ℝ) • liftCombination p v = liftCombination p w at hk
    rw [← map_smul] at hk
    exact ⟨k, k.ne_zero, (liftCombination_injective hp hk).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Units.mk0 k hk, (map_smul (liftCombination p) k v).symm⟩

/-- A homogeneous coefficient triple represents a point at infinity exactly when its sum is zero. -/
theorem coefficientPoint_on_infinity_iff {p : Fin 3 → Plane} (hp : ¬ Collinear ℝ (Set.range p))
    {w : Fin 3 → ℝ} (hw : w ≠ 0) :
    OnLine (coefficientPoint hp w hw) infinityLine ↔ w 0 + w 1 + w 2 = 0 := by
  rw [coefficientPoint, mk_on_infinityLine_iff, liftCombination_third]

/-- The barycentric coordinates of a finite point are its homogeneous coefficients divided by their sum. -/
theorem coefficientPoint_barycentric {p : Fin 3 → Plane} (hp : ¬ Collinear ℝ (Set.range p))
    {w : Fin 3 → ℝ} (hw : w ≠ 0) (hs : w 0 + w 1 + w 2 ≠ 0) (i : Fin 3) :
    ∃ h : coefficientPoint hp w hw ∈ affineChart,
      (triangleBasis p hp).coord i (affineChartEquiv.symm ⟨coefficientPoint hp w hw, h⟩) =
        w i / (w 0 + w 1 + w 2) := by
  let total := w 0 + w 1 + w 2
  have hz : (liftCombination p w).2.2 ≠ 0 := by rwa [liftCombination_third]
  refine ⟨(mk_mem_affineChart_iff (liftCombination_ne_zero hp hw)).mpr hz, ?_⟩
  unfold coefficientPoint
  rw [affineChartEquiv_symm_mk (liftCombination_ne_zero hp hw) hz]
  let b := triangleBasis p hp
  let v : Fin 3 → ℝ := fun j => w j / total
  have hv : ∑ j, v j = 1 := by
    simp only [v, Fin.sum_univ_three, ← add_div]
    exact div_self hs
  have hcoord := b.coord_apply_combination_of_mem (Finset.mem_univ i) hv
  rw [Finset.affineCombination_eq_linear_combination Finset.univ (b : Fin 3 → Plane) v hv] at hcoord
  have heq : (∑ j, v j • b j) =
      ((liftCombination p w).1 / (liftCombination p w).2.2, (liftCombination p w).2.1 / (liftCombination p w).2.2) := by
    change (∑ j, v j • p j) = _
    ext <;> simp [Fin.sum_univ_three, chartVector, v, total, smul_eq_mul] <;> field_simp
  rwa [heq] at hcoord

private theorem ab_direction_ne_zero {p : Fin 3 → Plane} (hp : ¬ Collinear ℝ (Set.range p)) : p 1 - p 0 ≠ 0 :=
  sub_ne_zero.mpr fun h => (by decide : (1 : Fin 3) ≠ 0) ((triangleBasis p hp).ind.injective h)

/-- The projective extension of the affine line through the first two vertices. -/
def abExtension {p : Fin 3 → Plane} (hp : ¬ Collinear ℝ (Set.range p)) : Line :=
  extensionThrough (p 0) (ab_direction_ne_zero hp)

private theorem ab_points_ne {p : Fin 3 → Plane} (hp : ¬ Collinear ℝ (Set.range p)) :
    chartPoint (p 0).1 (p 0).2 ≠ chartPoint (p 1).1 (p 1).2 := by
  intro he
  obtain ⟨hx, hy⟩ := chartPoint_eq_iff.mp he
  exact (by decide : (0 : Fin 3) ≠ 1) ((triangleBasis p hp).ind.injective (Prod.ext hx hy))

/-- The extension is the projective join of the first two lifted vertices. -/
theorem abExtension_eq_join {p : Fin 3 → Plane} (hp : ¬ Collinear ℝ (Set.range p)) :
    abExtension hp = join (chartPoint (p 0).1 (p 0).2) (chartPoint (p 1).1 (p 1).2) (ab_points_ne hp) := by
  apply (unique_join (ab_points_ne hp)).unique ?_ ⟨le_sup_left, le_sup_right⟩
  constructor
  · exact (extensionThrough_trace (p 0) (ab_direction_ne_zero hp) (p 0)).mpr (AffineSubspace.self_mem_mk' _ _)
  · apply (extensionThrough_trace (p 0) (ab_direction_ne_zero hp) (p 1)).mpr
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    exact Submodule.mem_span_singleton_self _

private theorem chartPoint_submodule (q : Plane) :
    (chartPoint q.1 q.2).submodule = ℝ ∙ chartVector q.1 q.2 := by
  rw [chartPoint, Projectivization.submodule_mk]

/-- The extension of `AB` is exactly the set of points with third triangle coefficient zero. -/
theorem coefficientPoint_on_abExtension_iff {p : Fin 3 → Plane} (hp : ¬ Collinear ℝ (Set.range p))
    {w : Fin 3 → ℝ} (hw : w ≠ 0) : OnLine (coefficientPoint hp w hw) (abExtension hp) ↔ w 2 = 0 := by
  rw [coefficientPoint, abExtension_eq_join, mk_onLine_iff]
  change liftCombination p w ∈ ((chartPoint (p 0).1 (p 0).2).submodule ⊔ (chartPoint (p 1).1 (p 1).2).submodule) ↔ _
  rw [chartPoint_submodule (p 0), chartPoint_submodule (p 1), Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hc : liftCombination p ![r, s, 0] = liftCombination p w := by
      simpa [Fin.sum_univ_three] using hxy
    have heq := congrFun (liftCombination_injective hp hc) 2
    simpa using heq.symm
  · intro h
    refine ⟨w 0 • chartVector (p 0).1 (p 0).2, Submodule.mem_span_singleton.mpr ⟨w 0, rfl⟩,
      w 1 • chartVector (p 1).1 (p 1).2, Submodule.mem_span_singleton.mpr ⟨w 1, rfl⟩, ?_⟩
    simp [Fin.sum_univ_three, h]

private theorem ab_coefficient_ne_zero : (![(1 : ℝ), -1, 0] : Fin 3 → ℝ) ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  norm_num at h₀

/-- The stated coefficient triple lifts to the difference of the first two normalized representatives. -/
theorem ab_lift_difference (p : Fin 3 → Plane) :
    liftCombination p ![1, -1, 0] = chartVector (p 0).1 (p 0).2 - chartVector (p 1).1 (p 1).2 := by
  simp [Fin.sum_univ_three, sub_eq_add_neg]

/-- The unique point at infinity of the extension of `AB` is `[Â - B̂]`. -/
theorem abExtension_meet_infinity {p : Fin 3 → Plane} (hp : ¬ Collinear ℝ (Set.range p)) :
    meet (abExtension hp) infinityLine (extensionThrough_ne_infinity (p 0) (ab_direction_ne_zero hp)) =
      coefficientPoint hp ![1, -1, 0] ab_coefficient_ne_zero := by
  apply (unique_meet (extensionThrough_ne_infinity (p 0) (ab_direction_ne_zero hp))).unique (meet_on_both _)
  constructor
  · exact (coefficientPoint_on_abExtension_iff hp ab_coefficient_ne_zero).mpr (by simp)
  · apply (coefficientPoint_on_infinity_iff hp ab_coefficient_ne_zero).mpr
    change (1 : ℝ) + (-1) + 0 = 0
    norm_num

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveTriangleCoordinates
