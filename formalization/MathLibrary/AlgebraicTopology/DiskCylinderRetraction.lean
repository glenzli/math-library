import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Basic

namespace MathLibrary.AlgebraicTopology.DiskCylinderRetraction

open Set unitInterval

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

abbrev Disk (E : Type*) [NormedAddCommGroup E] := ↥(Metric.closedBall (0 : E) 1)

abbrev Cylinder (E : Type*) [NormedAddCommGroup E] := Disk E × I

/-- The union of the bottom and the spherical side of the unit disk cylinder. -/
def lowerBoundary (E : Type*) [NormedAddCommGroup E] : Set (Cylinder E) :=
  {p | p.2 = 0 ∨ (p.1 : E) ∈ Metric.sphere 0 1}

theorem mem_lowerBoundary_iff (p : Cylinder E) :
    p ∈ lowerBoundary E ↔ p.2 = 0 ∨ ‖(p.1 : E)‖ = 1 := by
  simp only [lowerBoundary, mem_setOf_eq, Metric.mem_sphere, dist_zero_right]

private theorem disk_norm_le_one (x : Disk E) : ‖(x : E)‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using x.property

private def bottomFactor (t : I) : ℝ := (2 - (t : ℝ)) / 2

private theorem bottomFactor_le_one (t : I) : bottomFactor t ≤ 1 := by
  dsimp [bottomFactor]
  linarith only [t.property.1]

private theorem half_le_bottomFactor (t : I) : 1 / 2 ≤ bottomFactor t := by
  dsimp [bottomFactor]
  linarith only [t.property.2]

private theorem two_sub_ne_zero (t : I) : 2 - (t : ℝ) ≠ 0 := by
  have h : (t : ℝ) ≤ 1 := t.property.2
  linarith

private def rayDenominator (p : Cylinder E) : ℝ := max (bottomFactor p.2) ‖(p.1 : E)‖

private theorem rayDenominator_pos (p : Cylinder E) : 0 < rayDenominator p :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    ((half_le_bottomFactor p.2).trans (le_max_left ..))

/-- The first contact along the ray from `(0,2)`, expressed using the reciprocal of a
maximum whose value is at least `1/2`. -/
def rayScale (p : Cylinder E) : ℝ := 1 / rayDenominator p

theorem one_le_rayScale (p : Cylinder E) : 1 ≤ rayScale p := by
  apply (le_div_iff₀ (rayDenominator_pos p)).mpr
  rw [one_mul]
  exact max_le (bottomFactor_le_one p.2) (disk_norm_le_one p.1)

private theorem rayScale_pos (p : Cylinder E) : 0 < rayScale p :=
  lt_of_lt_of_le zero_lt_one (one_le_rayScale p)

private theorem rayScale_mul_denominator (p : Cylinder E) : rayScale p * rayDenominator p = 1 :=
  div_mul_cancel₀ _ (rayDenominator_pos p).ne'

/-- If the radius is below the bottom threshold then the selected scale hits the bottom. -/
theorem rayScale_eq_bottom (p : Cylinder E) (h : ‖(p.1 : E)‖ ≤ (2 - (p.2 : ℝ)) / 2) :
    rayScale p = 2 / (2 - (p.2 : ℝ)) := by
  rw [rayScale, rayDenominator, bottomFactor, max_eq_left h]
  field_simp [two_sub_ne_zero p.2]

/-- If the radius is above the bottom threshold then the selected scale hits the side. -/
theorem rayScale_eq_side (p : Cylinder E) (h : (2 - (p.2 : ℝ)) / 2 ≤ ‖(p.1 : E)‖) :
    rayScale p = 1 / ‖(p.1 : E)‖ := by
  rw [rayScale, rayDenominator, bottomFactor, max_eq_right h]

/-- Away from the central ray, the scale agrees with the minimum of the two textbook
thresholds. -/
theorem rayScale_eq_min (p : Cylinder E) (h_pos : 0 < ‖(p.1 : E)‖) :
    rayScale p = min (2 / (2 - (p.2 : ℝ))) (1 / ‖(p.1 : E)‖) := by
  have h_time : 0 < 2 - (p.2 : ℝ) := by linarith only [p.2.property.2]
  rcases le_total ‖(p.1 : E)‖ ((2 - (p.2 : ℝ)) / 2) with h | h
  · rw [rayScale_eq_bottom p h, min_eq_left]
    exact (div_le_div_iff₀ h_time h_pos).mpr (by linarith only [h])
  · rw [rayScale_eq_side p h, min_eq_right]
    exact (div_le_div_iff₀ h_pos h_time).mpr (by linarith only [h])

/-- In the radius-`1/2` neighborhood of the central ray, the bottom threshold is always used. -/
theorem rayScale_near_center (p : Cylinder E) (h : ‖(p.1 : E)‖ < 1 / 2) :
    rayScale p = 2 / (2 - (p.2 : ℝ)) :=
  rayScale_eq_bottom p (h.le.trans (half_le_bottomFactor p.2))

theorem bottom_threshold_le_two (t : I) : 2 / (2 - (t : ℝ)) ≤ 2 := by
  have h : 0 < 2 - (t : ℝ) := by linarith only [t.property.2]
  exact (div_le_iff₀ h).mpr (by linarith only [t.property.2])

theorem continuous_rayScale : Continuous (rayScale : Cylinder E → ℝ) := by
  have ht : Continuous (fun p : Cylinder E => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  have hx : Continuous (fun p : Cylinder E => (p.1 : E)) := continuous_subtype_val.comp continuous_fst
  exact continuous_const.div (((continuous_const.sub ht).div_const 2).max hx.norm)
    (fun p => (rayDenominator_pos p).ne')

private theorem mul_le_one_of_le_scale (p : Cylinder E) {k a : ℝ} (hk : k ≤ rayScale p)
    (ha₀ : 0 ≤ a) (ha : a ≤ rayDenominator p) : k * a ≤ 1 := by
  calc
    k * a ≤ rayScale p * a := mul_le_mul_of_nonneg_right hk ha₀
    _ ≤ rayScale p * rayDenominator p := mul_le_mul_of_nonneg_left ha (rayScale_pos p).le
    _ = 1 := rayScale_mul_denominator p

private theorem rayScale_mul_eq_one_iff (p : Cylinder E) (a : ℝ) :
    rayScale p * a = 1 ↔ a = rayDenominator p := by
  constructor
  · intro h
    exact mul_left_cancel₀ (rayScale_pos p).ne' (h.trans (rayScale_mul_denominator p).symm)
  · rintro rfl
    exact rayScale_mul_denominator p

private theorem rayScale_on_boundary (p : Cylinder E) (hp : p ∈ lowerBoundary E) : rayScale p = 1 := by
  rcases (mem_lowerBoundary_iff p).mp hp with h | h
  · rw [rayScale, rayDenominator, h, show bottomFactor (0 : I) = 1 by norm_num [bottomFactor],
      max_eq_left (disk_norm_le_one p.1), div_one]
  · rw [rayScale, rayDenominator, h, max_eq_right (bottomFactor_le_one p.2), div_one]

private def homotopyScale (s : I) (p : Cylinder E) : ℝ := 1 - (s : ℝ) + (s : ℝ) * rayScale p

private theorem one_le_homotopyScale (s : I) (p : Cylinder E) : 1 ≤ homotopyScale s p := by
  unfold homotopyScale
  have h := mul_le_mul_of_nonneg_left (one_le_rayScale p) s.property.1
  linarith only [h]

private theorem homotopyScale_le_scale (s : I) (p : Cylinder E) : homotopyScale s p ≤ rayScale p := by
  unfold homotopyScale
  have h := mul_le_mul_of_nonneg_left (one_le_rayScale p) (sub_nonneg.mpr s.property.2)
  linarith only [h]

variable [NormedSpace ℝ E]

/-- The ambient point at parameter `k` on the ray through `p` from `(0,2)`. -/
def rayPoint (p : Cylinder E) (k : ℝ) : E × ℝ :=
  (k • (p.1 : E), 2 + k * ((p.2 : ℝ) - 2))

/-- The textbook retraction, expressed in the ambient coordinates. -/
def retractionCoordinates (p : Cylinder E) : E × ℝ := rayPoint p (rayScale p)

private theorem rayPoint_norm_le_one (p : Cylinder E) {k : ℝ} (h₁ : 1 ≤ k) (h₂ : k ≤ rayScale p) :
    ‖(rayPoint p k).1‖ ≤ 1 := by
  rw [rayPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans h₁)]
  exact mul_le_one_of_le_scale p h₂ (norm_nonneg _) (le_max_right ..)

private theorem rayPoint_time_bounds (p : Cylinder E) {k : ℝ} (h₁ : 1 ≤ k) (h₂ : k ≤ rayScale p) :
    0 ≤ (rayPoint p k).2 ∧ (rayPoint p k).2 ≤ (p.2 : ℝ) := by
  have h_bottom : 0 ≤ bottomFactor p.2 := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
    (half_le_bottomFactor p.2)
  have low := mul_le_one_of_le_scale p h₂ h_bottom (le_max_left ..)
  change k * ((2 - (p.2 : ℝ)) / 2) ≤ 1 at low
  have h_time : (p.2 : ℝ) - 2 ≤ 0 := by linarith only [p.2.property.2]
  have high := mul_le_mul_of_nonpos_right h₁ h_time
  change 0 ≤ 2 + k * ((p.2 : ℝ) - 2) ∧ 2 + k * ((p.2 : ℝ) - 2) ≤ (p.2 : ℝ)
  exact ⟨by linarith only [low], by linarith only [high]⟩

theorem retraction_time_bounds (p : Cylinder E) :
    0 ≤ (retractionCoordinates p).2 ∧ (retractionCoordinates p).2 ≤ (p.2 : ℝ) :=
  rayPoint_time_bounds p (one_le_rayScale p) le_rfl

private theorem rayPoint_time_mem (p : Cylinder E) {k : ℝ} (h₁ : 1 ≤ k) (h₂ : k ≤ rayScale p) :
    (rayPoint p k).2 ∈ I :=
  ⟨(rayPoint_time_bounds p h₁ h₂).1, (rayPoint_time_bounds p h₁ h₂).2.trans p.2.property.2⟩

private def cylinderRayPoint (p : Cylinder E) (k : ℝ) (h₁ : 1 ≤ k) (h₂ : k ≤ rayScale p) :
    Cylinder E :=
  ⟨⟨(rayPoint p k).1, by
      simpa only [Metric.mem_closedBall, dist_zero_right] using rayPoint_norm_le_one p h₁ h₂⟩,
    ⟨(rayPoint p k).2, rayPoint_time_mem p h₁ h₂⟩⟩

private theorem continuous_cylinderRayPoint {A : Type*} [TopologicalSpace A]
    {f : A → Cylinder E} {k : A → ℝ} (hf : Continuous f) (hk : Continuous k)
    (h₁ : ∀ a, 1 ≤ k a) (h₂ : ∀ a, k a ≤ rayScale (f a)) :
    Continuous (fun a => cylinderRayPoint (f a) (k a) (h₁ a) (h₂ a)) := by
  have hx : Continuous (fun a => ((f a).1 : E)) := continuous_subtype_val.comp hf.fst
  have ht : Continuous (fun a => ((f a).2 : ℝ)) := continuous_subtype_val.comp hf.snd
  have time_cont : Continuous (fun a => 2 + k a * ((f a).2 - 2 : ℝ)) :=
    continuous_const.add (hk.mul (ht.sub continuous_const))
  exact ((hk.smul hx).subtype_mk (fun a => (cylinderRayPoint (f a) (k a) (h₁ a) (h₂ a)).1.property)).prodMk
    (time_cont.subtype_mk (fun a => rayPoint_time_mem (f a) (h₁ a) (h₂ a)))

/-- The image lies on the side exactly when the radius reaches the side threshold first. -/
theorem retraction_hits_side_iff (p : Cylinder E) :
    ‖(retractionCoordinates p).1‖ = 1 ↔ (2 - (p.2 : ℝ)) / 2 ≤ ‖(p.1 : E)‖ := by
  rw [retractionCoordinates, rayPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rayScale_pos p).le,
    rayScale_mul_eq_one_iff]
  change ‖(p.1 : E)‖ = max (bottomFactor p.2) ‖(p.1 : E)‖ ↔ bottomFactor p.2 ≤ ‖(p.1 : E)‖
  exact ⟨fun h => by simpa only [← h] using le_max_left (bottomFactor p.2) ‖(p.1 : E)‖,
    fun h => (max_eq_right h).symm⟩

/-- The image lies on the bottom exactly when the bottom threshold is reached first. -/
theorem retraction_hits_bottom_iff (p : Cylinder E) :
    (retractionCoordinates p).2 = 0 ↔ ‖(p.1 : E)‖ ≤ (2 - (p.2 : ℝ)) / 2 := by
  have h_zero : (retractionCoordinates p).2 = 0 ↔ rayScale p * bottomFactor p.2 = 1 := by
    change 2 + rayScale p * ((p.2 : ℝ) - 2) = 0 ↔ rayScale p * ((2 - (p.2 : ℝ)) / 2) = 1
    constructor <;> intro h <;> linarith only [h]
  rw [h_zero, rayScale_mul_eq_one_iff]
  change bottomFactor p.2 = max (bottomFactor p.2) ‖(p.1 : E)‖ ↔ ‖(p.1 : E)‖ ≤ bottomFactor p.2
  exact ⟨fun h => by simpa only [← h] using le_max_right (bottomFactor p.2) ‖(p.1 : E)‖,
    fun h => (max_eq_left h).symm⟩

private theorem cylinderRayPoint_one (p : Cylinder E) :
    cylinderRayPoint p 1 le_rfl (one_le_rayScale p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    exact one_smul ℝ (p.1 : E)
  · apply Subtype.ext
    change 2 + 1 * ((p.2 : ℝ) - 2) = (p.2 : ℝ)
    ring

private theorem retraction_mem_lowerBoundary (p : Cylinder E) :
    cylinderRayPoint p (rayScale p) (one_le_rayScale p) le_rfl ∈ lowerBoundary E := by
  rw [mem_lowerBoundary_iff]
  rcases le_total ‖(p.1 : E)‖ ((2 - (p.2 : ℝ)) / 2) with h | h
  · exact Or.inl (Subtype.ext ((retraction_hits_bottom_iff p).mpr h))
  · exact Or.inr ((retraction_hits_side_iff p).mpr h)

/-- The continuous retraction to the bottom and side of the disk cylinder. -/
def retraction : C(Cylinder E, lowerBoundary E) :=
  ⟨fun p => ⟨cylinderRayPoint p (rayScale p) (one_le_rayScale p) le_rfl,
      retraction_mem_lowerBoundary p⟩,
    (continuous_cylinderRayPoint continuous_id continuous_rayScale one_le_rayScale (fun _ => le_rfl)).subtype_mk
      retraction_mem_lowerBoundary⟩

theorem retraction_apply (p : Cylinder E) :
    (((retraction p : Cylinder E).1 : E), ((retraction p : Cylinder E).2 : ℝ)) =
      retractionCoordinates p := rfl

/-- The natural inclusion of the bottom and side. -/
def inclusion : C(lowerBoundary E, Cylinder E) := ⟨Subtype.val, continuous_subtype_val⟩

theorem retraction_comp_inclusion : (retraction (E := E)).comp inclusion = ContinuousMap.id (lowerBoundary E) := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  have hs := rayScale_on_boundary (p : Cylinder E) p.property
  change cylinderRayPoint p.1 (rayScale p.1) (one_le_rayScale p.1) le_rfl = p.1
  simpa only [hs] using cylinderRayPoint_one p.1

/-- A deformation along the ray from the identity to the retraction, fixing the bottom and
side at every time. -/
def deformation : (ContinuousMap.id (Cylinder E)).HomotopyRel
    ((inclusion (E := E)).comp retraction) (lowerBoundary E) where
  toHomotopy := {
    toFun := fun q => cylinderRayPoint q.2 (homotopyScale q.1 q.2)
      (one_le_homotopyScale q.1 q.2) (homotopyScale_le_scale q.1 q.2)
    continuous_toFun := by
      have ht : Continuous (fun q : I × Cylinder E => (q.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hk : Continuous (fun q : I × Cylinder E => homotopyScale q.1 q.2) :=
        (continuous_const.sub ht).add (ht.mul (continuous_rayScale.comp continuous_snd))
      exact continuous_cylinderRayPoint continuous_snd hk
        (fun q => one_le_homotopyScale q.1 q.2) (fun q => homotopyScale_le_scale q.1 q.2)
    map_zero_left := by
      intro p
      have hs : homotopyScale 0 p = 1 := by simp [homotopyScale]
      simpa only [hs, ContinuousMap.id_apply] using cylinderRayPoint_one p
    map_one_left := by
      intro p
      have hs : homotopyScale 1 p = rayScale p := by simp [homotopyScale]
      simp only [hs]
      rfl
  }
  prop' := by
    intro s p hp
    have hs : homotopyScale s p = 1 := by simp [homotopyScale, rayScale_on_boundary p hp]
    change cylinderRayPoint p (homotopyScale s p) (one_le_homotopyScale s p)
      (homotopyScale_le_scale s p) = p
    simpa only [hs] using cylinderRayPoint_one p

/-- Math Workspace anchor: h-e285e6cba574aafc. The textbook retraction on the Euclidean unit
disk, including the zero-dimensional disk. -/
theorem euclidean_disk_cylinder_retraction (n : ℕ) :
    ∃ R : C(Cylinder (EuclideanSpace ℝ (Fin n)), lowerBoundary (EuclideanSpace ℝ (Fin n))),
      R.comp inclusion = ContinuousMap.id (lowerBoundary (EuclideanSpace ℝ (Fin n))) :=
  ⟨retraction, retraction_comp_inclusion⟩

/-- Every point of the central ray maps to the bottom centre. This includes all points of
the zero-dimensional disk cylinder. -/
theorem retraction_central_ray (p : Cylinder E) (h : (p.1 : E) = 0) :
    retractionCoordinates p = (0, 0) := by
  apply Prod.ext
  · simp [retractionCoordinates, rayPoint, h]
  · exact (retraction_hits_bottom_iff p).mpr (by simpa only [h, norm_zero] using
      (show 0 ≤ bottomFactor p.2 from (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (half_le_bottomFactor _)))

theorem retraction_zero_dim (p : Cylinder (EuclideanSpace ℝ (Fin 0))) :
    retractionCoordinates p = (0, 0) :=
  retraction_central_ray p (Subsingleton.elim _ _)

theorem real_disk_eq_Icc : Metric.closedBall (0 : ℝ) 1 = Icc (-1) 1 := by
  ext x
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le, mem_Icc]

theorem real_scale_center_top : rayScale (E := ℝ) (⟨0, by simp⟩, 1) = 2 := by
  have h := rayScale_near_center (E := ℝ) (⟨0, by simp⟩, 1) (by norm_num)
  norm_num at h
  exact h

theorem real_scale_three_quarter_top :
    rayScale (E := ℝ) (⟨3 / 4, by norm_num [real_disk_eq_Icc]⟩, 1) = 4 / 3 := by
  have h := rayScale_eq_side (E := ℝ) (⟨3 / 4, by norm_num [real_disk_eq_Icc]⟩, 1)
    (by norm_num [Real.norm_eq_abs])
  norm_num [Real.norm_eq_abs] at h
  exact h

theorem real_retraction_center_top :
    retractionCoordinates (E := ℝ) (⟨0, by simp⟩, 1) = (0, 0) :=
  retraction_central_ray _ rfl

theorem real_retraction_three_quarter_top :
    retractionCoordinates (E := ℝ) (⟨3 / 4, by norm_num [real_disk_eq_Icc]⟩, 1) = (1, 2 / 3) := by
  norm_num [retractionCoordinates, rayPoint, real_scale_three_quarter_top, smul_eq_mul]

/-- Math Workspace anchor: h-77d320bde61237c0. In one dimension the absolute value gives
the thresholds in the paired exercise. -/
theorem real_retraction_contacts (p : Cylinder ℝ) :
    (|(retractionCoordinates p).1| = 1 ↔ (2 - (p.2 : ℝ)) / 2 ≤ |(p.1 : ℝ)|) ∧
      ((retractionCoordinates p).2 = 0 ↔ |(p.1 : ℝ)| ≤ (2 - (p.2 : ℝ)) / 2) :=
  ⟨by simpa only [Real.norm_eq_abs] using retraction_hits_side_iff p,
    by simpa only [Real.norm_eq_abs] using retraction_hits_bottom_iff p⟩

theorem real_retraction_hits_corner_iff (p : Cylinder ℝ) :
    ((retractionCoordinates p).2 = 0 ∧ |(retractionCoordinates p).1| = 1) ↔
      |(p.1 : ℝ)| = (2 - (p.2 : ℝ)) / 2 := by
  rw [(real_retraction_contacts p).1, (real_retraction_contacts p).2, le_antisymm_iff]

end

end MathLibrary.AlgebraicTopology.DiskCylinderRetraction
