import MathLibrary.AlgebraicTopology.DiskCellAttachment

namespace MathLibrary.AlgebraicTopology.PuncturedDiskDeformation

open Set Topology unitInterval
open DiskCellAttachment (Interior Boundary)
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- The closed unit disk with one point removed, with the subspace topology. -/
abbrev PuncturedDisk (q : E) := ↥(Metric.closedBall (0 : E) 1 \ {q})

private theorem puncture_ne {q : E} (z : PuncturedDisk q) : (z : E) ≠ q := by
  simpa only [mem_singleton_iff] using z.property.2

private theorem radius_pos {q : E} (z : PuncturedDisk q) : 0 < ‖(z : E) - q‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (puncture_ne z))

private theorem interior_norm (q : Interior E) : ‖(q : E)‖ < 1 := by
  simpa only [Metric.mem_ball, dist_zero_right] using q.property

variable [InnerProductSpace ℝ E]

/-- The unit direction from the puncture to the point on the ray. -/
def direction (q : E) (z : PuncturedDisk q) : E :=
  ‖(z : E) - q‖⁻¹ • ((z : E) - q)

theorem norm_direction (q : E) (z : PuncturedDisk q) : ‖direction q z‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (radius_pos z)),
    inv_mul_cancel₀ (radius_pos z).ne']

private theorem continuous_direction (q : E) : Continuous (direction q) := by
  have h : Continuous fun z : PuncturedDisk q => (z : E) - q :=
    continuous_subtype_val.sub continuous_const
  exact (h.norm.inv₀ fun z => (radius_pos z).ne').smul h

private theorem ray_representation (q : E) (z : PuncturedDisk q) :
    q + ‖(z : E) - q‖ • direction q z = (z : E) := by
  rw [direction, smul_smul, mul_inv_cancel₀ (radius_pos z).ne', one_smul, add_sub_cancel]

private def dot (q : Interior E) (z : PuncturedDisk (q : E)) : ℝ :=
  ⟪(q : E), direction (q : E) z⟫_ℝ

private def radicand (q : Interior E) (z : PuncturedDisk (q : E)) : ℝ :=
  dot q z ^ 2 + (1 - ‖(q : E)‖ ^ 2)

omit [InnerProductSpace ℝ E] in
private theorem norm_sq_interior (q : Interior E) : ‖(q : E)‖ ^ 2 < 1 := by
  simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr (interior_norm q)

private theorem radicand_pos (q : Interior E) (z : PuncturedDisk (q : E)) :
    0 < radicand q z :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr (norm_sq_interior q))

private theorem abs_dot_lt_sqrt (q : Interior E) (z : PuncturedDisk (q : E)) :
    |dot q z| < Real.sqrt (radicand q z) := by
  apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (radicand_pos q z).le]
  exact lt_add_of_pos_right _ (sub_pos.mpr (norm_sq_interior q))

/-- The positive root of the norm equation for the ray from an interior puncture. -/
def radialRoot (q : Interior E) (z : PuncturedDisk (q : E)) : ℝ :=
  -dot q z + Real.sqrt (radicand q z)

theorem radialRoot_apply (q : Interior E) (z : PuncturedDisk (q : E)) :
    radialRoot q z = -⟪(q : E), direction (q : E) z⟫_ℝ +
      Real.sqrt (⟪(q : E), direction (q : E) z⟫_ℝ ^ 2 + 1 - ‖(q : E)‖ ^ 2) := by
  unfold radialRoot radicand dot
  rw [add_sub_assoc]

theorem radialRoot_pos (q : Interior E) (z : PuncturedDisk (q : E)) : 0 < radialRoot q z := by
  have ht := (le_abs_self (dot q z)).trans_lt (abs_dot_lt_sqrt q z)
  unfold radialRoot
  linarith only [ht]

private theorem radialRoot_extra_pos (q : Interior E) (z : PuncturedDisk (q : E)) :
    0 < radialRoot q z + 2 * dot q z := by
  have ht := (neg_le_abs (dot q z)).trans_lt (abs_dot_lt_sqrt q z)
  unfold radialRoot
  linarith only [ht]

private theorem continuous_radialRoot (q : Interior E) : Continuous (radialRoot q) := by
  have h : Continuous (dot q) := continuous_const.inner (continuous_direction (q : E))
  exact h.neg.add ((h.pow 2).add continuous_const).sqrt

private theorem norm_on_ray (q : Interior E) (z : PuncturedDisk (q : E)) (s : ℝ) :
    ‖(q : E) + s • direction (q : E) z‖ ^ 2 =
      ‖(q : E)‖ ^ 2 + 2 * s * dot q z + s ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, norm_direction, mul_one, Real.norm_eq_abs,
    sq_abs, dot]
  ring

private theorem root_equation (q : Interior E) (z : PuncturedDisk (q : E)) :
    ‖(q : E) + radialRoot q z • direction (q : E) z‖ ^ 2 = 1 := by
  rw [norm_on_ray, radialRoot]
  have h := Real.sq_sqrt (radicand_pos q z).le
  unfold radicand at h ⊢
  nlinarith only [h]

private theorem norm_radialEndpoint (q : Interior E) (z : PuncturedDisk (q : E)) :
    ‖(q : E) + radialRoot q z • direction (q : E) z‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using root_equation q z)

private theorem ray_norm_difference (q : Interior E) (z : PuncturedDisk (q : E)) (s : ℝ) :
    ‖(q : E) + s • direction (q : E) z‖ ^ 2 - 1 =
      (s - radialRoot q z) * (s + (radialRoot q z + 2 * dot q z)) := by
  have h := root_equation q z
  rw [norm_on_ray] at h ⊢
  nlinarith only [h]

theorem radialRoot_unique (q : Interior E) (z : PuncturedDisk (q : E)) {s : ℝ} (hs : 0 < s) :
    ‖(q : E) + s • direction (q : E) z‖ = 1 ↔ s = radialRoot q z := by
  refine ⟨fun h => ?_, fun h => h ▸ norm_radialEndpoint q z⟩
  have hf := ray_norm_difference q z s
  rw [h, one_pow, sub_self] at hf
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_right
    (add_pos hs (radialRoot_extra_pos q z)).ne')

theorem radius_le_radialRoot (q : Interior E) (z : PuncturedDisk (q : E)) :
    ‖(z : E) - (q : E)‖ ≤ radialRoot q z := by
  refine le_of_not_gt fun h => ?_
  have hn : ‖(z : E)‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using z.property.1
  have hsq : ‖(z : E)‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hn
  have hp := mul_pos (sub_pos.mpr h) (add_pos (radius_pos z) (radialRoot_extra_pos q z))
  have hf := ray_norm_difference q z ‖(z : E) - (q : E)‖
  rw [ray_representation] at hf
  linarith only [hsq, hp, hf]

/-- Radial projection from an arbitrary interior puncture to the sphere boundary. -/
def radialEndpoint (q : Interior E) : C(PuncturedDisk (q : E), Boundary E) := by
  let f : PuncturedDisk (q : E) → E := fun z => (q : E) + radialRoot q z • direction (q : E) z
  have hf (z) : f z ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_radialEndpoint q z
  have hc : Continuous f :=
    continuous_const.add ((continuous_radialRoot q).smul (continuous_direction (q : E)))
  exact ⟨fun z => ⟨f z, hf z⟩, hc.subtype_mk hf⟩

theorem radialEndpoint_fixed (q : Interior E) (z : PuncturedDisk (q : E))
    (hz : (z : E) ∈ Metric.sphere 0 1) : (radialEndpoint q z : E) = (z : E) := by
  have hz' : ‖(z : E)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  have hr := (radialRoot_unique q z (radius_pos z)).mp
    (by rw [ray_representation]; exact hz')
  change (q : E) + radialRoot q z • direction (q : E) z = (z : E)
  rw [← hr, ray_representation]

/-- The sphere boundary is a subspace of the punctured disk. -/
def boundaryInclusion (q : Interior E) : C(Boundary E, PuncturedDisk (q : E)) :=
  ⟨fun b => ⟨(b : E), Metric.sphere_subset_closedBall b.property, by
    intro hb
    have he : (b : E) = (q : E) := mem_singleton_iff.mp hb
    have hn : ‖(b : E)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using b.property
    exact (interior_norm q).ne (he ▸ hn)⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem radialEndpoint_comp_boundaryInclusion (q : Interior E) :
    (radialEndpoint q).comp (boundaryInclusion q) = ContinuousMap.id (Boundary E) := by
  ext b
  exact radialEndpoint_fixed q (boundaryInclusion q b) b.property

private def deformPoint (q : Interior E) (t : I) (z : PuncturedDisk (q : E)) : E :=
  (1 - (t : ℝ)) • (z : E) + (t : ℝ) • (radialEndpoint q z : E)

private theorem deformPoint_on_ray (q : Interior E) (t : I) (z : PuncturedDisk (q : E)) :
    deformPoint q t z = (q : E) +
      ((1 - (t : ℝ)) * ‖(z : E) - (q : E)‖ + (t : ℝ) * radialRoot q z) • direction (q : E) z := by
  let r := ‖(z : E) - (q : E)‖
  let s := radialRoot q z
  let u := direction (q : E) z
  change (1 - (t : ℝ)) • (z : E) + (t : ℝ) • ((q : E) + s • u) =
    (q : E) + ((1 - (t : ℝ)) * r + (t : ℝ) * s) • u
  calc
    _ = (1 - (t : ℝ)) • ((q : E) + r • u) + (t : ℝ) • ((q : E) + s • u) :=
      congrArg (fun v : E => (1 - (t : ℝ)) • v + (t : ℝ) • ((q : E) + s • u))
        (ray_representation (q : E) z).symm
    _ = (q : E) + ((1 - (t : ℝ)) * r + (t : ℝ) * s) • u := by
      simp only [smul_add, smul_smul, add_add_add_comm]
      rw [← add_smul, sub_add_cancel, one_smul, ← add_smul]

private theorem deformPoint_mem (q : Interior E) (t : I) (z : PuncturedDisk (q : E)) :
    deformPoint q t z ∈ Metric.closedBall (0 : E) 1 \ {(q : E)} := by
  constructor
  · exact convex_closedBall (0 : E) 1 z.property.1
      (Metric.sphere_subset_closedBall (radialEndpoint q z).property)
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  · intro he
    have he' := mem_singleton_iff.mp he
    rw [deformPoint_on_ray] at he'
    have hh := mul_le_mul_of_nonneg_left (radius_le_radialRoot q z) t.property.1
    have hs : 0 < (1 - (t : ℝ)) * ‖(z : E) - (q : E)‖ + (t : ℝ) * radialRoot q z := by
      nlinarith only [hh, radius_pos z]
    have hu : direction (q : E) z ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_direction]; exact one_ne_zero)
    exact smul_ne_zero hs.ne' hu (add_left_cancel (he'.trans (add_zero _).symm))

/-- The straight-line homotopy stays in the punctured disk, starts at the identity and
ends at radial projection, and fixes the entire boundary. -/
def radialDeformation (q : Interior E) :
    (ContinuousMap.id (PuncturedDisk (q : E))).HomotopyRel
      ((boundaryInclusion q).comp (radialEndpoint q))
      {z | (z : E) ∈ Metric.sphere 0 1} where
  toHomotopy := {
    toFun := fun p => ⟨deformPoint q p.1 p.2, deformPoint_mem q p.1 p.2⟩
    continuous_toFun := by
      have ht : Continuous fun p : I × PuncturedDisk (q : E) => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have hz : Continuous fun p : I × PuncturedDisk (q : E) => (p.2 : E) :=
        continuous_subtype_val.comp continuous_snd
      have hr : Continuous fun p : I × PuncturedDisk (q : E) => (radialEndpoint q p.2 : E) :=
        continuous_subtype_val.comp ((radialEndpoint q).continuous.comp continuous_snd)
      exact (((continuous_const.sub ht).smul hz).add (ht.smul hr)).subtype_mk _
    map_zero_left := by
      intro z
      exact Subtype.ext (by simp [deformPoint])
    map_one_left := by
      intro z
      exact Subtype.ext (by simp [deformPoint, boundaryInclusion])
  }
  prop' := by
    intro t z hz
    apply Subtype.ext
    change deformPoint q t z = (z : E)
    rw [deformPoint, radialEndpoint_fixed q z hz, ← add_smul, sub_add_cancel, one_smul]

end

end MathLibrary.AlgebraicTopology.PuncturedDiskDeformation
