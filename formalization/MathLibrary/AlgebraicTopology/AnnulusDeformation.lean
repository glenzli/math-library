import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Basic

namespace MathLibrary.AlgebraicTopology.AnnulusDeformation

open unitInterval

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Annulus := {x : Plane // 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
abbrev OuterCircle := ↥(Metric.sphere (0 : Plane) 2)

private theorem annulus_norm_pos (x : Annulus) : 0 < ‖(x : Plane)‖ :=
  lt_of_lt_of_le zero_lt_one x.property.1

private theorem outer_circle_norm (x : OuterCircle) : ‖(x : Plane)‖ = 2 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property

/-- The scale factor that interpolates between the original radius and radius two. -/
def radial_scale (t : I) (x : Annulus) : ℝ :=
  1 - (t : ℝ) + 2 * (t : ℝ) / ‖(x : Plane)‖

theorem radial_scale_pos (t : I) (x : Annulus) : 0 < radial_scale t x := by
  rcases eq_or_lt_of_le t.property.1 with ht | ht
  · simp [radial_scale, ← ht]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
      (div_pos (mul_pos (by norm_num) ht) (annulus_norm_pos x))

/-- The ambient point at time `t` in the radial deformation. -/
def radial_motion (t : I) (x : Annulus) : Plane :=
  radial_scale t x • (x : Plane)

theorem radial_motion_norm (t : I) (x : Annulus) :
    ‖radial_motion t x‖ = (1 - (t : ℝ)) * ‖(x : Plane)‖ + 2 * (t : ℝ) := by
  rw [radial_motion, norm_smul, Real.norm_eq_abs, abs_of_pos (radial_scale_pos t x),
    radial_scale, add_mul, div_mul_cancel₀ _ (annulus_norm_pos x).ne']

theorem radial_motion_mem (t : I) (x : Annulus) :
    1 ≤ ‖radial_motion t x‖ ∧ ‖radial_motion t x‖ ≤ 2 := by
  rw [radial_motion_norm]
  have weight_nonneg : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  constructor
  · calc
      1 = (1 - (t : ℝ)) * 1 + 1 * (t : ℝ) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left x.property.1 weight_nonneg)
        (mul_le_mul_of_nonneg_right (by norm_num) t.property.1)
  · calc
      _ ≤ (1 - (t : ℝ)) * 2 + 2 * (t : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left x.property.2 weight_nonneg) le_rfl
      _ = 2 := by ring

theorem continuous_radial_motion : Continuous (fun p : I × Annulus => radial_motion p.1 p.2) := by
  have continuous_time : Continuous (fun p : I × Annulus => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have continuous_point : Continuous (fun p : I × Annulus => (p.2 : Plane)) :=
    continuous_subtype_val.comp continuous_snd
  unfold radial_motion radial_scale
  exact ((continuous_const.sub continuous_time).add
    ((continuous_const.mul continuous_time).div continuous_point.norm
      (fun p => (annulus_norm_pos p.2).ne'))).smul continuous_point

private theorem radial_motion_fixed (t : I) (x : Annulus) (hx : ‖(x : Plane)‖ = 2) :
    radial_motion t x = (x : Plane) := by
  have scale_one : radial_scale t x = 1 := by
    rw [radial_scale, hx]
    ring
  simp [radial_motion, scale_one]

private theorem outer_circle_in_annulus (x : OuterCircle) :
    1 ≤ ‖(x : Plane)‖ ∧ ‖(x : Plane)‖ ≤ 2 := by
  rw [outer_circle_norm x]
  norm_num

/-- The outer circle as a subspace of the annulus. -/
def inclusion : C(OuterCircle, Annulus) where
  toFun x := ⟨(x : Plane), outer_circle_in_annulus x⟩
  continuous_toFun := continuous_subtype_val.subtype_mk outer_circle_in_annulus

private theorem radial_motion_one_mem (x : Annulus) :
    radial_motion 1 x ∈ Metric.sphere (0 : Plane) 2 := by
  rw [Metric.mem_sphere, dist_zero_right, radial_motion_norm]
  simp

/-- The continuous radial projection to the outer circle. -/
def retraction : C(Annulus, OuterCircle) where
  toFun x := ⟨radial_motion 1 x, radial_motion_one_mem x⟩
  continuous_toFun :=
    (continuous_radial_motion.comp (continuous_const.prodMk continuous_id)).subtype_mk
      radial_motion_one_mem

theorem retraction_apply (x : Annulus) :
    (retraction x : Plane) = (2 / ‖(x : Plane)‖) • (x : Plane) := by
  change radial_motion 1 x = _
  simp [radial_motion, radial_scale]

theorem retraction_comp_inclusion : retraction.comp inclusion = ContinuousMap.id OuterCircle := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact radial_motion_fixed 1 (inclusion x) (outer_circle_norm x)

/-- Math Workspace anchor: h-5b804580c99dcf3d. The radial homotopy from the identity to the
outer-circle retraction fixes the outer circle throughout. -/
def deformation :
    (ContinuousMap.id Annulus).HomotopyRel (inclusion.comp retraction) (Set.range inclusion) where
  toHomotopy :=
    { toFun := fun p => ⟨radial_motion p.1 p.2, radial_motion_mem p.1 p.2⟩
      continuous_toFun := continuous_radial_motion.subtype_mk fun p => radial_motion_mem p.1 p.2
      map_zero_left := fun x => Subtype.ext (by simp [radial_motion, radial_scale])
      map_one_left := fun _ => rfl }
  prop' := by
    rintro t _ ⟨x, rfl⟩
    exact Subtype.ext (radial_motion_fixed t (inclusion x) (outer_circle_norm x))

theorem deformation_apply (t : I) (x : Annulus) :
    (deformation (t, x) : Plane) = radial_motion t x := rfl

end

end MathLibrary.AlgebraicTopology.AnnulusDeformation
