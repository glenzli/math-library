import MathLibrary.GeometricMeasureTheory.CroftonCauchyPerimeter.CroftonConvexExtrema
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set WithLp
open scoped ENNReal RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def perpendicular (u : Plane) : Plane := toLp 2 ![-u 1, u 0]

private theorem unit_coordinates {u : Plane} (hu : ‖u‖ = 1) : u 0 ^ 2 + u 1 ^ 2 = 1 := by
  have hn : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [hu, one_pow] at hn
  exact hn.symm

private theorem projection_perpendicular (u : Plane) :
    crofton_projection u (perpendicular u) = 0 := by
  rw [crofton_projection_coordinates]
  change u 0 * (-u 1) + u 1 * u 0 = 0
  ring

private theorem projection_perpendicular_self {u : Plane} (hu : ‖u‖ = 1) :
    crofton_projection (perpendicular u) (perpendicular u) = 1 := by
  rw [crofton_projection_coordinates]
  change (-u 1) * (-u 1) + u 0 * u 0 = 1
  nlinarith only [unit_coordinates hu]

private theorem plane_eq_of_two_projections {u x y : Plane} (hu : ‖u‖ = 1)
    (hp : crofton_projection u x = crofton_projection u y)
    (hq : crofton_projection (perpendicular u) x = crofton_projection (perpendicular u) y) :
    x = y := by
  have h0 : (u 0 ^ 2 + u 1 ^ 2) * (x 0 - y 0) = 0 := by
    calc
      _ = u 0 * (crofton_projection u x - crofton_projection u y) -
          u 1 * (crofton_projection (perpendicular u) x - crofton_projection (perpendicular u) y) := by
        simp only [crofton_projection_coordinates]
        change _ = u 0 * (u 0 * x 0 + u 1 * x 1 - (u 0 * y 0 + u 1 * y 1)) -
          u 1 * ((-u 1) * x 0 + u 0 * x 1 - ((-u 1) * y 0 + u 0 * y 1))
        ring
      _ = 0 := by simp [hp, hq]
  have h1 : (u 0 ^ 2 + u 1 ^ 2) * (x 1 - y 1) = 0 := by
    calc
      _ = u 1 * (crofton_projection u x - crofton_projection u y) +
          u 0 * (crofton_projection (perpendicular u) x - crofton_projection (perpendicular u) y) := by
        simp only [crofton_projection_coordinates]
        change _ = u 1 * (u 0 * x 0 + u 1 * x 1 - (u 0 * y 0 + u 1 * y 1)) +
          u 0 * ((-u 1) * x 0 + u 0 * x 1 - ((-u 1) * y 0 + u 0 * y 1))
        ring
      _ = 0 := by simp [hp, hq]
  rw [unit_coordinates hu, one_mul] at h0 h1
  apply PiLp.ext
  intro i
  fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1

private theorem same_offset_affine_combination {u a b x : Plane} {t r s : ℝ} (hu : ‖u‖ = 1)
    (ha : crofton_projection u a = t) (hb : crofton_projection u b = t)
    (hx : crofton_projection u x = t) (hrs : r + s = 1)
    (hCoord : r * crofton_projection (perpendicular u) a +
      s * crofton_projection (perpendicular u) b = crofton_projection (perpendicular u) x) :
    r • a + s • b = x := by
  apply plane_eq_of_two_projections hu
  · change crofton_projCLM u (r • a + s • b) = crofton_projection u x
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, crofton_projCLM_apply, crofton_projCLM_apply,
      ha, hb, hx, ← add_mul, hrs, one_mul]
  · change crofton_projCLM (perpendicular u) (r • a + s • b) = _
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, crofton_projCLM_apply, crofton_projCLM_apply]
    exact hCoord

private theorem interior_moves_along_line {K : Set Plane} {u x : Plane} (hu : ‖u‖ = 1) (hx : x ∈ interior K) :
    ∃ y z : Plane, y ∈ interior K ∧ z ∈ interior K ∧
      crofton_projection u y = crofton_projection u x ∧ crofton_projection u z = crofton_projection u x ∧
      crofton_projection (perpendicular u) y < crofton_projection (perpendicular u) x ∧
        crofton_projection (perpendicular u) x < crofton_projection (perpendicular u) z := by
  let F : ℝ → Plane := fun s => x + s • perpendicular u
  let D := F ⁻¹' interior K
  have hD : IsOpen D := isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hZero : (0 : ℝ) ∈ D := by simpa [D, F] using hx
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hD 0 hZero
  have hLeft : -(r / 2) ∈ ball (0 : ℝ) r := by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith⟩
  have hRight : r / 2 ∈ ball (0 : ℝ) r := by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith⟩
  have hAlong (s : ℝ) : crofton_projection u (F s) = crofton_projection u x := by
    change crofton_projCLM u (x + s • perpendicular u) = crofton_projection u x
    rw [map_add, map_smul, crofton_projCLM_apply, crofton_projCLM_apply, projection_perpendicular, smul_zero, add_zero]
  have hSide (s : ℝ) :
      crofton_projection (perpendicular u) (F s) = crofton_projection (perpendicular u) x + s := by
    change crofton_projCLM (perpendicular u) (x + s • perpendicular u) = _
    rw [map_add, map_smul, crofton_projCLM_apply, crofton_projCLM_apply, projection_perpendicular_self hu,
      smul_eq_mul, mul_one]
  refine ⟨F (-(r / 2)), F (r / 2), hBall hLeft, hBall hRight, hAlong _, hAlong _, ?_, ?_⟩
  · rw [hSide]
    linarith
  · rw [hSide]
    linarith

/-- At every intermediate offset the actual compact convex section is a nondegenerate
closed segment, and precisely its two endpoints belong to the true frontier.

Math Workspace anchor: h-306e36609fb47b08
-/
theorem crofton_convex_section_endpoints {K : Set Plane} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hInt : (interior K).Nonempty) {u : Plane} (hu : ‖u‖ = 1) {t : ℝ}
    (ht : t ∈ Ioo (crofton_min_projection K u) (crofton_max_projection K u)) :
    ∃ a b : Plane, a ≠ b ∧ crofton_line_fiber K u t = segment ℝ a b ∧
      crofton_line_fiber (frontier K) u t = {a, b} := by
  let S := crofton_line_fiber K u t
  let q := crofton_projection (perpendicular u)
  have hTarget : t ∈ crofton_projection u '' interior K := by
    rwa [crofton_interior_image_eq_Ioo hK hConv hInt hu]
  obtain ⟨x, hx, hxValue⟩ := hTarget
  have hxS : x ∈ S := ⟨interior_subset hx, hxValue⟩
  have hSCompact : IsCompact S := hK.inter_right
    ((isClosed_singleton (x := t)).preimage (crofton_projCLM u).continuous)
  have hSConv : Convex ℝ S := hConv.inter ((convex_singleton t).linear_preimage (crofton_projCLM u).toLinearMap)
  obtain ⟨a, ha, hMin⟩ := hSCompact.exists_isMinOn ⟨x, hxS⟩ (crofton_projCLM (perpendicular u)).continuous.continuousOn
  obtain ⟨b, hb, hMax⟩ := hSCompact.exists_isMaxOn ⟨x, hxS⟩ (crofton_projCLM (perpendicular u)).continuous.continuousOn
  have hMinQ {y : Plane} (hy : y ∈ S) : q a ≤ q y := hMin hy
  have hMaxQ {y : Plane} (hy : y ∈ S) : q y ≤ q b := hMax hy
  obtain ⟨y, z, hy, hz, hyP, hzP, hyQ, hzQ⟩ := interior_moves_along_line hu hx
  have hBelow : q a < q x := (hMinQ ⟨interior_subset hy, hyP.trans hxValue⟩).trans_lt hyQ
  have hAbove : q x < q b := hzQ.trans_le (hMaxQ ⟨interior_subset hz, hzP.trans hxValue⟩)
  have hlt : q a < q b := hBelow.trans hAbove
  have hA : a ∈ frontier K := by
    rw [frontier, hK.isClosed.closure_eq]
    refine ⟨ha.1, ?_⟩
    intro haInt
    obtain ⟨z, _, hzInt, _, hzP, _, hzQ, _⟩ := interior_moves_along_line hu haInt
    exact hzQ.not_ge (hMinQ ⟨interior_subset hzInt, hzP.trans ha.2⟩)
  have hB : b ∈ frontier K := by
    rw [frontier, hK.isClosed.closure_eq]
    refine ⟨hb.1, ?_⟩
    intro hbInt
    obtain ⟨_, z, _, hzInt, _, hzP, _, hzQ⟩ := interior_moves_along_line hu hbInt
    exact hzQ.not_ge (hMaxQ ⟨interior_subset hzInt, hzP.trans hb.2⟩)
  refine ⟨a, b, fun h => hlt.ne (congrArg q h), ?_, ?_⟩
  · refine subset_antisymm ?_ (hSConv.segment_subset ha hb)
    intro y hy
    obtain ⟨r, s, hr, hs, hrs, hq⟩ := (Convex.mem_Icc hlt.le).mp ⟨hMinQ hy, hMaxQ hy⟩
    exact ⟨r, s, hr, hs, hrs, same_offset_affine_combination hu ha.2 hb.2 hy.2 hrs hq⟩
  · ext y
    constructor
    · intro hy
      have hyS : y ∈ S := ⟨by
        have hFront := hy.1
        rw [frontier, hK.isClosed.closure_eq] at hFront
        exact hFront.1, hy.2⟩
      have hyNot : y ∉ interior K := by
        have hFront := hy.1
        rw [frontier] at hFront
        exact hFront.2
      have hSame {z : Plane} (hz : z ∈ S) (hEq : q y = q z) : y = z :=
        plane_eq_of_two_projections hu (hyS.2.trans hz.2.symm) hEq
      by_cases hya : q y = q a
      · exact mem_insert_iff.mpr (Or.inl (hSame ha hya))
      by_cases hyb : q y = q b
      · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (hSame hb hyb)))
      exfalso
      rcases lt_trichotomy (q y) (q x) with hyx | hyx | hxy
      · obtain ⟨r, s, hr, hs, hrs, hq⟩ :=
          (Convex.mem_Ioo hBelow).mp ⟨lt_of_le_of_ne (hMinQ hyS) (fun h => hya h.symm), hyx⟩
        have hSegment : y ∈ openSegment ℝ a x :=
          ⟨r, s, hr, hs, hrs, same_offset_affine_combination hu ha.2 hxS.2 hyS.2 hrs hq⟩
        exact hyNot (hConv.openSegment_self_interior_subset_interior ha.1 hx hSegment)
      · exact hyNot ((hSame hxS hyx).symm ▸ hx)
      · obtain ⟨r, s, hr, hs, hrs, hq⟩ :=
          (Convex.mem_Ioo hAbove).mp ⟨hxy, lt_of_le_of_ne (hMaxQ hyS) hyb⟩
        have hSegment : y ∈ openSegment ℝ x b :=
          ⟨r, s, hr, hs, hrs, same_offset_affine_combination hu hxS.2 hb.2 hyS.2 hrs hq⟩
        exact hyNot (hConv.openSegment_interior_self_subset_interior hx hb.1 hSegment)
    · intro hy
      rcases mem_insert_iff.mp hy with rfl | hy
      · exact ⟨hA, ha.2⟩
      · obtain rfl := mem_singleton_iff.mp hy
        exact ⟨hB, hb.2⟩

theorem crofton_boundary_count_inside {K : Set Plane} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hInt : (interior K).Nonempty) {u : Plane} (hu : ‖u‖ = 1) {t : ℝ}
    (ht : t ∈ Ioo (crofton_min_projection K u) (crofton_max_projection K u)) :
    crofton_count (frontier K) u t = 2 := by
  obtain ⟨a, b, hab, _, hFiber⟩ := crofton_convex_section_endpoints hK hConv hInt hu ht
  rw [crofton_count, hFiber, encard_pair hab]
  norm_num

theorem crofton_boundary_count_outside {K : Set Plane} (hK : IsCompact K) (u : Plane) {t : ℝ}
    (ht : t ∉ Icc (crofton_min_projection K u) (crofton_max_projection K u)) :
    crofton_count (frontier K) u t = 0 := by
  have hEmpty : crofton_line_fiber (frontier K) u t = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hFront := hx.1
    rw [frontier, hK.isClosed.closure_eq] at hFront
    exact ht (hx.2 ▸ crofton_projection_bounds hK u hFront.1)
  rw [crofton_count, hEmpty, encard_empty, ENat.toENNReal_zero]

/-- A fixed-direction boundary count integrates to twice the actual width.
The two endpoint offsets are removed by a Lebesgue-null modification.

Math Workspace anchor: h-306e36609fb47b08
-/
theorem crofton_boundary_count_lintegral {K : Set Plane} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hInt : (interior K).Nonempty) (θ : ℝ) :
    (∫⁻ t, crofton_count (frontier K) (crofton_normal θ) t) = 2 * ENNReal.ofReal (crofton_width K θ) := by
  classical
  let u := crofton_normal θ
  let lo := crofton_min_projection K u
  let hi := crofton_max_projection K u
  have hu : ‖u‖ = 1 := norm_planeUnitDirection θ
  have hLo : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({lo} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton lo)
  have hHi : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({hi} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton hi)
  have hCount : crofton_count (frontier K) u =ᵐ[(volume : Measure ℝ)]
      (Ioo lo hi).indicator (fun _ => (2 : ℝ≥0∞)) := by
    filter_upwards [hLo, hHi] with t htLo htHi
    by_cases ht : t ∈ Ioo lo hi
    · rw [indicator_of_mem ht]
      exact crofton_boundary_count_inside hK hConv hInt hu ht
    · rw [indicator_of_notMem ht]
      apply crofton_boundary_count_outside hK u
      intro hClosed
      have hlo : t ≠ lo := htLo
      have hhi : t ≠ hi := htHi
      exact ht ⟨lt_of_le_of_ne hClosed.1 hlo.symm, lt_of_le_of_ne hClosed.2 hhi⟩
  calc
    _ = ∫⁻ t, (Ioo lo hi).indicator (fun _ => (2 : ℝ≥0∞)) t := lintegral_congr_ae hCount
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
      rfl

end MathLibrary.GeometricMeasureTheory
