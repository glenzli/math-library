import MathLibrary.GeometricMeasureTheory.BrunnMinkowskiLineExamples.IntervalStepMass
import Mathlib.Analysis.Calculus.Deriv.Mul

open Filter MeasureTheory Set
open scoped Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "A" => (Ioo (0 : ℝ) 1 ∪ Ioo (2 : ℝ) 3)
local notation "B" => (Ioo (0 : ℝ) 2)
local notation "D₁" => (Ioo (0 : ℝ) (1 / 2))
local notation "D₂" => (Ioo (1 / 2 : ℝ) 1)
local notation "J₁" => (Ioo (0 : ℝ) 1)
local notation "J₂" => (Ioo (3 / 2 : ℝ) (5 / 2))

noncomputable def disconnected_step_left_density : ℝ → ℝ := line_mass_density A 1

noncomputable def disconnected_step_right_density : ℝ → ℝ := line_mass_density B 1

/-- The two open mass intervals exclude the shared break exactly. -/
def disconnected_step_parameters : Set ℝ := D₁ ∪ D₂

noncomputable def disconnected_step_mass_x (u : ℝ) : ℝ :=
  if u < 1 / 2 then 2 * u else 2 * u + 1

noncomputable def disconnected_step_midpoint (u : ℝ) : ℝ :=
  line_mass_mix (1 / 2) (disconnected_step_mass_x u) (2 * u)

noncomputable def disconnected_step_matched_image : Set ℝ :=
  disconnected_step_midpoint '' disconnected_step_parameters

def disconnected_step_all_pair_image : Set ℝ := image2 (line_mass_mix (1 / 2)) A B

noncomputable def disconnected_step_minimum : ℝ → ℝ := line_mass_density disconnected_step_all_pair_image 1

private theorem disjoint_open_intervals {a b c d : ℝ} (hbc : b ≤ c) :
    Disjoint (Ioo a b) (Ioo c d) := by
  rw [disjoint_left]
  intro x hx hy
  exact (hy.1.trans (hx.2.trans_le hbc)).false

private theorem integral_disjoint_interval_indicators {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (∫ x, line_mass_density (Ioo a b ∪ Ioo c d) 1 x) = (b - a) + (d - c) := by
  rw [line_mass_density, indicator_union_of_disjoint (disjoint_open_intervals hbc)]
  change (∫ x, line_mass_density (Ioo a b) 1 x + line_mass_density (Ioo c d) 1 x) = _
  rw [integral_add (integrable_line_mass_density_interval a b 1) (integrable_line_mass_density_interval c d 1),
    integral_line_mass_density_interval hab, integral_line_mass_density_interval hcd, mul_one, mul_one]

theorem disconnected_step_total_masses :
    (∫ x, disconnected_step_left_density x) = 2 ∧ (∫ y, disconnected_step_right_density y) = 2 := by
  constructor
  · rw [disconnected_step_left_density,
      integral_disjoint_interval_indicators (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (2 : ℝ) ≤ 3)]
    norm_num
  · rw [disconnected_step_right_density, integral_line_mass_density_interval (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- The actual normalized cumulative mass includes both components and the plateau in the gap.

Math Workspace anchor: h-4193e6be7d49118d
-/
theorem disconnected_step_cumulative (x : ℝ) :
    line_mass_cumulative disconnected_step_left_density x =
      (max (min x 1) 0 + max (min x 3 - 2) 0) / 2 := by
  rw [line_mass_cumulative, disconnected_step_total_masses.1, disconnected_step_left_density,
    line_mass_density, indicator_union_of_disjoint (disjoint_open_intervals (by norm_num : (1 : ℝ) ≤ 2))]
  change (∫ z in Iic x, line_mass_density (Ioo 0 1) 1 z + line_mass_density (Ioo 2 3) 1 z) / 2 = _
  rw [integral_add (integrable_line_mass_density_interval 0 1 1).restrict
      (integrable_line_mass_density_interval 2 3 1).restrict,
    integral_line_mass_density_interval_Iic, integral_line_mass_density_interval_Iic, sub_zero, mul_one, mul_one]

theorem disconnected_step_cumulative_left {x : ℝ} (hx : x ∈ J₁) :
    line_mass_cumulative disconnected_step_left_density x = x / 2 := by
  rw [disconnected_step_cumulative, min_eq_left hx.2.le, max_eq_left hx.1.le,
    min_eq_left (by linarith [hx.2] : x ≤ 3), max_eq_right (by linarith [hx.2] : x - 2 ≤ 0), add_zero]

theorem disconnected_step_cumulative_right {x : ℝ} (hx : x ∈ Ioo (2 : ℝ) 3) :
    line_mass_cumulative disconnected_step_left_density x = (x - 1) / 2 := by
  rw [disconnected_step_cumulative, min_eq_right (by linarith [hx.1] : 1 ≤ x),
    max_eq_left (by norm_num : (0 : ℝ) ≤ 1), min_eq_left hx.2.le,
    max_eq_left (sub_nonneg.mpr hx.1.le)]
  ring

theorem disconnected_step_cumulative_plateau {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    line_mass_cumulative disconnected_step_left_density x = 1 / 2 := by
  rw [disconnected_step_cumulative, min_eq_right hx.1,
    max_eq_left (by norm_num : (0 : ℝ) ≤ 1), min_eq_left (by linarith [hx.2] : x ≤ 3),
    max_eq_right (sub_nonpos.mpr hx.2), add_zero]

theorem disconnected_step_cumulative_second {y : ℝ} (hy : y ∈ B) :
    line_mass_cumulative disconnected_step_right_density y = y / 2 := by
  rw [disconnected_step_right_density, line_mass_cumulative_interval one_pos hy, sub_zero, sub_zero]

theorem disconnected_step_parameters_exact :
    disconnected_step_parameters = Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)} := by
  ext u
  change ((0 < u ∧ u < 1 / 2) ∨ (1 / 2 < u ∧ u < 1)) ↔ (0 < u ∧ u < 1) ∧ u ∉ ({1 / 2} : Set ℝ)
  rw [mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact ⟨⟨h.1, by linarith [h.2]⟩, h.2.ne⟩
    · exact ⟨⟨by linarith [h.1], h.2⟩, h.1.ne'⟩
  · rintro ⟨h, hne⟩
    rcases lt_or_gt_of_ne hne with hl | hr
    · exact Or.inl ⟨h.1, hl⟩
    · exact Or.inr ⟨hr, h.2⟩

/-- The two true normalized mass maps on their common open parameter intervals.

Math Workspace anchor: h-41b45303430d9974
-/
theorem disconnected_step_mass_coordinates {u : ℝ} (hu : u ∈ disconnected_step_parameters) :
    disconnected_step_mass_x u ∈ A ∧ (2 * u : ℝ) ∈ B ∧
      line_mass_cumulative disconnected_step_left_density (disconnected_step_mass_x u) = u ∧
      line_mass_cumulative disconnected_step_right_density (2 * u) = u := by
  have hu' : u ∈ Ioo (0 : ℝ) 1 := by
    rw [disconnected_step_parameters_exact] at hu
    exact hu.1
  have hy : (2 * u : ℝ) ∈ B := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  have hG : line_mass_cumulative disconnected_step_right_density (2 * u) = u := by
    rw [disconnected_step_cumulative_second hy]
    ring
  change u ∈ D₁ ∨ u ∈ D₂ at hu
  rcases hu with hl | hr
  · rw [disconnected_step_mass_x, if_pos hl.2]
    have hx : (2 * u : ℝ) ∈ J₁ := ⟨hy.1, by linarith [hl.2]⟩
    refine ⟨Or.inl hx, hy, ?_, hG⟩
    rw [disconnected_step_cumulative_left hx]
    ring
  · rw [disconnected_step_mass_x, if_neg (not_lt.mpr hr.1.le)]
    have hx : (2 * u + 1 : ℝ) ∈ Ioo 2 3 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨Or.inr hx, hy, ?_, hG⟩
    rw [disconnected_step_cumulative_right hx]
    ring

theorem disconnected_step_midpoint_left {u : ℝ} (hu : u ∈ D₁) : disconnected_step_midpoint u = 2 * u := by
  rw [disconnected_step_midpoint, disconnected_step_mass_x, if_pos hu.2, line_mass_mix]
  ring

theorem disconnected_step_midpoint_right {u : ℝ} (hu : u ∈ D₂) :
    disconnected_step_midpoint u = 1 / 2 + 2 * u := by
  rw [disconnected_step_midpoint, disconnected_step_mass_x, if_neg (not_lt.mpr hu.1.le), line_mass_mix]
  ring

/-- The matched midpoints give exactly the two stated open intervals.

Math Workspace anchor: h-41b45303430d9974
-/
theorem disconnected_step_matched_image_exact : disconnected_step_matched_image = J₁ ∪ J₂ := by
  have hLeft : disconnected_step_midpoint '' D₁ = J₁ := by
    calc
      _ = (fun u : ℝ => 0 + 2 * u) '' D₁ := image_congr fun u hu => by simp [disconnected_step_midpoint_left hu]
      _ = _ := by rw [line_mass_affine_image_Ioo (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hRight : disconnected_step_midpoint '' D₂ = J₂ := by
    calc
      _ = (fun u : ℝ => 1 / 2 + 2 * u) '' D₂ := image_congr fun _ hu => disconnected_step_midpoint_right hu
      _ = _ := by rw [line_mass_affine_image_Ioo (by norm_num : (0 : ℝ) < 2)]; norm_num
  rw [disconnected_step_matched_image, disconnected_step_parameters, image_union, hLeft, hRight]

/-- Taking all positive-density pairs yields the full open interval in the answer.

Math Workspace anchor: h-41b45303430d9974
-/
theorem disconnected_step_all_pair_image_exact : disconnected_step_all_pair_image = Ioo (0 : ℝ) (5 / 2) := by
  have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hFirst : image2 (line_mass_mix (1 / 2)) J₁ B = Ioo (0 : ℝ) (3 / 2) := by
    rw [line_mass_mix_intervals ht (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)]
    norm_num [line_mass_mix]
  have hSecond : image2 (line_mass_mix (1 / 2)) (Ioo (2 : ℝ) 3) B = Ioo (1 : ℝ) (5 / 2) := by
    rw [line_mass_mix_intervals ht (by norm_num : (2 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2)]
    norm_num [line_mass_mix]
  rw [disconnected_step_all_pair_image, image2_union_left, hFirst, hSecond]
  ext z
  change ((0 < z ∧ z < 3 / 2) ∨ (1 < z ∧ z < 5 / 2)) ↔ 0 < z ∧ z < 5 / 2
  constructor
  · rintro (h | h)
    · exact ⟨h.1, by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], h.2⟩
  · intro h
    by_cases hz : z < 3 / 2
    · exact Or.inl ⟨h.1, hz⟩
    · exact Or.inr ⟨by linarith [le_of_not_gt hz], h.2⟩

/-- Both endpoints remain in the part skipped by the open mass charts.

Math Workspace anchor: h-4193e6be7d49118d
-/
theorem disconnected_step_gap_exact :
    disconnected_step_all_pair_image \ disconnected_step_matched_image = Icc (1 : ℝ) (3 / 2) := by
  rw [disconnected_step_all_pair_image_exact, disconnected_step_matched_image_exact]
  ext z
  change (0 < z ∧ z < 5 / 2) ∧ ¬ ((0 < z ∧ z < 1) ∨ (3 / 2 < z ∧ z < 5 / 2)) ↔
    1 ≤ z ∧ z ≤ 3 / 2
  constructor
  · rintro ⟨hz, hd⟩
    exact ⟨le_of_not_gt fun h => hd (Or.inl ⟨hz.1, h⟩), le_of_not_gt fun h => hd (Or.inr ⟨h, hz.2⟩)⟩
  · intro hz
    exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩,
      fun hd => hd.elim (fun h => h.2.not_ge hz.1) (fun h => h.1.not_ge hz.2)⟩

private theorem disconnected_step_same_mass_midpoint {x y : ℝ} (hx : x ∈ A) (hy : y ∈ B)
    (h : line_mass_cumulative disconnected_step_left_density x =
      line_mass_cumulative disconnected_step_right_density y) :
    line_mass_mix (1 / 2) x y ∈ disconnected_step_matched_image := by
  rw [disconnected_step_cumulative_second hy] at h
  let u := y / 2
  have hyU : 2 * u = y := by dsimp [u]; ring
  change line_mass_cumulative disconnected_step_left_density x = u at h
  rcases hx with hl | hr
  · rw [disconnected_step_cumulative_left hl] at h
    have hu : u ∈ D₁ := ⟨by linarith [hy.1, hyU], by linarith [hl.2, h]⟩
    have hxU : disconnected_step_mass_x u = x := by rw [disconnected_step_mass_x, if_pos hu.2]; linarith
    exact ⟨u, Or.inl hu, by rw [disconnected_step_midpoint, hxU, hyU]⟩
  · rw [disconnected_step_cumulative_right hr] at h
    have hu : u ∈ D₂ := ⟨by linarith [hr.1, h], by linarith [hy.2, hyU]⟩
    have hxU : disconnected_step_mass_x u = x := by
      rw [disconnected_step_mass_x, if_neg (not_lt.mpr hu.1.le)]
      linarith
    exact ⟨u, Or.inr hu, by rw [disconnected_step_midpoint, hxU, hyU]⟩

/-- Every skipped midpoint comes from positive-density pairs of unequal normalized masses. -/
theorem disconnected_step_gap_from_different_mass {z x y : ℝ} (hz : z ∈ Icc (1 : ℝ) (3 / 2))
    (hx : x ∈ A) (hy : y ∈ B) (hxy : line_mass_mix (1 / 2) x y = z) :
    line_mass_cumulative disconnected_step_left_density x ≠
      line_mass_cumulative disconnected_step_right_density y := by
  intro h
  have hMatched := disconnected_step_same_mass_midpoint hx hy h
  rw [hxy] at hMatched
  rw [← disconnected_step_gap_exact] at hz
  exact hz.2 hMatched

theorem disconnected_step_minimum_isLeast :
    IsLeast {h : ℝ → ℝ | (∀ z, 0 ≤ h z) ∧
      ∀ x y, disconnected_step_left_density x ^ (1 - (1 / 2 : ℝ)) *
        disconnected_step_right_density y ^ (1 / 2 : ℝ) ≤ h (line_mass_mix (1 / 2) x y)}
      disconnected_step_minimum := by
  have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hIff (h : ℝ → ℝ) (hn : ∀ z, 0 ≤ h z) :
      (∀ x y, disconnected_step_left_density x ^ (1 - (1 / 2 : ℝ)) *
        disconnected_step_right_density y ^ (1 / 2 : ℝ) ≤ h (line_mass_mix (1 / 2) x y)) ↔
        disconnected_step_minimum ≤ h := by
    simpa only [disconnected_step_left_density, disconnected_step_right_density, disconnected_step_minimum,
      disconnected_step_all_pair_image, Real.one_rpow, one_mul] using line_mass_indicator_bound_iff ht A B 1 1 h hn
  have hPos : ∀ z, 0 ≤ disconnected_step_minimum z := line_mass_density_nonneg zero_le_one
  exact ⟨⟨hPos, (hIff _ hPos).2 le_rfl⟩, fun _ h => (hIff _ h.1).1 h.2⟩

private theorem disconnected_step_minimum_of_matched {z : ℝ} (hz : z ∈ disconnected_step_matched_image) :
    disconnected_step_minimum z = 1 := by
  have hz' : z ∈ disconnected_step_all_pair_image := by
    rcases hz with ⟨u, hu, rfl⟩
    obtain ⟨hx, hy, _, _⟩ := disconnected_step_mass_coordinates hu
    exact ⟨disconnected_step_mass_x u, hx, 2 * u, hy, rfl⟩
  exact indicator_of_mem hz' (fun _ : ℝ => (1 : ℝ))

/-- On both actual open branches, the derivative factor gives equality in the paired lower bound.

Math Workspace anchor: h-4193e6be7d49118d
-/
theorem disconnected_step_paired_integrand {u : ℝ} (hu : u ∈ disconnected_step_parameters) :
    HasDerivAt disconnected_step_midpoint 2 u ∧
      disconnected_step_minimum (disconnected_step_midpoint u) * deriv disconnected_step_midpoint u = 2 := by
  have hSlope : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
    simpa only [mul_one] using (hasDerivAt_id u).const_mul 2
  have hDeriv : HasDerivAt disconnected_step_midpoint 2 u := by
    rcases hu with hl | hr
    · have hNeighborhood : ∀ᶠ v in 𝓝 u, v ∈ D₁ := isOpen_Ioo.mem_nhds hl
      exact hSlope.congr_of_eventuallyEq (hNeighborhood.mono fun _ hv => disconnected_step_midpoint_left hv)
    · have hNeighborhood : ∀ᶠ v in 𝓝 u, v ∈ D₂ := isOpen_Ioo.mem_nhds hr
      have hShift : HasDerivAt (fun v : ℝ => 1 / 2 + 2 * v) 2 u := hSlope.const_add _
      exact hShift.congr_of_eventuallyEq
        (hNeighborhood.mono fun _ hv => disconnected_step_midpoint_right hv)
  exact ⟨hDeriv, by rw [hDeriv.deriv, disconnected_step_minimum_of_matched (mem_image_of_mem _ hu), one_mul]⟩

/-- The lost mass is exactly one half of a unit, so the paired lower bound is strict.

Math Workspace anchor: h-4193e6be7d49118d
-/
theorem disconnected_step_mass_integrals :
    (∫ z in disconnected_step_matched_image, disconnected_step_minimum z) = 2 ∧
      (∫ z in disconnected_step_all_pair_image \ disconnected_step_matched_image,
        disconnected_step_minimum z) = 1 / 2 ∧
      (∫ z, disconnected_step_minimum z) = 5 / 2 := by
  have hMeas : MeasurableSet disconnected_step_matched_image :=
    disconnected_step_matched_image_exact.symm ▸ measurableSet_Ioo.union measurableSet_Ioo
  have hUnionMass : (∫ z, line_mass_density (J₁ ∪ J₂) 1 z) = 2 := by
    rw [integral_disjoint_interval_indicators (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 5 / 2)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [setIntegral_congr_fun hMeas (fun z hz => disconnected_step_minimum_of_matched hz),
      ← integral_indicator hMeas]
    exact disconnected_step_matched_image_exact.symm ▸ hUnionMass
  · have hOne : EqOn disconnected_step_minimum (fun _ => 1) (Icc (1 : ℝ) (3 / 2)) := by
      intro z hz
      rw [← disconnected_step_gap_exact] at hz
      exact indicator_of_mem hz.1 (fun _ : ℝ => (1 : ℝ))
    rw [disconnected_step_gap_exact, setIntegral_congr_fun measurableSet_Icc hOne,
      setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 3 / 2), smul_eq_mul]
    norm_num
  · rw [disconnected_step_minimum, disconnected_step_all_pair_image_exact,
      integral_line_mass_density_interval (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    norm_num

/-- The actual pointwise least integral strictly exceeds the coupled and geometric-mean estimates.

Math Workspace anchor: h-4193e6be7d49118d
-/
theorem disconnected_step_strict_mass_bound :
    (∫ x, disconnected_step_left_density x) ^ (1 - (1 / 2 : ℝ)) *
      (∫ y, disconnected_step_right_density y) ^ (1 / 2 : ℝ) < ∫ z, disconnected_step_minimum z := by
  rw [disconnected_step_total_masses.1, disconnected_step_total_masses.2, disconnected_step_mass_integrals.2.2,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel, Real.rpow_one]
  norm_num

end MathLibrary.GeometricMeasureTheory
