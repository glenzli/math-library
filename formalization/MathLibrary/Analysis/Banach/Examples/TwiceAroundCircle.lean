import MathLibrary.Analysis.Banach.PlanarCrossingLength
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis

open Set MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

private theorem circle_period_pos : 0 < 2 * Real.pi := by positivity

private theorem shifted_cosine_periodic (θ : ℝ) :
    Function.Periodic (fun t => Real.cos (t - θ)) (2 * Real.pi) := by
  intro t
  change Real.cos (t + 2 * Real.pi - θ) = Real.cos (t - θ)
  rw [show t + 2 * Real.pi - θ = t - θ + 2 * Real.pi by ring, Real.cos_add_two_pi]

private theorem shifted_cosine_toIcoMod (θ x : ℝ) :
    Real.cos (toIcoMod circle_period_pos 0 x - θ) = Real.cos (x - θ) := by
  rw [← self_sub_toIcoDiv_zsmul circle_period_pos 0 x]
  exact (shifted_cosine_periodic θ).sub_zsmul_eq (toIcoDiv circle_period_pos 0 x)

private theorem cosine_level_encard_one_period (θ : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    ({t ∈ Ico (0 : ℝ) (2 * Real.pi) | Real.cos (t - θ) = y}).encard = 2 := by
  let α := Real.arccos y
  let u := toIcoMod circle_period_pos 0 (θ + α)
  let v := toIcoMod circle_period_pos 0 (θ - α)
  have hαpos : 0 < α := Real.arccos_pos.mpr hy.2
  have hαpi : α < Real.pi := Real.arccos_lt_pi.mpr hy.1
  have hArccos : Real.cos α = y := Real.cos_arccos hy.1.le hy.2.le
  have hU : u ∈ Ico (0 : ℝ) (2 * Real.pi) := toIcoMod_mem_Ico' circle_period_pos _
  have hV : v ∈ Ico (0 : ℝ) (2 * Real.pi) := toIcoMod_mem_Ico' circle_period_pos _
  have huLevel : Real.cos (u - θ) = y := by
    change Real.cos (toIcoMod circle_period_pos 0 (θ + α) - θ) = y
    rw [shifted_cosine_toIcoMod, show θ + α - θ = α by ring, hArccos]
  have hvLevel : Real.cos (v - θ) = y := by
    change Real.cos (toIcoMod circle_period_pos 0 (θ - α) - θ) = y
    rw [shifted_cosine_toIcoMod, show θ - α - θ = -α by ring, Real.cos_neg, hArccos]
  have different : u ≠ v := by
    intro h
    obtain ⟨z, hz⟩ := ((toIcoMod_eq_toIcoMod circle_period_pos).mp h :
      ∃ z : ℤ, (θ - α) - (θ + α) = z • (2 * Real.pi))
    rw [zsmul_eq_mul] at hz
    have hzNeg : z < 0 := by
      by_contra hn
      have hc : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (le_of_not_gt hn)
      linarith [mul_nonneg hc circle_period_pos.le]
    have hzAbove : -1 < z := by
      by_contra hn
      have hc : (z : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast (le_of_not_gt hn)
      linarith [mul_le_mul_of_nonneg_right hc circle_period_pos.le]
    omega
  have fiber : {t ∈ Ico (0 : ℝ) (2 * Real.pi) | Real.cos (t - θ) = y} = {u, v} := by
    ext t
    change (t ∈ Ico (0 : ℝ) (2 * Real.pi) ∧ Real.cos (t - θ) = y) ↔ t ∈ ({u, v} : Set ℝ)
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨ht, hLevel⟩
      have htCanonical : toIcoMod circle_period_pos 0 t = t :=
        (toIcoMod_eq_self circle_period_pos).mpr (by simpa only [zero_add] using ht)
      obtain ⟨z, hz | hz⟩ := Real.cos_eq_cos_iff.mp (hArccos.trans hLevel.symm)
      · left
        calc
          t = toIcoMod circle_period_pos 0 t := htCanonical.symm
          _ = toIcoMod circle_period_pos 0 ((θ + α) + (z : ℝ) * (2 * Real.pi)) :=
            congrArg (toIcoMod circle_period_pos 0) (by linarith)
          _ = u := toIcoMod_add_intCast_mul circle_period_pos 0 _ _
      · right
        calc
          t = toIcoMod circle_period_pos 0 t := htCanonical.symm
          _ = toIcoMod circle_period_pos 0 ((θ - α) + (z : ℝ) * (2 * Real.pi)) :=
            congrArg (toIcoMod circle_period_pos 0) (by linarith)
          _ = v := toIcoMod_add_intCast_mul circle_period_pos 0 _ _
    · rintro (rfl | rfl)
      · exact ⟨hU, huLevel⟩
      · exact ⟨hV, hvLevel⟩
  rw [fiber, encard_pair different]

private theorem shifted_cosine_at_two_periods (θ : ℝ) :
    Real.cos (4 * Real.pi - θ) = Real.cos θ := by
  calc
    _ = Real.cos (2 * Real.pi + 2 * Real.pi - θ) := by
      congr 1
      ring
    _ = Real.cos (2 * Real.pi - θ) := shifted_cosine_periodic θ (2 * Real.pi)
    _ = Real.cos ((0 : ℝ) - θ) := by
      simpa only [zero_add] using (shifted_cosine_periodic θ 0)
    _ = Real.cos θ := by rw [zero_sub, Real.cos_neg]

/-- The two periods give four distinct parameter points at every interior
height other than the height at the two closed endpoints. -/
theorem cosine_level_encard_two_periods (θ : ℝ) {y : ℝ}
    (hy : y ∈ Ioo (-1 : ℝ) 1) (hCut : y ≠ Real.cos θ) :
    ({t ∈ Icc (0 : ℝ) (4 * Real.pi) | Real.cos (t - θ) = y}).encard = 4 := by
  let first := {t ∈ Ico (0 : ℝ) (2 * Real.pi) | Real.cos (t - θ) = y}
  let second := {t ∈ Ico (2 * Real.pi) (4 * Real.pi) | Real.cos (t - θ) = y}
  have hFirst : first.encard = 2 := cosine_level_encard_one_period θ hy
  have secondImage : second = (fun t : ℝ => t + 2 * Real.pi) '' first := by
    ext t
    constructor
    · rintro ⟨ht, hValue⟩
      refine ⟨t - 2 * Real.pi, ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩, by ring⟩
      have periodicAt := shifted_cosine_periodic θ (t - 2 * Real.pi)
      change Real.cos (t - 2 * Real.pi + 2 * Real.pi - θ) =
        Real.cos (t - 2 * Real.pi - θ) at periodicAt
      rw [sub_add_cancel, hValue] at periodicAt
      exact periodicAt.symm
    · rintro ⟨s, ⟨hs, hValue⟩, rfl⟩
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
        (shifted_cosine_periodic θ s).trans hValue⟩
  have translateInjective : Function.Injective (fun t : ℝ => t + 2 * Real.pi) := by
    intro t s h
    linarith
  have hSecond : second.encard = 2 := by
    rw [secondImage, translateInjective.injOn.encard_image]
    exact hFirst
  have separate : Disjoint first second :=
    disjoint_left.mpr fun _ hFirst hSecond => hFirst.1.2.not_ge hSecond.1.1
  have combined : {t ∈ Icc (0 : ℝ) (4 * Real.pi) | Real.cos (t - θ) = y} = first ∪ second := by
    ext t
    constructor
    · rintro ⟨ht, hValue⟩
      have hUpper : t < 4 * Real.pi := ht.2.lt_of_ne fun h =>
        hCut (hValue.symm.trans (h.symm ▸ shifted_cosine_at_two_periods θ))
      by_cases hFirst : t < 2 * Real.pi
      · exact Or.inl ⟨⟨ht.1, hFirst⟩, hValue⟩
      · exact Or.inr ⟨⟨le_of_not_gt hFirst, hUpper⟩, hValue⟩
    · rintro (⟨ht, hValue⟩ | ⟨ht, hValue⟩)
      · exact ⟨⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩, hValue⟩
      · exact ⟨⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩, hValue⟩
  rw [combined, encard_union_eq separate, hFirst, hSecond]
  norm_num

/-- The full height integral is eight at every projection angle. -/
theorem lintegral_cosine_level_two_periods (θ : ℝ) :
    (∫⁻ y : ℝ, (({t ∈ Icc (0 : ℝ) (4 * Real.pi) | Real.cos (t - θ) = y}).encard).toENNReal) =
      8 := by
  have nullHeights : volume ({-1, 1, Real.cos θ} : Set ℝ) = 0 :=
    (((finite_singleton (Real.cos θ)).insert (1 : ℝ)).insert (-1)).countable.measure_zero volume
  have pointwise :
      (fun y : ℝ => (({t ∈ Icc (0 : ℝ) (4 * Real.pi) | Real.cos (t - θ) = y}).encard).toENNReal) =ᵐ[volume]
        (Ioo (-1 : ℝ) 1).indicator (fun _ => (4 : ℝ≥0∞)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp nullHeights] with y hy
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hy
    change (({t ∈ Icc (0 : ℝ) (4 * Real.pi) | Real.cos (t - θ) = y}).encard).toENNReal =
      (Ioo (-1 : ℝ) 1).indicator (fun _ => (4 : ℝ≥0∞)) y
    by_cases hInside : y ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hInside, cosine_level_encard_two_periods θ hInside hy.2.2]
      norm_num
    · have fiberEmpty : {t ∈ Icc (0 : ℝ) (4 * Real.pi) | Real.cos (t - θ) = y} = ∅ := by
        ext t
        change (t ∈ Icc (0 : ℝ) (4 * Real.pi) ∧ Real.cos (t - θ) = y) ↔ False
        refine ⟨?_, False.elim⟩
        rintro ⟨_, hLevel⟩
        exact hInside ⟨(Real.neg_one_le_cos _ |>.trans_eq hLevel).lt_of_ne (Ne.symm hy.1),
          (hLevel.symm.le.trans (Real.cos_le_one _)).lt_of_ne hy.2.1⟩
      rw [fiberEmpty, encard_empty, ENat.toENNReal_zero, indicator_of_notMem hInside]
  rw [lintegral_congr_ae pointwise, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
  norm_num

private def circle_plane_of_coordinates :
    (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap

/-- The unit circle with its angular parameter in the Euclidean plane. -/
def unit_circle_parametrization (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  circle_plane_of_coordinates ![Real.cos t, Real.sin t]

private theorem circle_coord_zero (t : ℝ) :
    unit_circle_parametrization t 0 = Real.cos t := rfl

private theorem circle_coord_one (t : ℝ) :
    unit_circle_parametrization t 1 = Real.sin t := rfl

private theorem plane_norm_eq_one_iff (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ = 1 ↔ v 0 ^ 2 + v 1 ^ 2 = 1 := by
  have squares : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simpa only [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq v
  constructor
  · intro h
    simpa only [h, one_pow] using squares.symm
  · intro h
    simpa only [Real.sqrt_sq (norm_nonneg v), Real.sqrt_one] using
      congrArg Real.sqrt (squares.trans h)

private theorem circle_has_deriv (t : ℝ) :
    HasDerivAt unit_circle_parametrization
      (circle_plane_of_coordinates ![-Real.sin t, Real.cos t]) t := by
  have coordinateDeriv :
      HasDerivAt (fun s => (![Real.cos s, Real.sin s] : Fin 2 → ℝ))
        ![-Real.sin t, Real.cos t] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact Real.hasDerivAt_cos t
    · exact Real.hasDerivAt_sin t
  exact HasFDerivAt.comp_hasDerivAt t circle_plane_of_coordinates.hasFDerivAt coordinateDeriv

private theorem circle_deriv_norm (t : ℝ) : ‖deriv unit_circle_parametrization t‖ = 1 := by
  rw [(circle_has_deriv t).deriv, plane_norm_eq_one_iff]
  change (-Real.sin t) ^ 2 + Real.cos t ^ 2 = 1
  rw [neg_sq, Real.sin_sq_add_cos_sq]

private theorem circle_interval_control (a b : ℝ) :
    HasIntervalIntegralControlOn unit_circle_parametrization a b (fun _ => 1) := by
  have hLipschitz : LipschitzWith 1 unit_circle_parametrization :=
    lipschitzWith_of_nnnorm_deriv_le (fun t => (circle_has_deriv t).differentiableAt)
      (fun t => by exact_mod_cast (circle_deriv_norm t).le)
  exact hasIntervalIntegralControlOn_const_of_lipschitzOnWith hLipschitz.lipschitzOnWith

/-- The two-turn and one-turn parameter intervals have the same image.

Math Workspace anchor: h-28af9d698207a8ff
-/
theorem unit_circle_two_turns_image_eq_one_turn :
    unit_circle_parametrization '' Icc (0 : ℝ) (4 * Real.pi) =
      unit_circle_parametrization '' Icc (0 : ℝ) (2 * Real.pi) := by
  have periodic : Function.Periodic unit_circle_parametrization (2 * Real.pi) := by
    intro t
    ext i
    fin_cases i
    · exact Real.cos_add_two_pi t
    · exact Real.sin_add_two_pi t
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases h : t ≤ 2 * Real.pi
    · exact ⟨t, ⟨ht.1, h⟩, rfl⟩
    · refine ⟨t - 2 * Real.pi, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
      simpa only [sub_add_cancel] using (periodic (t - 2 * Real.pi)).symm
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩, rfl⟩

/-- The one-turn image is the Euclidean unit circle.

Math Workspace anchor: h-28af9d698207a8ff
-/
theorem unit_circle_one_turn_image :
    unit_circle_parametrization '' Icc (0 : ℝ) (2 * Real.pi) =
      {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ = 1} := by
  ext v
  constructor
  · rintro ⟨t, _, rfl⟩
    change ‖unit_circle_parametrization t‖ = 1
    rw [plane_norm_eq_one_iff, circle_coord_zero, circle_coord_one, Real.cos_sq_add_sin_sq]
  · intro hv
    change ‖v‖ = 1 at hv
    let θ := Real.arccos (v 0)
    have hSq := (plane_norm_eq_one_iff v).mp hv
    have xBound : |v 0| ≤ 1 := by
      simpa only [Real.norm_eq_abs, hv] using PiLp.norm_apply_le v (0 : Fin 2)
    have cosθ : Real.cos θ = v 0 := Real.cos_arccos (abs_le.mp xBound).1 (abs_le.mp xBound).2
    have sinθ : Real.sin θ = |v 1| := by
      change Real.sin (Real.arccos (v 0)) = |v 1|
      rw [Real.sin_arccos, show 1 - v 0 ^ 2 = v 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    have θNonneg : 0 ≤ θ := Real.arccos_nonneg _
    have θBound : θ ≤ Real.pi := Real.arccos_le_pi _
    by_cases hY : 0 ≤ v 1
    · refine ⟨θ, ⟨θNonneg, by linarith [Real.pi_pos]⟩, ?_⟩
      ext i
      fin_cases i
      · exact cosθ
      · exact sinθ.trans (abs_of_nonneg hY)
    · refine ⟨2 * Real.pi - θ, ⟨by linarith [Real.pi_pos], sub_le_self _ θNonneg⟩, ?_⟩
      ext i
      fin_cases i
      · change Real.cos (2 * Real.pi - θ) = v 0
        rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, Real.cos_add_two_pi,
          Real.cos_neg, cosθ]
      · change Real.sin (2 * Real.pi - θ) = v 1
        rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, Real.sin_add_two_pi,
          Real.sin_neg, sinθ, abs_of_neg (lt_of_not_ge hY), neg_neg]

/-- Removing the final endpoint makes the one-turn parameterization injective. -/
theorem unit_circle_one_turn_injOn :
    InjOn unit_circle_parametrization (Ico (0 : ℝ) (2 * Real.pi)) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨circle_period_pos⟩
  intro t ht s hs h
  have hCos : Real.cos t = Real.cos s := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have hSin : Real.sin t = Real.sin s := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  have hAngle := Real.Angle.cos_sin_inj hCos hSin
  have ht' : t ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by simpa only [zero_add] using ht
  have hs' : s ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by simpa only [zero_add] using hs
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico ht' hs').mp hAngle

/-- The once-around parametrization has circumference \(2\pi\).

Math Workspace anchor: h-28af9d698207a8ff
-/
theorem unit_circle_one_turn_length :
    eVariationOn unit_circle_parametrization (Icc (0 : ℝ) (2 * Real.pi)) =
      ENNReal.ofReal (2 * Real.pi) := by
  rw [planar_eVariationOn_eq_lintegral_norm_deriv circle_period_pos.le (circle_interval_control _ _)]
  simp only [circle_deriv_norm, ENNReal.ofReal_one, lintegral_const, one_mul,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]

/-- For every projection angle, the twice-around curve has four parameter
preimages at almost every interior height.

Math Workspace anchor: h-28af9d698207a8ff
-/
theorem ae_unit_circle_two_turns_projection_count (θ : ℝ) :
    ∀ᵐ y ∂volume.restrict (Ioo (-1 : ℝ) 1),
      ({t ∈ Icc (0 : ℝ) (4 * Real.pi) |
          unit_circle_parametrization t 0 * Real.cos θ +
            unit_circle_parametrization t 1 * Real.sin θ = y}).encard = 4 := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  have nullCut : volume ({Real.cos θ} : Set ℝ) = 0 := by simp
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp nullCut] with y hCut hy
  simpa only [circle_coord_zero, circle_coord_one, Real.cos_sub] using
    cosine_level_encard_two_periods θ hy hCut

/-- The twice-around curve has angle-height crossing integral \(4\pi\) after
multiplication by the projection formula's factor of one half.

Math Workspace anchor: h-28af9d698207a8ff
-/
theorem unit_circle_two_turns_projection_integral :
    (1 / 2 : ℝ≥0∞) * (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ y : ℝ,
        (({t ∈ Icc (0 : ℝ) (4 * Real.pi) |
          unit_circle_parametrization t 0 * Real.cos θ +
            unit_circle_parametrization t 1 * Real.sin θ = y}).encard).toENNReal) =
      ENNReal.ofReal (4 * Real.pi) := by
  have heightIntegral (θ : ℝ) :
      (∫⁻ y : ℝ, (({t ∈ Icc (0 : ℝ) (4 * Real.pi) |
          unit_circle_parametrization t 0 * Real.cos θ +
            unit_circle_parametrization t 1 * Real.sin θ = y}).encard).toENNReal) = 8 := by
    simpa only [circle_coord_zero, circle_coord_one, Real.cos_sub] using
      lintegral_cosine_level_two_periods θ
  have halfEight : (1 / 2 : ℝ≥0∞) * 8 = 4 := by
    calc
      _ = (1 / 2 : ℝ≥0∞) * (2 * 4) := by norm_num
      _ = ((1 / 2 : ℝ≥0∞) * 2) * 4 := by rw [mul_assoc]
      _ = 4 := by rw [ENNReal.div_mul_cancel (by norm_num) (by simp), one_mul]
  rw [funext heightIntegral, lintegral_const, Measure.restrict_apply_univ, ← mul_assoc,
    halfEight, Real.volume_Icc, sub_zero, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- The variation of the twice-around parametrization is \(4\pi\).

Math Workspace anchor: h-28af9d698207a8ff
-/
theorem unit_circle_two_turns_length :
    eVariationOn unit_circle_parametrization (Icc (0 : ℝ) (4 * Real.pi)) =
      ENNReal.ofReal (4 * Real.pi) := by
  have hab : (0 : ℝ) ≤ 4 * Real.pi := by positivity
  exact (planar_crossing_length_of_interval_control hab (circle_interval_control 0 (4 * Real.pi))).2.trans
    unit_circle_two_turns_projection_integral

end
end MathLibrary.Analysis
