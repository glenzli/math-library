import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Set.NAry

open Filter MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- A real constant density on the specified set, with zero at all other points. -/
noncomputable def line_mass_density (A : Set ℝ) (c : ℝ) : ℝ → ℝ := A.indicator (fun _ => c)

/-- Cumulative Lebesgue mass divided by total Lebesgue mass. -/
noncomputable def line_mass_cumulative (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ z in Iic x, f z) / ∫ z, f z

/-- The physical value of a weighted pair on the line. -/
def line_mass_mix (t x y : ℝ) : ℝ := (1 - t) * x + t * y

theorem line_mass_density_nonneg {A : Set ℝ} {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    0 ≤ line_mass_density A c x :=
  indicator_nonneg (s := A) (fun _ _ => hc) x

theorem integrable_line_mass_density_interval (a b c : ℝ) :
    Integrable (line_mass_density (Ioo a b) c) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

theorem integral_line_mass_density_interval {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ x, line_mass_density (Ioo a b) c x) = (b - a) * c := by
  rw [line_mass_density, integral_indicator_const c measurableSet_Ioo, Real.volume_real_Ioo_of_le hab,
    smul_eq_mul]

theorem integral_line_mass_density_interval_Iic (a b c x : ℝ) :
    (∫ z in Iic x, line_mass_density (Ioo a b) c z) = max (min x b - a) 0 * c := by
  have hSet : (Iic x ∩ Ioo a b : Set ℝ) =ᵐ[(volume : Measure ℝ)] Ioc a (min x b) := by
    filter_upwards [(volume : Measure ℝ).ae_ne b] with z hz
    apply propext
    change z ≤ x ∧ (a < z ∧ z < b) ↔ a < z ∧ z ≤ min x b
    rw [le_min_iff]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.le⟩,
      fun h => ⟨h.2.1, h.1, lt_of_le_of_ne h.2.2 hz⟩⟩
  rw [line_mass_density, setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
    measureReal_def, measure_congr hSet, ← measureReal_def, Real.volume_real_Ioc]

theorem line_mass_cumulative_interval {a b c x : ℝ} (hc : 0 < c) (hx : x ∈ Ioo a b) :
    line_mass_cumulative (line_mass_density (Ioo a b) c) x = (x - a) / (b - a) := by
  rw [line_mass_cumulative, integral_line_mass_density_interval_Iic,
    integral_line_mass_density_interval (hx.1.trans hx.2).le,
    min_eq_left hx.2.le, max_eq_left (sub_nonneg.mpr hx.1.le), mul_div_mul_right _ _ hc.ne']

theorem line_mass_affine_image_Ioo {s : ℝ} (hs : 0 < s) (a l r : ℝ) :
    (fun x : ℝ => a + s * x) '' Ioo l r = Ioo (a + s * l) (a + s * r) :=
  ((OrderIso.mulLeft₀ s hs).trans (OrderIso.addLeft a)).image_Ioo l r

theorem line_mass_mix_intervals {t a b c d : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hab : a < b) (hcd : c < d) :
    image2 (line_mass_mix t) (Ioo a b) (Ioo c d) =
      Ioo (line_mass_mix t a c) (line_mass_mix t b d) := by
  have ht' : 0 < 1 - t := sub_pos.mpr ht.2
  let r := (1 - t) * (b - a) + t * (d - c)
  have hr : 0 < r := add_pos (mul_pos ht' (sub_pos.mpr hab)) (mul_pos ht.1 (sub_pos.mpr hcd))
  have hEnd : line_mass_mix t a c + r = line_mass_mix t b d := by
    dsimp [line_mass_mix, r]
    ring
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨add_lt_add (mul_lt_mul_of_pos_left hx.1 ht') (mul_lt_mul_of_pos_left hy.1 ht.1),
      add_lt_add (mul_lt_mul_of_pos_left hx.2 ht') (mul_lt_mul_of_pos_left hy.2 ht.1)⟩
  · intro hz
    have hImage : (fun u : ℝ => line_mass_mix t a c + r * u) '' Ioo 0 1 =
        Ioo (line_mass_mix t a c) (line_mass_mix t b d) := by
      rw [line_mass_affine_image_Ioo hr, mul_zero, add_zero, mul_one, hEnd]
    rw [← hImage] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have hx : a + (b - a) * u ∈ Ioo a b := by
      have h₀ := mul_pos (sub_pos.mpr hab) hu.1
      have h₁ := mul_lt_mul_of_pos_left hu.2 (sub_pos.mpr hab)
      constructor <;> linarith
    have hy : c + (d - c) * u ∈ Ioo c d := by
      have h₀ := mul_pos (sub_pos.mpr hcd) hu.1
      have h₁ := mul_lt_mul_of_pos_left hu.2 (sub_pos.mpr hcd)
      constructor <;> linarith
    refine ⟨_, hx, _, hy, ?_⟩
    dsimp [line_mass_mix, r]
    ring

/-- The least nonnegative pointwise bound is the constant product density on the actual pair image. -/
theorem line_mass_indicator_bound_iff {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (A B : Set ℝ) (p q : ℝ) (h : ℝ → ℝ) (hn : ∀ x, 0 ≤ h x) :
    (∀ x y, line_mass_density A p x ^ (1 - t) * line_mass_density B q y ^ t ≤
      h (line_mass_mix t x y)) ↔
      line_mass_density (image2 (line_mass_mix t) A B) (p ^ (1 - t) * q ^ t) ≤ h := by
  constructor
  · intro hxy z
    by_cases hz : z ∈ image2 (line_mass_mix t) A B
    · rw [line_mass_density, indicator_of_mem hz]
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      simpa only [line_mass_density, indicator_of_mem hx, indicator_of_mem hy] using hxy x y
    · exact (indicator_of_notMem hz _).trans_le (hn z)
  · intro hmin x y
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ B
      · have hz : line_mass_mix t x y ∈ image2 (line_mass_mix t) A B := ⟨x, hx, y, hy, rfl⟩
        simpa only [line_mass_density, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz]
          using hmin (line_mass_mix t x y)
      · simpa only [line_mass_density, indicator_of_notMem hy, Real.zero_rpow ht.1.ne', mul_zero]
          using hn (line_mass_mix t x y)
    · simpa only [line_mass_density, indicator_of_notMem hx,
        Real.zero_rpow (sub_pos.mpr ht.2).ne', zero_mul] using hn (line_mass_mix t x y)

end MathLibrary.GeometricMeasureTheory
