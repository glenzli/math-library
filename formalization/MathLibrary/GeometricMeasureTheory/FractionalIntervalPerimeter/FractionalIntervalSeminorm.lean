import MathLibrary.GeometricMeasureTheory.FractionalIntervalPerimeter.FractionalIntervalPerimeter

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

open Function MeasureTheory Set
open scoped ENNReal

local notation "χ[" E "]" => Set.indicator E (fun _ : ℝ => (1 : ℝ))

/-- The one-dimensional Slobodeckij seminorm as a nonnegative integral on
the product of two copies of Lebesgue measure. The value can be infinite. -/
def realSlobodeckijSeminorm (s : ℝ) (u : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |u p.1 - u p.2| * fractional_interval_kernel s p.1 p.2
    ∂(volume : Measure ℝ).prod volume

private theorem measurable_fractional_kernel (s : ℝ) :
    Measurable (uncurry (fractional_interval_kernel s)) := by
  unfold uncurry fractional_interval_kernel
  fun_prop

private theorem measurable_slobodeckij_integrand {s : ℝ} {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal |u p.1 - u p.2| * fractional_interval_kernel s p.1 p.2) := by
  have hAbs : Measurable (fun p : ℝ × ℝ => |u p.1 - u p.2|) :=
    continuous_abs.measurable.comp ((hu.comp measurable_fst).sub (hu.comp measurable_snd))
  exact hAbs.ennreal_ofReal.mul (measurable_fractional_kernel s)

theorem real_slobodeckij_seminorm_eq_iterated (s : ℝ) {u : ℝ → ℝ} (hu : Measurable u) :
    realSlobodeckijSeminorm s u =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal |u x - u y| * fractional_interval_kernel s x y :=
  lintegral_prod _ (measurable_slobodeckij_integrand hu).aemeasurable

/-- In an indicator seminorm, each unordered inside/outside pair appears in both orders.
Tonelli and symmetry give the exact identity even when the fractional perimeter is infinite. -/
theorem real_slobodeckij_seminorm_indicator_eq_two_perimeter (s : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    realSlobodeckijSeminorm s χ[E] = 2 * realFractionalPerimeter s E := by
  have hInside (x : ℝ) (hx : x ∈ E) :
      (∫⁻ y : ℝ, ENNReal.ofReal |χ[E] x - χ[E] y| * fractional_interval_kernel s x y) =
        ∫⁻ y in Eᶜ, fractional_interval_kernel s x y := by
    rw [← lintegral_indicator hE.compl]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ E <;> norm_num [Set.indicator, hx, hy]
  have hOutside (x : ℝ) (hx : x ∈ Eᶜ) :
      (∫⁻ y : ℝ, ENNReal.ofReal |χ[E] x - χ[E] y| * fractional_interval_kernel s x y) =
        ∫⁻ y in E, fractional_interval_kernel s x y := by
    rw [← lintegral_indicator hE]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ E <;> norm_num [Set.indicator, (mem_compl_iff _ _).mp hx, hy]
  have hSwap : (∫⁻ x in Eᶜ, ∫⁻ y in E, fractional_interval_kernel s x y) =
      ∫⁻ x in E, ∫⁻ y in Eᶜ, fractional_interval_kernel s x y := by
    refine (lintegral_lintegral_swap (measurable_fractional_kernel s).aemeasurable).trans ?_
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    simp only [fractional_interval_kernel, abs_sub_comm y x]
  rw [real_slobodeckij_seminorm_eq_iterated s (measurable_const.indicator hE),
    ← lintegral_add_compl _ hE, setLIntegral_congr_fun hE hInside,
    setLIntegral_congr_fun hE.compl hOutside, hSwap, two_mul, realFractionalPerimeter]

private theorem measurable_translation_difference {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable (fun p : ℝ × ℝ => ENNReal.ofReal |u (p.2 + p.1) - u p.2|) :=
  (continuous_abs.measurable.comp
    ((hu.comp (measurable_snd.add measurable_fst)).sub (hu.comp measurable_snd))).ennreal_ofReal

private theorem measurable_translation_kernel (s : ℝ) :
    Measurable (fun h : ℝ => ENNReal.ofReal (|h| ^ (-(1 + s)))) := by fun_prop

/-- The shift representation obtained by the actual translation y = x + h and Tonelli. -/
theorem real_slobodeckij_seminorm_eq_lintegral_translation (s : ℝ) {u : ℝ → ℝ} (hu : Measurable u) :
    realSlobodeckijSeminorm s u =
      ∫⁻ h : ℝ, ENNReal.ofReal (|h| ^ (-(1 + s))) *
        ∫⁻ x : ℝ, ENNReal.ofReal |u (x + h) - u x| := by
  let K (h : ℝ) := ENNReal.ofReal (|h| ^ (-(1 + s)))
  let D (h x : ℝ) := ENNReal.ofReal |u (x + h) - u x|
  have hD : Measurable (uncurry D) := measurable_translation_difference hu
  have hInner (x : ℝ) : (∫⁻ y : ℝ, ENNReal.ofReal |u x - u y| * fractional_interval_kernel s x y) =
      ∫⁻ h : ℝ, K h * D h x := by
    have hMeas : Measurable (fun y : ℝ => ENNReal.ofReal |u x - u y| * fractional_interval_kernel s x y) :=
      (measurable_slobodeckij_integrand hu).comp (measurable_const.prodMk measurable_id)
    calc
      _ = ∫⁻ h : ℝ, ENNReal.ofReal |u x - u (x + h)| * fractional_interval_kernel s x (x + h) :=
        ((measurePreserving_add_left (volume : Measure ℝ) x).lintegral_comp hMeas).symm
      _ = _ := by
        refine lintegral_congr fun h => ?_
        rw [fractional_interval_kernel, show x - (x + h) = -h by ring, abs_neg, abs_sub_comm]
        exact mul_comm _ _
  have hKD : Measurable (uncurry fun x h => K h * D h x) :=
    ((measurable_translation_kernel s).comp measurable_snd).mul (hD.comp measurable_swap)
  calc
    _ = ∫⁻ x : ℝ, ∫⁻ h : ℝ, K h * D h x := by
      rw [real_slobodeckij_seminorm_eq_iterated s hu]
      exact lintegral_congr hInner
    _ = ∫⁻ h : ℝ, ∫⁻ x : ℝ, K h * D h x := lintegral_lintegral_swap hKD.aemeasurable
    _ = _ := by
      refine lintegral_congr fun h => ?_
      exact lintegral_const_mul (K h) (hD.comp (measurable_const.prodMk measurable_id))

/-- For a true open interval the positive and negative shifts contribute equally. -/
theorem real_slobodeckij_seminorm_interval_eq_positive_shifts {L : ℝ} (hL : 0 < L) (s : ℝ) :
    realSlobodeckijSeminorm s χ[Ioo 0 L] =
      2 * (∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (h ^ (-(1 + s))) * ENNReal.ofReal (2 * min h L)) := by
  let G (h : ℝ) := ENNReal.ofReal (|h| ^ (-(1 + s))) * ENNReal.ofReal (2 * min |h| L)
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hEven (h : ℝ) : G (-h) = G h := by simp only [G, abs_neg]
  have hReflect : (fun h : ℝ => -h) ⁻¹' Ioi 0 = Iio 0 := by
    ext h
    simp
  have hNegative : (∫⁻ h in Iio (0 : ℝ), G h) = ∫⁻ h in Ioi (0 : ℝ), G h := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (measurableSet_Ioi (a := (0 : ℝ))) hG
    simpa only [hReflect, hEven] using h
  rw [real_slobodeckij_seminorm_eq_lintegral_translation s (measurable_const.indicator measurableSet_Ioo)]
  simp_rw [fractional_interval_translation_lintegral hL]
  change (∫⁻ h : ℝ, G h) = _
  calc
    _ = 2 * (∫⁻ h in Ioi (0 : ℝ), G h) := by
      rw [← lintegral_add_compl G measurableSet_Ioi, compl_Ioi,
        ← Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := volume) (a := (0 : ℝ))), hNegative, two_mul]
    _ = _ := by
      congr 1
      exact setLIntegral_congr_fun measurableSet_Ioi fun h hh => by
        simp only [G, abs_of_nonneg (mem_Ioi.mp hh).le]

/-- The exact two nonnegative integrals obtained by splitting the positive shifts at L.

Math Workspace anchor: h-0731f337c04b9e1f
-/
theorem real_slobodeckij_seminorm_interval_eq_power_integrals {L : ℝ} (hL : 0 < L) (s : ℝ) :
    realSlobodeckijSeminorm s χ[Ioo 0 L] =
      4 * ((∫⁻ h in Ioo (0 : ℝ) L, ENNReal.ofReal (h ^ (-s))) +
        ENNReal.ofReal L * (∫⁻ h in Ioi L, ENNReal.ofReal (h ^ (-(1 + s))))) := by
  let G (h : ℝ) := ENNReal.ofReal (h ^ (-(1 + s))) * ENNReal.ofReal (2 * min h L)
  have hLeft (h : ℝ) (hh : h ∈ Ioc 0 L) :
      G h = 2 * ENNReal.ofReal (h ^ (-s)) := by
    have hPower : h ^ (-(1 + s)) * h = h ^ (-s) := by
      calc
        _ = h ^ (-(1 + s)) * h ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = h ^ (-(1 + s) + 1) := (Real.rpow_add hh.1 _ _).symm
        _ = _ := by congr 1; ring
    calc
      _ = ENNReal.ofReal (h ^ (-(1 + s)) * (2 * h)) := by
        simp only [G, min_eq_left hh.2, ENNReal.ofReal_mul (Real.rpow_nonneg hh.1.le _)]
      _ = ENNReal.ofReal (2 * h ^ (-s)) := by rw [mul_left_comm, hPower]
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]; norm_num
  have hRight (h : ℝ) (hh : h ∈ Ioi L) :
      G h = (2 * ENNReal.ofReal L) * ENNReal.ofReal (h ^ (-(1 + s))) := by
    have hTwo : ENNReal.ofReal (2 * L) = 2 * ENNReal.ofReal L := by
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      norm_num
    simp only [G, min_eq_right (mem_Ioi.mp hh).le, hTwo]
    exact mul_comm _ _
  have hDisjoint : Disjoint (Ioc 0 L) (Ioi L) :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  have hMeasLeft : Measurable (fun h : ℝ => ENNReal.ofReal (h ^ (-s))) := by fun_prop
  have hMeasRight : Measurable (fun h : ℝ => ENNReal.ofReal (h ^ (-(1 + s)))) := by fun_prop
  rw [real_slobodeckij_seminorm_interval_eq_positive_shifts hL s]
  change 2 * (∫⁻ h in Ioi (0 : ℝ), G h) = _
  rw [← Ioc_union_Ioi_eq_Ioi hL.le, lintegral_union measurableSet_Ioi hDisjoint,
    setLIntegral_congr_fun measurableSet_Ioc hLeft, setLIntegral_congr_fun measurableSet_Ioi hRight,
    lintegral_const_mul 2 hMeasLeft, lintegral_const_mul (2 * ENNReal.ofReal L) hMeasRight,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := L))]
  ring

/-- The value of the actual double integral in the interval example.

Math Workspace anchor: h-0731f337c04b9e1f
-/
theorem real_slobodeckij_seminorm_interval {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hsOne : s < 1) :
    realSlobodeckijSeminorm s χ[Ioo 0 L] =
      ENNReal.ofReal (4 * L ^ (1 - s) / (s * (1 - s))) := by
  rw [real_slobodeckij_seminorm_indicator_eq_two_perimeter s measurableSet_Ioo,
    real_fractional_perimeter_interval hL hs hsOne]
  calc
    _ = ENNReal.ofReal ((2 : ℝ) * (2 * L ^ (1 - s) / (s * (1 - s)))) := by
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      norm_num
    _ = _ := by congr 1; ring

end MathLibrary.GeometricMeasureTheory
