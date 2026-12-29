import MathLibrary.GeometricMeasureTheory.Riesz.RieszEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- Lebesgue length restricted to the actual closed unit interval.

Math Workspace anchor: h-16a43c100b4417f7
-/
noncomputable def unitIntervalLebesgue : Measure ℝ :=
  volume.restrict (Icc 0 1)

instance instIsProbabilityMeasureUnitIntervalLebesgue :
    IsProbabilityMeasure unitIntervalLebesgue where
  measure_univ := by
    rw [unitIntervalLebesgue, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

private theorem real_atomless_prod_diagonal_eq_zero (μ : Measure ℝ)
    [SFinite μ] [NoAtoms μ] :
    (μ.prod μ) (diagonal ℝ) = 0 := by
  rw [Measure.prod_apply measurableSet_diagonal]
  have hf (x : ℝ) : Prod.mk x ⁻¹' diagonal ℝ = {x} := by
    ext y
    simp [diagonal, eq_comm]
  simp [hf]

/-- The diagonal is null for the unrestricted planar product of Lebesgue lengths
and for the product of the two unit interval restrictions.

Math Workspace anchor: h-c7e84fa4045939fb
-/
theorem unitIntervalRiesz_diagonal_eq_zero :
    ((volume : Measure ℝ).prod volume) (diagonal ℝ) = 0 ∧
    (unitIntervalLebesgue.prod unitIntervalLebesgue) (diagonal ℝ) = 0 := by
  exact ⟨real_atomless_prod_diagonal_eq_zero volume,
    real_atomless_prod_diagonal_eq_zero (volume.restrict (Icc 0 1))⟩

private def lowerTriangle : Set (ℝ × ℝ) := {z | z.2 < z.1}

private def upperTriangle : Set (ℝ × ℝ) := {z | z.1 < z.2}

private theorem measurableSet_lowerTriangle : MeasurableSet lowerTriangle :=
  measurableSet_lt measurable_snd measurable_fst

private theorem measurableSet_upperTriangle : MeasurableSet upperTriangle :=
  measurableSet_lt measurable_fst measurable_snd

private theorem lower_union_upper : lowerTriangle ∪ upperTriangle = (diagonal ℝ)ᶜ := by
  ext z
  change (z.2 < z.1 ∨ z.1 < z.2) ↔ z.1 ≠ z.2
  simpa only [or_comm] using (ne_iff_lt_or_gt (a := z.1) (b := z.2)).symm

private theorem disjoint_lower_upper : Disjoint lowerTriangle upperTriangle := by
  refine Set.disjoint_left.mpr (fun z hlow hupp => ?_)
  exact (not_lt_of_ge (show z.1 < z.2 from hupp).le) (show z.2 < z.1 from hlow)

private theorem lintegral_pair_slices {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (t : ℝ) :
    (∫⁻ z in s, rieszKernel t z.1 z.2 ∂unitIntervalLebesgue.prod unitIntervalLebesgue) =
    ∫⁻ x : ℝ, ∫⁻ y in Prod.mk x ⁻¹' s, rieszKernel t x y ∂unitIntervalLebesgue
      ∂unitIntervalLebesgue := by
  rw [← lintegral_indicator hs]
  rw [lintegral_prod _ ((measurable_rieszKernel (X := ℝ) t).indicator hs).aemeasurable]
  apply lintegral_congr
  intro x
  rw [← lintegral_indicator (hs.preimage (by fun_prop : Measurable (Prod.mk x)))]
  apply lintegral_congr
  intro y
  by_cases h : (x, y) ∈ s
  · have hm : y ∈ Prod.mk x ⁻¹' s := h
    simp [h, hm]
  · have hm : y ∉ Prod.mk x ⁻¹' s := h
    simp [h, hm]

private theorem unitIntervalLebesgue_restrict_Iio {x : ℝ} (hx : x ≤ 1) :
    unitIntervalLebesgue.restrict (Iio x) = volume.restrict (Ico 0 x) := by
  rw [unitIntervalLebesgue, Measure.restrict_restrict measurableSet_Iio]
  congr 1
  ext y
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hx⟩⟩

private theorem lintegral_lowerTriangle (t : ℝ) :
    (∫⁻ z in lowerTriangle, rieszKernel t z.1 z.2 ∂unitIntervalLebesgue.prod unitIntervalLebesgue) =
    ∫⁻ x in Icc (0 : ℝ) 1, ∫⁻ y in Ico 0 x, rieszKernel t x y := by
  rw [lintegral_pair_slices measurableSet_lowerTriangle]
  change (∫⁻ x in Icc (0 : ℝ) 1, ∫⁻ y in Iio x, rieszKernel t x y ∂unitIntervalLebesgue) = _
  exact setLIntegral_congr_fun measurableSet_Icc
    (fun _ hx => by rw [unitIntervalLebesgue_restrict_Iio hx.2])

/-- Tonelli and exchange of the two coordinates reduce energy to twice the integral
over the actual half-triangle `0 ≤ y < x ≤ 1`.

Math Workspace anchor: h-c7e84fa4045939fb
-/
theorem unitIntervalRiesz_eq_two_mul_lower (t : ℝ) :
    rieszEnergy unitIntervalLebesgue t =
      2 * (∫⁻ x in Icc (0 : ℝ) 1, ∫⁻ y in Ico 0 x, rieszKernel t x y) := by
  let μ := unitIntervalLebesgue
  let f : ℝ × ℝ → ℝ≥0∞ := fun z => rieszKernel t z.1 z.2
  have hdiag : (μ.prod μ).restrict (diagonal ℝ) = 0 :=
    Measure.restrict_eq_zero.mpr unitIntervalRiesz_diagonal_eq_zero.2
  have hswap : Prod.swap ⁻¹' upperTriangle = lowerTriangle := rfl
  have hsame : (∫⁻ z in lowerTriangle, f z ∂μ.prod μ) =
      ∫⁻ z in upperTriangle, f z ∂μ.prod μ := by
    have hs := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).setLIntegral_comp_preimage
      measurableSet_upperTriangle (measurable_rieszKernel (X := ℝ) t)
    change (∫⁻ z in Prod.swap ⁻¹' upperTriangle, f z.swap ∂μ.prod μ) = _ at hs
    rw [hswap] at hs
    refine (lintegral_congr (fun z => ?_)).trans hs
    exact congrArg (fun r : ℝ≥0∞ => r ^ (-t)) (edist_comm z.1 z.2)
  change rieszEnergy μ t = _
  rw [rieszEnergy_eq_lintegral_prod]
  change (∫⁻ z, f z ∂μ.prod μ) = _
  rw [← lintegral_add_compl f measurableSet_diagonal, hdiag, lintegral_zero_measure, zero_add,
    ← lower_union_upper, lintegral_union measurableSet_upperTriangle disjoint_lower_upper, ← hsame,
    ← two_mul]
  rw [lintegral_lowerTriangle]

private theorem lintegral_real_rpow_Ioc {a s : ℝ} (ha : 0 ≤ a) (hs : -1 < s) :
    ∫⁻ u in Ioc (0 : ℝ) a, ENNReal.ofReal (u ^ s) = ENNReal.ofReal (a ^ (s + 1) / (s + 1)) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
    (intervalIntegral.intervalIntegrable_rpow' hs (a := (0 : ℝ)) (b := a))
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) a)] (fun u : ℝ => u ^ s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact Real.rpow_nonneg hu.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le ha,
    integral_rpow (Or.inl hs)]
  rw [Real.zero_rpow (by linarith : s + 1 ≠ 0), sub_zero]

private theorem lintegral_real_rpow_Ioc_eq_top {a s : ℝ} (ha : 0 < a) (hs : s ≤ -1) :
    ∫⁻ u in Ioc (0 : ℝ) a, ENNReal.ofReal (u ^ s) = ∞ := by
  by_contra hn
  have hnneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) a)] (fun u : ℝ => u ^ s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact Real.rpow_nonneg hu.1.le _
  have hcont : ContinuousOn (fun u : ℝ => u ^ s) (Ioc (0 : ℝ) a) :=
    continuousOn_id.rpow_const (fun _ hu => Or.inl hu.1.ne')
  have hi : IntegrableOn (fun u : ℝ => u ^ s) (Ioc (0 : ℝ) a) :=
    ⟨hcont.aestronglyMeasurable measurableSet_Ioc,
      (hasFiniteIntegral_iff_ofReal hnneg).mpr (lt_top_iff_ne_top.mpr hn)⟩
  have hopen : IntegrableOn (fun u : ℝ => u ^ s) (Ioo (0 : ℝ) a) :=
    hi.mono_set Ioo_subset_Ioc_self
  exact (not_lt_of_ge hs) ((intervalIntegral.integrableOn_Ioo_rpow_iff ha).mp hopen)

private theorem riesz_slice_eq_real_rpow (t x b : ℝ) :
    ∫⁻ y in Ico (x - b) x, rieszKernel t x y =
      ∫⁻ u in Ioc (0 : ℝ) b, ENNReal.ofReal (u ^ (-t)) := by
  let p : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal u ^ (-t)
  have hpre : (fun y : ℝ => x - y) ⁻¹' Ioc (0 : ℝ) b = Ico (x - b) x := by
    ext y
    change (0 < x - y ∧ x - y ≤ b) ↔ (x - b ≤ y ∧ y < x)
    constructor
    · rintro ⟨hp, hq⟩
      constructor <;> linarith
    · rintro ⟨hp, hq⟩
      constructor <;> linarith
  have hp : Measurable p :=
    (ENNReal.continuous_rpow_const (y := -t)).measurable.comp ENNReal.measurable_ofReal
  have hsub := ((volume : Measure ℝ).measurePreserving_sub_left x).setLIntegral_comp_preimage
    measurableSet_Ioc hp (s := Ioc (0 : ℝ) b)
  rw [hpre] at hsub
  calc
    (∫⁻ y in Ico (x - b) x, rieszKernel t x y) = ∫⁻ y in Ico (x - b) x, p (x - y) := by
      apply setLIntegral_congr_fun measurableSet_Ico
      intro y hy
      have hpos : 0 < x - y := sub_pos.mpr hy.2
      rw [rieszKernel, edist_dist, Real.dist_eq, abs_of_pos hpos]
    _ = ∫⁻ u in Ioc (0 : ℝ) b, p u := hsub
    _ = ∫⁻ u in Ioc (0 : ℝ) b, ENNReal.ofReal (u ^ (-t)) :=
      setLIntegral_congr_fun measurableSet_Ioc (fun _ hu => ENNReal.ofReal_rpow_of_pos hu.1)

/-- The inner integral on the lower triangle has the stated finite power antiderivative.

Math Workspace anchor: h-c7e84fa4045939fb
-/
theorem unitIntervalRiesz_lowerSlice_eq_of_lt_one {t x : ℝ} (ht : t < 1) (hx : 0 ≤ x) :
    ∫⁻ y in Ico (0 : ℝ) x, rieszKernel t x y =
      ENNReal.ofReal (x ^ (1 - t) / (1 - t)) := by
  calc
    _ = ∫⁻ u in Ioc (0 : ℝ) x, ENNReal.ofReal (u ^ (-t)) := by
      simpa only [sub_self] using riesz_slice_eq_real_rpow t x x
    _ = _ := by
      have h := lintegral_real_rpow_Ioc hx (show -1 < -t by linarith)
      rwa [show -t + 1 = 1 - t by ring] at h

/-- At and above the critical exponent the inner integral diverges for every positive `x`.

Math Workspace anchor: h-c7e84fa4045939fb
-/
theorem unitIntervalRiesz_lowerSlice_eq_top {t x : ℝ} (ht : 1 ≤ t) (hx : 0 < x) :
    ∫⁻ y in Ico (0 : ℝ) x, rieszKernel t x y = ∞ := by
  calc
    _ = ∫⁻ u in Ioc (0 : ℝ) x, ENNReal.ofReal (u ^ (-t)) := by
      simpa only [sub_self] using riesz_slice_eq_real_rpow t x x
    _ = ∞ := lintegral_real_rpow_Ioc_eq_top hx (by linarith)

/-- The energy of Lebesgue length on the unit interval for `0 < t < 1`.

Math Workspace anchor: h-16a43c100b4417f7
-/
theorem unitIntervalRiesz_eq_of_pos_lt_one {t : ℝ} (_ht : 0 < t) (ht₁ : t < 1) :
    rieszEnergy unitIntervalLebesgue t = ENNReal.ofReal (2 / ((1 - t) * (2 - t))) := by
  have hd : 0 < 1 - t := by linarith
  have hinner :
      (∫⁻ x in Icc (0 : ℝ) 1, ∫⁻ y in Ico 0 x, rieszKernel t x y) =
      ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (x ^ (1 - t) / (1 - t)) :=
    setLIntegral_congr_fun measurableSet_Icc (fun _ hx => unitIntervalRiesz_lowerSlice_eq_of_lt_one ht₁ hx.1)
  have hout :
      (∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ (1 - t))) = ENNReal.ofReal ((2 - t)⁻¹) := by
    have h := lintegral_real_rpow_Ioc (by norm_num : (0 : ℝ) ≤ 1) (show -1 < 1 - t by linarith)
    rwa [show 1 - t + 1 = 2 - t by ring, Real.one_rpow, one_div] at h
  have hfactor (x : ℝ) :
      ENNReal.ofReal (x ^ (1 - t) / (1 - t)) =
        ENNReal.ofReal ((1 - t)⁻¹) * ENNReal.ofReal (x ^ (1 - t)) := by
    rw [div_eq_mul_inv, mul_comm (x ^ (1 - t)), ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
  rw [unitIntervalRiesz_eq_two_mul_lower, hinner, ← restrict_Ioc_eq_restrict_Icc]
  simp_rw [hfactor]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hout, ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  rw [htwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  field_simp

/-- The divergence threshold includes the endpoint `t = 1`.

Math Workspace anchor: h-16a43c100b4417f7
-/
theorem unitIntervalRiesz_eq_top_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    rieszEnergy unitIntervalLebesgue t = ∞ := by
  rw [unitIntervalRiesz_eq_two_mul_lower, ← restrict_Ioc_eq_restrict_Icc]
  have h : (∫⁻ x in Ioc (0 : ℝ) 1, ∫⁻ y in Ico 0 x, rieszKernel t x y) =
      ∫⁻ _ in Ioc (0 : ℝ) 1, (∞ : ℝ≥0∞) :=
    setLIntegral_congr_fun measurableSet_Ioc (fun _ hx => unitIntervalRiesz_lowerSlice_eq_top ht hx.1)
  rw [h, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
    mul_one, ENNReal.mul_top (by norm_num)]

/-- At or above the threshold every strip of pairs `0 < x - y < ε` has infinite energy.

Math Workspace anchor: h-c7e84fa4045939fb
-/
theorem unitIntervalRiesz_strip_eq_top {t ε : ℝ} (ht : 1 ≤ t) (hε : 0 < ε) :
    ∫⁻ z : ℝ × ℝ in {z | 0 < z.1 - z.2 ∧ z.1 - z.2 < ε}, rieszKernel t z.1 z.2
      ∂unitIntervalLebesgue.prod unitIntervalLebesgue = ∞ := by
  let s : Set (ℝ × ℝ) := {z | 0 < z.1 - z.2 ∧ z.1 - z.2 < ε}
  have hdiff : Measurable (fun z : ℝ × ℝ => z.1 - z.2) := measurable_fst.sub measurable_snd
  have hsm : MeasurableSet s :=
    (measurableSet_lt measurable_const hdiff).inter (measurableSet_lt hdiff measurable_const)
  change (∫⁻ z in s, rieszKernel t z.1 z.2 ∂unitIntervalLebesgue.prod unitIntervalLebesgue) = ∞
  rw [lintegral_pair_slices hsm]
  change (∫⁻ x in Icc (0 : ℝ) 1, ∫⁻ y in Prod.mk x ⁻¹' s, rieszKernel t x y
    ∂unitIntervalLebesgue) = ∞
  rw [← restrict_Ioc_eq_restrict_Icc]
  calc
    _ = ∫⁻ _ in Ioc (0 : ℝ) 1, (∞ : ℝ≥0∞) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro x hx
      let b := min x (ε / 2)
      have hb : 0 < b := lt_min hx.1 (by linarith)
      have hbx : b ≤ x := min_le_left _ _
      have hbε : b < ε := (min_le_right _ _).trans_lt (by linarith)
      have hsub : Ico (x - b) x ⊆ Prod.mk x ⁻¹' s := by
        intro y hy
        change 0 < x - y ∧ x - y < ε
        exact ⟨sub_pos.mpr hy.2, (sub_le_comm.mp hy.1).trans_lt hbε⟩
      have hsupport : Ico (x - b) x ⊆ Icc (0 : ℝ) 1 := by
        intro y hy
        exact ⟨(sub_nonneg.mpr hbx).trans hy.1, hy.2.le.trans hx.2⟩
      apply top_unique
      calc
        ∞ = ∫⁻ y in Ico (x - b) x, rieszKernel t x y := by
          rw [riesz_slice_eq_real_rpow, lintegral_real_rpow_Ioc_eq_top hb (by linarith)]
        _ = ∫⁻ y in Ico (x - b) x, rieszKernel t x y ∂unitIntervalLebesgue := by
          rw [unitIntervalLebesgue, Measure.restrict_restrict_of_subset hsupport]
        _ ≤ _ := lintegral_mono_set hsub
    _ = ∞ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
        mul_one]

end MathLibrary.GeometricMeasureTheory
