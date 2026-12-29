import MathLibrary.GeometricMeasureTheory.FractionalCutoffTail.FractionalTranslationL1
import MathLibrary.GeometricMeasureTheory.FractionalCutoffTail.FractionalRadialScale
import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialSphereArea

/-! # Fixed cutoffs do not change the normalized fractional limit -/

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

/-- The nonnegative angular-radial integrand of the translation formula. -/
noncomputable def fractionalRadialKernel {m : ℕ}
    (u : 𝔼[m + 1] → ℝ) (s : ℝ) (θ : 𝕊[m]) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (fractionalTranslationL1 u (r • (θ : 𝔼[m + 1])) * r ^ (-1 - s))

theorem fractional_radial_kernel_eq_div {m : ℕ}
    (u : 𝔼[m + 1] → ℝ) (s : ℝ) (θ : 𝕊[m]) {r : ℝ} (hr : 0 < r) :
    fractionalRadialKernel u s θ r =
      ENNReal.ofReal (fractionalTranslationL1 u (r • (θ : 𝔼[m + 1])) / r ^ (1 + s)) := by
  rw [fractionalRadialKernel, show (-1 - s : ℝ) = -(1 + s) by ring,
    Real.rpow_neg hr.le, div_eq_mul_inv]

theorem fractional_radial_kernel_eq_difference_quotient {m : ℕ}
    (u : 𝔼[m + 1] → ℝ) (s : ℝ) (θ : 𝕊[m]) {r : ℝ} (hr : 0 < r) :
    fractionalRadialKernel u s θ r =
      ENNReal.ofReal ((fractionalTranslationL1 u (r • (θ : 𝔼[m + 1])) / r) * r ^ (-s)) := by
  rw [fractionalRadialKernel, show (-1 - s : ℝ) = -1 + (-s) by ring,
    Real.rpow_add hr, Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]

/-- The unbounded fractional translation integral, normalized by `1-s`,
on the specified radial scales with normalized Hausdorff surface measure. -/
noncomputable def fractionalNormalizedRadialIntegral {m : ℕ}
    (u : 𝔼[m + 1] → ℝ) (A : Set ℝ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - s) * (∫⁻ θ, (∫⁻ r in A, fractionalRadialKernel u s θ r) ∂radialSphereArea m)

/-- A finite bound for the normalized contribution of all radii at least `R`. -/
noncomputable def fractionalTailMajorant {m : ℕ} (u : 𝔼[m + 1] → ℝ) (R s : ℝ) : ℝ :=
  2 * (radialSphereArea m).real univ * fractionalL1Norm u * (1 - s) * R ^ (-s) / s

private theorem measurable_fractional_radial_kernel {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) (s : ℝ) :
    Measurable (fun p : 𝕊[m] × ℝ => fractionalRadialKernel u s p.1 p.2) := by
  have hPow : Measurable (fun r : ℝ => r ^ (-1 - s)) :=
    measurable_of_continuousOn_compl_singleton 0
      (continuousOn_id.rpow_const (fun _ hr => Or.inl hr))
  have hShift : Measurable (fun p : 𝕊[m] × ℝ => p.2 • (p.1 : 𝔼[m + 1])) :=
    measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)
  exact (((measurable_fractional_translation_l1 hu).comp hShift).mul
    (hPow.comp measurable_snd)).ennreal_ofReal

/-- A fixed positive radius leaves a tail of size at most
`2 |S| ‖u‖₁ (1-s) R^(-s) / s`.

Math Workspace anchor: h-c19e201b2d25b084
Math Workspace anchor: h-12caea6f48a3315a
-/
theorem fractional_normalized_radial_tail_le {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) {R s : ℝ} (hR : 0 < R) (hs : s ∈ Ioo (0 : ℝ) 1) :
    fractionalNormalizedRadialIntegral u (Ici R) s ≤ ENNReal.ofReal (fractionalTailMajorant u R s) := by
  let K : ℝ := 2 * fractionalL1Norm u
  let μ := radialSphereArea m
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (fractional_l1_norm_nonneg u)
  have hInt : IntegrableOn (fun r : ℝ => K * r ^ (-1 - s)) (Ici R) :=
    (fractional_tail_radial_integrable hR hs.1).const_mul K
  have hNN : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ici R)] (fun r => K * r ^ (-1 - s)) :=
    ae_restrict_of_forall_mem measurableSet_Ici
      (fun _ hr => mul_nonneg hK (Real.rpow_nonneg (hR.le.trans hr) _))
  have hExact : (∫⁻ r in Ici R, ENNReal.ofReal (K * r ^ (-1 - s))) =
      ENNReal.ofReal (K * (R ^ (-s) / s)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hNN, integral_const_mul,
      fractional_tail_radial_integral hR hs.1]
  have hInner (θ : 𝕊[m]) : (∫⁻ r in Ici R, fractionalRadialKernel u s θ r) ≤
      ENNReal.ofReal (K * (R ^ (-s) / s)) := by
    rw [← hExact]
    apply lintegral_mono_ae
    refine ae_restrict_of_forall_mem measurableSet_Ici (fun r hr => ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (fractional_translation_l1_le_two_norm hu (r • (θ : 𝔼[m + 1])))
      (Real.rpow_nonneg (hR.le.trans hr) _))
  have hAngular :
      (∫⁻ θ, (∫⁻ r in Ici R, fractionalRadialKernel u s θ r) ∂μ) ≤
        ENNReal.ofReal (K * (R ^ (-s) / s)) * μ univ :=
    (lintegral_mono hInner).trans_eq (lintegral_const _)
  have hIntegralNN : 0 ≤ K * (R ^ (-s) / s) :=
    mul_nonneg hK (div_nonneg (Real.rpow_nonneg hR.le _) hs.1.le)
  calc
    _ ≤ ENNReal.ofReal (1 - s) * (ENNReal.ofReal (K * (R ^ (-s) / s)) * μ univ) :=
      mul_le_mul_right hAngular _
    _ = _ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ),
        ← ENNReal.ofReal_mul hIntegralNN, ← ENNReal.ofReal_mul (sub_nonneg.mpr hs.2.le)]
      apply congrArg ENNReal.ofReal
      dsimp [K, μ, fractionalTailMajorant, Measure.real]
      ring

theorem fractional_normalized_radial_tail_lt_top {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) {R s : ℝ} (hR : 0 < R) (hs : s ∈ Ioo (0 : ℝ) 1) :
    fractionalNormalizedRadialIntegral u (Ici R) s < ∞ :=
  (fractional_normalized_radial_tail_le hu hR hs).trans_lt ENNReal.ofReal_lt_top

theorem fractional_normalized_radial_tail_toReal_le {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) {R s : ℝ} (hR : 0 < R) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (fractionalNormalizedRadialIntegral u (Ici R) s).toReal ≤ fractionalTailMajorant u R s := by
  apply ENNReal.toReal_le_of_le_ofReal ?_ (fractional_normalized_radial_tail_le hu hR hs)
  rw [fractionalTailMajorant]
  exact div_nonneg
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (fractional_l1_norm_nonneg u))
        (sub_nonneg.mpr hs.2.le))
      (Real.rpow_nonneg hR.le _))
    hs.1.le

theorem tendsto_fractional_tail_majorant_zero {m : ℕ} (u : 𝔼[m + 1] → ℝ)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fractionalTailMajorant u R) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
  let C := 2 * (radialSphereArea m).real univ * fractionalL1Norm u
  have hPow : Continuous (fun s : ℝ => R ^ (-s)) :=
    (Real.continuous_const_rpow hR.ne').comp continuous_neg
  have hFirst : Continuous (fun s : ℝ => C * (1 - s)) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  have hc : ContinuousAt (fractionalTailMajorant u R) 1 :=
    (hFirst.mul hPow).continuousAt.div continuousAt_id (by norm_num)
  simpa only [fractionalTailMajorant, sub_self, mul_zero, zero_mul, zero_div] using
    hc.tendsto.mono_left nhdsWithin_le_nhds

theorem tendsto_fractional_normalized_radial_tail_zero {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) {R : ℝ} (hR : 0 < R) :
    Tendsto (fractionalNormalizedRadialIntegral u (Ici R)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
  have hMajorant :
      Tendsto (fun s => ENNReal.ofReal (fractionalTailMajorant u R s)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (tendsto_fractional_tail_majorant_zero u hR)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajorant ?_ ?_
  · exact Eventually.of_forall (fun _ => zero_le _)
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    exact fractional_normalized_radial_tail_le hu hR hs

theorem tendsto_fractional_normalized_radial_tail_toReal_zero {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun s => (fractionalNormalizedRadialIntegral u (Ici R) s).toReal)
      (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
  simpa only [ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_fractional_normalized_radial_tail_zero hu hR)

theorem fractional_normalized_radial_split {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    fractionalNormalizedRadialIntegral u (Ioi 0) s =
      fractionalNormalizedRadialIntegral u (Ioo 0 R) s +
        fractionalNormalizedRadialIntegral u (Ici R) s := by
  have hCover : Ioo 0 R ∪ Ici R = Ioi 0 := by
    ext r
    constructor
    · intro h
      rcases h with h | h
      · exact h.1
      · exact hR.trans_le h
    · intro h
      rcases lt_or_ge r R with hr | hr
      · exact Or.inl ⟨h, hr⟩
      · exact Or.inr hr
  have hDisjoint : Disjoint (Ioo 0 R) (Ici R) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => h₁.2.not_ge h₂)
  have hMeas : Measurable (fun θ : 𝕊[m] => ∫⁻ r in Ioo 0 R, fractionalRadialKernel u s θ r) :=
    (measurable_fractional_radial_kernel hu s).lintegral_prod_right' (ν := volume.restrict (Ioo 0 R))
  unfold fractionalNormalizedRadialIntegral
  rw [← hCover]
  simp_rw [lintegral_union measurableSet_Ici hDisjoint]
  rw [lintegral_add_left hMeas, mul_add]

theorem fractional_normalized_radial_full_tendsto_iff {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) {R : ℝ} (hR : 0 < R) {L : ℝ≥0∞} :
    Tendsto (fractionalNormalizedRadialIntegral u (Ioi 0)) (𝓝[<] (1 : ℝ)) (𝓝 L) ↔
      Tendsto (fractionalNormalizedRadialIntegral u (Ioo 0 R)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  have hTail := tendsto_fractional_normalized_radial_tail_zero hu hR
  constructor
  · intro hFull
    have hLower : Tendsto (fun s => fractionalNormalizedRadialIntegral u (Ioi 0) s -
        fractionalNormalizedRadialIntegral u (Ici R) s) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
      simpa only [tsub_zero] using ENNReal.Tendsto.sub hFull hTail (Or.inr ENNReal.zero_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLower hFull ?_ ?_
    · intro s
      exact tsub_le_iff_right.mpr (fractional_normalized_radial_split hu hR s).le
    · intro s
      rw [fractional_normalized_radial_split hu hR s]
      exact le_add_of_nonneg_right (zero_le _)
  · intro hNear
    have ht := hNear.add hTail
    rw [add_zero] at ht
    exact ht.congr' (Eventually.of_forall (fun s => (fractional_normalized_radial_split hu hR s).symm))

/-- Changing the cutoff from one to any positive radius preserves the limit.
The statement also retains the possibility of an infinite integral.

Math Workspace anchor: h-c19e201b2d25b084
Math Workspace anchor: h-12caea6f48a3315a
-/
theorem fractional_normalized_radial_cutoff_tendsto_iff {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) {R : ℝ} (hR : 0 < R) {L : ℝ≥0∞} :
    Tendsto (fractionalNormalizedRadialIntegral u (Ioo 0 R)) (𝓝[<] (1 : ℝ)) (𝓝 L) ↔
      Tendsto (fractionalNormalizedRadialIntegral u (Ioo 0 1)) (𝓝[<] (1 : ℝ)) (𝓝 L) :=
  (fractional_normalized_radial_full_tendsto_iff hu hR).symm.trans
    (fractional_normalized_radial_full_tendsto_iff hu zero_lt_one)

end MathLibrary.GeometricMeasureTheory
