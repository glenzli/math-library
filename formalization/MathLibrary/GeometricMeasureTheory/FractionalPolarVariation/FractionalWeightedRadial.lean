import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.FractionalNearScale
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The direction-weighted radial limit under directional BV bounds -/

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

/-- Weight the angular integral against normalized Hausdorff surface area. -/
noncomputable def fractionalWeightedRadialIntegral {m : ℕ}
    (u : 𝔼[m + 1] → ℝ) (w : 𝕊[m] → ℝ) (A : Set ℝ) (s : ℝ) : ℝ :=
  ∫ θ, w θ * fractionalDirectionRadialIntegral u A s θ ∂radialSphereArea m

theorem fractional_weighted_radial_integral_eq {m : ℕ}
    (u : 𝔼[m + 1] → ℝ) (w : 𝕊[m] → ℝ) (A : Set ℝ) (s : ℝ) :
    fractionalWeightedRadialIntegral u w A s =
      (1 - s) * (∫ θ, w θ *
        (∫ r in A, fractionalTranslationL1 u (r • (θ : 𝔼[m + 1])) * r ^ (-1 - s)) ∂radialSphereArea m) := by
  calc
    _ = ∫ θ, (1 - s) * (w θ *
        (∫ r in A, fractionalTranslationL1 u (r • (θ : 𝔼[m + 1])) * r ^ (-1 - s))) ∂radialSphereArea m := by
      refine integral_congr_ae (Eventually.of_forall (fun θ => ?_))
      change w θ * fractionalDirectionRadialIntegral u A s θ = _
      simp only [fractionalDirectionRadialIntegral, fractionalDirectionRadialIntegrand, integral_const_mul]
      ring
    _ = _ := integral_const_mul _ _

/-- The direction-independent bound on the far-scale integral at radius one. -/
noncomputable def fractionalDirectionTailMajorant {m : ℕ} (u : 𝔼[m + 1] → ℝ) (s : ℝ) : ℝ :=
  (1 - s) * (2 * fractionalL1Norm u) / s

theorem fractional_direction_radial_tail_control {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) (θ : 𝕊[m]) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fractionalDirectionRadialIntegrand u s θ) (Ici 1) ∧
      0 ≤ fractionalDirectionRadialIntegral u (Ici 1) s θ ∧
      fractionalDirectionRadialIntegral u (Ici 1) s θ ≤ fractionalDirectionTailMajorant u s := by
  let K := (1 - s) * (2 * fractionalL1Norm u)
  have hS : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
  have hD : IntegrableOn (fun r : ℝ => K * r ^ (-1 - s)) (Ici 1) :=
    (fractional_tail_radial_integrable zero_lt_one hs.1).const_mul K
  have hNN (r : ℝ) (hr : r ∈ Ici (1 : ℝ)) : 0 ≤ fractionalDirectionRadialIntegrand u s θ r :=
    mul_nonneg hS (mul_nonneg (fractional_translation_l1_nonneg _ _) (Real.rpow_nonneg (zero_le_one.trans hr) _))
  have hBound (r : ℝ) (hr : r ∈ Ici (1 : ℝ)) :
      fractionalDirectionRadialIntegrand u s θ r ≤ K * r ^ (-1 - s) := by
    have hPow := Real.rpow_nonneg (zero_le_one.trans hr) (-1 - s)
    calc
      _ ≤ (1 - s) * ((2 * fractionalL1Norm u) * r ^ (-1 - s)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (fractional_translation_l1_le_two_norm hu _) hPow) hS
      _ = _ := by simp only [K, mul_assoc]
  have hMeas := measurable_fractional_direction_radial_section hu s θ
  have hInt : IntegrableOn (fractionalDirectionRadialIntegrand u s θ) (Ici 1) :=
    hD.mono' hMeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ici (fun r hr => by
        rw [Real.norm_of_nonneg (hNN r hr)]
        exact hBound r hr))
  refine ⟨hInt, integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ici hNN), ?_⟩
  calc
    _ ≤ ∫ r in Ici 1, K * r ^ (-1 - s) :=
      setIntegral_mono_on hInt hD measurableSet_Ici hBound
    _ = _ := by
      rw [integral_const_mul, fractional_tail_radial_integral zero_lt_one hs.1, Real.one_rpow,
        fractionalDirectionTailMajorant, div_eq_mul_inv, one_mul, ← div_eq_mul_inv]

private theorem norm_weighted_direction_apply_le {m : ℕ} (w f : 𝕊[m] → ℝ) {C : ℝ}
    (hBound : ∀ θ, 0 ≤ f θ ∧ f θ ≤ C) (θ : 𝕊[m]) :
    ‖w θ * f θ‖ ≤ ‖w θ‖ * C := by
  rw [norm_mul, Real.norm_of_nonneg (hBound θ).1]
  exact mul_le_mul_of_nonneg_left (hBound θ).2 (norm_nonneg _)

private theorem integrable_weighted_direction {m : ℕ} {w f : 𝕊[m] → ℝ} {C : ℝ}
    (hw : Integrable w (radialSphereArea m)) (hf : Measurable f)
    (hBound : ∀ θ, 0 ≤ f θ ∧ f θ ≤ C) :
    Integrable (fun θ => w θ * f θ) (radialSphereArea m) :=
  (hw.norm.mul_const C).mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall (norm_weighted_direction_apply_le w f hBound))

/-- The angular weight contributes its (L^1) norm to the distant-tail bound. -/
theorem norm_fractional_weighted_radial_tail_le {m : ℕ} {u : 𝔼[m + 1] → ℝ} {w : 𝕊[m] → ℝ}
    (hu : Integrable u) (hw : Integrable w (radialSphereArea m)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ‖fractionalWeightedRadialIntegral u w (Ici 1) s‖ ≤
      (∫ θ, ‖w θ‖ ∂radialSphereArea m) * fractionalDirectionTailMajorant u s := by
  have hControl θ := (fractional_direction_radial_tail_control hu θ hs).2
  have hInt := integrable_weighted_direction hw
    (measurable_fractional_direction_radial_integral hu (Ici 1) s) hControl
  calc
    _ ≤ ∫ θ, ‖w θ * fractionalDirectionRadialIntegral u (Ici 1) s θ‖ ∂radialSphereArea m :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ θ, ‖w θ‖ * fractionalDirectionTailMajorant u s ∂radialSphereArea m :=
      integral_mono hInt.norm (hw.norm.mul_const _) (norm_weighted_direction_apply_le _ _ hControl)
    _ = _ := integral_mul_const _ _

theorem tendsto_fractional_weighted_radial_tail {m : ℕ} {u : 𝔼[m + 1] → ℝ} {w : 𝕊[m] → ℝ}
    (hu : Integrable u) (hw : Integrable w (radialSphereArea m)) :
    Tendsto (fractionalWeightedRadialIntegral u w (Ici 1)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hConst : Continuous (fun s : ℝ => (1 - s) * (2 * fractionalL1Norm u)) :=
    (continuous_const.sub continuous_id).mul continuous_const
  have hC : ContinuousAt (fractionalDirectionTailMajorant u) (1 : ℝ) :=
    hConst.continuousAt.div continuousAt_id (by norm_num)
  have hTail : Tendsto (fractionalDirectionTailMajorant u) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [fractionalDirectionTailMajorant, sub_self, zero_mul, zero_div] using
      hC.tendsto.mono_left nhdsWithin_le_nhds
  have hMajorant : Tendsto (fun s => (∫ θ, ‖w θ‖ ∂radialSphereArea m) * fractionalDirectionTailMajorant u s)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by simpa only [mul_zero] using hTail.const_mul (∫ θ, ‖w θ‖ ∂radialSphereArea m)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajorant
    (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
  exact norm_fractional_weighted_radial_tail_le hu hw hs

theorem tendsto_fractional_weighted_radial_near {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    {w V : 𝕊[m] → ℝ} {C : ℝ} (hu : Integrable u) (hw : Integrable w (radialSphereArea m))
    (hBound : ∀ θ r, r ∈ Ioo (0 : ℝ) 1 → fractionalDirectionalQuotient u θ r ≤ C)
    (hLimit : ∀ θ, Tendsto (fractionalDirectionalQuotient u θ) (𝓝[>] (0 : ℝ)) (𝓝 (V θ))) :
    Tendsto (fractionalWeightedRadialIntegral u w (Ioo 0 1)) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ, w θ * V θ ∂radialSphereArea m)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun θ => ‖w θ‖ * C)
  · exact Eventually.of_forall (fun s => hw.aestronglyMeasurable.mul
      (measurable_fractional_direction_radial_integral hu (Ioo 0 1) s).aestronglyMeasurable)
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    exact Eventually.of_forall (norm_weighted_direction_apply_le _ _ (fun θ =>
      (fractional_direction_radial_near_control hu θ hs.2 (hBound θ)).2))
  · exact hw.norm.mul_const C
  · exact Eventually.of_forall (fun θ =>
      (tendsto_fractional_direction_radial_near hu θ (hBound θ) (hLimit θ)).const_mul (w θ))

/-- Uniform directional variation control and the actual directional
difference-quotient limit imply the full direction-weighted radial limit. -/
theorem tendsto_fractional_weighted_radial {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    {w V : 𝕊[m] → ℝ} {C : ℝ} (hu : Integrable u) (hw : Integrable w (radialSphereArea m))
    (hBound : ∀ θ r, r ∈ Ioo (0 : ℝ) 1 → fractionalDirectionalQuotient u θ r ≤ C)
    (hLimit : ∀ θ, Tendsto (fractionalDirectionalQuotient u θ) (𝓝[>] (0 : ℝ)) (𝓝 (V θ))) :
    Tendsto (fractionalWeightedRadialIntegral u w (Ioi 0)) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ, w θ * V θ ∂radialSphereArea m)) := by
  have ht := (tendsto_fractional_weighted_radial_near hu hw hBound hLimit).add
    (tendsto_fractional_weighted_radial_tail hu hw)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
  have hNear θ := fractional_direction_radial_near_control hu θ hs.2 (hBound θ)
  have hFar θ := fractional_direction_radial_tail_control hu θ hs
  have hCover : Ioo (0 : ℝ) 1 ∪ Ici 1 = Ioi 0 := by
    ext r
    constructor
    · rintro (h | h)
      · exact h.1
      · exact (zero_lt_one' ℝ).trans_le h
    · intro h
      rcases lt_or_ge r 1 with hr | hr
      · exact Or.inl ⟨h, hr⟩
      · exact Or.inr hr
  have hDisjoint : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => h₁.2.not_ge h₂)
  have hNearInt := integrable_weighted_direction hw
    (measurable_fractional_direction_radial_integral hu (Ioo 0 1) s) (fun θ => (hNear θ).2)
  have hFarInt := integrable_weighted_direction hw
    (measurable_fractional_direction_radial_integral hu (Ici 1) s) (fun θ => (hFar θ).2)
  unfold fractionalWeightedRadialIntegral
  rw [← integral_add hNearInt hFarInt]
  refine integral_congr_ae (Eventually.of_forall (fun θ => ?_))
  change w θ * fractionalDirectionRadialIntegral u (Ioo 0 1) s θ +
    w θ * fractionalDirectionRadialIntegral u (Ici 1) s θ =
      w θ * fractionalDirectionRadialIntegral u (Ioi 0) s θ
  rw [← mul_add]
  have hSplit : fractionalDirectionRadialIntegral u (Ioo 0 1) s θ +
      fractionalDirectionRadialIntegral u (Ici 1) s θ =
        fractionalDirectionRadialIntegral u (Ioi 0) s θ := by
    unfold fractionalDirectionRadialIntegral
    rw [← hCover, setIntegral_union hDisjoint measurableSet_Ici (hNear θ).1 (hFar θ).1]
  rw [hSplit]

end MathLibrary.GeometricMeasureTheory
