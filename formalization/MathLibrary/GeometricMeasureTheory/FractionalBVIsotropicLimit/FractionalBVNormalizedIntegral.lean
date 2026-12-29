import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.FractionalWeightedBVLimit
import MathLibrary.GeometricMeasureTheory.FractionalEuclideanPolar.FractionalEuclideanPolar

/-! # The finite Bochner integral of the normalized radial kernel -/

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m]) 1

/-- Every positive directional difference quotient is bounded by the total
mass of the actual variation of the distributional gradient. -/
theorem bv_fractional_difference_quotient_le_gradient_mass {m : ℕ} {u : 𝔼[m] → ℝ}
    (hu : Integrable u) (D : VectorMeasure 𝔼[m] 𝔼[m]) (hFinite : D.variation univ ≠ ∞)
    (hDerivative : HasBVDistributionalGradient u D) (θ : 𝕊[m]) {r : ℝ} (hr : 0 < r) :
    fractionalDirectionalQuotient u θ r ≤ D.variation.real univ := by
  let μ := D.variation
  letI : IsFiniteMeasure μ := ⟨hFinite.lt_top⟩
  obtain ⟨G, _, hG, hDensity, hUnit⟩ := exists_euclidean_vector_measure_polar_density D hFinite
  let v : 𝔼[m] := θ.val
  let g (x : 𝔼[m]) := ⟪v, G x⟫_ℝ
  have hg : Integrable g μ := (innerSL ℝ v).integrable_comp hG
  have hProjection : bvDirectionalSignedMeasure D v = μ.withDensityᵥ g := by
    unfold bvDirectionalSignedMeasure
    rw [← hDensity]
    exact bv_mapRange_withDensity hG (innerSL ℝ v)
  have hVar : bvDirectionalVariation u v = ENNReal.ofReal (∫ x, |g x| ∂μ) := by
    apply bv_directional_variation_eq_of_signed_density_pairings hg
    intro φ hφ
    rw [hDerivative v φ hφ.1 hφ.2.1, hProjection]
  have hVarFinite : bvDirectionalVariation u v ≠ ∞ := by rw [hVar]; exact ENNReal.ofReal_ne_top
  have hDirectional := (bv_directional_translation_characterization hu θ hVarFinite).1 r hr
  rw [hVar, ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)] at hDirectional
  have hNorm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp θ.prop
  have hBound : ∀ᵐ x ∂μ, |g x| ≤ 1 := hUnit.mono fun x hx => by
    simpa only [g, hNorm, hx, one_mul] using abs_real_inner_le_norm v (G x)
  have hMass : (∫ x, |g x| ∂μ) ≤ μ.real univ := by
    simpa only [integral_const, smul_eq_mul, mul_one] using
      integral_mono_ae hg.abs (integrable_const (1 : ℝ)) hBound
  exact hDirectional.trans hMass

/-- Under the uniform small-scale difference-quotient bound, the normalized
radial integral is a finite Bochner integral and agrees with its nonnegative
Lebesgue integral. -/
theorem ofReal_fractional_unweighted_radial_integral {m : ℕ} {u : 𝔼[m] → ℝ}
    (hu : Integrable u) {s C : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hBound : ∀ θ r, r ∈ Ioo (0 : ℝ) 1 → fractionalDirectionalQuotient u θ r ≤ C) :
    ENNReal.ofReal (fractionalWeightedRadialIntegral u (fun _ => 1) (Ioi 0) s) =
      ∫⁻ θ : 𝕊[m], (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (fractionalDirectionRadialIntegrand u s θ r))
        ∂radialSphereArea m := by
  have hCover : Ioo (0 : ℝ) 1 ∪ Ici 1 = Ioi 0 := by
    ext r
    constructor
    · rintro (hr | hr)
      · exact hr.1
      · exact (show (0 : ℝ) < 1 by norm_num).trans_le (mem_Ici.mp hr)
    · intro hr
      by_cases h : r < 1
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr (le_of_not_gt h)
  have hDisjoint : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    disjoint_left.mpr fun _ hr hFar => hr.2.not_ge hFar
  have hSection (θ : 𝕊[m]) :
      IntegrableOn (fractionalDirectionRadialIntegrand u s θ) (Ioi 0) ∧
      0 ≤ fractionalDirectionRadialIntegral u (Ioi 0) s θ ∧
      fractionalDirectionRadialIntegral u (Ioi 0) s θ ≤ C + fractionalDirectionTailMajorant u s := by
    obtain ⟨hNearInt, hNearNonnegative, hNearBound⟩ :=
      fractional_direction_radial_near_control hu θ hs.2 (hBound θ)
    obtain ⟨hFarInt, hFarNonnegative, hFarBound⟩ := fractional_direction_radial_tail_control hu θ hs
    have hAdd : fractionalDirectionRadialIntegral u (Ioi 0) s θ =
        fractionalDirectionRadialIntegral u (Ioo 0 1) s θ +
          fractionalDirectionRadialIntegral u (Ici 1) s θ := by
      simp only [fractionalDirectionRadialIntegral]
      rw [← hCover, setIntegral_union hDisjoint measurableSet_Ici hNearInt hFarInt]
    refine ⟨hCover ▸ hNearInt.union hFarInt, ?_, ?_⟩
    · rw [hAdd]
      exact add_nonneg hNearNonnegative hFarNonnegative
    · rw [hAdd]
      exact add_le_add hNearBound hFarBound
  have hOuter : Integrable (fractionalDirectionRadialIntegral u (Ioi 0) s) (radialSphereArea m) :=
    (integrable_const (C + fractionalDirectionTailMajorant u s)).mono'
      (measurable_fractional_direction_radial_integral hu (Ioi 0) s).aestronglyMeasurable
      (Eventually.of_forall fun θ => by
        rw [Real.norm_of_nonneg (hSection θ).2.1]
        exact (hSection θ).2.2)
  change ENNReal.ofReal (∫ θ : 𝕊[m], 1 * fractionalDirectionRadialIntegral u (Ioi 0) s θ
    ∂radialSphereArea m) = _
  simp only [one_mul]
  rw [ofReal_integral_eq_lintegral_ofReal hOuter (Eventually.of_forall fun θ => (hSection θ).2.1)]
  refine lintegral_congr fun θ => ?_
  exact ofReal_integral_eq_lintegral_ofReal (hSection θ).1 <|
    ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
      mul_nonneg (sub_nonneg.mpr hs.2.le)
        (mul_nonneg (fractional_translation_l1_nonneg _ _) (Real.rpow_nonneg hr.le _))

/-- The normalized Euclidean Slobodeckij integral is finite under the
small-scale bound and agrees with the unweighted normalized radial integral. -/
theorem euclidean_fractional_seminorm_finite_and_scaled_eq_radial {m : ℕ} {u : 𝔼[m] → ℝ}
    (hu : Integrable u) {C s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hBound : ∀ θ r, r ∈ Ioo (0 : ℝ) 1 → fractionalDirectionalQuotient u θ r ≤ C) :
    euclideanSlobodeckijSeminorm m s u ≠ ∞ ∧
      (1 - s) * (euclideanSlobodeckijSeminorm m s u).toReal =
        fractionalWeightedRadialIntegral u (fun _ => 1) (Ioi 0) s := by
  let raw (θ : 𝕊[m]) (r : ℝ) :=
    ENNReal.ofReal (fractionalTranslationL1 u (r • (θ : 𝔼[m])) * r ^ (-1 - s))
  have hPower : Measurable (fun r : ℝ => r ^ (-1 - s)) :=
    measurable_of_continuousOn_compl_singleton 0 (continuousOn_id.rpow_const fun _ hr => Or.inl hr)
  have hJoint : Measurable (fun p : 𝕊[m] × ℝ => raw p.1 p.2) :=
    (((measurable_fractional_translation_l1 hu).comp
      (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst))).mul
      (hPower.comp measurable_snd)).ennreal_ofReal
  have hSection (θ : 𝕊[m]) : Measurable (raw θ) :=
    Measurable.of_uncurry_left (f := raw) (x := θ) hJoint
  have hOuter : Measurable fun θ : 𝕊[m] => ∫⁻ r in Ioi (0 : ℝ), raw θ r :=
    hJoint.lintegral_prod_right'
  have hPositive : 0 < 1 - s := sub_pos.mpr hs.2
  have hEquality : ENNReal.ofReal (fractionalWeightedRadialIntegral u (fun _ => 1) (Ioi 0) s) =
      ENNReal.ofReal (1 - s) * euclideanSlobodeckijSeminorm m s u := by
    rw [ofReal_fractional_unweighted_radial_integral hu hs hBound,
      euclidean_slobodeckij_seminorm_eq_spherical_l1 s hu]
    change _ = ENNReal.ofReal (1 - s) * ∫⁻ θ, (∫⁻ r in Ioi (0 : ℝ), raw θ r) ∂radialSphereArea m
    rw [← lintegral_const_mul _ hOuter]
    refine lintegral_congr fun θ => ?_
    rw [← lintegral_const_mul _ (hSection θ)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    exact ENNReal.ofReal_mul hPositive.le
  have hNonnegative : 0 ≤ fractionalWeightedRadialIntegral u (fun _ => 1) (Ioi 0) s := by
    refine integral_nonneg fun θ => ?_
    simp only [one_mul]
    exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
      mul_nonneg hPositive.le
        (mul_nonneg (fractional_translation_l1_nonneg _ _) (Real.rpow_nonneg hr.le _)))
  refine ⟨?_, ?_⟩
  · intro hInfinite
    rw [hInfinite, ENNReal.mul_top ((ENNReal.ofReal_ne_zero_iff).mpr hPositive)] at hEquality
    exact ENNReal.ofReal_ne_top hEquality
  · have hReal := congrArg ENNReal.toReal hEquality
    rw [ENNReal.toReal_ofReal hNonnegative, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hPositive.le] at hReal
    exact hReal.symm

end MathLibrary.GeometricMeasureTheory
