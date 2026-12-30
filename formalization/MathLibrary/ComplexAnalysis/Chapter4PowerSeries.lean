import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Centered power series and their Cauchy coefficients -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Real Set
open scoped ENNReal NNReal Topology

/-- The first `N` terms of the scalar power series centered at `a`. -/
noncomputable def powerSeriesPartialSum (a : ℂ) (c : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, c n * (z - a) ^ n

/-- A centered scalar power series represents `f` on the open disk if its ordinary partial sums
converge to `f` at every point. An infinite radius gives the entire plane. -/
def CenteredPowerSeriesOn (f : ℂ → ℂ) (a : ℂ) (R : ℝ≥0∞) (c : ℕ → ℂ) : Prop :=
  ∀ z ∈ eball a R, Tendsto (fun N => powerSeriesPartialSum a c N z) atTop (𝓝 (f z))

theorem powerSeriesTerm_tendsto_zero {a z L : ℂ} {c : ℕ → ℂ}
    (h : Tendsto (fun N => powerSeriesPartialSum a c N z) atTop (𝓝 L)) :
    Tendsto (fun n => c n * (z - a) ^ n) atTop (𝓝 0) := by
  simpa only [Function.comp_def, powerSeriesPartialSum, Finset.sum_range_succ, add_sub_cancel_left,
    sub_self] using (h.comp (tendsto_add_atTop_nat 1)).sub h

private theorem partialSum_ofScalars (a : ℂ) (c : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    (FormalMultilinearSeries.ofScalars ℂ c).partialSum N (z - a) = powerSeriesPartialSum a c N z := by
  simp [FormalMultilinearSeries.partialSum, powerSeriesPartialSum, smul_eq_mul, mul_comm]

theorem centeredPowerSeriesOn_iff {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0∞} {c : ℕ → ℂ} (hR : 0 < R) :
    CenteredPowerSeriesOn f a R c ↔
      HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) a R := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  constructor
  · intro hc
    have hrad : R ≤ p.radius := by
      by_contra! hn
      obtain ⟨t, hpt, htR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hn
      have hz : a + ((t : ℝ) : ℂ) ∈ eball a R := by
        rw [mem_eball, edist_eq_enorm_sub, add_sub_cancel_left, enorm_eq_nnnorm, Complex.nnnorm_real]
        simpa using htR
      have ht := powerSeriesTerm_tendsto_zero (hc _ hz)
      obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
      exact hpt.not_ge (p.le_radius_of_bound B fun n => by
        simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg t.2] using hB _ (mem_range_self n))
    refine ⟨hrad, hR, ?_⟩
    intro y hy
    have hy' : a + y ∈ eball a R := by simpa [edist_eq_enorm_sub] using hy
    have hy'' : y ∈ eball (0 : ℂ) p.radius := lt_of_lt_of_le hy hrad
    have hs := (p.summable hy'').hasSum
    have hlim := hs.tendsto_sum_nat
    have hval : (∑' n, p n (fun _ => y)) = f (a + y) :=
      tendsto_nhds_unique hlim (by
        simpa [p, smul_eq_mul, powerSeriesPartialSum, mul_comm] using hc (a + y) hy')
    rwa [hval] at hs
  · intro h z hz
    simpa [p, smul_eq_mul, powerSeriesPartialSum, mul_comm]
      using (h.hasSum_sub hz).tendsto_sum_nat

/-- Math Workspace anchor: h-466d245208efd024 -/
theorem centeredPowerSeriesOn_unique {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0∞} {c d : ℕ → ℂ}
    (hR : 0 < R) (hc : CenteredPowerSeriesOn f a R c) (hd : CenteredPowerSeriesOn f a R d) : c = d := by
  have hp := ((centeredPowerSeriesOn_iff hR).1 hc).hasFPowerSeriesAt.eq_formalMultilinearSeries
    ((centeredPowerSeriesOn_iff hR).1 hd).hasFPowerSeriesAt
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hp

/-- Math Workspace anchor: h-b25f053e48b14b0c
The finite Cauchy kernel expansion, including its common bound on a smaller closed disk. -/
theorem cauchyKernel_finite_expansion {a z ζ : ℂ} {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hz : ‖z - a‖ ≤ ρ) (hζ : ‖ζ - a‖ = r) (N : ℕ) :
    (ζ - z)⁻¹ = (∑ n ∈ Finset.range (N + 1), (z - a) ^ n / (ζ - a) ^ (n + 1)) +
      ((z - a) / (ζ - a)) ^ (N + 1) / (ζ - z) ∧
    ‖((z - a) / (ζ - a)) ^ (N + 1) / (ζ - z)‖ ≤ (ρ / r) ^ (N + 1) / (r - ρ) := by
  have hr := hρ.trans hρr
  have hdist : r - ρ ≤ ‖ζ - z‖ := by
    have h := norm_add_le (ζ - z) (z - a)
    rw [show ζ - z + (z - a) = ζ - a by ring, hζ] at h
    linarith
  have hza : ζ - a ≠ 0 := norm_pos_iff.mp (hζ ▸ hr)
  have hzz : ζ - z ≠ 0 := norm_pos_iff.mp ((sub_pos.mpr hρr).trans_le hdist)
  let q := (z - a) / (ζ - a)
  have hq : (1 - q) * (ζ - a) = ζ - z := by
    dsimp [q]
    field_simp
    ring
  constructor
  · have hgeom := geom_sum_mul_neg q (N + 1)
    have hsum : (∑ n ∈ Finset.range (N + 1), (z - a) ^ n / (ζ - a) ^ (n + 1)) =
        (∑ n ∈ Finset.range (N + 1), q ^ n) / (ζ - a) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro n _
      dsimp [q]
      rw [div_pow, div_div, pow_succ]
    change (ζ - z)⁻¹ = _ + q ^ (N + 1) / (ζ - z)
    rw [hsum]
    apply (mul_left_inj' hzz).mp
    rw [inv_mul_cancel₀ hzz, add_mul, div_mul_cancel₀ _ hzz]
    rw [show ((∑ i ∈ Finset.range (N + 1), q ^ i) / (ζ - a)) * (ζ - z) =
        (∑ i ∈ Finset.range (N + 1), q ^ i) * (1 - q) by
      rw [← hq, mul_comm (1 - q) (ζ - a), ← mul_assoc, div_mul_cancel₀ _ hza]]
    rw [hgeom, sub_add_cancel]
  · rw [norm_div, norm_pow, norm_div, hζ]
    have hd := sub_pos.mpr hρr
    gcongr

/-- The normalized integral of `f(ζ)/(ζ-a)^(n+1)` over the positive circle. -/
noncomputable def cauchyCircleCoefficient (f : ℂ → ℂ) (a : ℂ) (r : ℝ) (n : ℕ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(a, r), f ζ / (ζ - a) ^ (n + 1)

/-- The coefficient obtained from the `n`th complex derivative at the center. -/
noncomputable def centeredTaylorCoefficient (f : ℂ → ℂ) (a : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f a / n.factorial

private theorem cauchyPowerSeries_coeff_eq (f : ℂ → ℂ) (a : ℂ) (r : ℝ) (n : ℕ) :
    (cauchyPowerSeries f a r).coeff n = cauchyCircleCoefficient f a r n := by
  change (cauchyPowerSeries f a r n) (fun _ => 1) = _
  rw [cauchyPowerSeries_apply, cauchyCircleCoefficient]
  congr 1
  refine congrArg (fun g : ℂ → ℂ => circleIntegral g a r) ?_
  funext z
  simp only [div_eq_inv_mul, mul_one, smul_eq_mul, pow_succ, mul_inv, inv_pow, mul_assoc]

/-- Math Workspace anchor: h-466d245208efd024 -/
theorem cauchyCircleCoefficient_eq_centeredTaylorCoefficient {f : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall a r)) (hr : 0 < r) (n : ℕ) :
    cauchyCircleCoefficient f a r n = centeredTaylorCoefficient f a n := by
  have h := hf.circleIntegral_one_div_sub_center_pow_smul hr n
  simp only [one_div, smul_eq_mul, ← div_eq_inv_mul] at h
  rw [cauchyCircleCoefficient, h, centeredTaylorCoefficient, smul_eq_mul]
  field_simp [Complex.two_pi_I_ne_zero, Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private theorem hasFPowerSeriesOnBall_centeredTaylor_finite {f : ℂ → ℂ} {a : ℂ} {r : ℝ≥0}
    (hf : DifferentiableOn ℂ f (closedBall a r)) (hr : 0 < r) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (centeredTaylorCoefficient f a)) a r := by
  have h := hf.hasFPowerSeriesOnBall hr
  have hp : cauchyPowerSeries f a r =
      FormalMultilinearSeries.ofScalars ℂ (centeredTaylorCoefficient f a) := by
    ext n
    change (cauchyPowerSeries f a r).coeff n =
      (FormalMultilinearSeries.ofScalars ℂ (centeredTaylorCoefficient f a)).coeff n
    rw [cauchyPowerSeries_coeff_eq, FormalMultilinearSeries.coeff_ofScalars,
      cauchyCircleCoefficient_eq_centeredTaylorCoefficient hf hr]
  exact hp ▸ h

private theorem closedBall_subset_eball_of_lt {a : ℂ} {r : ℝ≥0} {R : ℝ≥0∞} (hr : (r : ℝ≥0∞) < R) :
    closedBall a r ⊆ eball a R := by
  intro z hz
  have hzr : edist z a ≤ (r : ℝ≥0∞) := by
    rw [edist_le_coe]
    exact hz
  exact hzr.trans_lt hr

/-- Math Workspace anchor: h-466d245208efd024 -/
theorem centeredTaylor_hasFPowerSeriesOnBall {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0∞}
    (hf : DifferentiableOn ℂ f (eball a R)) (hR : 0 < R) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (centeredTaylorCoefficient f a)) a R := by
  have hfinite (r : ℝ≥0) (hr : 0 < r) (hrR : (r : ℝ≥0∞) < R) :=
    hasFPowerSeriesOnBall_centeredTaylor_finite (hf.mono (closedBall_subset_eball_of_lt hrR)) hr
  refine ⟨?_, hR, ?_⟩
  · by_contra! h
    obtain ⟨r, hl, hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    exact hl.not_ge (hfinite r (ENNReal.coe_pos.mp (pos_of_gt hl)) hu).r_le
  · intro y hy
    obtain ⟨r, hl, hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hy
    exact (hfinite r (ENNReal.coe_pos.mp (pos_of_gt hl)) hu).hasSum hl

/-- Math Workspace anchor: h-466d245208efd024
The unique ordinary expansion, its uniform convergence on smaller closed disks, and the
coefficient formula on every admissible circle. The disk radius can be infinite. -/
theorem holomorphic_centeredPowerSeries {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0∞}
    (hf : DifferentiableOn ℂ f (eball a R)) (hR : 0 < R) :
    ∃! c : ℕ → ℂ, CenteredPowerSeriesOn f a R c ∧
      (∀ ρ : ℝ≥0, 0 < ρ → (ρ : ℝ≥0∞) < R →
        TendstoUniformlyOn (powerSeriesPartialSum a c) f atTop (closedBall a ρ)) ∧
      ∀ r : ℝ≥0, 0 < r → (r : ℝ≥0∞) < R → ∀ n, c n = cauchyCircleCoefficient f a r n := by
  let c := centeredTaylorCoefficient f a
  have hseries := centeredTaylor_hasFPowerSeriesOnBall hf hR
  refine ⟨c, ⟨(centeredPowerSeriesOn_iff hR).2 hseries, ?_, ?_⟩, ?_⟩
  · intro ρ _ hρ
    obtain ⟨s, hs, hsR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hρ
    simpa only [partialSum_ofScalars] using
      (hseries.tendstoUniformlyOn' hsR).mono (closedBall_subset_ball (ENNReal.coe_lt_coe.mp hs))
  · intro r hr hrR n
    exact (cauchyCircleCoefficient_eq_centeredTaylorCoefficient
      (hf.mono (closedBall_subset_eball_of_lt hrR)) hr n).symm
  · intro d hd
    exact centeredPowerSeriesOn_unique hR hd.1 ((centeredPowerSeriesOn_iff hR).2 hseries)

/-- Math Workspace anchor: h-399412fdc5766138
On any positive admissible circle the norm is attained and bounds every Taylor coefficient. -/
theorem cauchyCoefficient_bound_on_circle {f : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall a r)) (hr : 0 < r)
    {M : ℝ} (hM : ∀ z ∈ sphere a r, ‖f z‖ ≤ M) (n : ℕ) :
    ‖centeredTaylorCoefficient f a n‖ ≤ M / r ^ n := by
  rw [← cauchyCircleCoefficient_eq_centeredTaylorCoefficient hf hr, cauchyCircleCoefficient]
  have hb := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le
    (f := fun ζ => f ζ / (ζ - a) ^ (n + 1)) (C := M / r ^ (n + 1)) (c := a) (fun ζ hζ => by
      rw [mem_sphere, dist_eq_norm] at hζ
      rw [norm_div, norm_pow, hζ]
      gcongr
      exact hM _ (by rwa [mem_sphere, dist_eq_norm]))
  convert hb using 1
  rw [pow_succ]
  field_simp

/-- Math Workspace anchor: h-399412fdc5766138 -/
theorem cauchyCoefficient_attained_bound {f : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall a r)) (hr : 0 < r) :
    ∃ w ∈ sphere a r, (∀ z ∈ sphere a r, ‖f z‖ ≤ ‖f w‖) ∧
      ∀ n, ‖centeredTaylorCoefficient f a n‖ ≤ ‖f w‖ / r ^ n := by
  have hne : (sphere a r).Nonempty := ⟨circleMap a r 0, circleMap_mem_sphere _ hr.le _⟩
  obtain ⟨w, hw, hmax⟩ := (isCompact_sphere a r).exists_isMaxOn hne
    (hf.continuousOn.mono sphere_subset_closedBall).norm
  exact ⟨w, hw, hmax, cauchyCoefficient_bound_on_circle hf hr hmax⟩

/-- Math Workspace anchor: h-399412fdc5766138
A bound on the open disk gives the limiting coefficient inequality at its finite radius. -/
theorem cauchyCoefficient_bound_openDisk {f : ℂ → ℂ} {a : ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball a R))
    (hM : ∀ z ∈ ball a R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖centeredTaylorCoefficient f a n‖ ≤ M / R ^ n := by
  have ht : Tendsto (fun r : ℝ => M / r ^ n) (𝓝[<] R) (𝓝 (M / R ^ n)) :=
    (continuousAt_const.div (continuousAt_id.pow n) (pow_ne_zero n hR.ne')).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  have hsub : closedBall a r ⊆ ball a R := closedBall_subset_ball hr.2
  exact cauchyCoefficient_bound_on_circle (hf.mono hsub) hr.1
    (fun z hz => hM z (hsub (sphere_subset_closedBall hz))) n

/-- Math Workspace anchor: h-f2b7c83609c03d55
Higher complex derivatives exist throughout the disk. At its center they give `n! cₙ`. -/
theorem centeredPowerSeries_coefficients_derivatives {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0∞} {c : ℕ → ℂ}
    (hf : DifferentiableOn ℂ f (eball a R)) (hR : 0 < R) (hc : CenteredPowerSeriesOn f a R c) :
    ContDiffOn ℂ ⊤ f (eball a R) ∧ ∀ n, c n = iteratedDeriv n f a / n.factorial := by
  have hd := (centeredPowerSeriesOn_iff hR).mpr (centeredTaylor_hasFPowerSeriesOnBall hf hR)
  exact ⟨hf.contDiffOn isOpen_eball, congrFun (centeredPowerSeriesOn_unique hR hc hd)⟩

end MathLibrary.ComplexAnalysis
