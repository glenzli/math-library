import MathLibrary.ComplexAnalysis.Chapter7Uniqueness
import MathLibrary.ComplexAnalysis.Chapter6Examples

/-! # Singularities and the first nonzero Laurent coefficient -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Function Metric Real Set
open scoped ENat ENNReal NNReal Topology

theorem centeredAnnulus_zero_eq_puncturedDisk (a : ℂ) (R : ℝ≥0) :
    centeredAnnulus a 0 R = puncturedDisk a R := by
  ext z
  rw [mem_centeredAnnulus, mem_puncturedDisk_iff, ENNReal.coe_lt_coe]
  rfl

/-- Fill in the value of the rescaled function prescribed by the first allowed exponent. -/
noncomputable def laurentScaledExtension (f : ℂ → ℂ) (a : ℂ) (c : ℤ → ℂ) (p : ℕ) :
    ℂ → ℂ :=
  update (fun z => (z - a) ^ p * f z) a (c (-(p : ℤ)))

/-- If all exponents below `-p` vanish, multiplication by `(z-a)^p` gives a Taylor series
on the full disk, including at the center. -/
theorem laurentScaledExtension_hasFPowerSeriesOnBall {f : ℂ → ℂ} {a : ℂ}
    {R : ℝ≥0∞} {c : ℤ → ℂ} (hR : 0 < R)
    (hc : LaurentRepresents f a (centeredAnnulus a 0 R) c) (p : ℕ)
    (hl : ∀ n < -(p : ℤ), c n = 0) :
    HasFPowerSeriesOnBall (laurentScaledExtension f a c p)
      (FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ => c ((k : ℤ) - p))) a R := by
  apply (centeredPowerSeriesOn_iff hR).mp
  intro z hz
  by_cases hza : z = a
  · subst z
    have hzsum := hasSum_single (f := fun k : ℕ => c ((k : ℤ) - p) * (a - a) ^ k) 0
      (fun k hk => by simp [zero_pow hk])
    simpa [laurentScaledExtension, powerSeriesPartialSum] using hzsum.tendsto_sum_nat
  have hAnn : z ∈ centeredAnnulus a 0 R := ⟨hz, by simpa using hza⟩
  have hne := sub_ne_zero.mpr hza
  have he : HasSum (fun n : ℤ => c (n - p) * (z - a) ^ n) ((z - a) ^ p * f z) := by
    have hs := (Equiv.addRight (-(p : ℤ))).hasSum_iff.mpr ((hc.hasSum hAnn).mul_left ((z - a) ^ p))
    refine hs.congr_fun fun n => ?_
    symm
    change (z - a) ^ p * (c (n + -(p : ℤ)) * (z - a) ^ (n + -(p : ℤ))) = _
    rw [mul_left_comm, ← zpow_natCast (z - a) p, ← zpow_add₀ hne,
      show (p : ℤ) + (n + -(p : ℤ)) = n by omega,
      show n + -(p : ℤ) = n - p by omega]
  have hp : Summable (fun k : ℕ => c ((k : ℤ) - p) * (z - a) ^ (k : ℤ)) :=
    he.summable.comp_injective Int.ofNat_injective
  have hn : HasSum (fun k : ℕ => c (Int.negSucc k - p) * (z - a) ^ (Int.negSucc k)) 0 := by
    have hz' (k : ℕ) : c (Int.negSucc k - p) = 0 := hl _ (by omega)
    simp [hz']
  have hboth : HasSum (fun n : ℤ => c (n - p) * (z - a) ^ n)
      ((∑' k : ℕ, c ((k : ℤ) - p) * (z - a) ^ (k : ℤ)) + 0) :=
    hp.hasSum.of_nat_of_neg_add_one hn
  have hv := hboth.unique he
  rw [add_zero] at hv
  rw [laurentScaledExtension, update_of_ne hza, ← hv]
  simpa only [powerSeriesPartialSum, Function.comp_apply, zpow_natCast]
    using hp.hasSum.tendsto_sum_nat

/-- Conversely, a holomorphic extension of the rescaled function forces the lower Laurent
coefficients to vanish and determines the coefficient of exponent `-p`. -/
theorem laurent_coefficients_of_scaled_extension {f g : ℂ → ℂ} {a : ℂ}
    {R : ℝ≥0∞} {c : ℤ → ℂ} (hR : 0 < R)
    (hc : LaurentRepresents f a (centeredAnnulus a 0 R) c) (p : ℕ)
    (hg : AnalyticAt ℂ g a) (he : ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ p * f z) :
    c (-(p : ℤ)) = g a ∧ ∀ n < -(p : ℤ), c n = 0 := by
  obtain ⟨δ, hδ₁, hδ₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR
  obtain ⟨s, hs, h⟩ := exists_subdisk_of_eventually (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hδ₁))
    (hg.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp he))
  obtain ⟨ρ, hρ, hρs⟩ := exists_between hs.1
  let σ : ℝ≥0 := ⟨ρ, hρ.le⟩
  have hσ₀ : 0 < σ := hρ
  have hσδ : σ < δ := NNReal.coe_lt_coe.mp (show (σ : ℝ) < δ from hρs.trans_le hs.2)
  have hσR : (σ : ℝ≥0∞) < R := (ENNReal.coe_lt_coe.mpr hσδ).trans hδ₂
  have hball : closedBall a ρ ⊆ ball a s := closedBall_subset_ball hρs
  have h'g : DifferentiableOn ℂ g (closedBall a ρ) :=
    fun z hz => (h z (hball hz)).1.differentiableAt.differentiableWithinAt
  have hcoeff (n : ℤ) : c n =
      (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(a, ρ), (ζ - a) ^ (-n - 1 - p) * g ζ := by
    rw [← laurentCircleCoefficient_eq_of_represents hc hσ₀ hσR n]
    unfold laurentCircleCoefficient
    congr 1
    apply circleIntegral.integral_congr hρ.le
    intro ζ hζ
    have hζneq := norm_pos_iff.mp ((mem_sphere_iff_norm.mp hζ).symm ▸ hρ)
    have hζa := sub_ne_zero.mp hζneq
    have hn := (h ζ (hball (sphere_subset_closedBall hζ))).2 hζa
    change f ζ * (ζ - a) ^ (-n - 1) = (ζ - a) ^ (-n - 1 - p) * g ζ
    rw [hn, ← zpow_natCast (ζ - a) p, ← mul_assoc, ← zpow_add₀ hζneq,
      show -n - 1 - (p : ℤ) + p = -n - 1 by omega, mul_comm]
  constructor
  · rw [hcoeff, show -(-(p : ℤ)) - 1 - p = -1 by omega]
    simp only [zpow_neg_one]
    change (2 * π * I : ℂ)⁻¹ • (∮ ζ in C(a, ρ), (ζ - a)⁻¹ • g ζ) = g a
    rw [h'g.circleIntegral_sub_inv_smul (mem_ball_self hρ), inv_smul_smul₀ Complex.two_pi_I_ne_zero]
  · intro n hn
    let k := (-n - 1 - (p : ℤ)).toNat
    have hk : (k : ℤ) = -n - 1 - (p : ℤ) := Int.toNat_of_nonneg (by omega)
    rw [hcoeff, ← hk]
    simp only [zpow_natCast]
    have hd : DifferentiableOn ℂ (fun z => (z - a) ^ k * g z) (closedBall a ρ) :=
      (((differentiable_id.sub_const a).pow k).differentiableOn).mul h'g
    have hzero := (hd.diffContOnCl_ball (Subset.rfl)).circleIntegral_eq_zero hρ.le
    rw [hzero, smul_zero]

/-- Math Workspace anchor: h-68500c05ba37a731
The coefficient criterion for removability, including the extension value. It applies also
when the original punctured disk has infinite radius. -/
theorem laurent_removable_iff {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0∞} {c : ℤ → ℂ}
    (hR : 0 < R) (hc : LaurentRepresents f a (centeredAnnulus a 0 R) c) :
    (∃ g, AnalyticAt ℂ g a ∧ g =ᶠ[𝓝[≠] a] f) ↔ ∀ n < 0, c n = 0 := by
  constructor
  · rintro ⟨g, hg, he⟩
    simpa using (laurent_coefficients_of_scaled_extension hR hc 0 hg (by simpa using he)).2
  · intro hn
    have hs := laurentScaledExtension_hasFPowerSeriesOnBall hR hc 0 (by simpa using hn)
    refine ⟨_, hs.hasFPowerSeriesAt.analyticAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [laurentScaledExtension, update_of_ne hz]

theorem laurent_removable_extension_value {f g : ℂ → ℂ} {a : ℂ} {R : ℝ≥0∞} {c : ℤ → ℂ}
    (hR : 0 < R) (hc : LaurentRepresents f a (centeredAnnulus a 0 R) c)
    (hg : AnalyticAt ℂ g a) (he : g =ᶠ[𝓝[≠] a] f) :
    g a = c 0 := by
  simpa using (laurent_coefficients_of_scaled_extension hR hc 0 hg (by simpa using he)).1.symm

/-- For a removable function the first nonzero nonnegative Laurent coefficient determines the
analytic order. Zero order is allowed in this statement. -/
theorem laurent_removable_order {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0∞} {c : ℤ → ℂ}
    (hR : 0 < R) (hc : LaurentRepresents f a (centeredAnnulus a 0 R) c)
    (hn : ∀ n < 0, c n = 0) (k : ℕ) :
    analyticOrderAt (laurentScaledExtension f a c 0) a = (k : ℕ∞) ↔
      c k ≠ 0 ∧ ∀ j : ℕ, j < k → c j = 0 := by
  let G := laurentScaledExtension f a c 0
  have hs := laurentScaledExtension_hasFPowerSeriesOnBall hR hc 0 (by simpa using hn)
  have hG : AnalyticAt ℂ G a := hs.hasFPowerSeriesAt.analyticAt
  have hdiff : DifferentiableOn ℂ G (eball a R) :=
    fun z hz => (hs.analyticAt_of_mem hz).differentiableAt.differentiableWithinAt
  have hT := centeredTaylor_hasFPowerSeriesOnBall hdiff hR
  have ht := (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ)
    (hs.hasFPowerSeriesAt.eq_formalMultilinearSeries hT.hasFPowerSeriesAt)
  have he (j : ℕ) : centeredTaylorCoefficient G a j = c j := by
    simpa using (congrFun ht j).symm
  rw [analyticOrderAt_eq_firstTaylorCoefficient hG k]
  simp only [he]

theorem laurent_removable_all_zero {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0∞} {c : ℤ → ℂ}
    (hR : 0 < R) (hc : LaurentRepresents f a (centeredAnnulus a 0 R) c)
    (hn : ∀ n, c n = 0) :
    EqOn (laurentScaledExtension f a c 0) 0 (eball a R) ∧
      analyticOrderAt (laurentScaledExtension f a c 0) a = ⊤ := by
  have hs := laurentScaledExtension_hasFPowerSeriesOnBall hR hc 0 fun n _ => hn n
  have he : EqOn (laurentScaledExtension f a c 0) 0 (eball a R) := by
    intro z hz
    have hz' := hs.hasSum_sub hz
    simp [hn, FormalMultilinearSeries.ofScalars] at hz'
    exact hz'.unique hasSum_zero
  refine ⟨he, analyticOrderAt_eq_top.mpr ?_⟩
  filter_upwards [eball_mem_nhds a hR] with z hz
  exact he hz

/-- Math Workspace anchor: h-68500c05ba37a731
The exact pole order is the negative of the lowest nonzero Laurent exponent. -/
theorem laurent_poleOrder_iff {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0∞} {c : ℤ → ℂ} {p : ℕ}
    (hR : 0 < R) (hc : LaurentRepresents f a (centeredAnnulus a 0 R) c) :
    (∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, f z = (z - a) ^ (-(p : ℤ)) * g z) ↔
      c (-(p : ℤ)) ≠ 0 ∧ ∀ n < -(p : ℤ), c n = 0 := by
  constructor
  · rintro ⟨g, hg, hg₀, he⟩
    have he' : ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ p * f z := by
      filter_upwards [he, self_mem_nhdsWithin] with z hz hza
      rw [hz, ← mul_assoc, ← zpow_natCast (z - a) p, ← zpow_add₀ (sub_ne_zero.mpr hza),
        add_neg_cancel, zpow_zero, one_mul]
    obtain ⟨hval, hlow⟩ := laurent_coefficients_of_scaled_extension hR hc p hg he'
    exact ⟨hval.symm ▸ hg₀, hlow⟩
  · rintro ⟨hval, hlow⟩
    have hs := laurentScaledExtension_hasFPowerSeriesOnBall hR hc p hlow
    refine ⟨_, hs.hasFPowerSeriesAt.analyticAt, by simpa [laurentScaledExtension] using hval, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [laurentScaledExtension, update_of_ne hz, ← mul_assoc, ← zpow_natCast (z - a) p,
      ← zpow_add₀ (sub_ne_zero.mpr hz), neg_add_cancel, zpow_zero, one_mul]

/-- Finite-radius version in the book's earlier pole-order terminology. -/
theorem laurent_poleOrderInDisk_iff {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0} {c : ℤ → ℂ} {p : ℕ}
    (hR : 0 < R) (hc : LaurentRepresents f a (centeredAnnulus a 0 R) c) (hp : 0 < p) :
    PoleOrderInDisk f a R p ↔ c (-(p : ℤ)) ≠ 0 ∧ ∀ n < -(p : ℤ), c n = 0 := by
  rw [poleOrderInDisk_iff_eventuallyEq (NNReal.coe_pos.mpr hR), and_iff_right hp]
  exact laurent_poleOrder_iff (ENNReal.coe_pos.mpr hR) hc

/-- The exponential quotient in Example 7.8, for each specified denominator power. -/
noncomputable def laurentExponentialQuotient (p : ℕ) (z : ℂ) : ℂ :=
  (Complex.exp z - 1 - z) / z ^ p

theorem laurentExponentialQuotient_hasSum (p : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => z ^ ((k : ℤ) + 2 - p) / ((k + 2).factorial : ℂ))
      (laurentExponentialQuotient p z) := by
  have hf : laurentExponentialQuotient p z = z ^ (2 - (p : ℤ)) * exponentialQuadraticExtension z := by
    rw [laurentExponentialQuotient, complexExp_sub_linear_factor, ← zpow_natCast z p,
      zpow_sub₀ hz, zpow_ofNat, div_mul_eq_mul_div]
    rfl
  rw [hf]
  refine ((exponentialQuadraticExtension_hasSum z).mul_left _).congr_fun fun k => ?_
  symm
  rw [← mul_div_assoc, ← zpow_natCast z k, ← zpow_add₀ hz]
  congr 2
  omega

/-- Math Workspace anchor: h-2887afb9e7014e18
At denominator powers 1, 2 and 4 the actual exponential quotient respectively extends
with a simple zero, extends with value 1/2, and has a second order pole. -/
theorem laurentExponentialQuotient_classification {R : ℝ} (hR : 0 < R) :
    (∃ g, HolomorphicExtensionInDisk (laurentExponentialQuotient 1) g 0 R ∧
      analyticOrderAt g 0 = 1) ∧
    (∃ g, HolomorphicExtensionInDisk (laurentExponentialQuotient 2) g 0 R ∧ g 0 = 1 / 2) ∧
    PoleOrderInDisk (laurentExponentialQuotient 4) 0 R 2 := by
  obtain ⟨hg, hge, hg₀, _⟩ := exponentialQuadraticExtension_spec hR
  have hg_ne : exponentialQuadraticExtension 0 ≠ 0 := by rw [hg₀]; norm_num
  have hh : AnalyticAt ℂ exponentialQuadraticExtension 0 := hg.analyticAt 0
  have he (p : ℕ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      laurentExponentialQuotient p z = z ^ (2 - (p : ℤ)) * exponentialQuadraticExtension z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [laurentExponentialQuotient, complexExp_sub_linear_factor, ← zpow_natCast z p,
      zpow_sub₀ (fun h => hz h), zpow_ofNat, div_mul_eq_mul_div]
    rfl
  refine ⟨⟨fun z => z * exponentialQuadraticExtension z, ?_, ?_⟩,
    ⟨exponentialQuadraticExtension, hge, hg₀⟩, ?_⟩
  · exact (holomorphicExtensionInDisk_iff_eventuallyEq hR).2 ⟨analyticAt_id.mul hh, by
      filter_upwards [he 1] with z hz
      simpa using hz.symm⟩
  · change analyticOrderAt (id * exponentialQuadraticExtension) 0 = 1
    rw [analyticOrderAt_mul analyticAt_id hh, hh.analyticOrderAt_eq_zero.2 hg_ne, add_zero, analyticOrderAt_id]
  · exact (poleOrderInDisk_iff_eventuallyEq hR).2 ⟨by decide, _, hh, hg_ne, by
      filter_upwards [he 4] with z hz
      simpa using hz⟩

/-- The two terms of the principal part for the denominator power 4, and their analytic
remainder at the origin. -/
theorem laurentExponentialQuotient_four_principalPart :
    ∃ g, AnalyticAt ℂ g 0 ∧ ∀ z ≠ 0,
      laurentExponentialQuotient 4 z = 1 / (2 * z ^ 2) + 1 / (6 * z) + g z := by
  let q := exponentialQuadraticExtension
  have hs : HasFPowerSeriesOnBall q
      (FormalMultilinearSeries.ofScalars ℂ (fun k => ((k + 2).factorial : ℂ)⁻¹)) 0 ∞ :=
    centeredSeriesTail_hasFPowerSeriesOnBall complexExp_scalarPowerSeries 2
  refine ⟨centeredSeriesTail 0 (fun k => ((k + 2).factorial : ℂ)⁻¹) 2,
    (centeredSeriesTail_hasFPowerSeriesOnBall hs 2).hasFPowerSeriesAt.analyticAt, ?_⟩
  intro z hz
  have he := powerSeries_eq_partialSum_add_tail hs (show z ∈ eball (0 : ℂ) ∞ by simp) 2
  have hsum : powerSeriesPartialSum 0 (fun k => ((k + 2).factorial : ℂ)⁻¹) 2 z = 1 / 2 + z / 6 := by
    norm_num [powerSeriesPartialSum, Finset.sum_range_succ, Nat.factorial, div_eq_mul_inv, mul_comm]
  rw [laurentExponentialQuotient, complexExp_sub_linear_factor]
  change z ^ 2 * q z / z ^ 4 = _
  rw [he, hsum, sub_zero]
  field_simp

end MathLibrary.ComplexAnalysis
