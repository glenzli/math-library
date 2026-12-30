import MathLibrary.ComplexAnalysis.Chapter4PowerSeries
import Mathlib.Analysis.Analytic.Order

/-! # The order of a zero and the first nonzero Taylor coefficient -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Set
open scoped ENat ENNReal NNReal Topology

/-- A zero of positive order `m`, with a factor defined on a disk in the specified domain. -/
def HasZeroOrderOn (f : ℂ → ℂ) (U : Set ℂ) (a : ℂ) (m : ℕ) : Prop :=
  0 < m ∧ ∃ r : ℝ, 0 < r ∧ ball a r ⊆ U ∧ ∃ g : ℂ → ℂ,
    DifferentiableOn ℂ g (ball a r) ∧ EqOn f (fun z => (z - a) ^ m * g z) (ball a r) ∧ g a ≠ 0

/-- A zero with no other zero in some punctured disk contained in the domain. -/
def IsIsolatedZeroOn (f : ℂ → ℂ) (U : Set ℂ) (a : ℂ) : Prop :=
  f a = 0 ∧ ∃ r : ℝ, 0 < r ∧ ball a r ⊆ U ∧ ∀ z ∈ ball a r \ {a}, f z ≠ 0

/-- Math Workspace anchor: h-9fbc92e79973612c -/
theorem hasZeroOrderOn_iff_analyticOrderAt {f : ℂ → ℂ} {U : Set ℂ} {a : ℂ} {m : ℕ}
    (hU : IsOpen U) (ha : a ∈ U) (hf : DifferentiableOn ℂ f U) :
    HasZeroOrderOn f U a m ↔ 0 < m ∧ analyticOrderAt f a = (m : ℕ∞) := by
  have hfa := hf.analyticAt (hU.mem_nhds ha)
  constructor
  · rintro ⟨hm, r, hr, _, g, hg, he, hg₀⟩
    refine ⟨hm, hfa.analyticOrderAt_eq_natCast.mpr ⟨g, hg.analyticAt (ball_mem_nhds _ hr), hg₀, ?_⟩⟩
    filter_upwards [ball_mem_nhds a hr] with z hz using by simpa only [smul_eq_mul] using he hz
  · rintro ⟨hm, hn⟩
    obtain ⟨g, hg, hg₀, he⟩ := hfa.analyticOrderAt_eq_natCast.mp hn
    have huv : ∀ᶠ z in 𝓝 a, z ∈ U := hU.mem_nhds ha
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp (huv.and (hg.eventually_analyticAt.and he))
    exact ⟨hm, r, hr, fun z hz => (hb z hz).1, g,
      fun z hz => (hb z hz).2.1.differentiableAt.differentiableWithinAt,
      fun z hz => by simpa only [smul_eq_mul] using (hb z hz).2.2, hg₀⟩

/-- Math Workspace anchor: h-9fbc92e79973612c -/
theorem HasZeroOrderOn.isolated {f : ℂ → ℂ} {U : Set ℂ} {a : ℂ} {m : ℕ}
    (h : HasZeroOrderOn f U a m) : IsIsolatedZeroOn f U a := by
  obtain ⟨hm, r, hr, hsub, g, hg, he, hg₀⟩ := h
  have hn : ∀ᶠ z in 𝓝 a, g z ≠ 0 :=
    ((hg.continuousOn a (mem_ball_self hr)).continuousAt (ball_mem_nhds _ hr)).eventually_ne hg₀
  have hr' : ∀ᶠ z in 𝓝 a, z ∈ ball a r := ball_mem_nhds a hr
  obtain ⟨s, hs, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hr'.and hn)
  refine ⟨?_, s, hs, fun z hz => hsub (hb z hz).1, ?_⟩
  · simpa only [sub_self, zero_pow hm.ne', zero_mul] using he (mem_ball_self hr)
  · intro z hz
    rw [he (hb z hz.1).1]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hz.2)) (hb z hz.1).2

/-- Math Workspace anchor: h-9fbc92e79973612c
The actual scalar series whose coefficients start at index `m`. -/
noncomputable def centeredSeriesTail (a : ℂ) (c : ℕ → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, c (k + m) * (z - a) ^ k

/-- Math Workspace anchor: h-9fbc92e79973612c -/
theorem centeredSeriesTail_at_center (a : ℂ) (c : ℕ → ℂ) (m : ℕ) :
    centeredSeriesTail a c m a = c m := by
  rw [centeredSeriesTail, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-- Math Workspace anchor: h-9fbc92e79973612c -/
theorem centeredSeriesTail_hasSum {f : ℂ → ℂ} {a z : ℂ} {R : ℝ≥0∞} {c : ℕ → ℂ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) a R)
    (hz : z ∈ eball a R) (m : ℕ) :
    HasSum (fun k => c (k + m) * (z - a) ^ k) (centeredSeriesTail a c m z) := by
  by_cases hza : z = a
  · subst z
    rw [centeredSeriesTail_at_center]
    simpa only [sub_self, pow_zero, mul_one, zero_add] using
      (hasSum_single (f := fun k : ℕ => c (k + m) * (0 : ℂ) ^ k) 0
        fun k hk => by simp [zero_pow hk])
  · have hsum : Summable (fun k => c k * (z - a) ^ k) := by
      simpa [smul_eq_mul, mul_comm] using (hf.hasSum_sub hz).summable
    have hmul := ((summable_nat_add_iff (f := fun k => c k * (z - a) ^ k) m).mpr hsum).mul_right
      (((z - a) ^ m)⁻¹)
    have heq (k : ℕ) : (c (k + m) * (z - a) ^ (k + m)) * ((z - a) ^ m)⁻¹ =
        c (k + m) * (z - a) ^ k := by
      rw [pow_add, ← mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero _ (sub_ne_zero.mpr hza))]
    exact (hmul.congr heq).hasSum

/-- Math Workspace anchor: h-9fbc92e79973612c -/
theorem centeredSeriesTail_hasFPowerSeriesOnBall {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0∞} {c : ℕ → ℂ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) a R) (m : ℕ) :
    HasFPowerSeriesOnBall (centeredSeriesTail a c m)
      (FormalMultilinearSeries.ofScalars ℂ (fun k => c (k + m))) a R :=
  (centeredPowerSeriesOn_iff hf.r_pos).mp fun _ hz => (centeredSeriesTail_hasSum hf hz m).tendsto_sum_nat

/-- Math Workspace anchor: h-9fbc92e79973612c
Separate a Taylor polynomial from its tail on the original open disk of convergence. -/
theorem powerSeries_eq_partialSum_add_tail {f : ℂ → ℂ} {a z : ℂ} {R : ℝ≥0∞} {c : ℕ → ℂ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) a R)
    (hz : z ∈ eball a R) (m : ℕ) :
    f z = powerSeriesPartialSum a c m z + (z - a) ^ m * centeredSeriesTail a c m z := by
  have hs : HasSum (fun n => c n * (z - a) ^ n) (f z) := by
    simpa [smul_eq_mul, mul_comm] using hf.hasSum_sub hz
  have hshift : HasSum (fun n => c (n + m) * (z - a) ^ (n + m)) ((z - a) ^ m * centeredSeriesTail a c m z) :=
    ((centeredSeriesTail_hasSum hf hz m).mul_left ((z - a) ^ m)).congr_fun fun n => by
      rw [pow_add]
      ac_rfl
  simpa only [powerSeriesPartialSum, add_comm] using hs.unique ((hasSum_nat_add_iff m).mp hshift)

private theorem centeredTaylorCoefficient_eq_zero_iff (f : ℂ → ℂ) (a : ℂ) (m : ℕ) :
    centeredTaylorCoefficient f a m = 0 ↔ iteratedDeriv m f a = 0 := by
  rw [centeredTaylorCoefficient, div_eq_zero_iff]
  simp [Nat.factorial_ne_zero]

/-- Math Workspace anchor: h-9fbc92e79973612c
A finite analytic order is exactly the first nonzero Taylor coefficient. -/
theorem analyticOrderAt_eq_firstTaylorCoefficient {f : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ f a) (m : ℕ) :
    analyticOrderAt f a = (m : ℕ∞) ↔ centeredTaylorCoefficient f a m ≠ 0 ∧
      ∀ k < m, centeredTaylorCoefficient f a k = 0 := by
  have hl (n : ℕ) : (n : ℕ∞) ≤ analyticOrderAt f a ↔ ∀ k < n, centeredTaylorCoefficient f a k = 0 := by
    simp only [centeredTaylorCoefficient_eq_zero_iff, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
  have hstep : analyticOrderAt f a ≤ (m : ℕ∞) ↔ ¬ (m + 1 : ℕ) ≤ analyticOrderAt f a := by
    rw [not_le, Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.coe_ne_top m)]
  have hsucc : (∀ k < m + 1, centeredTaylorCoefficient f a k = 0) ↔
      centeredTaylorCoefficient f a m = 0 ∧ ∀ k < m, centeredTaylorCoefficient f a k = 0 := by
    constructor
    · intro h
      exact ⟨h m (by omega), fun k hk => h k (by omega)⟩
    · rintro ⟨h₁, h₂⟩ k hk
      rcases lt_or_eq_of_le (Nat.lt_add_one_iff.mp hk) with h | rfl
      · exact h₂ k h
      · exact h₁
  rw [le_antisymm_iff, hstep, hl (m + 1), hl m, hsucc]
  tauto

/-- Math Workspace anchor: h-9fbc92e79973612c -/
theorem hasZeroOrderOn_iff_firstTaylorCoefficient {f : ℂ → ℂ} {U : Set ℂ} {a : ℂ} {m : ℕ}
    (hU : IsOpen U) (ha : a ∈ U) (hf : DifferentiableOn ℂ f U) :
    HasZeroOrderOn f U a m ↔ 0 < m ∧ centeredTaylorCoefficient f a m ≠ 0 ∧
      ∀ k < m, centeredTaylorCoefficient f a k = 0 := by
  rw [hasZeroOrderOn_iff_analyticOrderAt hU ha hf,
    analyticOrderAt_eq_firstTaylorCoefficient (hf.analyticAt (hU.mem_nhds ha))]

/-- Math Workspace anchor: h-9fbc92e79973612c -/
theorem hasZeroOrderOn_unique {f : ℂ → ℂ} {U : Set ℂ} {a : ℂ} {m n : ℕ}
    (hU : IsOpen U) (ha : a ∈ U) (hf : DifferentiableOn ℂ f U)
    (hm : HasZeroOrderOn f U a m) (hn : HasZeroOrderOn f U a n) : m = n := by
  exact ENat.coe_inj.mp (((hasZeroOrderOn_iff_analyticOrderAt hU ha hf).mp hm).2.symm.trans
    ((hasZeroOrderOn_iff_analyticOrderAt hU ha hf).mp hn).2)

/-- Math Workspace anchor: h-9fbc92e79973612c
If all the coefficients vanish, the function vanishes on the entire open disk and has no
finite positive order there. -/
theorem centeredTaylor_all_zero {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball a R))
    (hc : ∀ k, centeredTaylorCoefficient f a k = 0) :
    EqOn f 0 (ball a R) ∧ ∀ m, ¬ HasZeroOrderOn f (ball a R) a m := by
  have hs := centeredTaylor_hasFPowerSeriesOnBall (a := a) (R := R)
    (by rwa [eball_coe]) (ENNReal.coe_pos.mpr hR) (f := f)
  constructor
  · intro z hz
    have h := hs.hasSum_sub (by rwa [eball_coe])
    have hzsum : HasSum (fun _ : ℕ => (0 : ℂ)) (f z) := by simpa [hc] using h
    simpa only [Pi.zero_apply, tsum_zero] using hzsum.tsum_eq.symm
  · intro m hm
    exact ((hasZeroOrderOn_iff_firstTaylorCoefficient isOpen_ball (mem_ball_self hR) hf).mp hm).2.1 (hc m)

/-- Math Workspace anchor: h-9fbc92e79973612c
The first nonzero Taylor term gives the analytic factor on the full disk and a nonvanishing
factor bounded above and below on a smaller disk. -/
theorem centeredTaylor_first_factor {f : ℂ → ℂ} {a : ℂ} {R : ℝ≥0} {m : ℕ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball a R))
    (hm : centeredTaylorCoefficient f a m ≠ 0) (hl : ∀ k < m, centeredTaylorCoefficient f a k = 0) :
    let G := centeredSeriesTail a (centeredTaylorCoefficient f a) m
    AnalyticOnNhd ℂ G (ball a R) ∧ EqOn f (fun z => (z - a) ^ m * G z) (ball a R) ∧
      G a = centeredTaylorCoefficient f a m ∧
      ∃ r ∈ Ioo 0 (R : ℝ), ∀ z ∈ ball a r,
        ‖centeredTaylorCoefficient f a m‖ / 2 < ‖G z‖ ∧ ‖G z‖ < 3 * ‖centeredTaylorCoefficient f a m‖ / 2 := by
  let c := centeredTaylorCoefficient f a
  let G := centeredSeriesTail a c m
  have hs := centeredTaylor_hasFPowerSeriesOnBall (a := a) (R := R)
    (by rwa [eball_coe]) (ENNReal.coe_pos.mpr hR) (f := f)
  have hG : AnalyticOnNhd ℂ G (ball a R) := by
    simpa only [eball_coe] using (centeredSeriesTail_hasFPowerSeriesOnBall hs m).analyticOnNhd
  have hcenter : G a = c m := centeredSeriesTail_at_center a c m
  refine ⟨hG, ?_, hcenter, ?_⟩
  · intro z hz
    have he := powerSeries_eq_partialSum_add_tail hs (by rwa [eball_coe]) m
    change f z = powerSeriesPartialSum a c m z + (z - a) ^ m * G z at he
    have hp : powerSeriesPartialSum a c m z = 0 := by
      unfold powerSeriesPartialSum
      exact Finset.sum_eq_zero fun k hk => by
        change centeredTaylorCoefficient f a k * (z - a) ^ k = 0
        rw [hl k (Finset.mem_range.mp hk), zero_mul]
    simpa only [hp, zero_add] using he
  · have hpos : 0 < ‖c m‖ / 2 := half_pos (norm_pos_iff.mpr hm)
    have hcont := (hG a (mem_ball_self hR)).continuousAt
    have hne : ∀ᶠ z in 𝓝 a, ‖G z - c m‖ < ‖c m‖ / 2 := by
      simpa only [mem_ball, dist_eq_norm, hcenter] using hcont.tendsto.eventually (ball_mem_nhds (G a) hpos)
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp hne
    obtain ⟨s, hs, hsr⟩ := exists_between (lt_min hr (show (0 : ℝ) < R from hR))
    refine ⟨s, ⟨hs, hsr.trans_le (min_le_right _ _)⟩, fun z hz => ?_⟩
    have h := hb z (ball_subset_ball (hsr.le.trans (min_le_left _ _)) hz)
    have h₁ := norm_sub_norm_le (G z) (c m)
    have h₂ := norm_sub_norm_le (c m) (G z)
    rw [norm_sub_rev] at h₂
    constructor <;> linarith

/-- Math Workspace anchor: h-38605d661a352add -/
theorem holomorphic_zeros_no_accumulation {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsConnected U) (hf : DifferentiableOn ℂ f U) (hne : ¬ EqOn f 0 U) {a : ℂ} (ha : a ∈ U) :
    ¬ AccPt a (𝓟 {z ∈ U | f z = 0}) := by
  intro h
  exact hne ((hf.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero hconn.isPreconnected ha
    ((accPt_iff_frequently_nhdsNE.mp h).mono fun _ hz => hz.2))

/-- Math Workspace anchor: h-38605d661a352add -/
theorem holomorphic_zero_has_finite_order {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsConnected U) (hf : DifferentiableOn ℂ f U) (hne : ¬ EqOn f 0 U)
    {a : ℂ} (ha : a ∈ U) (hz : f a = 0) :
    ∃! m, HasZeroOrderOn f U a m ∧ IsIsolatedZeroOn f U a := by
  have hfa := hf.analyticAt (hU.mem_nhds ha)
  have horder : analyticOrderAt f a ≠ ⊤ := by
    intro he
    exact hne ((hf.analyticOnNhd hU).eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn.isPreconnected ha
      (analyticOrderAt_eq_top.mp he))
  have hm : HasZeroOrderOn f U a (analyticOrderNatAt f a) := by
    have hpos : 0 < (analyticOrderNatAt f a : ℕ∞) := by
      rw [Nat.cast_analyticOrderNatAt horder]
      exact pos_of_ne_zero (hfa.analyticOrderAt_ne_zero.mpr hz)
    rw [hasZeroOrderOn_iff_analyticOrderAt hU ha hf, Nat.cast_analyticOrderNatAt horder]
    exact ⟨by exact_mod_cast hpos, rfl⟩
  exact ⟨_, ⟨hm, hm.isolated⟩, fun _ hn => hasZeroOrderOn_unique hU ha hf hn.1 hm⟩

end MathLibrary.ComplexAnalysis
