import MathLibrary.Analysis.FunctionSequences
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Examples of uniform convergence and integration

The index `k : ℕ` denotes textbook term number `k+1`. All integrability
claims on a closed interval refer to the Darboux integral.
-/

open Filter Finset Set
open scoped Topology BigOperators

namespace MathLibrary.Analysis

/-! ## A geometric series and termwise integration -/

/-- The terms `x^(k-1)/2^k`, indexed from zero. -/
noncomputable def half_geometric_term (k : ℕ) (x : ℝ) : ℝ :=
  x ^ k / (2 : ℝ) ^ (k + 1)

private theorem half_geometric_term_as_power (k : ℕ) (x : ℝ) :
    half_geometric_term k x = (1 / 2 : ℝ) * (x / 2) ^ k := by
  rw [half_geometric_term, div_pow, pow_succ]
  ring

/-- The geometric function series converges uniformly on the closed unit
interval to `x ↦ 1/(2-x)`, by its summable geometric majorant. -/
theorem half_geometric_series_uniform :
    TendstoUniformlyOn (fun N x ↦ ∑ k ∈ range N, half_geometric_term k x)
      (fun x ↦ 1 / (2 - x)) atTop (Set.Icc (0 : ℝ) 1) := by
  let M (k : ℕ) := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_norm_lt_one (by norm_num [Real.norm_eq_abs])
  have hM : Summable M := hgeom.mul_left (1 / 2 : ℝ)
  have hdom (k : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      ‖half_geometric_term k x‖ ≤ M k := by
    have hx0 : 0 ≤ x / 2 := div_nonneg hx.1 (by norm_num)
    have hxhalf : x / 2 ≤ 1 / 2 := by linarith [hx.2]
    rw [Real.norm_eq_abs, half_geometric_term_as_power, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxhalf _) (by norm_num)
  refine (tendstoUniformlyOn_tsum_nat hM hdom).congr_right ?_
  intro x hx
  have hx0 : 0 ≤ x / 2 := div_nonneg hx.1 (by norm_num)
  have hratio : ‖x / 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    linarith [hx.2]
  have hsum : HasSum (fun k ↦ half_geometric_term k x) ((1 / 2 : ℝ) * (1 - x / 2)⁻¹) := by
    simpa only [half_geometric_term_as_power] using
      (hasSum_geometric_of_norm_lt_one hratio).mul_left (1 / 2 : ℝ)
  change (∑' k, half_geometric_term k x) = 1 / (2 - x)
  rw [hsum.tsum_eq, show 1 - x / 2 = (2 - x) / 2 by ring, inv_div]
  ring

/-- Integrating the uniformly convergent geometric function series term by
term gives `log 2` as the sum of `1/(k 2^k)`. -/
theorem half_weighted_reciprocals_hasSum_log_two_by_integration :
    HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1))) (Real.log 2) := by
  let p (N : ℕ) (x : ℝ) := ∑ k ∈ range N, half_geometric_term k x
  let f (x : ℝ) := 1 / (2 - x)
  have hcont (k : ℕ) : Continuous (half_geometric_term k) := by
    unfold half_geometric_term
    fun_prop
  have hp (N : ℕ) : Continuous (p N) := continuous_finset_sum _ fun k _ ↦ hcont k
  have hp_int (N : ℕ) : Darboux.IntegrableOn (p N) 0 1 :=
    Darboux.integrableOn_of_continuousOn zero_le_one (hp N).continuousOn
  have hunif : TendstoUniformlyOn p f atTop (Set.Icc (0 : ℝ) 1) :=
    half_geometric_series_uniform
  have hlim := darboux_integral_uniform_limit zero_le_one hp_int hunif
  have hpartial (N : ℕ) : Darboux.lowerIntegral (p N) 0 1 =
      ∑ k ∈ range N, 1 / (((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) := by
    rw [← Darboux.orientedIntegral_of_le zero_le_one,
      Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn (hp N).continuousOn]
    unfold p
    rw [intervalIntegral.integral_finset_sum (fun k _ ↦ (hcont k).intervalIntegrable 0 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (∫ x in (0 : ℝ)..1, x ^ k / (2 : ℝ) ^ (k + 1)) = _
    rw [intervalIntegral.integral_div, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
    exact div_div _ _ _
  let G (x : ℝ) := -Real.log (2 - x)
  have hG (x : ℝ) (hx : x ≤ 1) : HasDerivAt G (f x) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 - y) (-1) x := by
      simpa using (hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x)
    have ht : 2 - x ≠ 0 := by linarith
    simpa [G, f, one_div, neg_div] using (hlin.log ht).neg
  have hfinal : Darboux.lowerIntegral f 0 1 = Real.log 2 := by
    rw [Darboux.lowerIntegral_eq_sub_of_hasDerivAt hlim.1
      (fun x hx ↦ (hG x hx.2).continuousAt.continuousWithinAt)
      (fun x hx ↦ hG x hx.2.le)]
    norm_num [G]
  have hnonneg (k : ℕ) : 0 ≤ 1 / (((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) := by positivity
  apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr
  simpa only [hpartial, hfinal] using hlim.2.2


/-! ## Rational peaks with vanishing integral -/

/-- The functions `nx/(1+n²x²)`, with zero-based sequence indices. -/
noncomputable def scaled_rational_peak (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1) * x / (1 + (((n : ℝ) + 1) * x) ^ 2)

private theorem scaled_rational_peak_continuous (n : ℕ) : Continuous (scaled_rational_peak n) := by
  unfold scaled_rational_peak
  have hlin : Continuous fun x : ℝ ↦ ((n : ℝ) + 1) * x := continuous_const.mul continuous_id
  exact hlin.div (continuous_const.add (hlin.pow 2)) (fun x ↦ by positivity)

private theorem scaled_rational_peak_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ scaled_rational_peak n x := by
  unfold scaled_rational_peak
  positivity

private theorem scaled_rational_peak_le_half (n : ℕ) (x : ℝ) :
    scaled_rational_peak n x ≤ 1 / 2 := by
  unfold scaled_rational_peak
  refine (div_le_iff₀ (by positivity)).mpr ?_
  nlinarith only [sq_nonneg (((n : ℝ) + 1) * x - 1)]

private theorem scaled_rational_peak_le_inv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    scaled_rational_peak n x ≤ 1 / (((n : ℝ) + 1) * x) := by
  unfold scaled_rational_peak
  have hy : 0 < ((n : ℝ) + 1) * x := by positivity
  exact (div_le_div_iff₀ (by positivity) hy).mpr (by nlinarith)

/-- Splitting the integration interval at `1/√n` gives the textbook's bound
`3/(2√n)` for the Darboux integral of the rational peak. -/
theorem scaled_rational_peak_integral_bound (n : ℕ) :
    Darboux.IntegrableOn (scaled_rational_peak n) 0 1 ∧
      0 ≤ Darboux.lowerIntegral (scaled_rational_peak n) 0 1 ∧
      Darboux.lowerIntegral (scaled_rational_peak n) 0 1 ≤ (3 / 2 : ℝ) / Real.sqrt ((n : ℝ) + 1) := by
  let t : ℝ := (n : ℝ) + 1
  let s := Real.sqrt t
  let r := 1 / s
  let g := scaled_rational_peak n
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hs₁ : 1 ≤ s := (Real.le_sqrt zero_le_one ht.le).mpr (by simpa using ht₁)
  have hr : 0 < r := one_div_pos.mpr hs
  have hr₁ : r ≤ 1 := (div_le_one₀ hs).mpr hs₁
  have htr : t * r = s := by
    change t * (1 / s) = s
    rw [← Real.sq_sqrt ht.le]
    change s ^ 2 * (1 / s) = s
    field_simp
  have hc := scaled_rational_peak_continuous n
  have hi : Darboux.IntegrableOn g 0 1 :=
    Darboux.integrableOn_of_continuousOn zero_le_one hc.continuousOn
  have hbridge : Darboux.lowerIntegral g 0 1 = ∫ x in (0 : ℝ)..1, g x := by
    rw [← Darboux.orientedIntegral_of_le zero_le_one,
      Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn hc.continuousOn]
  have hi₁ : IntervalIntegrable g MeasureTheory.volume 0 r := hc.intervalIntegrable 0 r
  have hi₂ : IntervalIntegrable g MeasureTheory.volume r 1 := hc.intervalIntegrable r 1
  have h₁ : (∫ x in (0 : ℝ)..r, g x) ≤ ∫ _ : ℝ in (0 : ℝ)..r, (1 / 2 : ℝ) :=
    intervalIntegral.integral_mono_on hr.le hi₁ (continuous_const.intervalIntegrable 0 r)
      (fun x _ ↦ scaled_rational_peak_le_half n x)
  have h₂ : (∫ x in r..(1 : ℝ), g x) ≤ ∫ _ : ℝ in r..(1 : ℝ), (1 / (t * r)) :=
    intervalIntegral.integral_mono_on hr₁ hi₂ (continuous_const.intervalIntegrable r 1)
      (fun x hx ↦
        (scaled_rational_peak_le_inv n (hr.trans_le hx.1)).trans
          (one_div_le_one_div_of_le (mul_pos ht hr) (mul_le_mul_of_nonneg_left hx.1 ht.le)))
  have hfirst : (∫ _ : ℝ in (0 : ℝ)..r, (1 / 2 : ℝ)) = r * (1 / 2) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hsecond : (∫ _ : ℝ in r..(1 : ℝ), (1 / (t * r))) = (1 - r) * (1 / (t * r)) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hl : (0 : ℝ) ≤ ∫ x in (0 : ℝ)..1, g x :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ hx ↦ scaled_rational_peak_nonneg n hx.1)
  refine ⟨hi, by rw [hbridge]; exact hl, ?_⟩
  rw [hbridge, ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  calc
    _ ≤ r * (1 / 2) + (1 - r) * (1 / (t * r)) := by
      rw [← hfirst, ← hsecond]
      exact add_le_add h₁ h₂
    _ ≤ r * (1 / 2) + 1 / (t * r) := by
      have hsup := mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) hr.le)
        (by positivity : 0 ≤ 1 / (t * r))
      rw [one_mul] at hsup
      linarith only [hsup]
    _ = _ := by
      rw [htr]
      change (1 / s) * (1 / 2) + 1 / s = (3 / 2) / s
      ring

/-- On the unit interval the rational peaks have pointwise limit zero and
maximum error `1/2`, so convergence is not uniform there. On every
`[a,1]` with `0<a≤1` they converge uniformly, and their integrals tend to zero. -/
theorem scaled_rational_peak_limits :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ scaled_rational_peak n x) atTop (𝓝 0)) ∧
      (∀ n, IsGreatest (Set.range (fun x : Set.Icc (0 : ℝ) 1 ↦ |scaled_rational_peak n x|))
        (1 / 2)) ∧
      ¬ TendstoUniformlyOn scaled_rational_peak (fun _ ↦ 0) atTop (Set.Icc (0 : ℝ) 1) ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 →
        TendstoUniformlyOn scaled_rational_peak (fun _ ↦ 0) atTop (Set.Icc a 1)) ∧
      Tendsto (fun n ↦ Darboux.lowerIntegral (scaled_rational_peak n) 0 1) atTop (𝓝 0) := by
  have hrec : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlocal (a : ℝ) (ha : 0 < a) (_ha₁ : a ≤ 1) :
      TendstoUniformlyOn scaled_rational_peak (fun _ ↦ 0) atTop (Set.Icc a 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    have hb : Tendsto (fun n : ℕ ↦ (1 / a) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hrec.const_mul (1 / a)
    filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn x hx
    have hx0 := ha.trans_le hx.1
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (scaled_rational_peak_nonneg n hx0.le)]
    calc
      scaled_rational_peak n x ≤ 1 / (((n : ℝ) + 1) * x) := scaled_rational_peak_le_inv n hx0
      _ ≤ 1 / (((n : ℝ) + 1) * a) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hx.1 (by positivity))
      _ = (1 / a) * (1 / ((n : ℝ) + 1)) := by
        rw [one_div_mul_one_div, mul_comm a]
      _ < ε := hn
  have hmax (n : ℕ) :
      IsGreatest (Set.range (fun x : Set.Icc (0 : ℝ) 1 ↦ |scaled_rational_peak n x|)) (1 / 2) := by
    let t : ℝ := (n : ℝ) + 1
    let s := 1 / t
    have ht : 0 < t := by dsimp [t]; positivity
    have ht₁ : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨(one_div_pos.mpr ht).le, (div_le_one₀ ht).mpr ht₁⟩
    refine ⟨⟨⟨s, hs⟩, ?_⟩, ?_⟩
    · have hts : t * s = 1 := by dsimp [s]; field_simp
      change |t * s / (1 + (t * s) ^ 2)| = 1 / 2
      rw [hts]
      norm_num
    · rintro _ ⟨x, rfl⟩
      change |scaled_rational_peak n (x : ℝ)| ≤ 1 / 2
      rw [abs_of_nonneg (scaled_rational_peak_nonneg n x.2.1)]
      exact scaled_rational_peak_le_half n x
  refine ⟨?_, hmax, ?_, hlocal, ?_⟩
  · intro x hx
    rcases hx.1.eq_or_lt with hzero | xpos
    · subst x
      simpa only [scaled_rational_peak, mul_zero, zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
    · exact (hlocal x xpos hx.2).tendsto_at (⟨le_rfl, hx.2⟩ : x ∈ Set.Icc x 1)
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h (1 / 4) (by norm_num))
    obtain ⟨x, hx⟩ := (hmax N).1
    change |scaled_rational_peak N (x : ℝ)| = 1 / 2 at hx
    have hnear := hN N le_rfl x x.2
    rw [Real.dist_eq, zero_sub, abs_neg, hx] at hnear
    norm_num at hnear
  · have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hs := Real.tendsto_sqrt_atTop.comp ht
    have hinv : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hs).const_mul (3 / 2 : ℝ)
    exact squeeze_zero (fun n ↦ (scaled_rational_peak_integral_bound n).2.1)
      (fun n ↦ (scaled_rational_peak_integral_bound n).2.2) hinv


/-! ## Triangular spikes with fixed area -/

/-- The triangular spike of height `2n` and base `[0,1/n]`, with its index
shifted to start at zero. -/
noncomputable def triangular_integral_spike (n : ℕ) (x : ℝ) : ℝ :=
  let t : ℝ := (n : ℝ) + 1
  4 * t ^ 2 * max 0 (min x (1 / t - x))

/-- Closed adjacent intervals give the two affine pieces and the zero tail.
The formulas agree at both shared endpoints. -/
theorem triangular_integral_spike_pieces (n : ℕ) :
    let t : ℝ := (n : ℝ) + 1
    let a : ℝ := 1 / (2 * t)
    let b : ℝ := 1 / t
    (∀ x ∈ Set.Icc 0 a, triangular_integral_spike n x = 4 * t ^ 2 * x) ∧
      (∀ x ∈ Set.Icc a b, triangular_integral_spike n x = 4 * t ^ 2 * (b - x)) ∧
      (∀ x ∈ Set.Ici b, triangular_integral_spike n x = 0) := by
  intro t a b
  have hba : b = 2 * a := by
    have ht : t ≠ 0 := by dsimp [t]; positivity
    change (1 : ℝ) / t = 2 * (1 / (2 * t))
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change 4 * t ^ 2 * max 0 (min x (b - x)) = _
    rw [min_eq_left (by linarith only [hba, hx.2]), max_eq_right hx.1]
  · intro x hx
    change 4 * t ^ 2 * max 0 (min x (b - x)) = _
    rw [min_eq_right (by linarith only [hba, hx.1]), max_eq_right (sub_nonneg.mpr hx.2)]
  · intro x hx
    change 4 * t ^ 2 * max 0 (min x (b - x)) = 0
    rw [max_eq_left ((min_le_right x (b - x)).trans (sub_nonpos.mpr hx)), mul_zero]

private theorem triangular_integral_spike_continuous (n : ℕ) : Continuous (triangular_integral_spike n) := by
  unfold triangular_integral_spike
  fun_prop

/-- Every spike is Darboux integrable with integral one, obtained by
integrating the two affine pieces and the zero tail. -/
theorem triangular_integral_spike_integral (n : ℕ) :
    Darboux.IntegrableOn (triangular_integral_spike n) 0 1 ∧
      Darboux.lowerIntegral (triangular_integral_spike n) 0 1 = 1 := by
  let t : ℝ := (n : ℝ) + 1
  let a : ℝ := 1 / (2 * t)
  let b : ℝ := 1 / t
  let h := triangular_integral_spike n
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := one_div_le_one_div_of_le ht (by linarith)
  have hb₁ : b ≤ 1 := (div_le_one₀ ht).mpr ht₁
  have hc : Continuous h := triangular_integral_spike_continuous n
  have hp := triangular_integral_spike_pieces n
  refine ⟨Darboux.integrableOn_of_continuousOn zero_le_one hc.continuousOn, ?_⟩
  rw [← Darboux.orientedIntegral_of_le zero_le_one,
    Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn hc.continuousOn]
  have ha_area : (∫ x in (0 : ℝ)..a, h x) = 1 / 2 := by
    calc
      _ = ∫ x in (0 : ℝ)..a, 4 * t ^ 2 * x :=
        intervalIntegral.integral_congr (by simpa only [uIcc_of_le ha] using hp.1)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        dsimp [a]
        field_simp
        ring
  have hb_area : (∫ x in a..b, h x) = 1 / 2 := by
    calc
      _ = ∫ x in a..b, 4 * t ^ 2 * (b - x) :=
        intervalIntegral.integral_congr (by simpa only [uIcc_of_le hab] using hp.2.1)
      _ = _ := by
        have hconst : IntervalIntegrable (fun _ : ℝ ↦ b) MeasureTheory.volume a b :=
          continuous_const.intervalIntegrable a b
        have hid : IntervalIntegrable (fun x : ℝ ↦ x) MeasureTheory.volume a b :=
          continuous_id.intervalIntegrable a b
        have hsub : (∫ x in a..b, b - x) = (∫ _ : ℝ in a..b, b) - ∫ x in a..b, x :=
          intervalIntegral.integral_sub hconst hid
        rw [intervalIntegral.integral_const_mul, hsub, intervalIntegral.integral_const, integral_id]
        simp only [smul_eq_mul]
        dsimp [a,b]
        field_simp
        ring
  have hz_area : (∫ x in b..(1 : ℝ), h x) = 0 := by
    calc
      _ = ∫ _ in b..(1 : ℝ), (0 : ℝ) := intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hb₁] at hx
        exact hp.2.2 x hx.1
      _ = _ := by simp
  have hleft : (∫ x in (0 : ℝ)..a, h x) + (∫ x in a..b, h x) = ∫ x in (0 : ℝ)..b, h x :=
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
      (hc.intervalIntegrable a b)
  have hright : (∫ x in (0 : ℝ)..b, h x) + (∫ x in b..(1 : ℝ), h x) =
      ∫ x in (0 : ℝ)..1, h x :=
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b)
      (hc.intervalIntegrable b 1)
  rw [← hright, ← hleft, ha_area, hb_area, hz_area]
  norm_num

/-- Continuous spikes tend pointwise to zero on the unit interval, but their
Darboux integrals do not tend to the integral of the zero function. -/
theorem triangular_integral_spike_counterexample :
    (∀ n, Continuous (triangular_integral_spike n)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ triangular_integral_spike n x) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun n ↦ Darboux.lowerIntegral (triangular_integral_spike n) 0 1) atTop
        (𝓝 (Darboux.lowerIntegral (fun _ ↦ 0) 0 1)) := by
  refine ⟨triangular_integral_spike_continuous, ?_, ?_⟩
  · intro x hx
    rcases hx.1.eq_or_lt with hzero | xpos
    · subst x
      have hpoint (n : ℕ) : triangular_integral_spike n 0 = 0 := by
        dsimp only [triangular_integral_spike]
        rw [sub_zero, min_eq_left (by positivity), max_self, mul_zero]
      simpa only [hpoint] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
      have hevent : (fun n : ℕ ↦ triangular_integral_spike n x) =ᶠ[atTop] (fun _ ↦ 0) := by
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have ht : 0 < (n : ℝ) + 1 := by positivity
        have hxgt : 1 / x < (n : ℝ) + 1 := by linarith
        have hprod : 1 < ((n : ℝ) + 1) * x := by
          simpa only [mul_comm] using (div_lt_iff₀ xpos).mp hxgt
        exact (triangular_integral_spike_pieces n).2.2 x ((div_le_iff₀ ht).mpr
          (by simpa only [mul_comm] using hprod.le))
      exact (tendsto_congr' hevent).mpr tendsto_const_nhds
  · intro h
    have hzero : Darboux.lowerIntegral (fun _ ↦ 0) 0 1 = 0 := by
      rw [← Darboux.orientedIntegral_of_le zero_le_one,
        Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn continuous_const.continuousOn]
      simp
    have hone (n : ℕ) : Darboux.lowerIntegral (triangular_integral_spike n) 0 1 = 1 :=
      (triangular_integral_spike_integral n).2
    have h' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
      simpa only [hzero, hone] using h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')

end MathLibrary.Analysis
