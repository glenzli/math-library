import MathLibrary.Analysis.DarbouxProperties
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The alternating harmonic sum by finite Darboux integration -/

open Set Filter Finset
open scoped BigOperators Topology

namespace MathLibrary.Analysis

open Darboux (IntegrableOn integrableOn_of_continuousOn orientedIntegral
  orientedIntegral_eq_intervalIntegral_of_continuousOn orientedIntegral_mono_on)

noncomputable def alternating_harmonic_partial_sum (N : ℕ) : ℝ :=
  ∑ k ∈ range N, (-1 : ℝ) ^ k / ((k : ℝ) + 1)

private theorem finite_geometric_reciprocal (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 / (1 + x) = (∑ k ∈ range N, (-1 : ℝ) ^ k * x ^ k) + (-1 : ℝ) ^ N * (x ^ N / (1 + x)) := by
  have hgeom : (∑ k ∈ range N, (-1 : ℝ) ^ k * x ^ k) * (1 + x) = 1 - (-1 : ℝ) ^ N * x ^ N := by
    have hsum : (∑ k ∈ range N, (-x) ^ k) = ∑ k ∈ range N, (-1 : ℝ) ^ k * x ^ k :=
      Finset.sum_congr rfl fun k _ => neg_pow x k
    have hg := geom_sum_mul_neg (-x) N
    rwa [hsum, neg_pow x N, sub_neg_eq_add] at hg
  have hden : 1 + x ≠ 0 := by linarith
  field_simp [hden]
  linarith only [hgeom]

private theorem integral_reciprocal_one_add :
    ∫ x : ℝ in (0 : ℝ)..1, 1 / (1 + x) = Real.log 2 := by
  simp_rw [one_div, add_comm (1 : ℝ)]
  rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => t⁻¹) 1]
  norm_num [integral_inv_of_pos]

private theorem integral_unit_pow (N : ℕ) :
    ∫ x : ℝ in (0 : ℝ)..1, x ^ N = 1 / ((N : ℝ) + 1) := by
  rw [integral_pow]
  norm_num [pow_succ]

private theorem integral_finite_geometric (N : ℕ) :
    (∫ x : ℝ in (0 : ℝ)..1, ∑ k ∈ range N, (-1 : ℝ) ^ k * x ^ k) =
      alternating_harmonic_partial_sum N := by
  have h (k : ℕ) : Continuous (fun x : ℝ => (-1 : ℝ) ^ k * x ^ k) := by fun_prop
  rw [intervalIntegral.integral_finset_sum (fun k _ => (h k).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_unit_pow]
  simp [div_eq_mul_inv]

/-- Integrating the finite geometric identity gives the exact Darboux
remainder and the two-sided bound on its signed value. -/
theorem alternating_harmonic_integral_remainder (N : ℕ) :
    let S := alternating_harmonic_partial_sum N
    let R := orientedIntegral (fun x : ℝ => x ^ N / (1 + x)) 0 1
    Real.log 2 = S + (-1 : ℝ) ^ N * R ∧
      (-1 : ℝ) ^ N * (Real.log 2 - S) = R ∧
      1 / (2 * ((N : ℝ) + 1)) ≤ (-1 : ℝ) ^ N * (Real.log 2 - S) ∧
        (-1 : ℝ) ^ N * (Real.log 2 - S) ≤ 1 / ((N : ℝ) + 1) := by
  intro S R
  let p (x : ℝ) := ∑ k ∈ range N, (-1 : ℝ) ^ k * x ^ k
  let q (x : ℝ) := x ^ N / (1 + x)
  let l (x : ℝ) := (1 / 2 : ℝ) * x ^ N
  let z (x : ℝ) := x ^ N
  have hden (x : ℝ) (hx : x ∈ Set.uIcc (0 : ℝ) 1) : 1 + x ≠ 0 := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    linarith [hx.1]
  have hp : Continuous p := continuous_finset_sum _ fun _ _ => by fun_prop
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hl : Continuous l := by dsimp [l]; fun_prop
  have hq : ContinuousOn q (Set.uIcc (0 : ℝ) 1) := by
    exact hz.continuousOn.div (by fun_prop) hden
  have hf : EqOn (fun x : ℝ => 1 / (1 + x)) (fun x => p x + (-1 : ℝ) ^ N * q x) (Set.uIcc (0 : ℝ) 1) := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact finite_geometric_reciprocal N hx.1
  have hscaled : ContinuousOn (fun x => (-1 : ℝ) ^ N * q x) (Set.uIcc (0 : ℝ) 1) :=
    continuousOn_const.mul hq
  have hg : ContinuousOn (fun x : ℝ => 1 / (1 + x)) (Set.uIcc (0 : ℝ) 1) :=
    continuousOn_const.div (by fun_prop) hden
  have hLog : orientedIntegral (fun x : ℝ => 1 / (1 + x)) 0 1 = Real.log 2 :=
    (orientedIntegral_eq_intervalIntegral_of_continuousOn hg).trans integral_reciprocal_one_add
  have hPart : orientedIntegral p 0 1 = S :=
    (orientedIntegral_eq_intervalIntegral_of_continuousOn hp.continuousOn).trans
      (integral_finite_geometric N)
  have hsum : Real.log 2 = S + (-1 : ℝ) ^ N * R := by
    rw [← hLog, ← hPart, orientedIntegral_eq_intervalIntegral_of_continuousOn hg,
      orientedIntegral_eq_intervalIntegral_of_continuousOn hp.continuousOn,
      intervalIntegral.integral_congr hf,
      intervalIntegral.integral_add (hp.intervalIntegrable 0 1) hscaled.intervalIntegrable,
      intervalIntegral.integral_const_mul, ← orientedIntegral_eq_intervalIntegral_of_continuousOn hq]
  have hsign : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
  have hsigned : (-1 : ℝ) ^ N * (Real.log 2 - S) = R := by
    rw [hsum, add_sub_cancel_left, ← mul_assoc, hsign, one_mul]
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : l x ≤ q x ∧ q x ≤ z x := by
    have hpos : 0 < 1 + x := by linarith [hx.1]
    have hn : 0 ≤ x ^ N := pow_nonneg hx.1 N
    constructor
    · change (1 / 2 : ℝ) * x ^ N ≤ x ^ N / (1 + x)
      apply (le_div_iff₀ hpos).mpr
      nlinarith only [mul_nonneg hn (sub_nonneg.mpr hx.2)]
    · change x ^ N / (1 + x) ≤ x ^ N
      exact (div_le_iff₀ hpos).mpr (by nlinarith only [mul_nonneg hn hx.1])
  have hIl := integrableOn_of_continuousOn zero_le_one hl.continuousOn
  have hIz := integrableOn_of_continuousOn zero_le_one hz.continuousOn
  have hIq : IntegrableOn q 0 1 := by
    apply integrableOn_of_continuousOn zero_le_one
    rwa [← Set.uIcc_of_le zero_le_one]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hL := orientedIntegral_mono_on hIl hIq h0 h1 zero_le_one (fun x hx => (hpoint x hx).1)
  have hU := orientedIntegral_mono_on hIq hIz h0 h1 zero_le_one (fun x hx => (hpoint x hx).2)
  have hlsum : orientedIntegral l 0 1 = 1 / (2 * ((N : ℝ) + 1)) := by
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hl.continuousOn]
    change (∫ x : ℝ in (0 : ℝ)..1, (1 / 2 : ℝ) * x ^ N) = _
    rw [intervalIntegral.integral_const_mul, integral_unit_pow, one_div_mul_one_div]
  have hzsum : orientedIntegral z 0 1 = 1 / ((N : ℝ) + 1) := by
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hz.continuousOn]
    exact integral_unit_pow N
  refine ⟨hsum, hsigned, ?_, ?_⟩
  · rw [hsigned, ← hlsum]
    exact hL
  · rw [hsigned, ← hzsum]
    exact hU

/-- The alternating harmonic series converges in its given order to log two. -/
theorem alternating_harmonic_tendsto_log_two :
    Tendsto alternating_harmonic_partial_sum atTop (𝓝 (Real.log 2)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat)
  intro N
  obtain ⟨_, _, hLo, hHi⟩ := alternating_harmonic_integral_remainder N
  change 1 / (2 * ((N : ℝ) + 1)) ≤
    (-1 : ℝ) ^ N * (Real.log 2 - alternating_harmonic_partial_sum N) at hLo
  change (-1 : ℝ) ^ N * (Real.log 2 - alternating_harmonic_partial_sum N) ≤
    1 / ((N : ℝ) + 1) at hHi
  have hp : 0 ≤ (-1 : ℝ) ^ N * (Real.log 2 - alternating_harmonic_partial_sum N) :=
    le_trans (by positivity) hLo
  rw [← abs_of_nonneg hp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hHi
  simpa only [Real.dist_eq, abs_sub_comm] using hHi

/-- At zero-based index `k`, take the positive or negative term of its pair. -/
noncomputable def paired_harmonic_term (u v : ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 0 then u / (((k / 2 : ℕ) : ℝ) + 1) else -(v / (((k / 2 : ℕ) : ℝ) + 1))

noncomputable def paired_harmonic_partial_sum (u v : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, paired_harmonic_term u v k

private theorem paired_harmonic_term_even (u v : ℝ) (m : ℕ) :
    paired_harmonic_term u v (2 * m) = u / ((m : ℝ) + 1) := by
  have hdiv : (2 * m) / 2 = m := by omega
  simp [paired_harmonic_term, hdiv]

private theorem paired_harmonic_term_odd (u v : ℝ) (m : ℕ) :
    paired_harmonic_term u v (2 * m + 1) = -(v / ((m : ℝ) + 1)) := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [paired_harmonic_term, hdiv]

/-- The even partial sums group into complete pairs. The odd partial sums
have one additional positive term. -/
theorem paired_harmonic_partial_sums {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (m : ℕ) :
    let H := ∑ k ∈ range m, (1 : ℝ) / ((k : ℝ) + 1)
    paired_harmonic_partial_sum u v (2 * m) = (u - v) * H ∧
      paired_harmonic_partial_sum u v (2 * m + 1) = (u - v) * H + u / ((m : ℝ) + 1) ∧
        (∑ k ∈ range (2 * m), |paired_harmonic_term u v k|) = (u + v) * H := by
  intro Hm
  let H (m : ℕ) : ℝ := ∑ k ∈ range m, 1 / ((k : ℝ) + 1)
  have hstep (m : ℕ) : H (m + 1) = H m + 1 / ((m : ℝ) + 1) := sum_range_succ _ _
  have hEven (m : ℕ) : paired_harmonic_partial_sum u v (2 * m) = (u - v) * H m := by
    induction m with
    | zero => simp [paired_harmonic_partial_sum, H]
    | succ m ih =>
      have hm : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [hm, paired_harmonic_partial_sum, sum_range_succ, sum_range_succ,
        ← paired_harmonic_partial_sum, ih, paired_harmonic_term_even, paired_harmonic_term_odd,
        hstep]
      ring
  have hOdd : paired_harmonic_partial_sum u v (2 * m + 1) =
      (u - v) * H m + u / ((m : ℝ) + 1) := by
    rw [paired_harmonic_partial_sum, sum_range_succ, ← paired_harmonic_partial_sum,
      hEven, paired_harmonic_term_even]
  have hAbs (m : ℕ) : (∑ k ∈ range (2 * m), |paired_harmonic_term u v k|) = (u + v) * H m := by
    induction m with
    | zero => simp [H]
    | succ m ih =>
      have hm : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [hm, sum_range_succ, sum_range_succ, ih, paired_harmonic_term_even, paired_harmonic_term_odd,
        abs_of_nonneg (div_nonneg hu (by positivity)), abs_neg,
        abs_of_nonneg (div_nonneg hv (by positivity)), hstep]
      ring
  exact ⟨hEven m, hOdd, hAbs m⟩

/-- The paired reciprocal series is absolutely convergent only for the
zero pair, converges to zero for equal coefficients, and diverges with the
sign of their difference otherwise. -/
theorem paired_harmonic_series_classification {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Summable (fun k => |paired_harmonic_term u v k|) ↔ u = 0 ∧ v = 0) ∧
      (u = v → Tendsto (paired_harmonic_partial_sum u v) atTop (𝓝 0)) ∧
      (v < u → Tendsto (paired_harmonic_partial_sum u v) atTop atTop) ∧
      (u < v → Tendsto (paired_harmonic_partial_sum u v) atTop atBot) := by
  let H (m : ℕ) : ℝ := ∑ k ∈ range m, 1 / ((k : ℝ) + 1)
  have hH : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hDiv : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨2 * b, ?_⟩
    intro n hn
    omega
  have hHDiv : Tendsto (fun n : ℕ => H (n / 2)) atTop atTop := hH.comp hDiv
  let e (n : ℕ) : ℝ := if n % 2 = 0 then 0 else u / (((n / 2 : ℕ) : ℝ) + 1)
  have hEge (n : ℕ) : 0 ≤ e n := by
    dsimp only [e]
    split_ifs
    · exact le_rfl
    · exact div_nonneg hu (by positivity)
  have hEle (n : ℕ) : e n ≤ u := by
    dsimp only [e]
    split_ifs
    · exact hu
    · exact div_le_self hu (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hEt : Tendsto e atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => 1 / (((n / 2 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hDiv
    have hbound : Tendsto (fun n : ℕ => u * (1 / (((n / 2 : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hb.const_mul u
    refine squeeze_zero hEge (fun n => ?_) hbound
    dsimp only [e]
    split_ifs
    · positivity
    · rw [mul_one_div]
  have hFormula (n : ℕ) : paired_harmonic_partial_sum u v n = (u - v) * H (n / 2) + e n := by
    by_cases hpar : n % 2 = 0
    · have hn : n = 2 * (n / 2) := by omega
      simpa only [e, hpar, if_pos, add_zero] using
        (congrArg (paired_harmonic_partial_sum u v) hn).trans
          (paired_harmonic_partial_sums hu hv (n / 2)).1
    · have hn : n = 2 * (n / 2) + 1 := by omega
      simpa only [e, hpar, if_neg] using
        (congrArg (paired_harmonic_partial_sum u v) hn).trans
          (paired_harmonic_partial_sums hu hv (n / 2)).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro habs
      by_contra hzero
      have hpos : 0 < u + v := by
        by_contra! hle
        exact hzero ⟨by linarith, by linarith⟩
      have hev : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
        refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b, ?_⟩
        intro n hn
        omega
      have hconv : Tendsto (fun m => ∑ k ∈ range (2 * m), |paired_harmonic_term u v k|) atTop
          (𝓝 (∑' k, |paired_harmonic_term u v k|)) := habs.hasSum.tendsto_sum_nat.comp hev
      have hAbs (m : ℕ) : (∑ k ∈ range (2 * m), |paired_harmonic_term u v k|) = (u + v) * H m :=
        (paired_harmonic_partial_sums hu hv m).2.2
      simp only [hAbs] at hconv
      exact (not_tendsto_nhds_of_tendsto_atTop (Tendsto.const_mul_atTop hpos hH) _) hconv
    · rintro ⟨rfl, rfl⟩
      simp [paired_harmonic_term]
  · intro h
    have heq : paired_harmonic_partial_sum u v = e := by
      funext n
      rw [hFormula n, h, sub_self, zero_mul, zero_add]
    rw [heq]
    exact hEt
  · intro h
    have hpos := Tendsto.const_mul_atTop (sub_pos.mpr h) hHDiv
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hpos.eventually_ge_atTop b] with n hn
    rw [hFormula n]
    exact hn.trans (le_add_of_nonneg_right (hEge n))
  · intro h
    have hneg := Tendsto.const_mul_atTop_of_neg (sub_neg.mpr h) hHDiv
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [hneg.eventually_le_atBot (b - u)] with n hn
    rw [hFormula n]
    change (u - v) * H (n / 2) ≤ b - u at hn
    linarith [hEle n]

theorem paired_harmonic_convergence_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((∃ S : ℝ, Tendsto (paired_harmonic_partial_sum u v) atTop (𝓝 S)) ↔ u = v) ∧
      (((∃ S : ℝ, Tendsto (paired_harmonic_partial_sum u v) atTop (𝓝 S)) ∧
          ¬Summable (fun k => |paired_harmonic_term u v k|)) ↔ u = v ∧ 0 < u) := by
  obtain ⟨habs, hzero, hpos, hneg⟩ := paired_harmonic_series_classification hu hv
  have hconv : (∃ S : ℝ, Tendsto (paired_harmonic_partial_sum u v) atTop (𝓝 S)) ↔ u = v := by
    refine ⟨?_, fun h => ⟨0, hzero h⟩⟩
    rintro ⟨S, hS⟩
    rcases lt_trichotomy u v with h | h | h
    · exact (not_tendsto_nhds_of_tendsto_atBot (hneg h) S hS).elim
    · exact h
    · exact (not_tendsto_nhds_of_tendsto_atTop (hpos h) S hS).elim
  refine ⟨hconv, ?_⟩
  rw [hconv, habs]
  constructor
  · rintro ⟨heq, hn⟩
    exact ⟨heq, lt_of_le_of_ne hu (fun h => hn ⟨h.symm, heq.symm.trans h.symm⟩)⟩
  · rintro ⟨heq, hp⟩
    exact ⟨heq, fun h => hp.ne' h.1⟩

end MathLibrary.Analysis
