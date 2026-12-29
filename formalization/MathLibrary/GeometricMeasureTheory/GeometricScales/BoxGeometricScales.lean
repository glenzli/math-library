import MathLibrary.GeometricMeasureTheory.LowerBoxHausdorff.DyadicBoxGrowth
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.GeometricMeasureTheory

open Set Filter Metric Bornology
open scoped Topology

/-- The positive geometric scale at a natural index. -/
noncomputable def geometricBoxScale (a : ℝ) (n : ℕ) : ℝ := (a⁻¹)^n

/-- The logarithmic growth ratio sampled at the geometric scales. -/
noncomputable def sampledCoveringExponent (a : ℝ) (K : ℝ → ℕ) (n : ℕ) : ℝ :=
  Real.log (K (geometricBoxScale a n) : ℝ) / ((n : ℝ) * Real.log a)

theorem geometricBoxScale_eq_rpow {a : ℝ} (ha : 1 < a) (n : ℕ) :
    geometricBoxScale a n = a ^ (-(n : ℝ)) := by
  rw [geometricBoxScale, Real.rpow_neg (zero_lt_one.trans ha).le, Real.rpow_natCast, inv_pow]

theorem log_geometricBoxScale_reciprocal (a : ℝ) (n : ℕ) :
    Real.log (1 / geometricBoxScale a n) = (n : ℝ) * Real.log a := by
  rw [geometricBoxScale, one_div, inv_pow, inv_inv, Real.log_pow]

theorem sampledCoveringExponent_at_scale (a : ℝ) (K : ℝ → ℕ) (n : ℕ) :
    sampledCoveringExponent a K n =
      Real.log (K (geometricBoxScale a n) : ℝ) / Real.log (1 / geometricBoxScale a n) := by
  rw [sampledCoveringExponent, log_geometricBoxScale_reciprocal]

private theorem geometricBoxScale_pos {a : ℝ} (ha : 1 < a) (n : ℕ) :
    0 < geometricBoxScale a n :=
  pow_pos (inv_pos.mpr (zero_lt_one.trans ha)) n

theorem geometricBoxScale_tendsto {a : ℝ} (ha : 1 < a) :
    Tendsto (geometricBoxScale a) atTop boxScaleFilter := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans ha).le)
    (inv_lt_one_of_one_lt₀ ha), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact ⟨geometricBoxScale_pos ha n, pow_lt_one₀ (inv_nonneg.mpr (zero_lt_one.trans ha).le)
    (inv_lt_one_of_one_lt₀ ha) hn.ne'⟩

private theorem boxScaleFilter_neBot : NeBot boxScaleFilter := by
  change NeBot (𝓝[Ioo (0 : ℝ) 1] 0)
  rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1)]
  infer_instance

private theorem eventually_mem_boxScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 :=
  self_mem_nhdsWithin

private theorem eventually_boxScale_lt {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r in boxScaleFilter, r < b :=
  nhdsWithin_le_nhds (Iio_mem_nhds hb)

private theorem log_reciprocal_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < Real.log (1 / r) :=
  Real.log_pos ((lt_div_iff₀ hr.1).2 (by simpa only [one_mul] using hr.2))

private theorem eventually_geometricScale_bracket {a : ℝ} (ha : 1 < a) (N : ℕ) :
    ∀ᶠ r in boxScaleFilter, ∃ n ≥ N, geometricBoxScale a (n + 1) ≤ r ∧ r ≤ geometricBoxScale a n := by
  filter_upwards [eventually_mem_boxScales, eventually_boxScale_lt (geometricBoxScale_pos ha N)]
    with r hr hSmall
  obtain ⟨n, hLo, hHi⟩ := exists_nat_pow_near_of_lt_one hr.1 hr.2.le
    (inv_pos.mpr (zero_lt_one.trans ha)) (inv_lt_one_of_one_lt₀ ha)
  refine ⟨n, ?_, hLo.le, hHi⟩
  by_contra! hN
  have hPow : geometricBoxScale a N ≤ geometricBoxScale a (n + 1) :=
    pow_le_pow_of_le_one (inv_nonneg.mpr (zero_lt_one.trans ha).le) (inv_lt_one_of_one_lt₀ ha).le
      (by omega)
  exact (hSmall.trans_le hPow).not_ge hLo.le

variable {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}

private theorem euclidean_boxCoveringExponent_eventually_interval (hd : 0 < d)
    (hE : IsBounded E) (hne : E.Nonempty) :
    ∀ᶠ r in boxScaleFilter, 0 ≤ boxCoveringExponent E r ∧ boxCoveringExponent E r ≤ (d : ℝ) + 1 := by
  obtain ⟨R, hR, _, hCover⟩ := euclidean_diameterCoveringNumber_estimate hd hE hne
  let C := (2 * R * Real.sqrt d + 1)^d
  have hRpos := zero_lt_one.trans_le hR
  have hC : 0 < C := by dsimp only [C]; positivity
  filter_upwards [eventually_mem_boxScales, eventually_boxScale_lt (one_div_pos.mpr hC)]
    with r hr hRsmall
  have hN : 1 ≤ (diameterCoveringNumber r E : ℝ) := by exact_mod_cast (hCover r hr).1
  have hLog := log_reciprocal_pos hr
  refine ⟨div_nonneg (Real.log_nonneg hN) hLog.le, ?_⟩
  have hInv : C ≤ 1 / r := by
    apply (le_div_iff₀ hr.1).2
    exact (mul_comm C r ▸ (lt_div_iff₀ hC).1 hRsmall).le
  have hCount : (diameterCoveringNumber r E : ℝ) ≤ C * (1 / r)^d :=
    (Nat.cast_le.2 (hCover r hr).2.1).trans (hCover r hr).2.2
  have hPow : (diameterCoveringNumber r E : ℝ) ≤ (1 / r)^(d + 1) := by
    rw [pow_succ, mul_comm]
    exact hCount.trans (mul_le_mul_of_nonneg_right hInv (by have := hr.1; positivity))
  apply (div_le_iff₀ hLog).2
  simpa only [Real.log_pow (1 / r) (d + 1), Nat.cast_add, Nat.cast_one] using
    Real.log_le_log (zero_lt_one.trans_le hN) hPow

theorem euclidean_sampledDiameterExponent_eventually_interval (hd : 0 < d) {a : ℝ} (ha : 1 < a)
    (hE : IsBounded E) (hne : E.Nonempty) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ sampledCoveringExponent a (fun r => diameterCoveringNumber r E) n ∧
      sampledCoveringExponent a (fun r => diameterCoveringNumber r E) n ≤ (d : ℝ) + 1 := by
  have h := (geometricBoxScale_tendsto ha).eventually
    (euclidean_boxCoveringExponent_eventually_interval hd hE hne)
  simpa only [sampledCoveringExponent_at_scale, boxCoveringExponent] using h

/-- Between two consecutive geometric scales, the logarithmic ratio is
bounded by the two sampled ratios with the stated factors.

Math Workspace anchor: h-28fe57e84d3b4eef
-/
theorem euclidean_geometric_diameterExponent_interpolation {a r : ℝ} (ha : 1 < a)
    (hE : IsBounded E) (hne : E.Nonempty) (hr : r ∈ Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) (hLo : geometricBoxScale a (n + 1) ≤ r) (hHi : r ≤ geometricBoxScale a n) :
    (n : ℝ) / ((n : ℝ) + 1) * sampledCoveringExponent a (fun r => diameterCoveringNumber r E) n ≤
      boxCoveringExponent E r ∧
    boxCoveringExponent E r ≤ ((n : ℝ) + 1) / (n : ℝ) *
      sampledCoveringExponent a (fun r => diameterCoveringNumber r E) (n + 1) := by
  let K := fun r => diameterCoveringNumber r E
  let u := sampledCoveringExponent a K
  have hT := hE.isCompact_closure.totallyBounded.subset subset_closure
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hSpos := geometricBoxScale_pos ha n
  have hSsucc := geometricBoxScale_pos ha (n + 1)
  have hLog := log_reciprocal_pos hr
  have hLogA := Real.log_pos ha
  have hDen : (n : ℝ) * Real.log a ≤ Real.log (1 / r) := by
    rw [← log_geometricBoxScale_reciprocal]
    exact Real.log_le_log (one_div_pos.mpr hSpos) (one_div_le_one_div_of_le hr.1 hHi)
  have hDenSucc : Real.log (1 / r) ≤ ((n : ℝ) + 1) * Real.log a := by
    calc
      _ ≤ Real.log (1 / geometricBoxScale a (n + 1)) :=
        Real.log_le_log (one_div_pos.mpr hr.1) (one_div_le_one_div_of_le hSsucc hLo)
      _ = _ := by rw [log_geometricBoxScale_reciprocal, Nat.cast_add, Nat.cast_one]
  have hKlo : 1 ≤ (K (geometricBoxScale a n) : ℝ) := by
    exact_mod_cast diameterCoveringNumber_pos hSpos hT hne
  have hKr : 0 < (K r : ℝ) := by exact_mod_cast diameterCoveringNumber_pos hr.1 hT hne
  have hKhi : 1 ≤ (K (geometricBoxScale a (n + 1)) : ℝ) := by
    exact_mod_cast diameterCoveringNumber_pos hSsucc hT hne
  have hCountLo : (K (geometricBoxScale a n) : ℝ) ≤ K r := by
    exact_mod_cast diameterCoveringNumber_antitone_scale hr.1 hHi hT
  have hCountHi : (K r : ℝ) ≤ K (geometricBoxScale a (n + 1)) := by
    exact_mod_cast diameterCoveringNumber_antitone_scale hSsucc hLo hT
  change (n : ℝ) / ((n : ℝ) + 1) * u n ≤ _ ∧ _ ≤ ((n : ℝ) + 1) / (n : ℝ) * u (n + 1)
  constructor
  · calc
      _ = Real.log (K (geometricBoxScale a n) : ℝ) / (((n : ℝ) + 1) * Real.log a) := by
        dsimp only [u, sampledCoveringExponent]
        field_simp [hnR.ne', hLogA.ne']
      _ ≤ Real.log (K (geometricBoxScale a n) : ℝ) / Real.log (1 / r) :=
        div_le_div_of_nonneg_left (Real.log_nonneg hKlo) hLog hDenSucc
      _ ≤ _ := div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le hKlo) hCountLo) hLog.le
  · calc
      boxCoveringExponent E r ≤ Real.log (K (geometricBoxScale a (n + 1)) : ℝ) / Real.log (1 / r) :=
        div_le_div_of_nonneg_right (Real.log_le_log hKr hCountHi) hLog.le
      _ ≤ Real.log (K (geometricBoxScale a (n + 1)) : ℝ) / ((n : ℝ) * Real.log a) :=
        div_le_div_of_nonneg_left (Real.log_nonneg hKhi) (mul_pos hnR hLogA) hDen
      _ = _ := by
        dsimp only [u, sampledCoveringExponent]
        rw [Nat.cast_add, Nat.cast_one]
        field_simp [hnR.ne', hLogA.ne']

private theorem interpolation_lower_error {n B u : ℝ} (hn : 0 < n) (hB : 0 ≤ B) (hu : u ≤ B) :
    u - B / n ≤ n / (n + 1) * u := by
  have h := (div_le_div_of_nonneg_right hu (by positivity : (0 : ℝ) ≤ n + 1)).trans
    (div_le_div_of_nonneg_left hB hn (by linarith : n ≤ n + 1))
  have hEq : n / (n + 1) * u = u - u / (n + 1) := by
    field_simp
    ring
  simpa only [hEq] using sub_le_sub_left h u

private theorem interpolation_upper_error {n B u : ℝ} (hn : 0 < n) (hu : u ≤ B) :
    (n + 1) / n * u ≤ u + B / n := by
  have hEq : (n + 1) / n * u = u + u / n := by
    field_simp
  rw [hEq]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hu hn.le)

/-- Both geometric-sample limits for the least diameter count agree with the
true limits over all small positive real scales.

Math Workspace anchor: h-28fe57e84d3b4eef
-/
theorem euclidean_boxDimensions_eq_geometric_diameterCount (hd : 0 < d) {a : ℝ} (ha : 1 < a)
    (hE : IsBounded E) (hne : E.Nonempty) :
    lowerBoxDimension E =
      liminf (sampledCoveringExponent a (fun r => diameterCoveringNumber r E)) atTop ∧
    upperBoxDimension E =
      limsup (sampledCoveringExponent a (fun r => diameterCoveringNumber r E)) atTop := by
  letI := boxScaleFilter_neBot
  let B := (d : ℝ) + 1
  let u := sampledCoveringExponent a (fun r => diameterCoveringNumber r E)
  let q := boxCoveringExponent E
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hU : ∀ᶠ n : ℕ in atTop, 0 ≤ u n ∧ u n ≤ B :=
    euclidean_sampledDiameterExponent_eventually_interval hd ha hE hne
  have hQ : ∀ᶠ r in boxScaleFilter, 0 ≤ q r ∧ q r ≤ B :=
    euclidean_boxCoveringExponent_eventually_interval hd hE hne
  have hUa := isBoundedUnder_of_eventually_le (hU.mono fun _ h => h.2)
  have hUb := isBoundedUnder_of_eventually_ge (hU.mono fun _ h => h.1)
  have hQa := isBoundedUnder_of_eventually_le (hQ.mono fun _ h => h.2)
  have hQb := isBoundedUnder_of_eventually_ge (hQ.mono fun _ h => h.1)
  have hMap := geometricBoxScale_tendsto ha
  have hErr : Tendsto (fun n : ℕ => B / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat B
  have hEq (n : ℕ) : u n = q (geometricBoxScale a n) := sampledCoveringExponent_at_scale a _ n
  change liminf q boxScaleFilter = liminf u atTop ∧ limsup q boxScaleFilter = limsup u atTop
  constructor
  · apply le_antisymm
    · refine (le_liminf_iff hUa.isCoboundedUnder_ge hUb).2 fun x hx => ?_
      simpa only [hEq] using hMap.eventually (eventually_lt_of_lt_liminf hx hQb)
    · refine (le_liminf_iff hQa.isCoboundedUnder_ge hQb).2 fun x hx => ?_
      obtain ⟨y, hxy, hy⟩ := exists_between hx
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_lt_of_lt_liminf hy hUb).and
        (hU.and ((hErr.eventually (Iio_mem_nhds (sub_pos.mpr hxy))).and (eventually_gt_atTop (0 : ℕ)))))
      filter_upwards [eventually_mem_boxScales, eventually_geometricScale_bracket ha N] with r hr h
      obtain ⟨n, hn, hLo, hHi⟩ := h
      obtain ⟨hu, hBnd, hSmall, hnPos⟩ := hN n hn
      have hReal : 0 < (n : ℝ) := by exact_mod_cast hnPos
      have hInterp := (euclidean_geometric_diameterExponent_interpolation ha hE hne hr hnPos hLo hHi).1
      have hAdj := interpolation_lower_error hReal hB hBnd.2
      change _ ≤ q r at hInterp
      have hErrSmall : B / (n : ℝ) < y - x := hSmall
      linarith only [hu, hErrSmall, hAdj.trans hInterp]
  · apply le_antisymm
    · refine (limsup_le_iff hQb.isCoboundedUnder_le hQa).2 fun x hx => ?_
      obtain ⟨y, hUy, hyx⟩ := exists_between hx
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_lt_of_limsup_lt hUy hUa).and
        (hU.and ((hErr.eventually (Iio_mem_nhds (sub_pos.mpr hyx))).and (eventually_gt_atTop (0 : ℕ)))))
      filter_upwards [eventually_mem_boxScales, eventually_geometricScale_bracket ha N] with r hr h
      obtain ⟨n, hn, hLo, hHi⟩ := h
      obtain ⟨_, _, hSmall, hnPos⟩ := hN n hn
      obtain ⟨hu, hBnd, _, _⟩ := hN (n + 1) (hn.trans (Nat.le_succ n))
      have hReal : 0 < (n : ℝ) := by exact_mod_cast hnPos
      have hInterp := (euclidean_geometric_diameterExponent_interpolation ha hE hne hr hnPos hLo hHi).2
      change q r ≤ _ at hInterp
      have hAdj := interpolation_upper_error hReal hBnd.2
      have hErrSmall : B / (n : ℝ) < x - y := hSmall
      linarith only [hu, hErrSmall, hInterp.trans hAdj]
    · refine (limsup_le_iff hUb.isCoboundedUnder_le hUa).2 fun x hx => ?_
      simpa only [hEq] using hMap.eventually (eventually_lt_of_limsup_lt hx hQa)

/-- The geometric power bounds imply convergence of the sampled logarithmic
ratio to their common growth exponent.

Math Workspace anchor: h-28fe57e84d3b4eef
-/
theorem sampledCoveringExponent_tendsto_of_geometric_power_bounds
    {a c₁ c₂ s : ℝ} (ha : 1 < a) (hc₁ : 0 < c₁) (hcc : c₁ ≤ c₂) {K : ℝ → ℕ}
    (hPower : ∀ᶠ n : ℕ in atTop,
      c₁ * a ^ ((n : ℝ) * s) ≤ (K (geometricBoxScale a n) : ℝ) ∧
        (K (geometricBoxScale a n) : ℝ) ≤ c₂ * a ^ ((n : ℝ) * s)) :
    Tendsto (sampledCoveringExponent a K) atTop (𝓝 s) := by
  have ha0 := zero_lt_one.trans ha
  have hLogA := Real.log_pos ha
  have hc₂ := hc₁.trans_le hcc
  have hError (c : ℝ) :
      Tendsto (fun n : ℕ => Real.log c / ((n : ℝ) * Real.log a)) atTop (𝓝 0) := by
    simpa only [div_div, mul_comm (Real.log a)] using
      tendsto_const_div_atTop_nhds_zero_nat (Real.log c / Real.log a)
  have hLimit (c : ℝ) :
      Tendsto (fun n : ℕ => s + Real.log c / ((n : ℝ) * Real.log a)) atTop (𝓝 s) := by
    simpa only [add_zero] using tendsto_const_nhds.add (hError c)
  have hBounds : ∀ᶠ n : ℕ in atTop,
      s + Real.log c₁ / ((n : ℝ) * Real.log a) ≤ sampledCoveringExponent a K n ∧
      sampledCoveringExponent a K n ≤ s + Real.log c₂ / ((n : ℝ) * Real.log a) := by
    filter_upwards [hPower, eventually_gt_atTop (0 : ℕ)] with n hn hnp
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hnp
    have hDen := mul_pos hnR hLogA
    have hExp : 0 < a ^ ((n : ℝ) * s) := Real.rpow_pos_of_pos ha0 _
    have h₁ := Real.log_le_log (mul_pos hc₁ hExp) hn.1
    have h₂ := Real.log_le_log ((mul_pos hc₁ hExp).trans_le hn.1) hn.2
    rw [Real.log_mul hc₁.ne' hExp.ne', Real.log_rpow ha0] at h₁
    rw [Real.log_mul hc₂.ne' hExp.ne', Real.log_rpow ha0] at h₂
    unfold sampledCoveringExponent
    constructor
    · apply (le_div_iff₀ hDen).2
      rw [add_mul, div_mul_cancel₀ _ hDen.ne']
      nlinarith only [h₁]
    · apply (div_le_iff₀ hDen).2
      rw [add_mul, div_mul_cancel₀ _ hDen.ne']
      nlinarith only [h₂]
  exact (hLimit c₁).squeeze' (hLimit c₂) (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2)

/-- The power bounds for the actual least diameter cover counts determine the
common box dimension.

Math Workspace anchor: h-28fe57e84d3b4eef
-/
theorem euclidean_hasBoxDimension_of_geometric_diameter_power_bounds (hd : 0 < d)
    (hE : IsBounded E) (hne : E.Nonempty) {a c₁ c₂ s : ℝ} (ha : 1 < a)
    (hc₁ : 0 < c₁) (hcc : c₁ ≤ c₂)
    (hPower : ∀ᶠ n : ℕ in atTop,
      c₁ * a ^ ((n : ℝ) * s) ≤ (diameterCoveringNumber (geometricBoxScale a n) E : ℝ) ∧
        (diameterCoveringNumber (geometricBoxScale a n) E : ℝ) ≤ c₂ * a ^ ((n : ℝ) * s)) :
    HasBoxDimension E s := by
  have hT := sampledCoveringExponent_tendsto_of_geometric_power_bounds
    (s := s) (K := fun r => diameterCoveringNumber r E) ha hc₁ hcc hPower
  obtain ⟨hL, hU⟩ := euclidean_boxDimensions_eq_geometric_diameterCount hd ha hE hne
  exact ⟨hL.trans hT.liminf_eq, hU.trans hT.limsup_eq⟩

/-- A set with box dimension s satisfies the inverse-power bounds with any
positive error in the exponent at all sufficiently small positive scales.

Math Workspace anchor: h-28fe57e84d3b4eef
-/
theorem euclidean_eventually_inverse_power_bounds_of_hasBoxDimension (hd : 0 < d)
    (hE : IsBounded E) (hne : E.Nonempty) {s η : ℝ} (hDim : HasBoxDimension E s) (hη : 0 < η) :
    ∀ᶠ r in boxScaleFilter,
      r ^ (-(s - η)) ≤ (diameterCoveringNumber r E : ℝ) ∧
        (diameterCoveringNumber r E : ℝ) ≤ r ^ (-(s + η)) := by
  have hBound := euclidean_boxCoveringExponent_eventually_interval hd hE hne
  have hAbove : ∀ᶠ r in boxScaleFilter, boxCoveringExponent E r < s + η :=
    eventually_lt_of_limsup_lt (show upperBoxDimension E < s + η by rw [hDim.2]; linarith)
      (isBoundedUnder_of_eventually_le (hBound.mono fun _ h => h.2))
  have hBelow : ∀ᶠ r in boxScaleFilter, s - η < boxCoveringExponent E r :=
    eventually_lt_of_lt_liminf (show s - η < lowerBoxDimension E by rw [hDim.1]; linarith)
      (isBoundedUnder_of_eventually_ge (hBound.mono fun _ h => h.1))
  have hTot := hE.isCompact_closure.totallyBounded.subset subset_closure
  filter_upwards [eventually_mem_boxScales, hBelow, hAbove] with r hr hlo hhi
  refine ⟨?_, diameterCoveringNumber_le_rpow_of_boxCoveringExponent_lt hTot hne hr hhi⟩
  have hNpos : 0 < (diameterCoveringNumber r E : ℝ) := by
    exact_mod_cast diameterCoveringNumber_pos hr.1 hTot hne
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hr.1 _) hNpos).1
  have h := (lt_div_iff₀ (log_reciprocal_pos hr)).1 hlo
  rw [Real.log_rpow hr.1, neg_mul]
  rw [one_div, Real.log_inv, mul_neg] at h
  exact h.le

end MathLibrary.GeometricMeasureTheory
