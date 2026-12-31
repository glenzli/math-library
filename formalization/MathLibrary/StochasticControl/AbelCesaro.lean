import Mathlib.Analysis.SpecificLimits.Normed

/-! Abel weights for the Cesàro means of a bounded real sequence. -/

open Filter
open scoped BigOperators Topology

namespace MathLibrary.StochasticControl.Discounted

noncomputable section

/-- The mean of the first `n + 1` terms of a running sequence. -/
def cesaroMean (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), a k) / (n + 1 : ℝ)

/-- The weight of the `n + 1`-term mean in the normalized discounted sum. -/
def abelWeight (β : ℝ) (n : ℕ) : ℝ := (1 - β) ^ 2 * (n + 1 : ℝ) * β ^ n

def normalizedDiscountedSum (β : ℝ) (a : ℕ → ℝ) : ℝ :=
  (1 - β) * ∑' k : ℕ, β ^ k * a k

private theorem summable_discount_norm {a : ℕ → ℝ} {B β : ℝ} (hB : ∀ n, |a n| ≤ B)
    (hβ : 0 ≤ β) (hβ₁ : β < 1) : Summable (fun n : ℕ => ‖β ^ n * a n‖) := by
  apply ((summable_geometric_of_lt_one hβ hβ₁).mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ n)]
  exact mul_le_mul_of_nonneg_left (hB n) (pow_nonneg hβ n)

private theorem hasSum_discounted_prefix {a : ℕ → ℝ} {B β : ℝ} (hB : ∀ n, |a n| ≤ B)
    (hβ : 0 ≤ β) (hβ₁ : β < 1) :
    HasSum (fun n : ℕ => β ^ n * ∑ k ∈ Finset.range (n + 1), a k)
      ((∑' k : ℕ, β ^ k * a k) / (1 - β)) := by
  have hgeom : Summable (fun n : ℕ => ‖β ^ n‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hβ _)] using
      summable_geometric_of_lt_one hβ hβ₁
  have h := hasSum_sum_range_mul_of_summable_norm (summable_discount_norm hB hβ hβ₁) hgeom
  rw [tsum_geometric_of_lt_one hβ hβ₁, ← div_eq_mul_inv] at h
  convert h using 1
  funext n
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Nat.add_sub_of_le hkn, pow_add]
  rw [Nat.add_sub_cancel_left]
  ring

/-- Math Workspace anchor: h-2b5c0a41178a1721

The Cesàro weights are nonnegative for admissible discounts. -/
theorem abelWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ abelWeight β n := by
  unfold abelWeight
  positivity

/-- Math Workspace anchor: h-2b5c0a41178a1721

The Cesàro weights sum to one. -/
theorem abelWeight_hasSum {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β < 1) : HasSum (abelWeight β) 1 := by
  have h := hasSum_discounted_prefix (a := fun _ => 1) (B := 1) (fun _ => by norm_num) hβ hβ₁
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ,
    tsum_geometric_of_lt_one hβ hβ₁] at h
  have he : (1 - β) ^ 2 * ((1 - β)⁻¹ / (1 - β)) = 1 := by
    field_simp [(sub_pos.mpr hβ₁).ne']
  rw [← he]
  convert h.mul_left ((1 - β) ^ 2) using 1
  funext n
  unfold abelWeight
  ring

/-- Math Workspace anchor: h-2b5c0a41178a1721

The normalized discounted sum is the stated weighted Cesàro average. -/
theorem Abel_Cesaro_identity {a : ℕ → ℝ} {B β : ℝ} (hB : ∀ n, |a n| ≤ B)
    (hβ : 0 ≤ β) (hβ₁ : β < 1) :
    HasSum (fun n => abelWeight β n * cesaroMean a n) (normalizedDiscountedSum β a) := by
  have h := (hasSum_discounted_prefix hB hβ hβ₁).mul_left ((1 - β) ^ 2)
  have hδ := (sub_pos.mpr hβ₁).ne'
  have he (z : ℝ) : (1 - β) ^ 2 * (z / (1 - β)) = (1 - β) * z := by
    field_simp [hδ]
  rw [he] at h
  convert h using 1
  funext n
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  unfold abelWeight cesaroMean
  field_simp [hn]

theorem cesaroMean_abs_le {a : ℕ → ℝ} {B : ℝ} (hB : ∀ n, |a n| ≤ B) (n : ℕ) :
    |cesaroMean a n| ≤ B := by
  have hpos : (0 : ℝ) < n + 1 := by positivity
  rw [cesaroMean, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), |a k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (n + 1), B := Finset.sum_le_sum (fun k _ => hB k)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- Math Workspace anchor: h-2b5c0a41178a1721

Every fixed finite prefix of the weights tends to zero. -/
theorem abelWeight_prefix_tendsto_zero (N : ℕ) :
    Tendsto (fun β : ℝ => ∑ n ∈ Finset.range N, abelWeight β n) (𝓝 1) (𝓝 0) := by
  have h (n : ℕ) : ContinuousAt (fun β : ℝ => abelWeight β n) 1 := by
    unfold abelWeight
    fun_prop
  simpa [abelWeight] using tendsto_finset_sum (Finset.range N) (fun n _ => (h n).tendsto)

private theorem summable_abelWeight_mul {u : ℕ → ℝ} {B β : ℝ} (hB : ∀ n, |u n| ≤ B)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) : Summable (fun n => abelWeight β n * u n) := by
  refine ((abelWeight_hasSum hβ₀ hβ₁).summable.mul_right B).of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abelWeight_nonneg hβ₀ n)]
  exact mul_le_mul_of_nonneg_left (hB n) (abelWeight_nonneg hβ₀ n)

private theorem abel_weighted_eventually_lt {u : ℕ → ℝ} {B L y : ℝ}
    (hB : ∀ n, |u n| ≤ B) (hL : ∀ᶠ n in atTop, u n ≤ L) (hy : L < y) :
    ∀ᶠ β in 𝓝[Set.Ioo (0 : ℝ) 1] 1, (∑' n, abelWeight β n * u n) < y := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hL
  have hbound {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
      (∑' n, abelWeight β n * u n) ≤ L +
        ∑ n ∈ Finset.range N, abelWeight β n * (u n - L) := by
    let f (n : ℕ) := abelWeight β n * u n
    let g (n : ℕ) := abelWeight β n * L
    have hf : Summable f := summable_abelWeight_mul hB hβ₀ hβ₁
    have hg : Summable g := (abelWeight_hasSum hβ₀ hβ₁).summable.mul_right L
    have hgs : ∑' n, g n = L := by
      unfold g
      rw [tsum_mul_right, (abelWeight_hasSum hβ₀ hβ₁).tsum_eq, one_mul]
    have htail : (∑' n, (f - g) (n + N)) ≤ 0 := tsum_nonpos fun n => by
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (hN _ (Nat.le_add_left N n))
        (abelWeight_nonneg hβ₀ _))
    have he : (∑' n, f n) - L = ∑ n ∈ Finset.range N, (f - g) n + ∑' n, (f - g) (n + N) := by
      calc
        _ = ∑' n, (f - g) n := by simp only [Pi.sub_apply, hf.tsum_sub hg, hgs]
        _ = _ := ((hf.sub hg).sum_add_tsum_nat_add N).symm
    have he₀ : (∑' n, f n) - L ≤ ∑ n ∈ Finset.range N, (f - g) n := by linarith only [he, htail]
    exact sub_le_iff_le_add'.mp (by simpa only [f, g, Pi.sub_apply, mul_sub] using he₀)
  have hp : Tendsto (fun β : ℝ => ∑ n ∈ Finset.range N, abelWeight β n * (u n - L)) (𝓝 1) (𝓝 0) := by
    have h (n : ℕ) : ContinuousAt (fun β : ℝ => abelWeight β n * (u n - L)) 1 := by
      unfold abelWeight
      fun_prop
    simpa [abelWeight] using tendsto_finset_sum (Finset.range N) (fun n _ => (h n).tendsto)
  have he := (hp.mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))).eventually_lt_const
    (sub_pos.mpr hy)
  filter_upwards [he, self_mem_nhdsWithin] with β hβ hdomain
  exact (hbound hdomain.1.le hdomain.2).trans_lt (by linarith only [hβ])

private theorem abel_weighted_eventually_gt {u : ℕ → ℝ} {B L y : ℝ}
    (hB : ∀ n, |u n| ≤ B) (hL : ∀ᶠ n in atTop, L ≤ u n) (hy : y < L) :
    ∀ᶠ β in 𝓝[Set.Ioo (0 : ℝ) 1] 1, y < (∑' n, abelWeight β n * u n) := by
  have h := abel_weighted_eventually_lt (u := fun n => -u n) (B := B) (L := -L) (y := -y)
    (by simpa only [abs_neg] using hB) (hL.mono fun _ hn => neg_le_neg hn) (neg_lt_neg hy)
  filter_upwards [h] with β hb
  simp only [mul_neg, tsum_neg, neg_lt_neg_iff] at hb
  exact hb

theorem discountedSum_abs_le {a : ℕ → ℝ} {B β : ℝ} (hB : ∀ n, |a n| ≤ B)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) : |normalizedDiscountedSum β a| ≤ B := by
  rw [← (Abel_Cesaro_identity hB hβ₀ hβ₁).tsum_eq, abs_le]
  have hs := summable_abelWeight_mul (cesaroMean_abs_le hB) hβ₀ hβ₁
  have hw := abelWeight_hasSum hβ₀ hβ₁
  constructor
  · have h := (hw.summable.mul_right (-B)).tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left ((abs_le.mp (cesaroMean_abs_le hB n)).1)
        (abelWeight_nonneg hβ₀ n)) hs
    simpa only [tsum_mul_right, hw.tsum_eq, one_mul] using h
  · have h := hs.tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left ((abs_le.mp (cesaroMean_abs_le hB n)).2)
        (abelWeight_nonneg hβ₀ n)) (hw.summable.mul_right B)
    simpa only [tsum_mul_right, hw.tsum_eq, one_mul] using h

private theorem discountFilter_neBot : (𝓝[Set.Ioo (0 : ℝ) 1] 1).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [closure_Ioo zero_ne_one]
  exact ⟨zero_le_one, le_rfl⟩

/-- Math Workspace anchor: h-2b5c0a41178a1721

The Abel lower and upper limits lie between the corresponding Cesàro limits. -/
theorem abel_cesaro_liminf_limsup {a : ℕ → ℝ} {B : ℝ} (hB : ∀ n, |a n| ≤ B) :
    liminf (cesaroMean a) atTop ≤ liminf (fun β => normalizedDiscountedSum β a) (𝓝[Set.Ioo (0 : ℝ) 1] 1) ∧
      limsup (fun β => normalizedDiscountedSum β a) (𝓝[Set.Ioo (0 : ℝ) 1] 1) ≤ limsup (cesaroMean a) atTop := by
  letI := discountFilter_neBot
  have hupper := isBoundedUnder_of_eventually_le (Eventually.of_forall fun n =>
    (abs_le.mp (cesaroMean_abs_le hB n)).2 : ∀ᶠ n in atTop, cesaroMean a n ≤ B)
  have hlower := isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n =>
    (abs_le.mp (cesaroMean_abs_le hB n)).1 : ∀ᶠ n in atTop, -B ≤ cesaroMean a n)
  have habs : ∀ᶠ β in 𝓝[Set.Ioo (0 : ℝ) 1] 1, |normalizedDiscountedSum β a| ≤ B :=
    (show ∀ᶠ β in 𝓝[Set.Ioo (0 : ℝ) 1] 1, β ∈ Set.Ioo (0 : ℝ) 1 from self_mem_nhdsWithin).mono
      fun _ hb => discountedSum_abs_le hB hb.1.le hb.2
  have haU := isBoundedUnder_of_eventually_le (habs.mono fun _ hn => (abs_le.mp hn).2)
  have haL := isBoundedUnder_of_eventually_ge (habs.mono fun _ hn => (abs_le.mp hn).1)
  constructor
  · apply (le_liminf_iff haU.isCoboundedUnder_ge haL).mpr
    intro y hy
    obtain ⟨L, hyL, hL⟩ := exists_between hy
    have ht := (eventually_lt_of_lt_liminf hL hlower).mono fun _ hn => hn.le
    have he := abel_weighted_eventually_gt (cesaroMean_abs_le hB) ht hyL
    filter_upwards [he, self_mem_nhdsWithin] with β hb hd
    rwa [(Abel_Cesaro_identity hB hd.1.le hd.2).tsum_eq] at hb
  · apply (limsup_le_iff haL.isCoboundedUnder_le haU).mpr
    intro y hy
    obtain ⟨L, hL, hLy⟩ := exists_between hy
    have ht := (eventually_lt_of_limsup_lt hL hupper).mono fun _ hn => hn.le
    have he := abel_weighted_eventually_lt (cesaroMean_abs_le hB) ht hLy
    filter_upwards [he, self_mem_nhdsWithin] with β hb hd
    rwa [(Abel_Cesaro_identity hB hd.1.le hd.2).tsum_eq] at hb

/-- Math Workspace anchor: h-2b5c0a41178a1721

Cesàro convergence implies the same normalized discounted limit. -/
theorem abel_tendsto_of_cesaro_tendsto {a : ℕ → ℝ} {B l : ℝ} (hB : ∀ n, |a n| ≤ B)
    (h : Tendsto (cesaroMean a) atTop (𝓝 l)) :
    Tendsto (fun β => normalizedDiscountedSum β a) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 l) := by
  letI := discountFilter_neBot
  obtain ⟨hlo, hhi⟩ := abel_cesaro_liminf_limsup hB
  rw [h.liminf_eq] at hlo
  rw [h.limsup_eq] at hhi
  have hb : ∀ᶠ β in 𝓝[Set.Ioo (0 : ℝ) 1] 1, |normalizedDiscountedSum β a| ≤ B :=
    (show ∀ᶠ β in 𝓝[Set.Ioo (0 : ℝ) 1] 1, β ∈ Set.Ioo (0 : ℝ) 1 from self_mem_nhdsWithin).mono
      fun _ hd => discountedSum_abs_le hB hd.1.le hd.2
  exact tendsto_of_le_liminf_of_limsup_le hlo hhi
    (isBoundedUnder_of_eventually_le (hb.mono fun _ hh => (abs_le.mp hh).2))
    (isBoundedUnder_of_eventually_ge (hb.mono fun _ hh => (abs_le.mp hh).1))

end

end MathLibrary.StochasticControl.Discounted
