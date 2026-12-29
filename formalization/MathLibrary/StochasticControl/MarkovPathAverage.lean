import MathLibrary.StochasticControl.MarkovPath
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Almost-sure average cost on the infinite path law of a finite chain. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal MeasureTheory Topology

namespace MathLibrary.StochasticControl.AverageCost.MarkovPath

noncomputable section

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

theorem square_average_tail_bound (P : Kernel S) (h : S → ℝ) (x : S) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) :
    path_law P x {ω | ε ≤ |poisson_sum P h (k ^ 2) ω / (k : ℝ) ^ 2|} ≤
      ENNReal.ofReal (span h ^ 2 / ε ^ 2 / (k : ℝ) ^ 2) := by
  by_cases hk : k = 0
  · subst k
    simp [hε.not_ge]
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hk₂ : 0 < (k : ℝ) ^ 2 := pow_pos hkpos _
  let M := poisson_sum P h (k ^ 2)
  let μ := path_law P x
  let d := ε * (k : ℝ) ^ 2
  have hd : 0 < d := mul_pos hε hk₂
  have hset : {ω | ε ≤ |M ω / (k : ℝ) ^ 2|} = {ω | d ^ 2 ≤ M ω ^ 2} := by
    ext ω
    change ε ≤ |M ω / (k : ℝ) ^ 2| ↔ d ^ 2 ≤ M ω ^ 2
    rw [abs_div, abs_of_nonneg hk₂.le, le_div_iff₀ hk₂]
    simpa only [sq_abs] using (sq_le_sq₀ hd.le (abs_nonneg (M ω))).symm
  change μ {ω | ε ≤ |M ω / (k : ℝ) ^ 2|} ≤ _
  rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  change μ.real {ω | d ^ 2 ≤ M ω ^ 2} ≤ _
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all μ fun ω => sq_nonneg (M ω)) (integrable_poisson_sum_sq P h x (k ^ 2)) (d ^ 2)
  have hb : ∫ ω, M ω ^ 2 ∂μ ≤ (k : ℝ) ^ 2 * span h ^ 2 := by
    have hp : ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by norm_cast
    rw [← hp]
    exact poisson_sum_second_moment_le P h x (k ^ 2)
  calc
    _ ≤ ((k : ℝ) ^ 2 * span h ^ 2) / d ^ 2 :=
      (le_div_iff₀ (pow_pos hd _)).2 (by simpa only [mul_comm] using hm.trans hb)
    _ = _ := by
      unfold d
      field_simp [hε.ne', hkpos.ne']

theorem square_average_ae_zero (P : Kernel S) (h : S → ℝ) (x : S) :
    ∀ᵐ ω ∂path_law P x,
      Tendsto (fun k : ℕ => poisson_sum P h (k ^ 2) ω / (k : ℝ) ^ 2) atTop (𝓝 0) := by
  let μ := path_law P x
  let q := fun (k : ℕ) ω => poisson_sum P h (k ^ 2) ω / (k : ℝ) ^ 2
  have htail (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, |q k ω| < ε := by
    let A := fun k => {ω | ε ≤ |q k ω|}
    have hs : Summable (fun k : ℕ => span h ^ 2 / ε ^ 2 / (k : ℝ) ^ 2) := by
      simpa only [mul_one_div] using
        ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide)).mul_left (span h ^ 2 / ε ^ 2)
    have hsum : (∑' k, μ (A k)) ≠ ∞ :=
      ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
        (ENNReal.tsum_le_tsum fun k => square_average_tail_bound P h x hε k)
    exact (ae_eventually_notMem hsum).mono fun _ hω => hω.mono fun _ hk => lt_of_not_ge hk
  have hall : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ k in atTop, |q k ω| < 1 / (m + 1 : ℝ) :=
    ae_all_iff.2 fun m => htail _ (by positivity)
  filter_upwards [hall] with ω hω
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm' : 1 / (m + 1 : ℝ) < ε := by
    have hm' := (div_lt_iff₀ hε).1 hm
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [hm', hε])
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hω m)
  exact ⟨K, fun k hk => by simpa only [Real.dist_eq, sub_zero] using (hK k hk).trans hm'⟩

private theorem average_zero_of_squares {Ω : Type*} (f : ℕ → Ω → ℝ) (ω : Ω) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ t, |f t ω| ≤ B)
    (hs : Tendsto (fun k : ℕ => running_sum f (k ^ 2) ω / (k : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => running_sum f n ω / (n : ℝ)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hε₂ : 0 < ε / 2 := by positivity
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hs (ε / 2) hε₂
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (max (2 * B / (ε / 2)) 0)
  refine ⟨(max K₀ K₁) ^ 2, fun n hn => ?_⟩
  let k := n.sqrt
  have hk : max K₀ K₁ ≤ k := Nat.le_sqrt'.2 hn
  have hk₀ : K₀ ≤ k := (le_max_left _ _).trans hk
  have hk₁ : (K₁ : ℝ) ≤ k := by exact_mod_cast (le_max_right K₀ K₁).trans hk
  have hkpos : 0 < (k : ℝ) := (le_max_right _ _).trans_lt (hK₁.trans_le hk₁)
  have hrem : 2 * B / (k : ℝ) < ε / 2 := by
    have hb := (le_max_left (2 * B / (ε / 2)) 0).trans_lt (hK₁.trans_le hk₁)
    exact (div_lt_iff₀ hkpos).2 (by simpa only [mul_comm] using (div_lt_iff₀ hε₂).1 hb)
  have hsquare : k ^ 2 ≤ n := Nat.sqrt_le' n
  have hsquare' : (k : ℝ) ^ 2 ≤ n := by exact_mod_cast hsquare
  have hgap : n - k ^ 2 ≤ k + k := by
    have hnat := Nat.sqrt_le_add n
    change n ≤ k * k + k + k at hnat
    rw [← pow_two] at hnat
    omega
  have hgap' : ((n - k ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) + k := by exact_mod_cast hgap
  have hd := running_sum_gap_bound f ω hf (k ^ 2) (n - k ^ 2)
  have hsquare_add : k ^ 2 + (n - k ^ 2) = n := by omega
  rw [hsquare_add] at hd
  have hdiff : |running_sum f n ω - running_sum f (k ^ 2) ω| ≤ ((k : ℝ) + k) * B :=
    hd.trans (mul_le_mul_of_nonneg_right hgap' hB)
  have hsum : |running_sum f n ω| ≤ |running_sum f (k ^ 2) ω| + ((k : ℝ) + k) * B := by
    have htri := abs_add_le (running_sum f (k ^ 2) ω) (running_sum f n ω - running_sum f (k ^ 2) ω)
    rw [← add_sub_assoc, add_sub_cancel_left] at htri
    exact htri.trans (add_le_add (le_refl _) hdiff)
  have hk₂ : 0 < (k : ℝ) ^ 2 := pow_pos hkpos _
  have hnpos : 0 < (n : ℝ) := hk₂.trans_le hsquare'
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg hnpos.le]
  calc
    _ ≤ (|running_sum f (k ^ 2) ω| + ((k : ℝ) + k) * B) / (n : ℝ) :=
      div_le_div_of_nonneg_right hsum hnpos.le
    _ ≤ (|running_sum f (k ^ 2) ω| + ((k : ℝ) + k) * B) / (k : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hk₂ hsquare'
    _ = |running_sum f (k ^ 2) ω / (k : ℝ) ^ 2| + 2 * B / (k : ℝ) := by
      rw [abs_div, abs_of_nonneg hk₂.le, add_div]
      congr 1
      field_simp [hkpos.ne']
      ring
    _ < ε := by
      have hstep : |running_sum f (k ^ 2) ω / (k : ℝ) ^ 2| < ε / 2 := by
        simpa only [Real.dist_eq, sub_zero] using hK₀ k hk₀
      linarith only [hstep, hrem]

theorem poisson_sum_average_ae_zero (P : Kernel S) (h : S → ℝ) (x : S) :
    ∀ᵐ ω ∂path_law P x,
      Tendsto (fun n : ℕ => poisson_sum P h n ω / (n : ℝ)) atTop (𝓝 0) :=
  (square_average_ae_zero P h x).mono fun ω hω =>
    average_zero_of_squares (poisson_increment P h) ω (span_nonneg h) (fun t => increment_bound P h t ω) hω

theorem path_average_ae_of_poisson {P : Kernel S} {c h : S → ℝ} {g : ℝ}
    (hh : Poisson P c g h) (x : S) :
    ∀ᵐ ω ∂path_law P x, Tendsto (fun n : ℕ => path_average c n ω) atTop (𝓝 g) := by
  filter_upwards [poisson_sum_average_ae_zero P h x] with ω hω
  have hend (n : ℕ) : |h (ω 0) - h (ω n)| ≤ span h := by
    rw [abs_le, span]
    exact ⟨by linarith only [lower_value_le h (ω 0), le_upper_value h (ω n)],
      by linarith only [le_upper_value h (ω 0), lower_value_le h (ω n)]⟩
  have hbound (n : ℕ) : ‖(h (ω 0) - h (ω n)) / (n : ℝ)‖ ≤ span h / (n : ℝ) := by
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))]
    exact div_le_div_of_nonneg_right (hend n) (by positivity)
  have hlim : Tendsto (fun n : ℕ => span h / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlast := squeeze_zero_norm hbound hlim
  have havg : (fun n : ℕ => g + (h (ω 0) - h (ω n)) / (n : ℝ) + poisson_sum P h n ω / (n : ℝ))
      =ᶠ[atTop] (fun n => path_average c n ω) := by
    refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he := path_decomposition hh n ω
    unfold path_average
    field_simp [hn']
    linarith only [he]
  have hg : Tendsto (fun _ : ℕ => g) atTop (𝓝 g) := tendsto_const_nhds
  have hsum := (hg.add hlast).add hω
  simpa only [add_zero] using hsum.congr' havg

/-- Math Workspace anchor: h-ffd80a0fabac9940

Starting at any state of a finite irreducible chain, path averages converge almost surely
to the stationary mean cost. -/
theorem irreducible_path_average_ae {P : Kernel S} (hI : P.Irreducible)
    {ρ : Distribution S} (hρ : P.Stationary ρ) (c : S → ℝ) (x : S) :
    ∀ᵐ ω ∂path_law P x, Tendsto (fun n : ℕ => path_average c n ω) atTop (𝓝 (ρ.mean c)) := by
  obtain ⟨h, ⟨hh, _⟩, _⟩ := poisson_reference hI hρ c x
  exact path_average_ae_of_poisson hh x

end

end MathLibrary.StochasticControl.AverageCost.MarkovPath
