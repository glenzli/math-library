import MathLibrary.Analysis.AbelLimits
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Uniform convergence of trigonometric harmonic series

Term index `n` represents frequency `n+1`. Partial sums use the number of
terms as their index.
-/

open Filter Finset
open scoped Topology BigOperators

namespace MathLibrary.Analysis

/-- The `(n+1)`st coefficient of the cosine harmonic series. -/
noncomputable def cosine_harmonic_term (n : ℕ) (θ : ℝ) : ℝ :=
  Real.cos (((n : ℝ) + 1) * θ) / ((n : ℝ) + 1)

/-- The `(n+1)`st coefficient of the sine harmonic series. -/
noncomputable def sine_harmonic_term (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sin (((n : ℝ) + 1) * θ) / ((n : ℝ) + 1)

/-- Multiplication by `2 sin(θ/2)` makes the unweighted finite sine and
cosine sums telescope. -/
theorem trigonometric_partial_sums_telescope (N : ℕ) (θ : ℝ) :
    (2 * Real.sin (θ / 2)) * (∑ n ∈ range N, Real.cos (((n : ℝ) + 1) * θ)) =
      Real.sin (((N : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2) ∧
    (2 * Real.sin (θ / 2)) * (∑ n ∈ range N, Real.sin (((n : ℝ) + 1) * θ)) =
      Real.cos (θ / 2) - Real.cos (((N : ℝ) + 1 / 2) * θ) := by
  let x (n : ℕ) : ℝ := ((n : ℝ) + 1 / 2) * θ
  have hx₁ (n : ℕ) : x (n + 1) = ((n : ℝ) + 1) * θ + θ / 2 := by
    push_cast [x]
    ring
  have hx₀ (n : ℕ) : x n = ((n : ℝ) + 1) * θ - θ / 2 := by
    dsimp [x]
    ring
  have hcos (n : ℕ) : (2 * Real.sin (θ / 2)) * Real.cos (((n : ℝ) + 1) * θ) =
      Real.sin (x (n + 1)) - Real.sin (x n) := by
    rw [hx₁, hx₀, Real.sin_add, Real.sin_sub]
    ring
  have hsin (n : ℕ) : (2 * Real.sin (θ / 2)) * Real.sin (((n : ℝ) + 1) * θ) =
      Real.cos (x n) - Real.cos (x (n + 1)) := by
    rw [hx₁, hx₀, Real.cos_add, Real.cos_sub]
    ring
  have hz : x 0 = θ / 2 := by dsimp [x]; ring
  constructor
  · rw [mul_sum]
    simp_rw [hcos]
    exact (sum_range_sub (fun n ↦ Real.sin (x n)) N).trans (by rw [hz])
  · rw [mul_sum]
    simp_rw [hsin]
    exact (sum_range_sub' (fun n ↦ Real.cos (x n)) N).trans (by rw [hz])

private theorem sin_half_angle_lower_bound {δ θ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hθ : θ ∈ Set.Icc δ (2 * Real.pi - δ)) :
    0 < Real.sin (δ / 2) ∧ Real.sin (δ / 2) ≤ Real.sin (θ / 2) := by
  have hδpos := Real.sin_pos_of_pos_of_lt_pi (show 0 < δ / 2 by linarith)
    (show δ / 2 < Real.pi by linarith [Real.pi_pos])
  refine ⟨hδpos, ?_⟩
  have hlo := hθ.1
  have hhi := hθ.2
  by_cases hmid : θ / 2 ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid (by linarith)
  · rw [← Real.sin_pi_sub (θ / 2)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)

/-- On the closed angular interval cut off by `δ`, both unweighted partial
sums have the common bound `1 / sin(δ/2)`. -/
theorem trigonometric_partial_sums_bound {δ θ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hθ : θ ∈ Set.Icc δ (2 * Real.pi - δ)) (N : ℕ) :
    |∑ n ∈ range N, Real.cos (((n : ℝ) + 1) * θ)| ≤ 1 / Real.sin (δ / 2) ∧
    |∑ n ∈ range N, Real.sin (((n : ℝ) + 1) * θ)| ≤ 1 / Real.sin (δ / 2) := by
  obtain ⟨hδpos, hsin⟩ := sin_half_angle_lower_bound hδ hδπ hθ
  have hθpos := hδpos.trans_le hsin
  have hscale : 0 < 2 * Real.sin (θ / 2) := by positivity
  have hbound {p u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
      (hp : (2 * Real.sin (θ / 2)) * p = u - v) : |p| ≤ 1 / Real.sin (δ / 2) := by
    have habs : (2 * Real.sin (θ / 2)) * |p| ≤ 2 := by
      rw [← abs_of_pos hscale, ← abs_mul, hp]
      calc
        _ ≤ |u - 0| + |0 - v| := abs_sub_le _ _ _
        _ ≤ 2 := by simpa only [sub_zero, zero_sub, abs_neg, one_add_one_eq_two] using add_le_add hu hv
    refine (le_div_iff₀ hδpos).mpr ?_
    exact (mul_le_mul_of_nonneg_left hsin (abs_nonneg p)).trans (by nlinarith only [habs])
  have ht := trigonometric_partial_sums_telescope N θ
  exact ⟨hbound (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) ht.1,
    hbound (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) ht.2⟩

private theorem tendstoUniformlyOn_harmonic_weights {E : Set ℝ} {a : ℕ → ℝ → ℝ} {C : ℝ}
    (h : ∀ N θ, θ ∈ E → |∑ n ∈ range N, a n θ| ≤ C) :
    ∃ F : ℝ → ℝ, TendstoUniformlyOn (fun N θ ↦ ∑ n ∈ range N, a n θ / ((n : ℝ) + 1)) F atTop E := by
  let b := fun (n : ℕ) (_ : ℝ) ↦ 1 / ((n : ℝ) + 1)
  have h₀ (θ : ℝ) (_hθ : θ ∈ E) (n : ℕ) : 0 ≤ b n θ := by dsimp [b]; positivity
  have ha (θ : ℝ) (_hθ : θ ∈ E) : Antitone fun n ↦ b n θ := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hb : TendstoUniformlyOn b (fun _ ↦ 0) atTop E :=
    tendsto_one_div_add_atTop_nhds_zero_nat.tendstoUniformlyOn_const E
  simpa only [b, mul_one_div] using tendstoUniformlyOn_dirichlet_series h h₀ ha hb

/-- Each of the two trigonometric harmonic series converges uniformly on an
angular interval bounded away from both multiples of `2π`. -/
theorem trig_harmonic_series_uniform {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    (∃ F : ℝ → ℝ, TendstoUniformlyOn (fun N θ ↦ ∑ n ∈ range N, cosine_harmonic_term n θ)
      F atTop (Set.Icc δ (2 * Real.pi - δ))) ∧
    (∃ G : ℝ → ℝ, TendstoUniformlyOn (fun N θ ↦ ∑ n ∈ range N, sine_harmonic_term n θ)
      G atTop (Set.Icc δ (2 * Real.pi - δ))) := by
  refine ⟨?_, ?_⟩
  · exact tendstoUniformlyOn_harmonic_weights (fun N _ hθ ↦ (trigonometric_partial_sums_bound hδ hδπ hθ N).1)
  · exact tendstoUniformlyOn_harmonic_weights (fun N _ hθ ↦ (trigonometric_partial_sums_bound hδ hδπ hθ N).2)

/-- Every angle strictly between `0` and `2π` belongs to one of the closed
angular intervals on which both harmonic series converge uniformly. -/
theorem trig_harmonic_series_pointwise {θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ < 2 * Real.pi) :
    (∃ S : ℝ, Tendsto (fun N ↦ ∑ n ∈ range N, cosine_harmonic_term n θ) atTop (𝓝 S)) ∧
    (∃ T : ℝ, Tendsto (fun N ↦ ∑ n ∈ range N, sine_harmonic_term n θ) atTop (𝓝 T)) := by
  let δ := min θ (2 * Real.pi - θ) / 2
  have hδ : 0 < δ := half_pos (lt_min hθ₀ (sub_pos.mpr hθπ))
  have hmin : min θ (2 * Real.pi - θ) ≤ Real.pi := by
    by_cases h : θ ≤ Real.pi
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hδπ : δ < Real.pi := by dsimp [δ]; linarith [Real.pi_pos]
  have hleft : min θ (2 * Real.pi - θ) ≤ θ := min_le_left _ _
  have hright : min θ (2 * Real.pi - θ) ≤ 2 * Real.pi - θ := min_le_right _ _
  have hθ : θ ∈ Set.Icc δ (2 * Real.pi - δ) := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  obtain ⟨⟨F, hF⟩, ⟨G, hG⟩⟩ := trig_harmonic_series_uniform hδ hδπ
  exact ⟨⟨F θ, hF.tendsto_at hθ⟩, ⟨G θ, hG.tendsto_at hθ⟩⟩

/-- The specified angle `π/(4N)` gives a fixed positive lower bound on the
sine series tail over frequencies `N+1` to `2N`. -/
theorem sine_harmonic_tail_lower_bound {N : ℕ} (hN : 0 < N) :
    let θ := Real.pi / (4 * (N : ℝ))
    θ ∈ Set.Ioo 0 (2 * Real.pi) ∧
      Real.sqrt 2 / 4 ≤ ∑ j ∈ Finset.Ico N (2 * N), sine_harmonic_term j θ := by
  intro θ
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hN)
  have hθpos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθle : θ ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hmul : (N : ℝ) * θ = Real.pi / 4 := by
    dsimp [θ]
    field_simp [hNreal.ne']
  refine ⟨⟨hθpos, by linarith [Real.pi_pos]⟩, ?_⟩
  have hterm (j : ℕ) (hj : j ∈ Finset.Ico N (2 * N)) :
      (Real.sqrt 2 / 2) / (2 * (N : ℝ)) ≤ sine_harmonic_term j θ := by
    have hindex := Finset.mem_Ico.mp hj
    have hl : (N : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (show N ≤ j + 1 by omega)
    have hu : (j : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast (show j + 1 ≤ 2 * N by omega)
    have hlo : Real.pi / 4 ≤ ((j : ℝ) + 1) * θ := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_right hl hθpos.le
    have hhi : ((j : ℝ) + 1) * θ ≤ Real.pi / 2 := by
      have h := mul_le_mul_of_nonneg_right hu hθpos.le
      nlinarith only [h, hmul]
    have hs : Real.sqrt 2 / 2 ≤ Real.sin (((j : ℝ) + 1) * θ) := by
      rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhi hlo
    calc
      _ ≤ (Real.sqrt 2 / 2) / ((j : ℝ) + 1) := div_le_div_of_nonneg_left (by positivity) (by positivity) hu
      _ ≤ _ := div_le_div_of_nonneg_right hs (by positivity)
  calc
    _ = ∑ _j ∈ Finset.Ico N (2 * N), (Real.sqrt 2 / 2) / (2 * (N : ℝ)) := by
      rw [Finset.sum_const, Nat.card_Ico, show 2 * N - N = N by omega, nsmul_eq_mul]
      field_simp [hNreal.ne']
      ring
    _ ≤ _ := sum_le_sum hterm

/-- The sine harmonic series fails the uniform Cauchy condition over the
whole open angular interval. -/
theorem not_tendstoUniformlyOn_sine_harmonic_open :
    ¬ ∃ F : ℝ → ℝ, TendstoUniformlyOn (fun N θ ↦ ∑ n ∈ range N, sine_harmonic_term n θ)
      F atTop (Set.Ioo 0 (2 * Real.pi)) := by
  rintro ⟨F, hF⟩
  have hε : 0 < Real.sqrt 2 / 4 := by positivity
  obtain ⟨M, hM⟩ := Metric.uniformCauchySeqOn_iff.mp hF.uniformCauchySeqOn _ hε
  let N := max M 1
  have hN : 0 < N := Nat.zero_lt_of_lt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1))
  have hMN : M ≤ N := le_max_left M 1
  have hNN : N ≤ 2 * N := by omega
  let θ := Real.pi / (4 * (N : ℝ))
  have htail := sine_harmonic_tail_lower_bound hN
  change θ ∈ Set.Ioo 0 (2 * Real.pi) ∧
    Real.sqrt 2 / 4 ≤ ∑ n ∈ Finset.Ico N (2 * N), sine_harmonic_term n θ at htail
  have hdist := hM (2 * N) (hMN.trans hNN) N hMN θ htail.1
  rw [Real.dist_eq, ← sum_Ico_eq_sub _ hNN] at hdist
  exact (not_lt_of_ge (htail.2.trans (le_abs_self _))) hdist

end MathLibrary.Analysis
