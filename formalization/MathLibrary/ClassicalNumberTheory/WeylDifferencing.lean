import MathLibrary.ClassicalNumberTheory.TorusRotations
import Mathlib.Algebra.Order.Chebyshev

/-! # Shift correlations and a rational quadratic orbit -/

namespace MathLibrary.ClassicalNumberTheory

open Filter Finset Real UnitAddTorus
open scoped BigOperators ComplexConjugate Topology

noncomputable section

private def sequenceMean (z : ℕ → ℂ) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ range N, z (n + 1)

private def correlation (z : ℕ → ℂ) (h n : ℕ) : ℂ := z (n + h) * conj (z n)

private theorem norm_sum_le_count (f : ℕ → ℂ) (N : ℕ)
    (hf : ∀ n ∈ range N, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ range N, f n‖ ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ range N, (1 : ℝ) := sum_le_sum hf
    _ = _ := by simp

private theorem constant_div_sample_tendsto (C : ℝ) :
    Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (𝓝 0) := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simpa [div_eq_mul_inv] using hN.inv_tendsto_atTop.const_mul C

private theorem sequenceMean_shift_error (z : ℕ → ℂ) (h : ℕ)
    (hz : ∀ n, 0 < n → ‖z n‖ ≤ 1) :
    Tendsto (fun N => sequenceMean (fun n => z (n + h)) N - sequenceMean z N)
      atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun N : ℕ => (2 * (h : ℝ)) / (N : ℝ)) ?_
    (constant_div_sample_tendsto _)
  intro N
  dsimp only
  let f : ℕ → ℂ := fun j => z (j + 1)
  have ha := sum_range_add f h N
  have hb := sum_range_add f N h
  rw [Nat.add_comm h N] at ha
  have hsum :
      (∑ j ∈ range N, z (j + 1 + h)) - (∑ j ∈ range N, z (j + 1)) =
        (∑ j ∈ range h, f (j + N)) - (∑ j ∈ range h, f j) := by
    have he := ha.symm.trans hb
    simp only [Nat.add_comm h, Nat.add_comm N] at he
    calc
      _ = (∑ j ∈ range N, f (j + h)) - (∑ j ∈ range N, f j) := by
        congr 1
        apply sum_congr rfl
        intro j hj
        dsimp [f]
        congr 1
        omega
      _ = _ := by linear_combination he
  rw [sequenceMean, sequenceMean, ← mul_sub, hsum, norm_mul, norm_inv, RCLike.norm_natCast,
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ := norm_sum_le_count (fun j => f (j + N)) h (fun j _ => hz _ (by omega))
  have h₂ := norm_sum_le_count f h (fun j _ => hz _ (by omega))
  exact (norm_sub_le _ _).trans (by linarith)

private theorem correlation_norm (z : ℕ → ℂ) (hz : ∀ n, 0 < n → ‖z n‖ ≤ 1)
    (h : ℕ) {n : ℕ} (hn : 0 < n) : ‖correlation z h n‖ ≤ 1 := by
  rw [correlation, norm_mul, Complex.norm_conj]
  exact mul_le_one₀ (hz _ (by omega)) (norm_nonneg _) (hz _ hn)

private theorem correlation_mean_tendsto (z : ℕ → ℂ) (h : ℕ)
    (hz : ∀ n, 0 < n → ‖z n‖ ≤ 1)
    (hc : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ range (N - h), correlation z h (n + 1)) atTop (𝓝 0)) :
    Tendsto (sequenceMean (correlation z h)) atTop (𝓝 0) := by
  let truncated : ℕ → ℂ := fun N => (N : ℂ)⁻¹ *
    ∑ n ∈ range (N - h), correlation z h (n + 1)
  have he : Tendsto (fun N => sequenceMean (correlation z h) N - truncated N)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun N : ℕ => (h : ℝ) / (N : ℝ)) ?_
      (constant_div_sample_tendsto _)
    filter_upwards [eventually_ge_atTop h] with N hN
    let f : ℕ → ℂ := fun n => correlation z h (n + 1)
    have hsplit := sum_range_add f (N - h) h
    rw [Nat.sub_add_cancel hN] at hsplit
    change ‖(N : ℂ)⁻¹ * (∑ n ∈ range N, f n) -
      (N : ℂ)⁻¹ * (∑ n ∈ range (N - h), f n)‖ ≤ (h : ℝ) / (N : ℝ)
    rw [← mul_sub, hsplit, add_sub_cancel_left, norm_mul, norm_inv, RCLike.norm_natCast,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_sum_le_count _ _ (fun n _ => correlation_norm z hz h (Nat.succ_pos _)))
      (by positivity)
  have htr : Tendsto truncated atTop (𝓝 0) := hc
  simpa only [sub_add_cancel, add_zero] using he.add htr

private theorem sequenceMean_re (z : ℕ → ℂ) (N : ℕ) :
    (sequenceMean z N).re = (N : ℝ)⁻¹ * ∑ n ∈ range N, (z (n + 1)).re := by
  have hcast : (N : ℂ)⁻¹ = ((N : ℝ)⁻¹ : ℝ) := by simp
  simp only [sequenceMean, hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum]

private theorem sequenceMean_norm_sq_le (z : ℕ → ℂ) (N : ℕ) :
    ‖sequenceMean z N‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖z (n + 1)‖ ^ 2 := by
  have hnorm : ‖sequenceMean z N‖ ≤ (∑ n ∈ range N, ‖z (n + 1)‖) / (N : ℝ) := by
    rw [sequenceMean, norm_mul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by
    simpa [div_eq_inv_mul] using
      (sum_div_card_sq_le_sum_sq_div_card (s := range N) (f := fun n => ‖z (n + 1)‖)))

private theorem norm_sum_complex_sq (f : ℕ → ℂ) (H : ℕ) :
    ‖∑ i ∈ range H, f i‖ ^ 2 =
      ∑ i ∈ range H, ∑ j ∈ range H, (f i * conj (f j)).re := by
  have h := congrArg Complex.re (Complex.mul_conj' (∑ i ∈ range H, f i))
  rw [sum_comm]
  simpa only [map_sum, sum_mul, mul_sum, Complex.re_sum, ← Complex.ofReal_pow,
    Complex.ofReal_re] using h.symm

private theorem pairCorrelation_re_tendsto (z : ℕ → ℂ)
    (hz : ∀ n, 0 < n → ‖z n‖ ≤ 1)
    (hc : ∀ h, 0 < h → Tendsto (sequenceMean (correlation z h)) atTop (𝓝 0))
    {i j : ℕ} (hij : i ≠ j) :
    Tendsto (fun N => (sequenceMean (fun n => z (n + i) * conj (z (n + j))) N).re)
      atTop (𝓝 0) := by
  have hpos (a b : ℕ) (hab : b < a) :
      Tendsto (sequenceMean (fun n => z (n + a) * conj (z (n + b)))) atTop (𝓝 0) := by
    have hshift := sequenceMean_shift_error (correlation z (a - b)) b (fun n hn => correlation_norm z hz _ hn)
    have hsum := hshift.add (hc (a - b) (by omega))
    have hseq : (fun n => correlation z (a - b) (n + b)) =
        (fun n => z (n + a) * conj (z (n + b))) := by
      funext n
      have hindex : n + b + (a - b) = n + a := by omega
      rw [correlation, hindex]
    simpa only [hseq, sub_add_cancel, add_zero] using hsum
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hswap (N : ℕ) :
        (sequenceMean (fun n => z (n + j) * conj (z (n + i))) N).re =
          (sequenceMean (fun n => z (n + i) * conj (z (n + j))) N).re := by
      simp only [sequenceMean_re]
      congr 1
      apply sum_congr rfl
      intro n hn
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have h := (Complex.continuous_re.tendsto 0).comp (hpos j i hlt)
    exact (by simpa only [Function.comp_apply, Complex.zero_re] using h :
      Tendsto (fun N => (sequenceMean (fun n => z (n + j) * conj (z (n + i))) N).re)
        atTop (𝓝 0)).congr hswap
  · simpa only [Function.comp_apply, Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp (hpos i j hgt)

private theorem sequenceMean_diagonal_le (z : ℕ → ℂ)
    (hz : ∀ n, 0 < n → ‖z n‖ ≤ 1) (i : ℕ) {N : ℕ} (hN : 0 < N) :
    (sequenceMean (fun n => z (n + i) * conj (z (n + i))) N).re ≤ 1 := by
  rw [sequenceMean_re, ← div_eq_inv_mul, div_le_iff₀ (by exact_mod_cast hN), one_mul]
  calc
    _ ≤ ∑ _ ∈ range N, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hz (n + 1 + i) (by omega)) 2
    _ = _ := by simp

/-- Van der Corput's criterion with the correlation sum truncated at `N - h`.
Math Workspace anchor: h-f25999eeeab95ffb -/
theorem van_der_corput_tendsto_zero (z : ℕ → ℂ) (hz : ∀ n, 0 < n → ‖z n‖ ≤ 1)
    (hc : ∀ h : ℕ, 0 < h → Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ range (N - h), z (n + 1 + h) * conj (z (n + 1))) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N, z (n + 1)) atTop (𝓝 0) := by
  change Tendsto (sequenceMean z) atTop (𝓝 0)
  have hfull h (hh : 0 < h) : Tendsto (sequenceMean (correlation z h)) atTop (𝓝 0) :=
    correlation_mean_tendsto z h hz (hc h hh)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < (ε / 2) ^ 2 by positivity)
  let H := m + 1
  have hH : 0 < H := Nat.succ_pos m
  have hHr : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hHc : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hsmall : 1 / (H : ℝ) < (ε / 2) ^ 2 := by simpa [H] using hm
  let w (n : ℕ) := ∑ i ∈ range H, z (n + i)
  let A (N : ℕ) := (H : ℂ)⁻¹ * sequenceMean w N
  let pair (N i j : ℕ) := (sequenceMean (fun n => z (n + i) * conj (z (n + j))) N).re
  -- With H fixed, only finitely many off-diagonal correlations contribute to the error.
  let error (N : ℕ) := ∑ i ∈ range H, ∑ j ∈ range H, if i = j then 0 else |pair N i j|
  have herr : Tendsto error atTop (𝓝 0) := by
    have hterm (i j : ℕ) : Tendsto (fun N => if i = j then 0 else |pair N i j|) atTop (𝓝 0) := by
      by_cases hij : i = j
      · simp [hij]
      · simpa [hij, pair] using (pairCorrelation_re_tendsto z hz hfull hij).abs
    have hrow (i : ℕ) : Tendsto (fun N => ∑ j ∈ range H, if i = j then 0 else |pair N i j|)
        atTop (𝓝 0) := by
      simpa using tendsto_finset_sum (range H) (fun j _ => hterm i j)
    simpa [error] using tendsto_finset_sum (range H) (fun i _ => hrow i)
  have hbound (N : ℕ) (hN : 0 < N) :
      ‖A N‖ ^ 2 ≤ 1 / (H : ℝ) + ((H : ℝ)⁻¹) ^ 2 * error N := by
    have hexpand :
        (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖w (n + 1)‖ ^ 2 =
          ∑ i ∈ range H, ∑ j ∈ range H, pair N i j := by
      simp only [w, pair, norm_sum_complex_sq, sequenceMean_re, mul_sum]
      rw [sum_comm (s := range N) (t := range H)]
      apply sum_congr rfl
      intro i hi
      exact sum_comm
    have hoff : (∑ i ∈ range H, ∑ j ∈ range H, pair N i j) ≤ (H : ℝ) + error N := by
      calc
        _ ≤ ∑ i ∈ range H, ∑ j ∈ range H,
            ((if i = j then 1 else 0) + (if i = j then 0 else |pair N i j|)) := by
          apply sum_le_sum
          intro i hi
          apply sum_le_sum
          intro j hj
          by_cases hij : i = j
          · subst j
            simpa [pair] using sequenceMean_diagonal_le z hz i hN
          · simpa [hij] using le_abs_self (pair N i j)
        _ = _ := by
          simp only [sum_add_distrib, error]
          congr 1
          calc
            _ = ∑ _ ∈ range H, (1 : ℝ) := by
              apply sum_congr rfl
              intro i hi
              simp [hi]
            _ = _ := by simp
    calc
      ‖A N‖ ^ 2 = ((H : ℝ)⁻¹) ^ 2 * ‖sequenceMean w N‖ ^ 2 := by
        dsimp only [A]
        rw [norm_mul, norm_inv, RCLike.norm_natCast, mul_pow]
      _ ≤ ((H : ℝ)⁻¹) ^ 2 * ((H : ℝ) + error N) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sequenceMean_norm_sq_le w N).trans (hexpand ▸ hoff)
      _ = _ := by field_simp
  -- Averaging the first H shifts changes the original mean by a vanishing error.
  have hshift :
      Tendsto (fun N => sequenceMean z N - A N) atTop (𝓝 0) := by
    have hdiff (N : ℕ) :
        sequenceMean z N - A N = (H : ℂ)⁻¹ *
          ∑ i ∈ range H, (sequenceMean z N - sequenceMean (fun n => z (n + i)) N) := by
      have hline : sequenceMean w N =
          ∑ i ∈ range H, sequenceMean (fun n => z (n + i)) N := by
        simp only [w, sequenceMean, ← mul_sum]
        congr 1
        exact sum_comm
      dsimp only [A]
      rw [hline, sum_sub_distrib, mul_sub, sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hHc, one_mul]
    have hlim := tendsto_finset_sum (range H) (fun i _ => (sequenceMean_shift_error z i hz).neg)
    simp only [neg_sub, neg_zero, sum_const_zero] at hlim
    simpa only [hdiff, mul_zero] using hlim.const_mul ((H : ℂ)⁻¹)
  have hlim : Tendsto (fun N => 1 / (H : ℝ) + ((H : ℝ)⁻¹) ^ 2 * error N)
      atTop (𝓝 (1 / (H : ℝ))) := by
    simpa only [mul_zero, add_zero] using
      (herr.const_mul ((H : ℝ)⁻¹ ^ 2)).const_add (1 / (H : ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℕ), (tendsto_order.1 hlim).2 _ hsmall,
      Metric.tendsto_nhds.1 hshift (ε / 2) (by positivity)] with N hN hb he
  have hA : ‖A N‖ < ε / 2 := by
    have hs := (hbound N hN).trans_lt hb
    nlinarith [norm_nonneg (A N)]
  rw [dist_zero_right] at he ⊢
  calc
    ‖sequenceMean z N‖ = ‖(sequenceMean z N - A N) + A N‖ := by rw [sub_add_cancel]
    _ ≤ ‖sequenceMean z N - A N‖ + ‖A N‖ := norm_add_le _ _
    _ < ε := by linarith

/-- The phase in Exercise 12.2.
Math Workspace anchor: h-f23f8a4b95d4cda0 -/
def rationalQuadraticPhase (n : ℕ) : ℝ := (n : ℝ) ^ 2 / 4 + (n : ℝ) / 6 + √2

/-- The phase projected to the one-dimensional torus.
Math Workspace anchor: h-f23f8a4b95d4cda0 -/
def rationalQuadraticOrbit (n : ℕ) : UnitAddTorus Unit :=
  fun _ => (rationalQuadraticPhase n : UnitAddCircle)

/-- Twelve steps change the real phase by the integer in the solution.
Math Workspace anchor: h-f23f8a4b95d4cda0 -/
theorem rationalQuadraticPhase_shift (n : ℕ) :
    rationalQuadraticPhase (n + 12) - rationalQuadraticPhase n =
      ((6 * (n : ℤ) + 36 + 2 : ℤ) : ℝ) := by
  unfold rationalQuadraticPhase
  push_cast
  ring

/-- The orbit has period twelve modulo one.
Math Workspace anchor: h-f23f8a4b95d4cda0 -/
theorem rationalQuadraticOrbit_period : Function.Periodic rationalQuadraticOrbit 12 := by
  intro n
  funext i
  change (rationalQuadraticPhase (n + 12) : UnitAddCircle) =
    (rationalQuadraticPhase n : UnitAddCircle)
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, rationalQuadraticPhase_shift]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨6 * (n : ℤ) + 36 + 2, by simp⟩

/-- Every point of the orbit occurs in its first twelve terms.
Math Workspace anchor: h-f23f8a4b95d4cda0 -/
theorem rationalQuadraticOrbit_finite_range : (Set.range rationalQuadraticOrbit).Finite := by
  refine (Set.finite_range (fun r : Fin 12 => rationalQuadraticOrbit r)).subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨n % 12, Nat.mod_lt _ (by decide)⟩, ?_⟩
  change rationalQuadraticOrbit (n % 12) = rationalQuadraticOrbit n
  calc
    _ = rationalQuadraticOrbit (n % 12 + n / 12 * 12) :=
      (rationalQuadraticOrbit_period.nat_mul (n / 12) (n % 12)).symm
    _ = _ := by
      congr 1
      simpa only [Nat.mul_comm] using (Nat.mod_add_div n 12)

/-- At frequency twelve the contribution of the nonconstant terms is integral.
Math Workspace anchor: h-f23f8a4b95d4cda0 -/
theorem rationalQuadraticOrbit_twelfth_mode (n : ℕ) :
    mFourier (fun _ : Unit => (12 : ℤ)) (rationalQuadraticOrbit n) =
      weylExp (12 * √2) := by
  unfold rationalQuadraticOrbit
  rw [torusFourier_apply_coe]
  have hphase : (12 : ℝ) * rationalQuadraticPhase n =
      ((3 * (n : ℤ) ^ 2 + 2 * (n : ℤ) : ℤ) : ℝ) + 12 * √2 := by
    unfold rationalQuadraticPhase
    push_cast
    ring
  simp only [Fintype.sum_unique, Int.cast_ofNat, hphase, weylExp_add, weylExp_intCast, one_mul]

/-- The average at frequency twelve is constant on every nonempty sample.
Math Workspace anchor: h-f23f8a4b95d4cda0 -/
theorem rationalQuadraticOrbit_twelfth_mean {N : ℕ} (hN : 0 < N) :
    torusFourierMean rationalQuadraticOrbit (fun _ => (12 : ℤ)) N = weylExp (12 * √2) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [torusFourierMean, rationalQuadraticOrbit_twelfth_mode, nsmul_eq_mul, hN0]

/-- The twelfth Fourier average has modulus one on every nonempty sample.
Math Workspace anchor: h-f23f8a4b95d4cda0 -/
theorem rationalQuadraticOrbit_twelfth_mean_norm {N : ℕ} (hN : 0 < N) :
    ‖torusFourierMean rationalQuadraticOrbit (fun _ => (12 : ℤ)) N‖ = 1 := by
  rw [rationalQuadraticOrbit_twelfth_mean hN, weylExp_norm]

/-- The frequency twelve witnesses failure of the Weyl vanishing condition.
Math Workspace anchor: h-f23f8a4b95d4cda0 -/
theorem rationalQuadraticOrbit_weyl_obstruction :
    ∃ k : Unit → ℤ, k ≠ 0 ∧
      ¬ Tendsto (torusFourierMean rationalQuadraticOrbit k) atTop (𝓝 0) := by
  refine ⟨fun _ => 12, ?_, ?_⟩
  · intro h
    have h₀ := congrFun h ()
    norm_num at h₀
  · intro h
    have hphase : Tendsto (torusFourierMean rationalQuadraticOrbit (fun _ => (12 : ℤ)))
        atTop (𝓝 (weylExp (12 * √2))) :=
      tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun _ hN =>
        (rationalQuadraticOrbit_twelfth_mean hN).symm)
    have hzero := tendsto_nhds_unique hphase h
    simpa [hzero] using weylExp_norm (12 * √2)

end

end MathLibrary.ClassicalNumberTheory
