import MathLibrary.AnalyticCombinatorics.BinomialGamma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option autoImplicit false

open Set Filter
open scoped Topology Asymptotics

namespace MathLibrary.AnalyticCombinatorics

noncomputable def normalizedPowerCoeff (α : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)^(α+1) * realPowerCoeff α n

noncomputable def coefficientStepRatio (α x : ℝ) : ℝ :=
  (1+x)^α * (1-α*x)

private theorem coefficientStepRatio_deriv (α x : ℝ) (hx : -1 < x) :
    HasDerivAt (coefficientStepRatio α) (-α*(α+1)*x*(1+x)^(α-1)) x := by
  have h : (1+x : ℝ) ≠ 0 := by linarith
  have hpow := ((hasDerivAt_id x).const_add 1).rpow_const
    (p := α) (Or.inl h)
  have hlin := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul α)
  have hh := hpow.mul hlin
  convert hh using 1
  simp only [id_eq, mul_one, one_mul, zero_sub, Pi.sub_apply]
  have hh' : (1+x)^α = (1+x)^(α-1)*(1+x) := by
    calc
      (1+x)^α = (1+x)^(α-1+1) := by congr 1; ring
      _ = (1+x)^(α-1)*(1+x) := by
        rw [Real.rpow_add (by linarith : 0 < 1+x), Real.rpow_one]
  rw [hh']
  ring

private theorem rpow_bound_unit_interval (α x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (1+x)^(α-1) ≤ (2:ℝ)^(max (α-1) 0) := by
  have h₁ : 1 ≤ 1+x := by linarith
  have h₂ : 1+x ≤ 2 := by linarith
  exact (Real.rpow_le_rpow_of_exponent_le h₁ (le_max_left _ _)).trans
    (Real.rpow_le_rpow (by positivity) h₂ (le_max_right _ _))

/-- First-order term cancels exactly, so the multiplicative increment has
a genuine quadratic error, uniformly on 0 ≤ x ≤ 1 for each fixed α.
Math Workspace anchor: h-a9bf4d2d02ac5032 -/
theorem coefficientStepRatio_quadratic (α x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |coefficientStepRatio α x - 1| ≤
      (|α*(α+1)| * (2:ℝ)^(max (α-1) 0))*x^2 := by
  by_cases h0 : x = 0
  · subst x
    simp [coefficientStepRatio]
  have hpos := lt_of_le_of_ne hx (Ne.symm h0)
  have hc : ContinuousOn (coefficientStepRatio α) (Icc 0 x) := by
    intro t ht
    exact (coefficientStepRatio_deriv α t (by linarith [ht.1])).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope
    (coefficientStepRatio α) (fun t => -α*(α+1)*t*(1+t)^(α-1)) hpos hc
    (fun t ht => coefficientStepRatio_deriv α t (by linarith [ht.1]))
  have hz : coefficientStepRatio α 0 = 1 := by simp [coefficientStepRatio]
  rw [hz, sub_zero] at he
  have he' : coefficientStepRatio α x - 1 = (-α*(α+1)*t*(1+t)^(α-1))*x := by
    apply (div_eq_iff h0).mp
    exact he.symm
  have ht0 : 0 ≤ 1+t := by linarith [ht.1]
  rw [he', abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos ht.1,
    abs_of_nonneg (Real.rpow_nonneg ht0 (α-1)), abs_of_nonneg hx]
  have hb := rpow_bound_unit_interval α t ht.1.le (ht.2.le.trans hx')
  have hA : 0 ≤ |α*(α+1)| := abs_nonneg _
  have hB : 0 ≤ (2:ℝ)^(max (α-1) 0) := by positivity
  have htR : t * (1+t)^(α-1) ≤ x * (2:ℝ)^(max (α-1) 0) :=
    mul_le_mul ht.2.le hb (Real.rpow_nonneg ht0 _) hx
  calc
    |α| * |α+1| * t * (1+t)^(α-1) * x =
        |α*(α+1)| * (t * (1+t)^(α-1)) * x := by rw [abs_mul]; ring
    _ ≤ |α*(α+1)| * (x * (2:ℝ)^(max (α-1) 0)) * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htR hA) hx
    _ = |α*(α+1)| * (2:ℝ)^(max (α-1) 0) * x^2 := by ring

/-- Math Workspace anchor: h-a9bf4d2d02ac5032 -/
theorem normalizedPowerCoeff_step (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    normalizedPowerCoeff α (n+1) =
      normalizedPowerCoeff α n * coefficientStepRatio α (1/(n : ℝ)) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < (n : ℝ)+1 := by positivity
  have hi : 0 < 1+1/(n : ℝ) := by positivity
  rw [normalizedPowerCoeff, realPowerCoeff_succ, normalizedPowerCoeff, coefficientStepRatio]
  push_cast
  rw [Real.rpow_add hs α 1, Real.rpow_one,
    Real.rpow_add hp α 1, Real.rpow_one]
  have he : ((n:ℝ)+1)^α = (n:ℝ)^α * (1+1/(n:ℝ))^α := by
    rw [← Real.mul_rpow hp.le hi.le]
    congr 1
    field_simp
  rw [he]
  field_simp

private theorem normalizedPowerCoeff_difference_bound (α : ℝ)
    (hα : ∀ k : ℤ, α ≠ (k : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |normalizedPowerCoeff α (n+1)-normalizedPowerCoeff α n| ≤ C/(n : ℝ)^2 := by
  have hconv : Tendsto (normalizedPowerCoeff α) atTop (𝓝 (1/Real.Gamma (-α))) :=
    realPowerCoeff_scaled_limit α hα
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp
    (Metric.isBounded_range_of_tendsto _ hconv)
  have hbound (n : ℕ) : |normalizedPowerCoeff α n| ≤ B := by
    have h := hB (mem_range_self n)
    simpa [Metric.mem_closedBall, Real.dist_eq] using h
  have hBn : 0 ≤ B := (abs_nonneg _).trans (hbound 0)
  let A := |α*(α+1)| * (2:ℝ)^(max (α-1) 0)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨B*A, mul_nonneg hBn hA, ?_⟩
  intro n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hrat := coefficientStepRatio_quadratic α (1/(n:ℝ))
    (by positivity) ((div_le_one hp).mpr hp')
  rw [normalizedPowerCoeff_step α hn, ← mul_sub_one, abs_mul]
  calc
    |normalizedPowerCoeff α n| * |coefficientStepRatio α (1/(n:ℝ))-1| ≤
        B * (A*(1/(n:ℝ))^2) :=
      mul_le_mul (hbound n) hrat (abs_nonneg _) hBn
    _ = B*A/(n:ℝ)^2 := by field_simp

/-- Quantitative convergence from a summable 1/n² bound on successive increments.
The finite telescoping bound is proved by induction, then passed to the actual limit. -/
private theorem convergent_increment_rate (b : ℕ → ℝ) (L C : ℝ)
    (hC : 0 ≤ C) (hl : Tendsto b atTop (𝓝 L))
    (hd : ∀ n : ℕ, 1 ≤ n → |b (n+1)-b n| ≤ C/(n:ℝ)^2) :
    ∀ n : ℕ, 1 ≤ n → |b n-L| ≤ 2*C/(n:ℝ) := by
  intro n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfin (k : ℕ) : |b (n+k)-b n| ≤ 2*C*(1/(n:ℝ)-1/((n+k:ℕ):ℝ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : 1 ≤ n+k := by omega
      have hk' : 1 ≤ ((n+k:ℕ):ℝ) := by exact_mod_cast hk
      let y : ℝ := ((n+k:ℕ):ℝ)
      have hy : 1 ≤ y := hk'
      have hy0 : 0 < y := by linarith
      have hy1 : 0 < y+1 := by linarith
      have hstep : C/y^2 ≤ 2*C*(1/y-1/(y+1)) := by
        have hbase : 1/y^2 ≤ 2*(1/y-1/(y+1)) := by
          field_simp
          nlinarith
        simpa [mul_div_assoc, mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_left hbase hC
      calc
        |b (n+(k+1))-b n| ≤ |b ((n+k)+1)-b (n+k)|+|b (n+k)-b n| := by
          simpa [Nat.add_assoc] using abs_sub_le (b ((n+k)+1)) (b (n+k)) (b n)
        _ ≤ C/y^2 + 2*C*(1/(n:ℝ)-1/y) := add_le_add (hd _ hk) ih
        _ ≤ 2*C*(1/y-1/(y+1)) + 2*C*(1/(n:ℝ)-1/y) := add_le_add hstep le_rfl
        _ = 2*C*(1/(n:ℝ)-1/((n+(k+1):ℕ):ℝ)) := by dsimp [y]; push_cast; ring
  have hlim : Tendsto (fun k : ℕ => |b (n+k)-b n|) atTop (𝓝 |L-b n|) := by
    have hb : Tendsto (fun k : ℕ => b (n+k)) atTop (𝓝 L) := by
      simpa [Nat.add_comm] using hl.comp (tendsto_add_atTop_nat n)
    exact (hb.sub_const _).abs
  have hle : |L-b n| ≤ 2*C/(n:ℝ) := by
    apply le_of_tendsto' hlim
    intro k
    have hk0 : 0 ≤ 1/((n+k:ℕ):ℝ) := by positivity
    calc
      |b (n+k)-b n| ≤ 2*C*(1/(n:ℝ)-1/((n+k:ℕ):ℝ)) := hfin k
      _ ≤ 2*C*(1/(n:ℝ)) := mul_le_mul_of_nonneg_left (sub_le_self _ hk0) (by positivity)
      _ = 2*C/(n:ℝ) := by ring
  rwa [abs_sub_comm]


/-- Math Workspace anchor: h-a9bf4d2d02ac5032 -/
theorem normalizedPowerCoeff_rate (α : ℝ) (hα : ∀ k : ℤ, α ≠ (k : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |normalizedPowerCoeff α n - 1/Real.Gamma (-α)| ≤ C/(n : ℝ) := by
  obtain ⟨C, hC, hd⟩ := normalizedPowerCoeff_difference_bound α hα
  exact ⟨2*C, by positivity,
    convergent_increment_rate _ _ _ hC (realPowerCoeff_scaled_limit α hα) hd⟩

noncomputable def relativePowerError (α : ℝ) (n : ℕ) : ℝ :=
  normalizedPowerCoeff α n * Real.Gamma (-α) - 1

/-- Math Workspace anchor: h-a9bf4d2d02ac5032 -/
theorem relativePowerError_bound (α : ℝ) (hα : ∀ k : ℤ, α ≠ (k : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |relativePowerError α n| ≤ C/(n:ℝ) := by
  obtain ⟨C, hC, hb⟩ := normalizedPowerCoeff_rate α hα
  have hg : Real.Gamma (-α) ≠ 0 := by
    intro he
    apply gamma_leading_constant_nonzero α hα
    simp [he]
  refine ⟨C*|Real.Gamma (-α)|, by positivity, ?_⟩
  intro n hn
  have he : relativePowerError α n =
      (normalizedPowerCoeff α n - 1/Real.Gamma (-α))*Real.Gamma (-α) := by
    rw [relativePowerError]
    field_simp
  rw [he, abs_mul]
  exact (mul_le_mul_of_nonneg_right (hb n hn) (abs_nonneg _)).trans_eq (by ring)

/-- Math Workspace anchor: h-a9bf4d2d02ac5032 -/
theorem relativePowerError_bigO (α : ℝ) (hα : ∀ k : ℤ, α ≠ (k : ℝ)) :
    (relativePowerError α) =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  obtain ⟨C, hC, hb⟩ := relativePowerError_bound α hα
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  simpa [div_eq_mul_inv] using hb n hn

/-- Math Workspace anchor: h-a9bf4d2d02ac5032 -/
theorem realPowerCoeff_relative_identity (α : ℝ) (hα : ∀ k : ℤ, α ≠ (k : ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    realPowerCoeff α n = (n:ℝ)^(-α-1)/Real.Gamma (-α)*(1+relativePowerError α n) := by
  have hg : Real.Gamma (-α) ≠ 0 := by
    intro he
    apply gamma_leading_constant_nonzero α hα
    simp [he]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [relativePowerError, normalizedPowerCoeff, show -α-1 = -(α+1) by ring,
    Real.rpow_neg hn'.le]
  field_simp [Real.rpow_ne_zero _ hn'.ne']
  ring

/-- The complete quantitative conclusion of Theorem 4.6.
The relative error is O(1/n), derived independently of the external Stirling input,
not inferred from pointwise convergence.
Math Workspace anchor: h-a9bf4d2d02ac5032 -/
theorem realPowerCoeff_transfer (α : ℝ) (hα : ∀ k : ℤ, α ≠ (k : ℝ)) :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) ∧
      (∀ n : ℕ, 1 ≤ n →
        realPowerCoeff α n = (n:ℝ)^(-α-1)/Real.Gamma (-α)*(1+e n)) ∧
      1/Real.Gamma (-α) ≠ 0 ∧
      (α < 0 → 0 < 1/Real.Gamma (-α)) ∧
      (∀ m : ℕ, (m:ℝ) < α → α < (m:ℝ)+1 →
         0 < (-1:ℝ)^(m+1)*(1/Real.Gamma (-α))) :=
  ⟨relativePowerError α, relativePowerError_bigO α hα,
    fun _ hn => realPowerCoeff_relative_identity α hα hn,
    gamma_leading_constant_nonzero α hα,
    gamma_leading_constant_pos α, gamma_leading_constant_sign α hα⟩

/-- Quantitative shifted Gamma ratio in the noninteger case; not claimed
for all arbitrary real pairs of shifts in Lemma 4.5.
Math Workspace anchor: h-a9bf4d2d02ac5032 -/
theorem gamma_ratio_noninteger_shift (α : ℝ) (hα : ∀ k : ℤ, α ≠ (k : ℝ)) :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) ∧
      ∀ n : ℕ, 1 ≤ n →
      Real.Gamma ((n:ℝ)-α)/Real.Gamma ((n:ℝ)+1) =
        (n:ℝ)^(-α-1)*(1+e n) := by
  obtain ⟨e, he, hid, _⟩ := realPowerCoeff_transfer α hα
  refine ⟨e, he, ?_⟩
  intro n hn
  have hg : Real.Gamma (-α) ≠ 0 := by
    intro he'
    apply gamma_leading_constant_nonzero α hα
    simp [he']
  have hf : Real.Gamma ((n:ℝ)+1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h := hid n hn
  rw [realPowerCoeff_gamma α hα] at h
  field_simp at h ⊢
  linear_combination h


noncomputable def normalizedGammaShift (s : ℝ) (n : ℕ) : ℝ :=
  (Real.Gamma ((n:ℝ)+s)/Real.Gamma ((n:ℝ)+1)) / (n:ℝ)^(s-1)

private def GammaShiftRate (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ n : ℕ, N ≤ n → |normalizedGammaShift s n-1| ≤ C/(n:ℝ)

private theorem normalizedGammaShift_step (s : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hs : (n:ℝ)+s ≠ 0) :
    normalizedGammaShift (s+1) n =
      normalizedGammaShift s n * (1+s/(n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hf : Real.Gamma ((n:ℝ)+1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [normalizedGammaShift, normalizedGammaShift,
    show (n:ℝ)+(s+1) = (n:ℝ)+s+1 by ring, Real.Gamma_add_one hs,
    show s+1-1 = (s-1)+1 by ring, Real.rpow_add hn', Real.rpow_one]
  field_simp [Real.rpow_ne_zero _ hn'.ne']

private theorem gammaShiftRate_zero : GammaShiftRate 0 := by
  refine ⟨0, le_rfl, 1, le_rfl, ?_⟩
  intro n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hg := (Real.Gamma_pos_of_pos hp).ne'
  rw [normalizedGammaShift, add_zero, zero_sub, Real.Gamma_add_one hp.ne',
    Real.rpow_neg hp.le, Real.rpow_one]
  field_simp
  simp

private theorem gammaShiftRate_succ (s : ℝ) (h : GammaShiftRate s) :
    GammaShiftRate (s+1) := by
  obtain ⟨C, hC, N, hN, hb⟩ := h
  obtain ⟨M, hM⟩ := exists_nat_gt (|s|+1)
  refine ⟨C*(1+|s|)+|s|, by positivity, max N M, hN.trans (le_max_left _ _), ?_⟩
  intro n hn
  have hnN := (le_max_left N M).trans hn
  have hn1 := hN.trans hnN
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnge : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hnM : (M:ℝ) ≤ (n:ℝ) := by exact_mod_cast ((le_max_right N M).trans hn)
  have hs0 : 0 < (n:ℝ)+s := by linarith [neg_abs_le s]
  have hsmall : |s|/(n:ℝ) ≤ |s| := by
    simpa using div_le_div_of_nonneg_left (abs_nonneg s) (by norm_num : (0:ℝ)<1) hnge
  have hratio : |1+s/(n:ℝ)| ≤ 1+|s| := by
    calc
      |1+s/(n:ℝ)| ≤ |(1:ℝ)|+|s/(n:ℝ)| := abs_add_le _ _
      _ ≤ 1+|s| := by rw [abs_one, abs_div, abs_of_pos hn']; linarith
  rw [normalizedGammaShift_step s hn1 hs0.ne', show normalizedGammaShift s n *
      (1+s/(n:ℝ))-1 = (normalizedGammaShift s n-1)*(1+s/(n:ℝ))+s/(n:ℝ) by ring]
  calc
    |(normalizedGammaShift s n-1)*(1+s/(n:ℝ))+s/(n:ℝ)| ≤
        |normalizedGammaShift s n-1| * |1+s/(n:ℝ)| + |s|/(n:ℝ) := by
      simpa only [abs_mul, abs_div, abs_of_pos hn'] using abs_add_le
        ((normalizedGammaShift s n-1)*(1+s/(n:ℝ))) (s/(n:ℝ))
    _ ≤ (C/(n:ℝ))*(1+|s|)+|s|/(n:ℝ) :=
      add_le_add (mul_le_mul (hb n hnN) hratio (abs_nonneg _) (by positivity)) le_rfl
    _ = (C*(1+|s|)+|s|)/(n:ℝ) := by ring

private theorem gammaShiftRate_pred (s : ℝ) (h : GammaShiftRate s) :
    GammaShiftRate (s-1) := by
  obtain ⟨C, hC, N, hN, hb⟩ := h
  let t := s-1
  obtain ⟨M, hM⟩ := exists_nat_gt (2*|t|+1)
  refine ⟨2*(C+|t|), by positivity, max N M, hN.trans (le_max_left _ _), ?_⟩
  intro n hn
  have hnN := (le_max_left N M).trans hn
  have hn1 := hN.trans hnN
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnM : (M:ℝ) ≤ (n:ℝ) := by exact_mod_cast ((le_max_right N M).trans hn)
  have ht0 : 0 < (n:ℝ)+t := by linarith [neg_abs_le t, abs_nonneg t]
  have hsmall : |t/(n:ℝ)| < 1/2 := by
    rw [abs_div, abs_of_pos hn', div_lt_iff₀ hn']
    linarith
  have hpos : (1:ℝ)/2 < 1+t/(n:ℝ) := by linarith [(abs_lt.mp hsmall).1]
  have he := normalizedGammaShift_step t hn1 ht0.ne'
  have hs : t+1 = s := by dsimp [t]; ring
  rw [hs] at he
  change |normalizedGammaShift t n-1| ≤ _
  have he' : normalizedGammaShift t n-1 =
      ((normalizedGammaShift s n-1)-t/(n:ℝ))/(1+t/(n:ℝ)) := by
    apply (eq_div_iff (by linarith : 1+t/(n:ℝ) ≠ 0)).mpr
    rw [he]
    ring
  rw [he', abs_div, abs_of_pos (by linarith : 0<1+t/(n:ℝ))]
  calc
    |(normalizedGammaShift s n-1)-t/(n:ℝ)|/(1+t/(n:ℝ)) ≤
        (|(normalizedGammaShift s n-1)|+|t/(n:ℝ)|)/(1/2) :=
      (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hpos.le).trans
        ((div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<1/2)).2 (abs_sub _ _))
    _ ≤ 2*(C+|t|)/(n:ℝ) := by
      rw [abs_div, abs_of_pos hn']
      have hb' := hb n hnN
      calc
        (|normalizedGammaShift s n-1|+|t|/(n:ℝ))/(1/2) ≤
            (C/(n:ℝ)+|t|/(n:ℝ))/(1/2) :=
          (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<1/2)).2
            (add_le_add hb' le_rfl)
        _ = _ := by ring

private theorem gammaShiftRate_all (s : ℝ) : GammaShiftRate s := by
  by_cases hs : ∀ k : ℤ, s ≠ (k:ℝ)
  · have ha : ∀ k : ℤ, -s ≠ (k:ℝ) := by
      intro k hk
      apply hs (-k)
      push_cast
      linarith
    obtain ⟨C, hC, hb⟩ := relativePowerError_bound (-s) ha
    refine ⟨C,hC,1,le_rfl,?_⟩
    intro n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hg : Real.Gamma s ≠ 0 := by
      apply Real.Gamma_ne_zero
      intro k hk
      apply hs (-(k:ℤ))
      simpa using hk
    have hf : Real.Gamma ((n:ℝ)+1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have he : normalizedGammaShift s n-1 = relativePowerError (-s) n := by
      rw [normalizedGammaShift, relativePowerError, normalizedPowerCoeff,
        realPowerCoeff_gamma (-s) ha, neg_neg, sub_neg_eq_add,
        show -s+1 = -(s-1) by ring, Real.rpow_neg hn'.le]
      field_simp [Real.rpow_ne_zero _ hn'.ne']
    rw [he]
    exact hb n hn
  · push Not at hs
    obtain ⟨k, rfl⟩ := hs
    induction k using Int.induction_on with
    | zero => simpa using gammaShiftRate_zero
    | succ i ih => push_cast at *; exact gammaShiftRate_succ (i:ℝ) ih
    | pred i ih => push_cast at *; exact gammaShiftRate_pred (-(i:ℝ)) ih


/-- Fixed real shifts including nonpositive integers, with the complete
relative O(1/n) estimate in Lemma 4.5.
Math Workspace anchor: h-1094ace24b15694a -/
theorem gamma_ratio_fixed_shifts (u v : ℝ) :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun n : ℕ => (n:ℝ)⁻¹) ∧
      ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ)+u ∧ 0 < (n:ℝ)+v ∧
        Real.Gamma ((n:ℝ)+u)/Real.Gamma ((n:ℝ)+v) =
          (n:ℝ)^(u-v)*(1+e n) := by
  obtain ⟨Cu,hCu,Nu,hNu,hu⟩ := gammaShiftRate_all u
  obtain ⟨Cv,hCv,Nv,hNv,hv⟩ := gammaShiftRate_all v
  obtain ⟨M,hM⟩ := exists_nat_gt (2*Cv+|u|+|v|+1)
  let N := max M (max Nu Nv)
  let e := fun n : ℕ => normalizedGammaShift u n / normalizedGammaShift v n - 1
  have hmain (n : ℕ) (hn : N ≤ n) : 0 < (n:ℝ)+u ∧ 0 < (n:ℝ)+v ∧
      |e n| ≤ (2*(Cu+Cv))/(n:ℝ) ∧
      Real.Gamma ((n:ℝ)+u)/Real.Gamma ((n:ℝ)+v) =
        (n:ℝ)^(u-v)*(1+e n) := by
    have hnM : (M:ℝ) ≤ (n:ℝ) := by
      exact_mod_cast ((le_max_left M (max Nu Nv)).trans hn)
    have hnu : Nu ≤ n := (le_max_left Nu Nv).trans ((le_max_right M (max Nu Nv)).trans hn)
    have hnv : Nv ≤ n := (le_max_right Nu Nv).trans ((le_max_right M (max Nu Nv)).trans hn)
    have hn' : 0 < (n:ℝ) := by linarith [abs_nonneg u, abs_nonneg v]
    have hu' : 0 < (n:ℝ)+u := by linarith [neg_abs_le u, abs_nonneg v]
    have hv' : 0 < (n:ℝ)+v := by linarith [neg_abs_le v, abs_nonneg u]
    have hvsmall : |normalizedGammaShift v n-1| < 1/2 :=
      (hv n hnv).trans_lt ((div_lt_iff₀ hn').2 (by linarith [abs_nonneg u, abs_nonneg v]))
    have hvpos : (1:ℝ)/2 < normalizedGammaShift v n := by
      linarith [(abs_lt.mp hvsmall).1]
    have herror : e n = ((normalizedGammaShift u n-1)-(normalizedGammaShift v n-1)) /
        normalizedGammaShift v n := by
      dsimp [e]
      field_simp [show normalizedGammaShift v n ≠ 0 by linarith]
      ring
    refine ⟨hu', hv', ?_, ?_⟩
    · rw [herror, abs_div, abs_of_pos (by linarith : 0 < normalizedGammaShift v n)]
      calc
        |(normalizedGammaShift u n-1)-(normalizedGammaShift v n-1)| /
            normalizedGammaShift v n ≤
            (|normalizedGammaShift u n-1|+|normalizedGammaShift v n-1|)/(1/2) :=
          (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hvpos.le).trans
            ((div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<1/2)).2 (abs_sub _ _))
        _ ≤ (Cu/(n:ℝ)+Cv/(n:ℝ))/(1/2) :=
          (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<1/2)).2
            (add_le_add (hu n hnu) (hv n hnv))
        _ = _ := by ring
    · have hg : Real.Gamma ((n:ℝ)+v) ≠ 0 := (Real.Gamma_pos_of_pos hv').ne'
      have hf : Real.Gamma ((n:ℝ)+1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      dsimp [e, normalizedGammaShift]
      have hpow : (n:ℝ)^(u-v) = (n:ℝ)^(u-1)/(n:ℝ)^(v-1) := by
        rw [← Real.rpow_sub hn']
        congr 1
        ring
      rw [hpow]
      field_simp [Real.rpow_ne_zero _ hn'.ne']
      ring
  refine ⟨e, ?_, ?_⟩
  · apply Asymptotics.IsBigO.of_bound (2*(Cu+Cv))
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    simpa [div_eq_mul_inv] using (hmain n hn).2.2.1
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact ⟨(hmain n hn).1, (hmain n hn).2.1, (hmain n hn).2.2.2⟩


private theorem five_halves_noninteger (k : ℤ) : (5/2 : ℝ) ≠ (k:ℝ) := by
  intro h
  have h' : ((2*k:ℤ):ℝ) = 5 := by push_cast; linarith
  have h'' : 2*k = 5 := by exact_mod_cast h'
  omega

/-- Math Workspace anchor: h-f039a10bfd8de7fd -/
theorem five_halves_coefficients :
    realPowerCoeff (5/2) 0 = 1 ∧
    realPowerCoeff (5/2) 1 = -5/2 ∧
    realPowerCoeff (5/2) 2 = 15/8 ∧
    realPowerCoeff (5/2) 3 = -5/16 := by
  norm_num [realPowerCoeff, Finset.prod_range_succ]

/-- Math Workspace anchor: h-f039a10bfd8de7fd -/
theorem five_halves_coefficients_tail_negative (n : ℕ) (hn : 3 ≤ n) :
    realPowerCoeff (5/2) n < 0 := by
  have h := realPowerCoeff_sign (5/2) 2 (by norm_num) (by norm_num) n
  rw [min_eq_right (by omega : 2+1 ≤ n)] at h
  norm_num at h
  linarith

/-- Math Workspace anchor: h-f039a10bfd8de7fd -/
theorem gamma_negative_five_halves :
    Real.Gamma (-(5/2)) = -8 * Real.sqrt Real.pi / 15 := by
  have h1 := Real.Gamma_add_one (s := -(5/2)) (by norm_num)
  have h2 := Real.Gamma_add_one (s := -(3/2)) (by norm_num)
  have h3 := Real.Gamma_add_one (s := -(1/2)) (by norm_num)
  norm_num at h1 h2 h3
  have h4 := Real.Gamma_one_half_eq
  linarith

/-- Math Workspace anchor: h-f039a10bfd8de7fd -/
theorem five_halves_asymptotic :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun n : ℕ => (n:ℝ)⁻¹) ∧
    ∀ n : ℕ, 1 ≤ n →
      realPowerCoeff (5/2) n =
        (-15/(8*Real.sqrt Real.pi))*(n:ℝ)^(-7/2:ℝ)*(1+e n) := by
  obtain ⟨e,he,hid,_⟩ := realPowerCoeff_transfer (5/2) five_halves_noninteger
  refine ⟨e,he,?_⟩
  intro n hn
  rw [hid n hn, gamma_negative_five_halves, show -(5/2:ℝ)-1 = (-7/2:ℝ) by norm_num]
  have hpos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp

end MathLibrary.AnalyticCombinatorics
