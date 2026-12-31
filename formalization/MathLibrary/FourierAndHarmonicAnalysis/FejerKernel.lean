import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators ComplexConjugate
open Finset MeasureTheory

namespace MathLibrary.FourierAndHarmonicAnalysis

noncomputable section

/-- The real circle of period `2π` from the textbook. -/
abbrev PeriodicCircle := AddCircle (2 * Real.pi)

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The frequencies from `-n` through `n`, inclusive. -/
def frequency_band (n : ℕ) : Finset ℤ := Icc (-(n : ℤ)) n

private theorem mem_frequency_band {k : ℤ} {n : ℕ} :
    k ∈ frequency_band n ↔ k.natAbs ≤ n := by
  simp only [frequency_band, mem_Icc]
  omega

/-- The ordinary Dirichlet kernel, as a function on the circle. -/
def dirichlet_kernel (n : ℕ) (t : PeriodicCircle) : ℂ :=
  ∑ k ∈ frequency_band n, fourier k t

/-- The Fejér kernel as the arithmetic mean of the first `n + 1` Dirichlet kernels. -/
def fejer_kernel (n : ℕ) (t : PeriodicCircle) : ℂ :=
  ((n : ℂ) + 1)⁻¹ * ∑ j ∈ range (n + 1), dirichlet_kernel j t

/-- The ordinary symmetric Fourier partial sum. -/
def partial_sum (f : PeriodicCircle → ℂ) (n : ℕ) (x : PeriodicCircle) : ℂ :=
  ∑ k ∈ frequency_band n, fourierCoeff f k * fourier k x

/-- The arithmetic mean of the first `n + 1` symmetric Fourier partial sums. -/
def fejer_mean (f : PeriodicCircle → ℂ) (n : ℕ) (x : PeriodicCircle) : ℂ :=
  ((n : ℂ) + 1)⁻¹ * ∑ j ∈ range (n + 1), partial_sum f j x

/-- A frequency's weight inside the symmetric truncation band. -/
def fejer_weight (n : ℕ) (k : ℤ) : ℝ := 1 - (k.natAbs : ℝ) / ((n : ℝ) + 1)

private theorem sum_symmetric_truncations (n : ℕ) (a : ℤ → ℂ) :
    (∑ j ∈ range (n + 1), ∑ k ∈ frequency_band j, a k) =
      ∑ k ∈ frequency_band n, (↑(n + 1 - k.natAbs) : ℂ) * a k := by
  have row (j : ℕ) (hj : j ∈ range (n + 1)) :
      (∑ k ∈ frequency_band j, a k) =
        ∑ k ∈ frequency_band n, if k ∈ frequency_band j then a k else 0 := by
    rw [← sum_filter]
    have hjn : j ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hj
    congr 1
    ext k
    simp only [mem_filter, mem_frequency_band]
    exact ⟨fun h => ⟨h.trans hjn, h⟩, And.right⟩
  calc
    _ = ∑ j ∈ range (n + 1), ∑ k ∈ frequency_band n,
        if k ∈ frequency_band j then a k else 0 := sum_congr rfl row
    _ = ∑ k ∈ frequency_band n, ∑ j ∈ range (n + 1),
        if k ∈ frequency_band j then a k else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_filter]
      have selected : (range (n + 1)).filter (fun j => k ∈ frequency_band j) =
          Ico k.natAbs (n + 1) := by
        ext j
        simp only [mem_filter, mem_range, mem_frequency_band, mem_Ico, and_comm]
      rw [selected, sum_const, nsmul_eq_mul, Nat.card_Ico]

private theorem normalize_count {n : ℕ} {k : ℤ} (hk : k ∈ frequency_band n) :
    ((n : ℂ) + 1)⁻¹ * (↑(n + 1 - k.natAbs) : ℂ) = (fejer_weight n k : ℂ) := by
  have hkn : k.natAbs ≤ n + 1 := (mem_frequency_band.mp hk).trans (Nat.le_succ n)
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  simp only [fejer_weight, Nat.cast_sub hkn, Nat.cast_add, Nat.cast_one,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_natCast]
  field_simp

/-- Math Workspace anchor: h-b239b2fd8ac70a21

The Dirichlet-kernel average has the triangular frequency weights. -/
theorem fejer_kernel_frequency (n : ℕ) (x : PeriodicCircle) :
    fejer_kernel n x =
      ∑ k ∈ frequency_band n, (fejer_weight n k : ℂ) * fourier k x := by
  simp only [fejer_kernel, dirichlet_kernel, sum_symmetric_truncations, mul_sum]
  exact sum_congr rfl fun k hk => by rw [← mul_assoc, normalize_count hk]

private theorem interval_pair_count (n : ℕ) (k : ℤ) :
    #(((Icc (0 : ℤ) n) ×ˢ (Icc (0 : ℤ) n)).filter (fun p => p.1 - p.2 = k)) =
      n + 1 - k.natAbs := by
  let pairs := ((Icc (0 : ℤ) n) ×ˢ (Icc (0 : ℤ) n)).filter (fun p => p.1 - p.2 = k)
  change #pairs = _
  calc
    _ = #(Icc (max 0 (-k)) (min (n : ℤ) ((n : ℤ) - k))) := by
      refine card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [pairs, mem_filter, mem_product, mem_Icc] at hp
        simp only [mem_Icc, max_le_iff, le_min_iff]
        omega
      · intro p hp q hq heq
        have hp' : p.1 - p.2 = k := (mem_filter.mp hp).2
        have hq' : q.1 - q.2 = k := (mem_filter.mp hq).2
        change p.2 = q.2 at heq
        exact Prod.ext (by omega) heq
      · intro s hs
        simp only [mem_Icc, max_le_iff, le_min_iff] at hs
        refine ⟨(k + s, s), ?_, rfl⟩
        simp only [pairs, mem_filter, mem_product, mem_Icc]
        omega
    _ = _ := by
      rw [Int.card_Icc]
      rcases le_total 0 k with hp | hn
      · rw [max_eq_left (neg_nonpos.mpr hp), min_eq_right (by omega)]
        omega
      · rw [max_eq_right (neg_nonneg.mpr hn), min_eq_left (by omega)]
        omega

private theorem sum_pair_differences (n : ℕ) (a : ℤ → ℂ) :
    (∑ r ∈ Icc (0 : ℤ) n, ∑ s ∈ Icc (0 : ℤ) n, a (r - s)) =
      ∑ k ∈ frequency_band n, (↑(n + 1 - k.natAbs) : ℂ) * a k := by
  let pairs := (Icc (0 : ℤ) n) ×ˢ (Icc (0 : ℤ) n)
  let difference (p : ℤ × ℤ) := p.1 - p.2
  have hband : ∀ p ∈ pairs, difference p ∈ frequency_band n := by
    intro p hp
    simp only [pairs, mem_product, mem_Icc] at hp
    simp only [frequency_band, mem_Icc, difference]
    omega
  rw [← sum_product (f := fun p : ℤ × ℤ => a (p.1 - p.2))]
  change (∑ p ∈ pairs, a (difference p)) = _
  rw [← sum_fiberwise_of_maps_to hband (fun p => a (difference p))]
  refine sum_congr rfl fun k _ => ?_
  calc
    _ = ∑ _p ∈ pairs.filter (fun p => difference p = k), a k := by
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, interval_pair_count]

/-- Math Workspace anchor: h-b239b2fd8ac70a21

The Cesàro average of the Dirichlet kernels is the normalized square modulus
of the one-sided exponential sum. -/
theorem fejer_kernel_square (n : ℕ) (x : PeriodicCircle) :
    fejer_kernel n x =
      ((‖∑ r ∈ Icc (0 : ℤ) n, fourier r x‖ ^ 2 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
  have pair_id :
      (∑ r ∈ Icc (0 : ℤ) n, fourier r x) * conj (∑ s ∈ Icc (0 : ℤ) n, fourier s x) =
        ∑ r ∈ Icc (0 : ℤ) n, ∑ s ∈ Icc (0 : ℤ) n, fourier (r - s) x := by
    rw [map_sum, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [← fourier_neg, sub_eq_add_neg, fourier_add]
  rw [Complex.ofReal_div, Complex.sq_norm, ← Complex.mul_conj, pair_id,
    sum_pair_differences n (fun k => fourier k x)]
  simp only [fejer_kernel, dirichlet_kernel, sum_symmetric_truncations,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, div_eq_mul_inv]
  exact mul_comm _ _

/-- Math Workspace anchor: h-b239b2fd8ac70a21

The ordinary Fourier partial sums have triangular weights after averaging. -/
theorem fejer_mean_frequency (f : PeriodicCircle → ℂ) (n : ℕ) (x : PeriodicCircle) :
    fejer_mean f n x =
      ∑ k ∈ frequency_band n, (fejer_weight n k : ℂ) * fourierCoeff f k * fourier k x := by
  simp only [fejer_mean, partial_sum, sum_symmetric_truncations, mul_sum]
  exact sum_congr rfl fun k hk => by rw [← mul_assoc, normalize_count hk, ← mul_assoc]

/-- The circle character agrees with the source's exponential on the real line. -/
theorem fourier_real (k : ℤ) (x : ℝ) :
    fourier k (x : PeriodicCircle) = Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- Math Workspace anchor: h-3755d5b1e43742ae

A single circle character has precisely its own Fourier coefficient. -/
theorem mode_coefficient (m k : ℤ) :
    fourierCoeff (fourier m : PeriodicCircle → ℂ) k = if k = m then 1 else 0 := by
  rw [fourierCoeff_fourier]
  by_cases h : k = m
  · subst k
    simp
  · simp [h, Pi.single]

/-- Coefficients of finite character sums are computed term by term. -/
theorem fourier_coeff_sum_modes (s : Finset ℤ) (a : ℤ → ℂ) (k : ℤ) :
    fourierCoeff (fun z : PeriodicCircle => ∑ j ∈ s, a j * fourier j z) k =
      ∑ j ∈ s, a j * fourierCoeff (fourier j : PeriodicCircle → ℂ) k := by
  let term (j : ℤ) (z : PeriodicCircle) := a j * fourier j z
  have hfun : (fun z : PeriodicCircle => ∑ j ∈ s, a j * fourier j z) =
      ∑ j ∈ s, term j := by
    funext z
    rw [sum_apply]
  have hintegrable (j : ℤ) (_ : j ∈ s) : Integrable (term j) AddCircle.haarAddCircle :=
    ((fourier j).continuous.const_mul (a j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hfun, fourierCoeff.sum s term hintegrable, sum_apply]
  exact sum_congr rfl fun j _ => fourierCoeff.const_mul (fourier j) (a j) k

/-- A finite character sum has exactly the supplied coefficients on its frequencies. -/
theorem fourier_coeff_sum_modes_indicator (s : Finset ℤ) (a : ℤ → ℂ) (k : ℤ) :
    fourierCoeff (fun z : PeriodicCircle => ∑ j ∈ s, a j * fourier j z) k =
      if k ∈ s then a k else 0 := by
  rw [fourier_coeff_sum_modes]
  simp_rw [mode_coefficient, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]

/-- Math Workspace anchor: h-ec6861e63436a150

The Fejér mean multiplies coefficients inside its band by the triangular weights
and kills all coefficients outside the band. -/
theorem fejer_mean_coefficient (f : PeriodicCircle → ℂ) (n : ℕ) (k : ℤ) :
    fourierCoeff (fejer_mean f n) k =
      if k.natAbs ≤ n then (fejer_weight n k : ℂ) * fourierCoeff f k else 0 := by
  have hexpand : fejer_mean f n = fun x =>
      ∑ m ∈ frequency_band n, (fejer_weight n m : ℂ) * fourierCoeff f m * fourier m x :=
    funext (fejer_mean_frequency f n)
  rw [hexpand, fourier_coeff_sum_modes_indicator]
  simp only [mem_frequency_band]

/-- Math Workspace anchor: h-3755d5b1e43742ae

The average on a single mode is zero below its frequency cutoff. -/
theorem fejer_mean_mode (n : ℕ) (m : ℤ) (x : PeriodicCircle) :
    fejer_mean (fourier m) n x =
      if n < m.natAbs then 0 else (fejer_weight n m : ℂ) * fourier m x := by
  rw [fejer_mean_frequency]
  simp only [mode_coefficient]
  by_cases h : n < m.natAbs
  · rw [if_pos h]
    refine sum_eq_zero fun k hk => ?_
    have hkm : k ≠ m := by
      intro heq
      subst k
      exact Nat.not_lt_of_ge (mem_frequency_band.mp hk) h
    simp [hkm]
  · rw [if_neg h, sum_eq_single m]
    · simp
    · intro k _ hkm
      simp [hkm]
    · exact fun hm => (hm (mem_frequency_band.mpr (Nat.le_of_not_lt h))).elim

/-- Math Workspace anchor: h-3755d5b1e43742ae

The error of averaging a pure mode has constant magnitude on the circle. -/
theorem fejer_mean_mode_error (n : ℕ) (m : ℤ) (x : PeriodicCircle) :
    ‖fejer_mean (fourier m) n x - fourier m x‖ =
      if n < m.natAbs then 1 else (m.natAbs : ℝ) / ((n : ℝ) + 1) := by
  have hnorm : ‖fourier m x‖ = 1 := by
    rw [fourier_apply, Circle.norm_coe]
  rw [fejer_mean_mode]
  split_ifs
  · rw [zero_sub, norm_neg, hnorm]
  · have heq : (fejer_weight n m : ℂ) * fourier m x - fourier m x =
        ((fejer_weight n m : ℂ) - 1) * fourier m x := by rw [sub_mul, one_mul]
    rw [heq, norm_mul, hnorm, mul_one,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    simp [fejer_weight, abs_of_nonneg hn]

/-- Math Workspace anchor: h-3755d5b1e43742ae

The error supremum is over the entire real line, as in the exercise. -/
theorem fejer_mean_mode_sup_error (n : ℕ) (m : ℤ) :
    sSup (Set.range fun x : ℝ =>
      ‖fejer_mean (fourier m) n (x : PeriodicCircle) - fourier m (x : PeriodicCircle)‖) =
      if n < m.natAbs then 1 else (m.natAbs : ℝ) / ((n : ℝ) + 1) := by
  simp_rw [fejer_mean_mode_error]
  simp

/-- Math Workspace anchor: h-3755d5b1e43742ae

In the zero-frequency case both the function and all its averages are one. -/
theorem fejer_mean_mode_zero (n : ℕ) (x : PeriodicCircle) :
    fourier 0 x = 1 ∧ fejer_mean (fourier 0) n x = 1 := by
  refine ⟨fourier_zero, ?_⟩
  rw [fejer_mean_mode, fourier_zero]
  simp [fejer_weight]

local notation "circleHaar" => (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)

/-- Haar integration on the circle is the normalized integral over the source interval. -/
theorem circle_integral_interval (g : PeriodicCircle → ℂ) :
    (∫ t, g t ∂circleHaar) = (2 * Real.pi)⁻¹ • ∫ t in -Real.pi..Real.pi, g (t : PeriodicCircle) := by
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simpa only [fourierCoeff, neg_zero, fourier_zero, one_smul, hend, one_div] using
    fourierCoeff_eq_intervalIntegral g 0 (-Real.pi)

/-- Math Workspace anchor: h-b239b2fd8ac70a21

Integrating a Fejér kernel against normalized Haar measure gives one. -/
theorem fejer_kernel_mass (n : ℕ) : (∫ t, fejer_kernel n t ∂circleHaar) = 1 := by
  have hmode (k : ℤ) : (∫ t : PeriodicCircle, fourier k t ∂circleHaar) = if 0 = k then 1 else 0 := by
    simpa only [fourierCoeff, neg_zero, fourier_zero, one_smul] using mode_coefficient k 0
  simp_rw [fejer_kernel_frequency]
  rw [integral_finset_sum]
  · have split_integral (k : ℤ) :
        (∫ t : PeriodicCircle, (fejer_weight n k : ℂ) * fourier k t ∂circleHaar) =
          (fejer_weight n k : ℂ) * (if 0 = k then 1 else 0) := by
      calc
        _ = (fejer_weight n k : ℂ) * (∫ t : PeriodicCircle, fourier k t ∂circleHaar) :=
          integral_const_mul (μ := circleHaar) _ (fun t : PeriodicCircle => fourier k t)
        _ = _ := by rw [hmode]
    simp_rw [split_integral]
    rw [sum_eq_single 0]
    · simp [fejer_weight]
    · intro k _ hk
      simp [Ne.symm hk]
    · exact fun h => (h (mem_frequency_band.mpr (Nat.zero_le n))).elim
  · intro k _
    exact ((fourier k).continuous.const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The chapter's convolution, written on the circle with normalized Haar measure. -/
def periodic_convolution (f K : PeriodicCircle → ℂ) (x : PeriodicCircle) : ℂ :=
  ∫ t, f (x - t) * K t ∂circleHaar

private theorem integral_translated_mode (f : PeriodicCircle → ℂ) (k : ℤ) (x : PeriodicCircle) :
    (∫ t, f (x - t) * fourier k t ∂circleHaar) = fourierCoeff f k * fourier k x := by
  calc
    _ = ∫ u, f u * fourier k (x - u) ∂circleHaar := by
      simpa only [sub_sub_cancel] using
        integral_sub_left_eq_self (fun u => f u * fourier k (x - u)) circleHaar x
    _ = ∫ u, (fourier (-k) u • f u) * fourier k x ∂circleHaar := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      have hchar : fourier k (x - u) = fourier k x * fourier (-k) u := by
        simp only [fourier_apply, sub_eq_add_neg, smul_add, AddCircle.toCircle_add,
          Circle.coe_mul, ← neg_smul, smul_neg]
      change f u * fourier k (x - u) = (fourier (-k) u • f u) * fourier k x
      rw [hchar, smul_eq_mul]
      ring
    _ = _ := integral_mul_const _ _

/-- Math Workspace anchor: h-ec6861e63436a150

The ordinary partial sum of a Haar-integrable function is its Dirichlet convolution. -/
theorem partial_sum_convolution (f : PeriodicCircle → ℂ) (hf : Integrable f circleHaar)
    (n : ℕ) (x : PeriodicCircle) :
    partial_sum f n x = periodic_convolution f (dirichlet_kernel n) x := by
  unfold partial_sum periodic_convolution dirichlet_kernel
  simp_rw [mul_sum]
  rw [integral_finset_sum]
  · exact sum_congr rfl fun k _ => (integral_translated_mode f k x).symm
  · intro k _
    simpa only [smul_eq_mul, mul_comm] using (hf.comp_sub_left x).fourier_smul k

/-- The Fejér mean of any Haar-integrable function is its convolution with the kernel. -/
theorem fejer_mean_convolution (f : PeriodicCircle → ℂ) (hf : Integrable f circleHaar)
    (n : ℕ) (x : PeriodicCircle) :
    fejer_mean f n x = periodic_convolution f (fejer_kernel n) x := by
  rw [fejer_mean_frequency, periodic_convolution]
  simp_rw [fejer_kernel_frequency, mul_sum]
  rw [integral_finset_sum]
  · refine sum_congr rfl fun k _ => ?_
    simp_rw [show ∀ t : PeriodicCircle,
      f (x - t) * (↑(fejer_weight n k) * fourier k t) =
        ↑(fejer_weight n k) * (f (x - t) * fourier k t) from fun t => by ring]
    calc
      _ = (fejer_weight n k : ℂ) * (∫ t, f (x - t) * fourier k t ∂circleHaar) := by
        rw [integral_translated_mode, mul_assoc]
      _ = _ := (integral_const_mul (μ := circleHaar) _ (fun t => f (x - t) * fourier k t)).symm
  · intro k _
    have h : Integrable (fun t => f (x - t) * fourier k t) circleHaar := by
      simpa only [smul_eq_mul, mul_comm] using (hf.comp_sub_left x).fourier_smul k
    convert h.const_mul (fejer_weight n k : ℂ) using 1
    funext t
    ring

/-- Lifting the convolution to the real fundamental interval gives exactly the
chapter's normalized integral. -/
theorem periodic_convolution_real (f K : PeriodicCircle → ℂ) (x : ℝ) :
    periodic_convolution f K (x : PeriodicCircle) =
      (2 * Real.pi)⁻¹ • ∫ t in -Real.pi..Real.pi,
        f ((x - t : ℝ) : PeriodicCircle) * K (t : PeriodicCircle) := by
  simpa only [periodic_convolution, QuotientAddGroup.mk_sub] using
    circle_integral_interval (fun t => f ((x : PeriodicCircle) - t) * K t)

/-- Math Workspace anchor: h-b239b2fd8ac70a21

The kernel is real and nonnegative. -/
theorem fejer_kernel_real_nonneg (n : ℕ) (x : PeriodicCircle) :
    (fejer_kernel n x).im = 0 ∧ 0 ≤ (fejer_kernel n x).re := by
  rw [fejer_kernel_square, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by positivity⟩

/-- Math Workspace anchor: h-b239b2fd8ac70a21

Reflection leaves the kernel unchanged. -/
theorem fejer_kernel_even (n : ℕ) : Function.Even (fejer_kernel n) := by
  intro x
  have hneg (r : ℤ) : fourier r (-x) = conj (fourier r x) := by
    rw [← fourier_neg]
    simp only [fourier_apply, smul_neg, neg_smul]
  rw [fejer_kernel_square, fejer_kernel_square]
  simp_rw [hneg]
  rw [← map_sum, Complex.norm_conj]

private theorem sum_nonnegative_modes (n : ℕ) (t : ℝ) :
    (∑ r ∈ Icc (0 : ℤ) n, fourier r (t : PeriodicCircle)) =
      ∑ r ∈ range (n + 1), Complex.exp (Complex.I * (t : ℂ)) ^ r := by
  symm
  refine sum_bij' (fun r _ => (r : ℤ)) (fun r _ => r.toNat) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_range] at hr
    simp only [mem_Icc]
    omega
  · intro r hr
    simp only [mem_Icc] at hr
    simp only [mem_range]
    omega
  · intro r _
    simp
  · intro r hr
    exact Int.toNat_of_nonneg (mem_Icc.mp hr).1
  · intro r _
    rw [fourier_real, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring

/-- Math Workspace anchor: h-b239b2fd8ac70a21

At any angle with nonzero half-angle sine, the geometric sum gives the sine quotient. -/
theorem fejer_kernel_sine_quotient (n : ℕ) (t : ℝ) (ht : Real.sin (t / 2) ≠ 0) :
    fejer_kernel n (t : PeriodicCircle) =
      (((Real.sin (((n : ℝ) + 1) * t / 2) / Real.sin (t / 2)) ^ 2 /
        ((n : ℝ) + 1) : ℝ) : ℂ) := by
  have hden := Complex.norm_exp_I_mul_ofReal_sub_one t
  have hz : Complex.exp (Complex.I * (t : ℂ)) ≠ 1 := by
    intro he
    rw [he, sub_self, norm_zero] at hden
    exact ht ((mul_eq_zero.mp (norm_eq_zero.mp hden.symm)).resolve_left (by norm_num))
  have hnum : ‖Complex.exp (↑(n + 1 : ℕ) * (Complex.I * (t : ℂ))) - 1‖ =
      ‖2 * Real.sin (((n : ℝ) + 1) * t / 2)‖ := by
    have he : (↑(n + 1 : ℕ) : ℂ) * (Complex.I * (t : ℂ)) =
        Complex.I * (↑(((n : ℝ) + 1) * t) : ℂ) := by
      push_cast
      ring
    rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [fejer_kernel_square, sum_nonnegative_modes, geom_sum_eq hz, norm_div, ← Complex.exp_nat_mul,
    hnum, hden]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), ← abs_div, sq_abs]

/-- Math Workspace anchor: h-b239b2fd8ac70a21

The source's exceptional set consists of the real integer multiples of the period. -/
theorem sin_half_zero_iff_period_multiple (t : ℝ) :
    Real.sin (t / 2) = 0 ↔ ∃ m : ℤ, t = (m : ℝ) * (2 * Real.pi) := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by linarith⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩

/-- Math Workspace anchor: h-b239b2fd8ac70a21

At every multiple of the period the continuous value of the kernel is `n + 1`. -/
theorem fejer_kernel_period_multiple (n : ℕ) (t : ℝ)
    (ht : ∃ m : ℤ, t = (m : ℝ) * (2 * Real.pi)) :
    fejer_kernel n (t : PeriodicCircle) = (n : ℂ) + 1 := by
  obtain ⟨m, rfl⟩ := ht
  have hzero : (↑((m : ℝ) * (2 * Real.pi)) : PeriodicCircle) = 0 := by
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  have hcard : #(Icc (0 : ℤ) (n : ℤ)) = n + 1 := by
    rw [Int.card_Icc]
    omega
  rw [hzero, fejer_kernel_square]
  simp only [fourier_eval_zero, sum_const, nsmul_eq_mul, mul_one, hcard, Complex.norm_natCast]
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  push_cast
  rw [pow_two, mul_div_cancel_right₀ _ hn]

/-- Math Workspace anchor: h-b239b2fd8ac70a21

On the part of the fundamental interval at distance at least `δ` from zero,
the Fejér kernel is bounded by the chapter's sine-denominator estimate. -/
theorem fejer_kernel_pointwise_tail (n : ℕ) (δ t : ℝ) (hδ : 0 < δ)
    (hδt : δ ≤ |t|) (ht : |t| ≤ Real.pi) :
    (fejer_kernel n (t : PeriodicCircle)).re ≤
      1 / (((n : ℝ) + 1) * Real.sin (δ / 2) ^ 2) := by
  have hδpos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have habs : Real.sin (δ / 2) ≤ |Real.sin (t / 2)| := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [abs_div]; norm_num; linarith),
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)
  have hsin : Real.sin (t / 2) ≠ 0 := by
    intro h
    rw [h, abs_zero] at habs
    exact (not_lt_of_ge habs) hδpos
  have hnum : Real.sin (((n : ℝ) + 1) * t / 2) ^ 2 ≤ 1 := by
    have h := Real.abs_sin_le_one (((n : ℝ) + 1) * t / 2)
    nlinarith [abs_nonneg (Real.sin (((n : ℝ) + 1) * t / 2)),
      sq_abs (Real.sin (((n : ℝ) + 1) * t / 2))]
  have hsq : Real.sin (δ / 2) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
    nlinarith [abs_nonneg (Real.sin (t / 2)), sq_abs (Real.sin (t / 2))]
  rw [fejer_kernel_sine_quotient n t hsin, Complex.ofReal_re, div_pow, div_div]
  rw [mul_comm (Real.sin (t / 2) ^ 2)]
  exact div_le_div₀ (by norm_num) hnum (by positivity)
    (mul_le_mul_of_nonneg_left hsq (by positivity))

/-- The kernel is continuous on the circle. -/
theorem continuous_fejer_kernel (n : ℕ) : Continuous (fejer_kernel n) := by
  rw [show fejer_kernel n = fun t =>
    ∑ k ∈ frequency_band n, (fejer_weight n k : ℂ) * fourier k t from
      funext (fejer_kernel_frequency n)]
  exact continuous_finset_sum (frequency_band n)
    (fun k _ => (fourier k).continuous.const_mul (fejer_weight n k : ℂ))

/-- The subset of the source interval at absolute distance at least `δ` from zero. -/
def tail_set (δ : ℝ) : Set ℝ := {t | δ ≤ |t| ∧ |t| ≤ Real.pi}

private theorem tail_set_measurable (δ : ℝ) : MeasurableSet (tail_set δ) :=
  (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

private theorem tail_set_subset_interval (δ : ℝ) :
    tail_set δ ⊆ Set.Icc (-Real.pi) Real.pi := fun _ ht => abs_le.mp ht.2

/-- The source's normalized tail integral on the real fundamental interval. -/
def fejer_tail_integral (n : ℕ) (δ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t in tail_set δ, (fejer_kernel n (t : PeriodicCircle)).re

/-- Math Workspace anchor: h-b239b2fd8ac70a21

The normalized tail integral is nonnegative and has the claimed upper bound.
The full interval is measured using `dt / (2π)`. -/
theorem fejer_kernel_tail (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ fejer_tail_integral n δ ∧
      fejer_tail_integral n δ ≤ 1 / (((n : ℝ) + 1) * Real.sin (δ / 2) ^ 2) := by
  let bound : ℝ := 1 / (((n : ℝ) + 1) * Real.sin (δ / 2) ^ 2)
  let value (t : ℝ) := (fejer_kernel n (t : PeriodicCircle)).re
  have hnorm : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hbound : 0 ≤ bound := by
    dsimp [bound]
    positivity
  have hvalue : Continuous value :=
    Complex.continuous_re.comp ((continuous_fejer_kernel n).comp (AddCircle.continuous_mk' _))
  have hint : IntegrableOn value (tail_set δ) :=
    (hvalue.continuousOn.integrableOn_compact isCompact_Icc).mono_set (tail_set_subset_interval δ)
  have hconst : IntegrableOn (fun _ : ℝ => bound) (tail_set δ) :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (tail_set_subset_interval δ)
  have hle : (∫ t in tail_set δ, value t) ≤ ∫ _t in tail_set δ, bound :=
    setIntegral_mono_on hint hconst (tail_set_measurable δ) fun t ht =>
      fejer_kernel_pointwise_tail n δ t hδ ht.1 ht.2
  have hvolume : volume.real (tail_set δ) ≤ 2 * Real.pi := by
    calc
      _ ≤ volume.real (Set.Icc (-Real.pi) Real.pi) :=
        measureReal_mono (tail_set_subset_interval δ) measure_Icc_lt_top.ne
      _ = _ := by
        rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
        ring
  constructor
  · exact mul_nonneg hnorm (setIntegral_nonneg (tail_set_measurable δ) fun t _ =>
      (fejer_kernel_real_nonneg n (t : PeriodicCircle)).2)
  · change (2 * Real.pi)⁻¹ * (∫ t in tail_set δ, value t) ≤ bound
    calc
      _ ≤ (2 * Real.pi)⁻¹ * (volume.real (tail_set δ) * bound) := by
        have hvolume_const :
            (∫ _t in tail_set δ, bound) = volume.real (tail_set δ) * bound := by
          rw [setIntegral_const, smul_eq_mul]
        rw [← hvolume_const]
        exact mul_le_mul_of_nonneg_left hle hnorm
      _ ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * bound) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvolume hbound) hnorm
      _ = bound := inv_mul_cancel_left₀ (by positivity) _

/-- Math Workspace anchor: h-b239b2fd8ac70a21

At the endpoint `δ = π`, the tail set has zero Lebesgue measure. -/
theorem fejer_kernel_tail_at_pi (n : ℕ) : fejer_tail_integral n Real.pi = 0 := by
  have hnull : volume (tail_set Real.pi) = 0 := by
    have hsub : tail_set Real.pi ⊆ ({-Real.pi, Real.pi} : Set ℝ) := by
      intro t ht
      simp only [tail_set, Set.mem_setOf_eq] at ht
      have ha : |t| = Real.pi := le_antisymm ht.2 ht.1
      rcases abs_choice t with h | h
      · simp [show t = Real.pi from h.symm.trans ha]
      · simp [show t = -Real.pi by linarith]
    have hfinite : ({-Real.pi, Real.pi} : Set ℝ).Finite := by simp
    exact measure_mono_null hsub (hfinite.measure_zero volume)
  unfold fejer_tail_integral
  rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure, mul_zero]

/-- Math Workspace anchor: h-b239b2fd8ac70a21

The first Fejér kernel has constant value one. -/
theorem fejer_kernel_order_zero (t : PeriodicCircle) : fejer_kernel 0 t = 1 := by
  simp [fejer_kernel, dirichlet_kernel, frequency_band]

/-- Math Workspace anchor: h-b239b2fd8ac70a21

The first Fejér mean keeps just the zeroth coefficient. -/
theorem fejer_mean_order_zero (f : PeriodicCircle → ℂ) (x : PeriodicCircle) :
    fejer_mean f 0 x = fourierCoeff f 0 := by
  simp [fejer_mean, partial_sum, frequency_band]

/-- Periodic functions integrable on the chapter's interval give integrable circle functions. -/
theorem integrable_periodic_lift (f : ℝ → ℂ) (hf : Function.Periodic f (2 * Real.pi))
    (hi : IntervalIntegrable f volume (-Real.pi) Real.pi) :
    Integrable hf.lift circleHaar := by
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hlift : AddCircle.liftIoc (2 * Real.pi) (-Real.pi) f = hf.lift := by
    funext z
    let r := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) z
    have hz : ((r : ℝ) : PeriodicCircle) = z :=
      (AddCircle.equivIoc (2 * Real.pi) (-Real.pi)).symm_apply_apply z
    rw [← hz, hf.lift_coe, AddCircle.liftIoc_coe_apply r.property]
  have hLp :
      MemLp f 1 (volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) := by
    rw [hend, memLp_one_iff_integrable]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp hi
  rw [← memLp_one_iff_integrable, memLp_haarAddCircle_iff, ← hlift]
  exact hLp.memLp_liftIoc

/-- On periodic functions the Mathlib coefficient has the source's sign and normalization. -/
theorem fourier_coeff_real (f : ℝ → ℂ) (hf : Function.Periodic f (2 * Real.pi)) (k : ℤ) :
    fourierCoeff hf.lift k = (2 * Real.pi)⁻¹ • ∫ t in -Real.pi..Real.pi,
      f t * Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I) := by
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [fourierCoeff_eq_intervalIntegral hf.lift k (-Real.pi), hend, one_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change fourier (-k) (t : PeriodicCircle) • hf.lift (t : PeriodicCircle) =
    f t * Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I)
  rw [fourier_real, hf.lift_coe, Int.cast_neg, smul_eq_mul, mul_comm]

/-- Math Workspace anchor: h-b239b2fd8ac70a21

The Fejér mean equals the normalized convolution of the original periodic function
over the chapter's real interval, with the Bochner notion of interval integrability. -/
theorem fejer_mean_real_convolution (f : ℝ → ℂ) (hf : Function.Periodic f (2 * Real.pi))
    (hi : IntervalIntegrable f volume (-Real.pi) Real.pi) (n : ℕ) (x : ℝ) :
    fejer_mean hf.lift n (x : PeriodicCircle) =
      (2 * Real.pi)⁻¹ • ∫ t in -Real.pi..Real.pi,
        f (x - t) * fejer_kernel n (t : PeriodicCircle) := by
  rw [fejer_mean_convolution hf.lift (integrable_periodic_lift f hf hi),
    periodic_convolution_real]
  simp_rw [hf.lift_coe]

/-- Math Workspace anchor: h-ec6861e63436a150

The ordinary partial sum of a periodic integrable function has the source's
normalized Dirichlet-convolution formula on the real fundamental interval. -/
theorem partial_sum_real_convolution (f : ℝ → ℂ) (hf : Function.Periodic f (2 * Real.pi))
    (hi : IntervalIntegrable f volume (-Real.pi) Real.pi) (n : ℕ) (x : ℝ) :
    partial_sum hf.lift n (x : PeriodicCircle) =
      (2 * Real.pi)⁻¹ • ∫ t in -Real.pi..Real.pi,
        f (x - t) * dirichlet_kernel n (t : PeriodicCircle) := by
  rw [partial_sum_convolution hf.lift (integrable_periodic_lift f hf hi),
    periodic_convolution_real]
  simp_rw [hf.lift_coe]

end
end MathLibrary.FourierAndHarmonicAnalysis
