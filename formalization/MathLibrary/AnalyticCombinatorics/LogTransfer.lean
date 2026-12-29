import MathLibrary.AnalyticCombinatorics.GammaRate
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option autoImplicit false

open Set Filter Finset
open scoped Topology Asymptotics

namespace MathLibrary.AnalyticCombinatorics

noncomputable def powerProduct (α : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, ((j:ℝ)-α)

noncomputable def powerProductDerivative (α : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => powerProductDerivative α n*((n:ℝ)-α)-powerProduct α n

noncomputable def logPowerCoeff (α : ℝ) (n : ℕ) : ℝ :=
  powerProductDerivative α n / (n.factorial:ℝ)

noncomputable def logPowerGerm (α : ℝ) (z : ℂ) : ℂ :=
  realPowerGerm α z * Complex.log (1-z)

private theorem powerProduct_succ (α : ℝ) (n : ℕ) :
    powerProduct α (n+1) = powerProduct α n*((n:ℝ)-α) := by
  rw [powerProduct, powerProduct, Finset.prod_range_succ]

/-- Math Workspace anchor: h-44189ffef1ea6fef -/
theorem powerProduct_hasDerivAt (α : ℝ) (n : ℕ) :
    HasDerivAt (fun a : ℝ => powerProduct a n) (powerProductDerivative α n) α := by
  induction n with
  | zero => simpa [powerProduct, powerProductDerivative] using hasDerivAt_const α (1:ℝ)
  | succ n ih =>
    simp only [powerProduct_succ, powerProductDerivative]
    have hf := (hasDerivAt_const α (n:ℝ)).sub (hasDerivAt_id α)
    convert ih.mul hf using 1
    simp [sub_eq_add_neg]

/-- Math Workspace anchor: h-44189ffef1ea6fef -/
theorem logPowerCoeff_parameter_deriv (α : ℝ) (n : ℕ) :
    HasDerivAt (fun a : ℝ => realPowerCoeff a n) (logPowerCoeff α n) α := by
  exact (powerProduct_hasDerivAt α n).div_const (n.factorial : ℝ)

private theorem slitPlane_one_sub {z : ℂ} (hz : ‖z‖ < 1) :
    1-z ∈ Complex.slitPlane := by
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one
    (z := -z) (by simpa using hz)

private theorem log_one_sub_deriv (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ => Complex.log (1-w)) (-1/(1-z)) z := by
  simpa using ((hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)).clog
    (slitPlane_one_sub hz)

private theorem powerGerm_deriv (a : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt (realPowerGerm a) (-(a:ℂ)*realPowerGerm (a-1) z) z := by
  have h0 : 1-z ≠ 0 := Complex.slitPlane_ne_zero (slitPlane_one_sub hz)
  have hf := ((log_one_sub_deriv z hz).const_mul (a:ℂ)).cexp
  have he := realPowerGerm_shift (a-1) z hz
  rw [sub_add_cancel] at he
  change HasDerivAt (fun w => Complex.exp (↑a * Complex.log (1-w))) _ _
  convert hf using 1
  change -(a:ℂ)*realPowerGerm (a-1) z =
    realPowerGerm a z * ((a:ℂ)*(-1/(1-z)))
  rw [he]
  field_simp

private theorem logPowerGerm_deriv (a : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt (logPowerGerm a)
      (-(a:ℂ)*logPowerGerm (a-1) z-realPowerGerm (a-1) z) z := by
  have h0 : 1-z ≠ 0 := Complex.slitPlane_ne_zero (slitPlane_one_sub hz)
  have h := (powerGerm_deriv a z hz).mul (log_one_sub_deriv z hz)
  have he := realPowerGerm_shift (a-1) z hz
  rw [sub_add_cancel] at he
  convert h using 1
  simp only [logPowerGerm]
  rw [he]
  field_simp
  ring

private theorem powerLog_iterated (a : ℝ) (n : ℕ) :
    Set.EqOn (iteratedDerivWithin n (logPowerGerm a) (Metric.ball (0:ℂ) 1))
      (fun z => (powerProduct a n : ℂ)*logPowerGerm (a-(n:ℝ)) z +
        (powerProductDerivative a n : ℂ)*realPowerGerm (a-(n:ℝ)) z)
      (Metric.ball (0:ℂ) 1) := by
  induction n with
  | zero => intro z hz; simp [powerProduct, powerProductDerivative]
  | succ n ih =>
    intro z hz
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun w hw => ih hw) (ih hz),
      derivWithin_of_isOpen Metric.isOpen_ball hz]
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hp := (logPowerGerm_deriv (a-(n:ℝ)) z hz').const_mul
      (powerProduct a n:ℂ)
    have hd := (powerGerm_deriv (a-(n:ℝ)) z hz').const_mul
      (powerProductDerivative a n:ℂ)
    have hh : HasDerivAt (fun w =>
        (powerProduct a n:ℂ)*logPowerGerm (a-(n:ℝ)) w +
        (powerProductDerivative a n:ℂ)*realPowerGerm (a-(n:ℝ)) w) _ z := hp.add hd
    rw [hh.deriv, powerProduct_succ, powerProductDerivative]
    push_cast
    have he : a-(n:ℝ)-1 = a-((n:ℝ)+1) := by ring
    rw [he]
    ring

/-- The actual local Taylor expansion of (1-z)^α Log(1-z), with the
coefficient equal to the derivative of the exact parameter polynomial.
This establishes the analytic identification without differentiating an
asymptotic expansion or assuming unjustified interchange of limits.
Math Workspace anchor: h-44189ffef1ea6fef -/
theorem logPowerGerm_series (a : ℝ) :
    HasFPowerSeriesAt (logPowerGerm a)
      (FormalMultilinearSeries.ofScalars ℂ fun n => (logPowerCoeff a n:ℂ)) 0 := by
  have hlog : AnalyticAt ℂ (fun z : ℂ => Complex.log (1-z)) 0 :=
    (analyticAt_const.sub analyticAt_id).clog (by simp [Complex.slitPlane])
  have hp : AnalyticAt ℂ (realPowerGerm a) 0 := (realPowerGerm_series a).analyticAt
  have h : AnalyticAt ℂ (logPowerGerm a) 0 := hp.mul hlog
  have hs := h.hasFPowerSeriesAt
  have heq : (fun n => (logPowerCoeff a n:ℂ)) =
      (fun n => iteratedDeriv n (logPowerGerm a) 0 / (n.factorial:ℂ)) := by
    funext n
    have he := powerLog_iterated a n (show (0:ℂ) ∈ Metric.ball 0 1 by simp)
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (by simp)] at he
    simp [logPowerGerm, realPowerGerm] at he
    rw [he, logPowerCoeff]
    push_cast
    rfl
  rw [heq]
  exact hs

private theorem powerProduct_ne_zero (a : ℝ) (ha : ∀ k : ℕ, a ≠ (k:ℝ)) (n : ℕ) :
    powerProduct a n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (ha j).symm

/-- Math Workspace anchor: h-44189ffef1ea6fef -/
theorem logPowerCoeff_harmonic (a : ℝ) (ha : ∀ k : ℕ, a ≠ (k:ℝ)) (n : ℕ) :
    logPowerCoeff a n = -realPowerCoeff a n *
      (∑ j ∈ Finset.range n, 1/((j:ℝ)-a)) := by
  have hd : powerProductDerivative a n = -powerProduct a n *
      (∑ j ∈ Finset.range n, 1/((j:ℝ)-a)) := by
    induction n with
    | zero => simp [powerProduct, powerProductDerivative]
    | succ n ih =>
      rw [powerProductDerivative, powerProduct_succ, Finset.sum_range_succ, ih]
      have hn : (n:ℝ)-a ≠ 0 := sub_ne_zero.mpr (ha n).symm
      field_simp
      ring
  rw [logPowerCoeff, realPowerCoeff]
  change powerProductDerivative a n / _ = -(powerProduct a n / _)*_
  rw [hd]
  ring


/-- The Gamma representation requires only that α is not a nonnegative integer.
Math Workspace anchor: h-44189ffef1ea6fef -/
theorem realPowerCoeff_gamma_extended (a : ℝ) (ha : ∀ k : ℕ, a ≠ (k:ℝ)) (n : ℕ) :
    realPowerCoeff a n = Real.Gamma ((n:ℝ)-a) /
      (Real.Gamma (-a)*Real.Gamma ((n:ℝ)+1)) := by
  have hprod (n : ℕ) : Real.Gamma ((n:ℝ)-a) = Real.Gamma (-a)*powerProduct a n := by
    induction n with
    | zero => simp [powerProduct]
    | succ n ih =>
      have hn : (n:ℝ)-a ≠ 0 := sub_ne_zero.mpr (ha n).symm
      rw [Nat.cast_succ, show (n:ℝ)+1-a = ((n:ℝ)-a)+1 by ring,
        Real.Gamma_add_one hn, ih, powerProduct_succ]
      ring
  have hg : Real.Gamma (-a) ≠ 0 := Real.Gamma_ne_zero (by
    intro m he; exact ha m (neg_injective he))
  rw [hprod, Real.Gamma_nat_eq_factorial, realPowerCoeff]
  change powerProduct a n / _ = _
  field_simp

/-- Math Workspace anchor: h-44189ffef1ea6fef -/
theorem realPowerCoeff_transfer_extended (a : ℝ) (ha : ∀ k : ℕ, a ≠ (k:ℝ)) :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun n : ℕ => (n:ℝ)⁻¹) ∧
      ∀ᶠ n : ℕ in atTop,
        realPowerCoeff a n = (n:ℝ)^(-a-1)/Real.Gamma (-a)*(1+e n) := by
  obtain ⟨e, he, heq⟩ := gamma_ratio_fixed_shifts (-a) 1
  refine ⟨e,he,?_⟩
  filter_upwards [heq] with n hn
  rw [realPowerCoeff_gamma_extended a ha]
  have h := hn.2.2
  rw [sub_eq_add_neg] 
  calc
    Real.Gamma ((n:ℝ)+(-a))/(Real.Gamma (-a)*Real.Gamma ((n:ℝ)+1)) =
      (Real.Gamma ((n:ℝ)+(-a))/Real.Gamma ((n:ℝ)+1))/Real.Gamma (-a) := by ring
    _ = (n:ℝ)^(-a-1)/Real.Gamma (-a)*(1+e n) := by rw [h]; ring

private theorem harmonic_real_eq_sum (n : ℕ) :
    (harmonic n : ℝ) = ∑ j ∈ Finset.range n, 1/((j:ℝ)+1) := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_range_succ]
    simp [Nat.cast_succ, one_div]

private theorem shifted_harmonic_difference_summable (a : ℝ) :
    Summable (fun j : ℕ => |1/((j:ℝ)-a)-1/((j:ℝ)+1)|) := by
  have hsum : Summable (fun j : ℕ => (2*|a+1|)/(j:ℝ)^2) := by
    have hh := (Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)
    simpa only [div_eq_mul_inv, one_mul] using hh.mul_left (2*|a+1|)
  apply hsum.of_norm_bounded_eventually_nat
  obtain ⟨N,hN⟩ := exists_nat_gt (2*|a|+1)
  filter_upwards [eventually_ge_atTop N] with j hj
  have hJ : (N:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hj' : 0 < (j:ℝ) := by linarith [abs_nonneg a]
  have hj0 : 0 < (j:ℝ)-a := by linarith [le_abs_self a]
  have hj1 : (j:ℝ)/2 ≤ (j:ℝ)-a := by linarith [le_abs_self a]
  have hj2 : 0 < (j:ℝ)+1 := by positivity
  have he : 1/((j:ℝ)-a)-1/((j:ℝ)+1) =
      (a+1)/(((j:ℝ)-a)*((j:ℝ)+1)) := by
    field_simp
    ring
  rw [Real.norm_eq_abs, abs_abs, he, abs_div, abs_of_pos (mul_pos hj0 hj2)]
  have hden : (j:ℝ)^2/2 ≤ ((j:ℝ)-a)*((j:ℝ)+1) := by
    calc
      (j:ℝ)^2/2 = ((j:ℝ)/2)*(j:ℝ) := by ring
      _ ≤ ((j:ℝ)-a)*((j:ℝ)+1) := mul_le_mul hj1 (by linarith) hj'.le hj0.le
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden).trans_eq (by ring)

/-- Math Workspace anchor: h-44189ffef1ea6fef -/
theorem shifted_harmonic_log_bound (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |(∑ j ∈ Finset.range n, 1/((j:ℝ)-a))-Real.log (n:ℝ)| ≤ C := by
  let f := fun j : ℕ => |1/((j:ℝ)-a)-1/((j:ℝ)+1)|
  have hs : Summable f := shifted_harmonic_difference_summable a
  let B := ∑' j, f j
  have hB : 0 ≤ B := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨B+1,by positivity,?_⟩
  intro n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlo : Real.log (n:ℝ) ≤ (harmonic n:ℝ) := by
    apply (Real.log_le_log hn' (by push_cast; linarith : (n:ℝ) ≤ ((n+1:ℕ):ℝ))).trans
    exact log_add_one_le_harmonic n
  have hhi := harmonic_le_one_add_log n
  have hh : |(harmonic n:ℝ)-Real.log (n:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith
  have hdiff : |(∑ j ∈ Finset.range n, 1/((j:ℝ)-a))-(harmonic n:ℝ)| ≤ B := by
    rw [harmonic_real_eq_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (hs.sum_le_tsum _ (fun _ _ => abs_nonneg _))
  exact (abs_sub_le _ (harmonic n:ℝ) _).trans (add_le_add hdiff hh)

/-- Math Workspace anchor: h-44189ffef1ea6fef -/
theorem logPowerCoeff_transfer (a : ℝ) (ha : ∀ k : ℕ, a ≠ (k:ℝ)) :
    (fun n : ℕ => logPowerCoeff a n +
      (n:ℝ)^(-a-1)*Real.log (n:ℝ)/Real.Gamma (-a)) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(-a-1)) := by
  obtain ⟨e,he,heq⟩ := realPowerCoeff_transfer_extended a ha
  obtain ⟨B,hB,harm⟩ := shifted_harmonic_log_bound a
  obtain ⟨C,hCn,hC⟩ := Asymptotics.IsBigO.exists_nonneg he
  apply Asymptotics.IsBigO.of_bound ((B+C*(1+B))*|1/Real.Gamma (-a)|)
  filter_upwards [heq, hC.bound, eventually_ge_atTop (1:ℕ)] with n hn hc hn1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnge : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  let H := ∑ j ∈ Finset.range n, 1/((j:ℝ)-a)
  let L := Real.log (n:ℝ)
  have hH : |H-L| ≤ B := harm n hn1
  have hLpos : 0 ≤ L := Real.log_nonneg hnge
  have hL : L ≤ (n:ℝ) := Real.log_le_self hn'.le
  have he' : |e n| ≤ C/(n:ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn'), div_eq_mul_inv] using hc
  have hHC : |H| ≤ (n:ℝ)+B := by
    calc
      |H| = |(H-L)+L| := by rw [sub_add_cancel]
      _ ≤ |H-L|+|L| := abs_add_le _ _
      _ ≤ (n:ℝ)+B := by rw [abs_of_nonneg hLpos]; linarith
  have hbnd : |e n * H| ≤ C*(1+B) := by
    rw [abs_mul]
    have h1 := mul_le_mul he' hHC (abs_nonneg H) (by positivity : 0 ≤ C/(n:ℝ))
    have h2 : C/(n:ℝ)*((n:ℝ)+B) ≤ C*(1+B) := by
      have h3 : B/(n:ℝ) ≤ B := by
        simpa using div_le_div_of_nonneg_left hB (by norm_num : (0:ℝ)<1) hnge
      calc
        C/(n:ℝ)*((n:ℝ)+B) = C*(1+B/(n:ℝ)) := by field_simp
        _ ≤ C*(1+B) := mul_le_mul_of_nonneg_left (by linarith) hCn
    exact h1.trans h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, logPowerCoeff_harmonic a ha n, hn]
  change |-((n:ℝ)^(-a-1)/Real.Gamma (-a)*(1+e n))*H +
      (n:ℝ)^(-a-1)*L/Real.Gamma (-a)| ≤ _
  have heq' : -((n:ℝ)^(-a-1)/Real.Gamma (-a)*(1+e n))*H +
      (n:ℝ)^(-a-1)*L/Real.Gamma (-a) =
      ((n:ℝ)^(-a-1)*(1/Real.Gamma (-a)))*((L-H)-e n*H) := by ring
  rw [heq', abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn'.le _)]
  have hs : |(L-H)-e n*H| ≤ B+C*(1+B) := by
    exact (abs_sub _ _).trans (add_le_add (by rwa [abs_sub_comm]) hbnd)
  calc
    (n:ℝ)^(-a-1) * |1/Real.Gamma (-a)| * |(L-H)-e n*H| ≤
        (n:ℝ)^(-a-1) * |1/Real.Gamma (-a)| * (B+C*(1+B)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring


private theorem powerProduct_of_nat_zero (m n : ℕ) (hm : m < n) :
    powerProduct (m:ℝ) n = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hm) (sub_self _)

private theorem powerProduct_at_nat (m : ℕ) :
    powerProduct (m:ℝ) m = (-1:ℝ)^m*(m.factorial:ℝ) := by
  rw [powerProduct, ← Finset.prod_range_reflect]
  have h : ∏ j ∈ Finset.range m, (((m-1-j:ℕ):ℝ)-(m:ℝ)) =
      ∏ j ∈ Finset.range m, -((j:ℝ)+1) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [Nat.cast_sub (by omega : j ≤ m-1), Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    ring
  rw [h, Finset.prod_neg, Finset.card_range]
  have hp : (∏ j ∈ Finset.range m, ((j:ℝ)+1)) = (m.factorial:ℝ) := by
    exact_mod_cast Finset.prod_range_add_one_eq_factorial m
  rw [hp]

private theorem powerProductDerivative_nat_succ (m k : ℕ) :
    powerProductDerivative (m:ℝ) (m+1+k) =
      (-1:ℝ)^(m+1)*(m.factorial:ℝ)*(k.factorial:ℝ) := by
  induction k with
  | zero =>
    rw [Nat.add_zero, powerProductDerivative, powerProduct_at_nat]
    rw [pow_succ]
    ring
  | succ k ih =>
    rw [show m+1+(k+1) = (m+1+k)+1 by omega, powerProductDerivative, ih,
      powerProduct_of_nat_zero m (m+1+k) (by omega), Nat.factorial_succ]
    push_cast
    ring

/-- Math Workspace anchor: h-44189ffef1ea6fef -/
theorem logPowerCoeff_nat_exact_factorial (m n : ℕ) (hn : m < n) :
    logPowerCoeff (m:ℝ) n =
      (-1:ℝ)^(m+1)*(m.factorial:ℝ)*((n-m-1).factorial:ℝ)/(n.factorial:ℝ) := by
  have he : n = m+1+(n-m-1) := by omega
  unfold logPowerCoeff
  have hd : powerProductDerivative (m:ℝ) n =
      (-1:ℝ)^(m+1)*(m.factorial:ℝ)*((n-m-1).factorial:ℝ) := by
    nth_rw 1 [he]
    exact powerProductDerivative_nat_succ m (n-m-1)
  rw [hd]

private theorem falling_product_factorial (m n : ℕ) (hn : m < n) :
    (∏ j ∈ Finset.range (m+1), ((n:ℝ)-(j:ℝ)))*((n-m-1).factorial:ℝ) =
      (n.factorial:ℝ) := by
  have he : n = (n-m-1)+(m+1) := by omega
  have fprod (k : ℕ) :
      (∏ j ∈ Finset.range k, (((n-m-1:ℕ):ℝ)+(j:ℝ)+1))*((n-m-1).factorial:ℝ) =
         (((n-m-1)+k).factorial:ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, mul_assoc, mul_comm _ ((n-m-1).factorial:ℝ), ← mul_assoc, ih,
        show n-m-1+(k+1) = n-m-1+k+1 by omega, Nat.factorial_succ]
      push_cast
      ring
  rw [← Finset.prod_range_reflect]
  have h : ∏ j ∈ Finset.range (m+1),
      ((n:ℝ)-((m+1-1-j:ℕ):ℝ)) =
      ∏ j ∈ Finset.range (m+1), (((n-m-1:ℕ):ℝ)+(j:ℝ)+1) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j ≤ m := by have := Finset.mem_range.mp hj; omega
    rw [Nat.add_sub_cancel, Nat.cast_sub hj', Nat.cast_sub (by omega : 1 ≤ n-m),
      Nat.cast_sub (by omega : m ≤ n)]
    push_cast
    ring
  rw [h, fprod, ← he]

/-- Math Workspace anchor: h-44189ffef1ea6fef -/
theorem logPowerCoeff_nat_exact (m n : ℕ) (hn : m<n) :
    logPowerCoeff (m:ℝ) n =
      (-1:ℝ)^(m+1)*(m.factorial:ℝ) /
        (∏ j ∈ Finset.range (m+1), ((n:ℝ)-(j:ℝ))) := by
  rw [logPowerCoeff_nat_exact_factorial m n hn]
  have hp : (∏ j ∈ Finset.range (m+1), ((n:ℝ)-(j:ℝ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    have : j<n := by have := Finset.mem_range.mp hj; omega
    exact_mod_cast this.ne'
  have he := falling_product_factorial m n hn
  field_simp
  exact (mul_comm _ _).trans he

/-- Math Workspace anchor: h-44189ffef1ea6fef -/
theorem realPowerGerm_nat_polynomial (m : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    realPowerGerm (m:ℝ) z = (1-z)^m := by
  have h0 := Complex.slitPlane_ne_zero (slitPlane_one_sub hz)
  rw [realPowerGerm]
  push_cast
  rw [mul_comm, ← Complex.cpow_def_of_ne_zero h0, Complex.cpow_natCast]

/-- Math Workspace anchor: h-44189ffef1ea6fef -/
theorem realPowerCoeff_nat_zero (m n : ℕ) (hn : m<n) : realPowerCoeff (m:ℝ) n = 0 := by
  change powerProduct (m:ℝ) n / _ = 0
  rw [powerProduct_of_nat_zero m n hn, zero_div]


/-- Math Workspace anchor: h-44189ffef1ea6fef -/
theorem pureLogCoeff_exact (n : ℕ) (hn : 1 ≤ n) :
    logPowerCoeff 0 n = -1/(n:ℝ) := by
  have h := logPowerCoeff_nat_exact 0 n (by omega)
  norm_num [Finset.prod_range_succ] at h
  exact h

/-- Math Workspace anchor: h-321d2306f6380c09 -/
theorem linearLogCoeff_exact (n : ℕ) (hn : 2 ≤ n) :
    logPowerCoeff 1 n = 1/((n:ℝ)*((n:ℝ)-1)) := by
  have h := logPowerCoeff_nat_exact 1 n (by omega)
  norm_num [Finset.prod_range_succ] at h
  simpa [mul_comm] using h

private theorem half_not_nat (k : ℕ) : (1/2:ℝ) ≠ (k:ℝ) := by
  intro h
  have h' : ((2*k:ℕ):ℝ) = 1 := by push_cast; linarith
  have h'' : 2*k=1 := by exact_mod_cast h'
  omega

/-- Math Workspace anchor: h-321d2306f6380c09 -/
theorem gamma_negative_half_exact : Real.Gamma (-(1/2)) = -2*Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := -(1/2)) (by norm_num)
  norm_num at h
  rw [Real.Gamma_one_half_eq] at h
  linarith

/-- The half-power logarithmic model has its genuine logarithmic main term.
Math Workspace anchor: h-321d2306f6380c09 -/
theorem halfLogCoeff_asymptotic :
    (fun n : ℕ => logPowerCoeff (1/2) n -
      (1/(2*Real.sqrt Real.pi))*(n:ℝ)^(-3/2:ℝ)*Real.log (n:ℝ)) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(-3/2:ℝ)) := by
  have h := logPowerCoeff_transfer (1/2) half_not_nat
  rw [gamma_negative_half_exact, show -(1/2:ℝ)-1 = (-3/2:ℝ) by norm_num] at h
  refine h.congr_left ?_
  intro n
  ring


noncomputable def falseSinglePointExample (z : ℂ) : ℂ :=
  realPowerGerm (1/2) z + (1-z)^2/(1+z)

noncomputable def falseSinglePointCoeff (n : ℕ) : ℂ :=
  (realPowerCoeff (1/2) n:ℂ) +
    (if n=0 then -3 else if n=1 then 1 else 0) + 4*(-1:ℂ)^n

private theorem falseSinglePoint_partial_fraction (z : ℂ) (hz : 1+z ≠ 0) :
    falseSinglePointExample z = realPowerGerm (1/2) z+(z-3)+4/(1+z) := by
  unfold falseSinglePointExample
  field_simp
  ring

private theorem linear_polynomial_series :
    HasFPowerSeriesAt (fun z : ℂ => z-3)
      (FormalMultilinearSeries.ofScalars ℂ
        fun n => if n=0 then (-3:ℂ) else if n=1 then 1 else 0) 0 := by
  have h : AnalyticAt ℂ (fun z : ℂ => z-3) 0 := analyticAt_id.sub analyticAt_const
  have hs := h.hasFPowerSeriesAt
  have heq : (fun n : ℕ => if n=0 then (-3:ℂ) else if n=1 then 1 else 0) =
      (fun n => iteratedDeriv n (fun z : ℂ => z-3) 0/(n.factorial:ℂ)) := by
    funext n
    cases n with
    | zero => simp
    | succ n =>
      change _ = iteratedDeriv (n+1) ((id : ℂ → ℂ) - fun _ => (3:ℂ)) 0 / _
      rw [iteratedDeriv_sub (by fun_prop) (by fun_prop), iteratedDeriv_id, iteratedDeriv_const]
      cases n with
      | zero => simp
      | succ n => simp
  rw [heq]
  exact hs

private theorem alternating_geometric_series :
    HasFPowerSeriesAt (fun z : ℂ => 4/(1+z))
      (FormalMultilinearSeries.ofScalars ℂ (fun n => 4*(-1:ℂ)^n)) 0 := by
  have h := (Complex.one_div_sub_hasFPowerSeriesOnBall_zero (z := -1) (by norm_num)).hasFPowerSeriesAt
  have hp := h.const_smul (c := (-4:ℂ))
  have he : (-4:ℂ) • (FormalMultilinearSeries.ofScalars ℂ fun n => ((-1:ℂ)^(n+1))⁻¹) =
      FormalMultilinearSeries.ofScalars ℂ (fun n => 4*(-1:ℂ)^n) := by
    rw [← FormalMultilinearSeries.ofScalars_smul]
    apply (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ _ _).mpr
    funext n
    simp [Pi.smul_apply, smul_eq_mul, pow_succ]
    rw [← inv_pow]
    simp
  rw [he] at hp
  convert hp using 1
  ext z
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (-1:ℂ)-z = -(1+z) by ring, div_neg, one_div]
  ring

/-- Math Workspace anchor: h-dc69aad36fe80ecf -/
theorem falseSinglePoint_series :
    HasFPowerSeriesAt falseSinglePointExample
      (FormalMultilinearSeries.ofScalars ℂ falseSinglePointCoeff) 0 := by
  have hp := ((realPowerGerm_series (1/2)).hasFPowerSeriesAt.add linear_polynomial_series).add
    alternating_geometric_series
  rw [← FormalMultilinearSeries.ofScalars_add, ← FormalMultilinearSeries.ofScalars_add] at hp
  apply hp.congr
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with z hz
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have h0 : 1+z ≠ 0 := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hz')
  exact (falseSinglePoint_partial_fraction z h0).symm

/-- The actual function near 1 satisfies the expected local square-root model
with O(|1-z|²) remainder; this estimate alone does not suffice for transfer.
Math Workspace anchor: h-dc69aad36fe80ecf -/
theorem falseSinglePoint_local_at_one :
    (fun z => falseSinglePointExample z-realPowerGerm (1/2) z) =O[𝓝 (1:ℂ)]
      (fun z => (1-z)^2) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [Metric.ball_mem_nhds (1:ℂ) one_pos] with z hz
  have hd : ‖z-1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hden : 1 ≤ ‖(1:ℂ)+z‖ := by
    have h := norm_sub_le ((1:ℂ)+z) (z-1)
    have he : (1:ℂ)+z-(z-1) = 2 := by ring
    rw [he] at h
    norm_num at h
    linarith
  rw [falseSinglePointExample, add_sub_cancel_left, norm_div, one_mul]
  exact div_le_self (norm_nonneg _) hden

private theorem realPowerGerm_analytic_negative_one :
    AnalyticAt ℂ (realPowerGerm (1/2)) (-1) := by
  have hlog : AnalyticAt ℂ (fun z : ℂ => Complex.log (1-z)) (-1) := by
    apply (analyticAt_const.sub analyticAt_id).clog
    norm_num [Complex.slitPlane]
  exact (analyticAt_const.mul hlog).cexp

/-- No continuous function at -1 can agree with the example on a punctured
neighborhood there. In particular a single-point analytic continuation fails.
Math Workspace anchor: h-dc69aad36fe80ecf -/
theorem falseSinglePoint_no_extension (g : ℂ → ℂ)
    (he : g =ᶠ[𝓝[≠] (-1:ℂ)] falseSinglePointExample) :
    ¬ ContinuousAt g (-1) := by
  intro hg
  have h1 : Tendsto (fun z : ℂ => (1+z)*(g z-realPowerGerm (1/2) z))
      (𝓝[≠] (-1:ℂ)) (𝓝 0) := by
    have hzero : (1:ℂ)+(-1) = 0 := by norm_num
    have hc1 : ContinuousAt (fun z : ℂ => 1+z) (-1) := by fun_prop
    have hc : Tendsto (fun z : ℂ => (1+z)*(g z-realPowerGerm (1/2) z))
      (𝓝[≠] (-1:ℂ)) (𝓝 ((1+(-1:ℂ))*(g (-1)-realPowerGerm (1/2) (-1)))) :=
      (hc1.mul (hg.sub realPowerGerm_analytic_negative_one.continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [hzero] using hc
  have h2 : Tendsto (fun z : ℂ => (1+z)*(g z-realPowerGerm (1/2) z))
      (𝓝[≠] (-1:ℂ)) (𝓝 4) := by
    have hc : ContinuousAt (fun z : ℂ => (1-z)^2) (-1) := by fun_prop
    have ht : Tendsto (fun z : ℂ => (1-z)^2) (𝓝[≠] (-1:ℂ)) (𝓝 4) := by
      have hh := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-1:ℂ)}ᶜ))
      norm_num at hh
      exact hh
    refine ht.congr' ?_
    filter_upwards [he, self_mem_nhdsWithin] with z hz hz'
    rw [hz, falseSinglePointExample, add_sub_cancel_left]
    have h0 : 1+z ≠ 0 := by
      intro h
      apply hz'
      have : z = (-1:ℂ) := by linear_combination h
      simp [this]
    field_simp
  have hf : (0:ℂ)=4 := tendsto_nhds_unique h1 h2
  norm_num at hf

/-- Math Workspace anchor: h-dc69aad36fe80ecf -/
theorem falseSinglePoint_coeff_exact (n : ℕ) (hn : 2 ≤ n) :
    falseSinglePointCoeff n = 4*(-1:ℂ)^n+(realPowerCoeff (1/2) n:ℂ) := by
  simp [falseSinglePointCoeff, show n≠0 by omega, show n≠1 by omega, add_comm]

/-- Math Workspace anchor: h-dc69aad36fe80ecf -/
theorem falseSinglePoint_coeff_transfer :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun n : ℕ => (n:ℝ)⁻¹) ∧
      ∀ᶠ n : ℕ in atTop,
      falseSinglePointCoeff n =
        4*(-1:ℂ)^n + ((-(n:ℝ)^(-3/2:ℝ)/(2*Real.sqrt Real.pi)*(1+e n):ℝ):ℂ) := by
  obtain ⟨e,he,heq⟩ := realPowerCoeff_transfer_extended (1/2) half_not_nat
  refine ⟨e,he,?_⟩
  filter_upwards [heq, eventually_ge_atTop (2:ℕ)] with n h hn
  rw [falseSinglePoint_coeff_exact n hn, h, gamma_negative_half_exact,
    show -(1/2:ℝ)-1 = (-3/2:ℝ) by norm_num]
  congr 1
  ring


/-- Math Workspace anchor: h-dc69aad36fe80ecf -/
theorem falseSinglePoint_not_analytic_Delta (R θ : ℝ)
    (hR : 1 < R) (hθ : 0 < θ) (hθ' : θ < Real.pi/2) :
    ¬ AnalyticOnNhd ℂ falseSinglePointExample
      {z : ℂ | ‖z‖ < R ∧ z ≠ 1 ∧ θ < |Complex.arg (z-1)|} := by
  intro h
  have hm : (-1:ℂ) ∈ {z : ℂ | ‖z‖ < R ∧ z ≠ 1 ∧ θ < |Complex.arg (z-1)|} := by
    change ‖(-1:ℂ)‖ < R ∧ (-1:ℂ) ≠ 1 ∧ θ < |Complex.arg ((-1:ℂ)-1)|
    refine ⟨by simpa using hR, by norm_num, ?_⟩
    rw [show (-1:ℂ)-1 = ((-2:ℝ):ℂ) by norm_num, Complex.arg_ofReal_of_neg (by norm_num),
      abs_of_pos Real.pi_pos]
    linarith [Real.pi_pos]
  exact falseSinglePoint_no_extension falseSinglePointExample EventuallyEq.rfl (h _ hm).continuousAt

/-- Math Workspace anchor: h-dc69aad36fe80ecf -/
theorem falseSinglePoint_additive_error :
    (fun n : ℕ => falseSinglePointCoeff n -
       (4*(-1:ℂ)^n - (((n:ℝ)^(-3/2:ℝ)/(2*Real.sqrt Real.pi):ℝ):ℂ))) =O[atTop]
       (fun n : ℕ => (n:ℝ)^(-5/2:ℝ)) := by
  obtain ⟨e,he,heq⟩ := falseSinglePoint_coeff_transfer
  obtain ⟨C,hCn,hC⟩ := Asymptotics.IsBigO.exists_nonneg he
  have hp : 0 < 2*Real.sqrt Real.pi := by positivity
  apply Asymptotics.IsBigO.of_bound (C/(2*Real.sqrt Real.pi))
  filter_upwards [heq,hC.bound,eventually_ge_atTop (1:ℕ)] with n hn hc hn1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he' : |e n| ≤ C/(n:ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn'), div_eq_mul_inv] using hc
  have hid : falseSinglePointCoeff n -
       (4*(-1:ℂ)^n-(((n:ℝ)^(-3/2:ℝ)/(2*Real.sqrt Real.pi):ℝ):ℂ)) =
       ((-(n:ℝ)^(-3/2:ℝ)/(2*Real.sqrt Real.pi)*e n:ℝ):ℂ) := by
    rw [hn]
    push_cast
    ring
  rw [hid, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_div, abs_neg, abs_of_nonneg (Real.rpow_nonneg hn'.le _),
    abs_of_pos hp, abs_of_nonneg (Real.rpow_nonneg hn'.le _)]
  calc
    (n:ℝ)^(-3/2:ℝ)/(2*Real.sqrt Real.pi)*|e n| ≤
       (n:ℝ)^(-3/2:ℝ)/(2*Real.sqrt Real.pi)*(C/(n:ℝ)) :=
      mul_le_mul_of_nonneg_left he' (by positivity)
    _ = C/(2*Real.sqrt Real.pi)*(n:ℝ)^(-5/2:ℝ) := by
      have hpow : (n:ℝ)^(-5/2:ℝ) = (n:ℝ)^(-3/2:ℝ)/(n:ℝ) := by
        rw [show (-5/2:ℝ) = (-3/2:ℝ)-1 by norm_num, Real.rpow_sub hn', Real.rpow_one]
      rw [hpow]
      ring


/-- Math Workspace anchor: h-321d2306f6380c09 -/
theorem linearLogCoeff_difference (n : ℕ) (hn : 2 ≤ n) :
    logPowerCoeff 1 n = logPowerCoeff 0 n-logPowerCoeff 0 (n-1) := by
  have hn' : 1 ≤ n := by omega
  have hm : 1 ≤ n-1 := by omega
  rw [linearLogCoeff_exact n hn, pureLogCoeff_exact n hn',
    pureLogCoeff_exact (n-1) hm, Nat.cast_sub hn']
  push_cast
  have hnp : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hne : (n:ℝ)-1 ≠ 0 := by linarith
  have hne' : -1+(n:ℝ) ≠ 0 := by linarith
  field_simp [hne,hne']
  ring

/-- Math Workspace anchor: h-dc69aad36fe80ecf -/
theorem halfPower_local_prediction :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun n : ℕ => (n:ℝ)⁻¹) ∧
      ∀ᶠ n : ℕ in atTop, realPowerCoeff (1/2) n =
        -(n:ℝ)^(-3/2:ℝ)/(2*Real.sqrt Real.pi)*(1+e n) := by
  obtain ⟨e, he, h⟩ := realPowerCoeff_transfer_extended (1/2) half_not_nat
  refine ⟨e,he,?_⟩
  filter_upwards [h] with n hn
  rw [hn, gamma_negative_half_exact, show -(1/2:ℝ)-1 = (-3/2:ℝ) by norm_num]
  ring


/-- The actual log model is analytic throughout the prescribed complex open disk.
Math Workspace anchor: h-44189ffef1ea6fef -/
theorem logPowerGerm_analytic_disk (α : ℝ) :
    AnalyticOnNhd ℂ (logPowerGerm α) (Metric.ball (0:ℂ) 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hlog : AnalyticAt ℂ (fun w : ℂ => Complex.log (1-w)) z :=
    (analyticAt_const.sub analyticAt_id).clog (slitPlane_one_sub hz')
  have hp : AnalyticAt ℂ (realPowerGerm α) z := (analyticAt_const.mul hlog).cexp
  exact hp.mul hlog

end MathLibrary.AnalyticCombinatorics
