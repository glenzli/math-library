import MathLibrary.ClassicalNumberTheory.TorusWeyl
import Mathlib.Algebra.Field.GeomSum
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Linear torus rotations and their Fourier averages -/

namespace MathLibrary.ClassicalNumberTheory

open Filter Finset MeasureTheory Real UnitAddTorus
open scoped BigOperators Topology

noncomputable section

variable {d : Type*} [Fintype d]

/-- The dot product between an integer frequency and a real torus representative.
Math Workspace anchor: h-88534045bb3535a6 -/
def torusDot (k : d → ℤ) (a : d → ℝ) : ℝ :=
  ∑ i, (k i : ℝ) * a i

/-- Linear motion with real step and phase, projected coordinatewise to the torus.
Math Workspace anchor: h-88534045bb3535a6 -/
def linearTorusRotation (a b : d → ℝ) (n : ℕ) : UnitAddTorus d :=
  fun i => (((n : ℝ) * a i + b i : ℝ) : UnitAddCircle)

/-- Adding phases multiplies their exponentials.
Math Workspace anchor: h-c6ac7b6d7845c276 -/
theorem weylExp_add (t u : ℝ) : weylExp (t + u) = weylExp t * weylExp u := by
  unfold weylExp
  push_cast
  rw [mul_add, add_mul, Complex.exp_add]

/-- A natural multiple of the phase gives the corresponding power of its exponential.
Math Workspace anchor: h-c6ac7b6d7845c276 -/
theorem weylExp_nat_mul (n : ℕ) (t : ℝ) : weylExp ((n : ℝ) * t) = weylExp t ^ n := by
  unfold weylExp
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Every real phase has a unit-modulus exponential.
Math Workspace anchor: h-c6ac7b6d7845c276 -/
theorem weylExp_norm (t : ℝ) : ‖weylExp t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- A real phase has exponential one exactly at the integers.
Math Workspace anchor: h-c6ac7b6d7845c276 -/
theorem weylExp_eq_one_iff (t : ℝ) : weylExp t = 1 ↔ ∃ m : ℤ, t = (m : ℝ) := by
  rw [weylExp, Complex.exp_eq_one_iff]
  have hc : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  constructor
  · rintro ⟨m, hm⟩
    have he : (t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast at hm
      rw [← hm]
      ring
    exact ⟨m, by exact_mod_cast (mul_right_cancel₀ hc he)⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    ring

/-- Integer phases have exponential one.
Math Workspace anchor: h-c6ac7b6d7845c276 -/
theorem weylExp_intCast (m : ℤ) : weylExp (m : ℝ) = 1 :=
  (weylExp_eq_one_iff _).mpr ⟨m, rfl⟩

/-- The Fourier phase of linear motion is affine in the time index.
Math Workspace anchor: h-e80ae518cc444ba2 -/
theorem linearTorusRotation_fourier (a b : d → ℝ) (k : d → ℤ) (n : ℕ) :
    mFourier k (linearTorusRotation a b n) =
      weylExp ((n : ℝ) * torusDot k a + torusDot k b) := by
  change mFourier k (fun i => (((n : ℝ) * a i + b i : ℝ) : UnitAddCircle)) = _
  rw [torusFourier_apply_coe]
  congr 1
  simp only [torusDot, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The exact geometric-sum formula for a Fourier mean at a nonresonant frequency.
Math Workspace anchor: h-e80ae518cc444ba2 -/
theorem linearTorusRotation_mean_formula (a b : d → ℝ) (k : d → ℤ) {N : ℕ}
    (hN : 0 < N) (hz : weylExp (torusDot k a) ≠ 1) :
    let z := weylExp (torusDot k a)
    torusFourierMean (linearTorusRotation a b) k N =
      weylExp (torusDot k b) * z * (1 - z ^ N) / ((N : ℂ) * (1 - z)) := by
  let z := weylExp (torusDot k a)
  let w := weylExp (torusDot k b)
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz₀ : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hz₁ : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hf (n : ℕ) : mFourier k (linearTorusRotation a b (n + 1)) = w * (z * z ^ n) := by
    rw [linearTorusRotation_fourier, weylExp_add, weylExp_nat_mul, pow_succ', mul_comm]
  simp only [torusFourierMean, hf, ← mul_sum]
  rw [geom_sum_eq (show z ≠ 1 from hz)]
  change (N : ℂ)⁻¹ * (w * (z * ((z ^ N - 1) / (z - 1)))) =
    w * z * (1 - z ^ N) / ((N : ℂ) * (1 - z))
  field_simp
  ring

/-- The norm in the geometric-sum formula is independent of the initial phase.
Math Workspace anchor: h-e80ae518cc444ba2 -/
theorem linearTorusRotation_mean_norm (a b : d → ℝ) (k : d → ℤ) {N : ℕ}
    (hN : 0 < N) (hz : weylExp (torusDot k a) ≠ 1) :
    let z := weylExp (torusDot k a)
    ‖torusFourierMean (linearTorusRotation a b) k N‖ =
      ‖z * (1 - z ^ N)‖ / ((N : ℝ) * ‖1 - z‖) := by
  rw [linearTorusRotation_mean_formula a b k hN hz, norm_div, norm_mul (N : ℂ),
    Complex.norm_natCast, mul_assoc, norm_mul, weylExp_norm, one_mul]

/-- Section 11.2's quantitative bound at every positive sample size.
Math Workspace anchor: h-e80ae518cc444ba2 -/
theorem linearTorusRotation_mean_norm_le (a b : d → ℝ) (k : d → ℤ) {N : ℕ}
    (hN : 0 < N) (hz : weylExp (torusDot k a) ≠ 1) :
    ‖torusFourierMean (linearTorusRotation a b) k N‖ ≤
      2 / ((N : ℝ) * ‖1 - weylExp (torusDot k a)‖) := by
  rw [linearTorusRotation_mean_norm a b k hN hz]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [norm_mul, weylExp_norm, one_mul]
  simpa only [norm_one, norm_pow, weylExp_norm, one_pow, one_add_one_eq_two] using
    norm_sub_le (1 : ℂ) (weylExp (torusDot k a) ^ N)

/-- A resonant mode is constant, and its average equals the initial phase.
Math Workspace anchor: h-31b78d5dbb92b1b9 -/
theorem linearTorusRotation_resonant_mean (a b : d → ℝ) (k : d → ℤ) {N : ℕ}
    (hN : 0 < N) (hz : weylExp (torusDot k a) = 1) :
    torusFourierMean (linearTorusRotation a b) k N = weylExp (torusDot k b) := by
  simp_rw [torusFourierMean, linearTorusRotation_fourier, weylExp_add, weylExp_nat_mul, hz,
    one_pow, one_mul, Finset.sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (by exact_mod_cast hN.ne'), one_mul]

/-- Every fixed nonresonant mode has vanishing mean.
Math Workspace anchor: h-e80ae518cc444ba2 -/
theorem linearTorusRotation_mean_tendsto (a b : d → ℝ) (k : d → ℤ)
    (hz : weylExp (torusDot k a) ≠ 1) :
    Tendsto (torusFourierMean (linearTorusRotation a b) k) atTop (𝓝 0) := by
  have hinv := (tendsto_natCast_atTop_atTop :
    Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).inv_tendsto_atTop
  have ht := hinv.const_mul (2 / ‖1 - weylExp (torusDot k a)‖)
  have ht' : Tendsto (fun N : ℕ => 2 / ((N : ℝ) * ‖1 - weylExp (torusDot k a)‖)) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, mul_inv_rev, mul_assoc] using ht
  exact squeeze_zero_norm' ((eventually_gt_atTop (0 : ℕ)).mono
    fun _ hN => linearTorusRotation_mean_norm_le a b k hN hz) ht'

/-- The linear rotation has the Haar limit exactly when every nonzero frequency is nonresonant.
Math Workspace anchor: h-31b78d5dbb92b1b9 -/
theorem linearTorusRotation_empirical_tendsto_iff (a b : d → ℝ) :
    Tendsto (torusEmpiricalLaw (linearTorusRotation a b)) atTop (𝓝 torusHaarProbability) ↔
      ∀ k : d → ℤ, k ≠ 0 → ¬ ∃ m : ℤ, torusDot k a = (m : ℝ) := by
  rw [torus_empirical_tendsto_iff_fourier]
  constructor
  · intro h k hk hbad
    have hz := (weylExp_eq_one_iff _).mpr hbad
    have ht : Tendsto (torusFourierMean (linearTorusRotation a b) k) atTop
        (𝓝 (weylExp (torusDot k b))) :=
      tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℕ)).mono
        fun _ hN => (linearTorusRotation_resonant_mean a b k hN hz).symm)
    have he := tendsto_nhds_unique ht (h k hk)
    simpa only [he, norm_zero, zero_ne_one] using weylExp_norm (torusDot k b)
  · intro h k hk
    exact linearTorusRotation_mean_tendsto a b k (fun hz => h k hk ((weylExp_eq_one_iff _).mp hz))

/-- Theorem 11.2 in its nonresonance formulation.
Math Workspace anchor: h-31b78d5dbb92b1b9 -/
theorem linearTorusRotation_uniform_iff (a b : d → ℝ) :
    TorusUniformlyDistributed (linearTorusRotation a b) ↔
      ∀ k : d → ℤ, k ≠ 0 → ¬ ∃ m : ℤ, torusDot k a = (m : ℝ) :=
  (torus_weyl_criterion _).trans ((torus_empirical_tendsto_iff_fourier _).symm.trans
    (linearTorusRotation_empirical_tendsto_iff a b))

/-- An irrational step in one coordinate gives the normalized Haar limit.
Math Workspace anchor: h-31b78d5dbb92b1b9 -/
theorem irrational_circleRotation_uniform {a : ℝ} (ha : Irrational a) (b : ℝ) :
    TorusUniformlyDistributed (linearTorusRotation (d := Unit) (fun _ => a) (fun _ => b)) := by
  apply torusUniformlyDistributed_of_empirical_tendsto
  apply (linearTorusRotation_empirical_tendsto_iff _ _).mpr
  intro k hk
  have hk0 : k () ≠ 0 := fun h => hk (funext fun i => by cases i; exact h)
  rintro ⟨m, hm⟩
  have hi := ha.intCast_mul hk0
  change Irrational ((k () : ℝ) * a) at hi
  rw [torusDot, Fintype.sum_unique] at hm
  exact hi.ne_int m hm

private theorem linearTorusRotation_arith_prog (a : ℝ) (m : ℕ) (r : ℤ) :
    linearTorusRotation (d := Unit) (fun _ => (m : ℝ) * a) (fun _ => (r : ℝ) * a) =
      fun (j : ℕ) _ => ((((m : ℝ) * j + (r : ℝ)) * a : ℝ) : UnitAddCircle) := by
  funext j i
  exact congrArg (fun y : ℝ => (y : UnitAddCircle)) (by ring)

/-- Exercise 11.5 gives uniform distribution along a fixed arithmetic progression.
Math Workspace anchor: h-dccf1b3b748309f9 -/
theorem irrational_circleRotation_subsequence_uniform {a : ℝ} (ha : Irrational a)
    {m : ℕ} (hm : 0 < m) (r : ℤ) :
    TorusUniformlyDistributed (d := Unit) (fun j _ =>
      ((((m : ℝ) * j + (r : ℝ)) * a : ℝ) : UnitAddCircle)) := by
  rw [← linearTorusRotation_arith_prog a m r]
  exact irrational_circleRotation_uniform (ha.natCast_mul hm.ne') ((r : ℝ) * a)

/-- Exercise 11.5 gives the geometric bound along a fixed arithmetic progression.
Math Workspace anchor: h-dccf1b3b748309f9 -/
theorem irrational_circleRotation_subsequence_bound {a : ℝ} (ha : Irrational a)
    {m : ℕ} (hm : 0 < m) (r k : ℤ) (hk : k ≠ 0) {N : ℕ} (hN : 0 < N) :
    ‖torusFourierMean (d := Unit) (fun j _ =>
      ((((m : ℝ) * j + (r : ℝ)) * a : ℝ) : UnitAddCircle)) (fun _ => k) N‖ ≤
      2 / ((N : ℝ) * ‖1 - weylExp ((k : ℝ) * m * a)‖) := by
  let α (i : Unit) := (m : ℝ) * a
  let β (i : Unit) := (r : ℝ) * a
  have hi := (ha.natCast_mul hm.ne').intCast_mul hk
  have ha' : torusDot (fun _ => k) α = (k : ℝ) * ((m : ℝ) * a) := by simp [torusDot, α]
  have hz : weylExp (torusDot (fun _ => k) α) ≠ 1 := by
    rw [ha', ne_eq, weylExp_eq_one_iff]
    exact fun ⟨z, hz⟩ => hi.ne_int z hz
  have hf : linearTorusRotation α β = fun (j : ℕ) _ =>
      ((((m : ℝ) * j + (r : ℝ)) * a : ℝ) : UnitAddCircle) :=
    linearTorusRotation_arith_prog a m r
  simpa only [hf, ha', mul_assoc] using linearTorusRotation_mean_norm_le α β (fun _ => k) hN hz

/-- The real family consisting of one and all the coordinates of the rotation step.
Math Workspace anchor: h-88534045bb3535a6 -/
def torusStepWithOne (a : d → ℝ) : Option d → ℝ
  | none => 1
  | some i => a i

/-- The integer nonresonance condition is equivalent to rational linear independence.
Math Workspace anchor: h-31b78d5dbb92b1b9 -/
theorem linearTorusRotation_nonresonance_iff_linearIndependent (a : d → ℝ) :
    (∀ k : d → ℤ, k ≠ 0 → ¬ ∃ m : ℤ, torusDot k a = (m : ℝ)) ↔
      LinearIndependent ℚ (torusStepWithOne a) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  constructor
  · intro h g hg i
    let k (j : d) := g (some j)
    have he : (g none : ℝ) + torusDot k a = 0 := by
      simpa [Fintype.sum_option, torusStepWithOne, torusDot, k, zsmul_eq_mul] using hg
    have hk : k = 0 := by
      by_contra hz
      apply h k hz
      exact ⟨-g none, by push_cast; linarith⟩
    have hn : g none = 0 := by
      rw [hk] at he
      simpa [torusDot] using he
    cases i with
    | none => exact hn
    | some j => exact congrFun hk j
  · intro h k hk
    rintro ⟨m, hm⟩
    let g : Option d → ℤ
      | none => -m
      | some j => k j
    have he : ∑ i, g i • torusStepWithOne a i = 0 := by
      simp only [Fintype.sum_option, g, torusStepWithOne, zsmul_eq_mul, Int.cast_neg, mul_one]
      change -(m : ℝ) + torusDot k a = 0
      rw [hm, neg_add_cancel]
    exact hk (funext fun j => h g he (some j))

/-- Theorem 11.2 in its equivalent rational linear-independence formulation.
Math Workspace anchor: h-31b78d5dbb92b1b9 -/
theorem linearTorusRotation_uniform_iff_linearIndependent (a b : d → ℝ) :
    TorusUniformlyDistributed (linearTorusRotation a b) ↔ LinearIndependent ℚ (torusStepWithOne a) :=
  (linearTorusRotation_uniform_iff a b).trans (linearTorusRotation_nonresonance_iff_linearIndependent a)

private theorem weylExp_re (x : ℝ) : (weylExp x).re = Real.cos (2 * Real.pi * x) :=
  Complex.exp_ofReal_mul_I_re _

private theorem nearRational_mode (p : ℤ) {q : ℕ} (hq : 0 < q) (e : ℝ) (n : ℕ) :
    mFourier (fun _ : Unit => (q : ℤ))
      (linearTorusRotation (fun _ : Unit => (p : ℝ) / (q : ℝ) + e) (fun _ => 0) n) =
      weylExp ((n : ℝ) * q * e) := by
  rw [linearTorusRotation_fourier]
  simp only [torusDot, Fintype.sum_unique, Int.cast_natCast, mul_zero, add_zero]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h : (n : ℝ) * (q * ((p : ℝ) / q + e)) =
      ((n : ℤ) * p : ℤ) + (n : ℝ) * q * e := by
    push_cast
    field_simp
  rw [h, weylExp_add, weylExp_intCast, one_mul]

/-- Exercise 11.4 gives a lower bound on the real mean near a rational step.
Math Workspace anchor: h-396ec864093a3dce -/
theorem nearRational_rotation_real_mean_lower (p : ℤ) {q N : ℕ} (hq : 0 < q) (hN : 0 < N)
    (e : ℝ) (he : (N : ℝ) * q * |e| ≤ 1 / 12) :
    √3 / 2 ≤ (torusFourierMean
      (linearTorusRotation (fun _ : Unit => (p : ℝ) / (q : ℝ) + e) (fun _ => 0))
        (fun _ => (q : ℤ)) N).re := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hterm (j : ℕ) (hj : j ∈ range N) :
      √3 / 2 ≤ (weylExp (((j + 1 : ℕ) : ℝ) * q * e)).re := by
    rw [weylExp_re]
    let t := 2 * π * (((j + 1 : ℕ) : ℝ) * q * e)
    have hjN : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.le_of_lt_succ (Nat.succ_lt_succ (mem_range.mp hj)))
    have hs : |t| ≤ π / 6 := by
      calc
        |t| = 2 * π * (((j + 1 : ℕ) : ℝ) * q * |e|) := by
          simp only [t, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos pi_pos,
            abs_of_nonneg (show (0 : ℝ) ≤ (j + 1 : ℕ) from Nat.cast_nonneg _),
            abs_of_nonneg (show (0 : ℝ) ≤ q from Nat.cast_nonneg _)]
        _ ≤ 2 * π * ((N : ℝ) * q * |e|) := by gcongr
        _ ≤ π / 6 := by linarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hπ0 : 0 ≤ π / 6 := by positivity
    have hπ : π / 6 ≤ π := by linarith [pi_pos]
    simpa only [Real.cos_pi_div_six, Real.cos_abs] using
      Real.antitoneOn_cos ⟨abs_nonneg _, hs.trans hπ⟩ ⟨hπ0, hπ⟩ hs
  have hsum := sum_le_sum (s := range N) hterm
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  rw [torusFourierMean, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.real_smul,
    Complex.smul_re, Complex.re_sum]
  simp_rw [nearRational_mode p hq e]
  rw [smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hN0]
  simpa only [mul_comm] using hsum

/-- For a fixed nonzero perturbation the finite-window condition bounds the sample size.
Math Workspace anchor: h-396ec864093a3dce -/
theorem nearRational_rotation_window_bound {q N : ℕ} (hq : 0 < q) {e : ℝ}
    (he₀ : e ≠ 0) (he : (N : ℝ) * q * |e| ≤ 1 / 12) :
    (N : ℝ) ≤ (1 / 12) / ((q : ℝ) * |e|) := by
  apply (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hq) (abs_pos.mpr he₀))).mpr
  simpa only [mul_assoc] using he

/-- The same irrational rotation is uniformly distributed and its fixed nonzero modes vanish.
Math Workspace anchor: h-396ec864093a3dce -/
theorem nearRational_rotation_long_run (p : ℤ) (q : ℕ) (e : ℝ)
    (ha : Irrational ((p : ℝ) / q + e)) :
    TorusUniformlyDistributed
      (linearTorusRotation (fun _ : Unit => (p : ℝ) / (q : ℝ) + e) (fun _ => 0)) ∧
      ∀ k : Unit → ℤ, k ≠ 0 → Tendsto
        (torusFourierMean
          (linearTorusRotation (fun _ : Unit => (p : ℝ) / (q : ℝ) + e) (fun _ => 0)) k)
        atTop (𝓝 0) := by
  exact ⟨irrational_circleRotation_uniform ha 0,
    (torus_weyl_criterion _).mp (irrational_circleRotation_uniform ha 0)⟩

end

end MathLibrary.ClassicalNumberTheory
