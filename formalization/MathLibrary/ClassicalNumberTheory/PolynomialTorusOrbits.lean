import MathLibrary.ClassicalNumberTheory.WeylDifferencing
import Mathlib.Data.Fin.VecNotation

/-! # Polynomial torus orbits with square-root coefficients -/

namespace MathLibrary.ClassicalNumberTheory

open Filter Finset Real UnitAddTorus
open scoped BigOperators ComplexConjugate Topology

noncomputable section

private theorem weylExp_conj (t : ℝ) : conj (weylExp t) = weylExp (-t) := by
  rw [weylExp, weylExp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem affine_weyl_mean_tendsto {a : ℝ} (ha : Irrational a) (b : ℝ) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N,
      weylExp (((n + 1 : ℕ) : ℝ) * a + b)) atTop (𝓝 0) := by
  have hdot (x : ℝ) : torusDot (fun _ : Unit => (1 : ℤ)) (fun _ => x) = x := by simp [torusDot]
  have hne : weylExp (torusDot (fun _ : Unit => (1 : ℤ)) (fun _ => a)) ≠ 1 := by
    rw [hdot]
    intro he
    obtain ⟨m, hm⟩ := (weylExp_eq_one_iff a).mp he
    exact ha.ne_int m hm
  have ht := linearTorusRotation_mean_tendsto (fun _ : Unit => a) (fun _ => b) (fun _ => 1) hne
  change Tendsto (fun N => torusFourierMean
    (linearTorusRotation (fun _ : Unit => a) (fun _ => b)) (fun _ => 1) N) atTop (𝓝 0) at ht
  simpa only [torusFourierMean, linearTorusRotation_fourier, hdot] using ht

private theorem normalized_prefix_tendsto_zero (z : ℕ → ℂ) (M : ℕ → ℕ)
    (hM : Tendsto M atTop atTop) (hle : ∀ N, M N ≤ N)
    (hz : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N, z n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range (M N), z n) atTop (𝓝 0) := by
  have hlim := (hz.comp hM).norm
  simp only [Function.comp_apply, norm_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hM.eventually (eventually_gt_atTop (0 : ℕ))] with N hMN
  have hpos : 0 < N := hMN.trans_le (hle N)
  have hne : (M N : ℂ) ≠ 0 := by exact_mod_cast hMN.ne'
  have hbound : ‖(N : ℂ)⁻¹ * (M N : ℂ)‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast, ← div_eq_inv_mul]
    exact (div_le_one₀ (by exact_mod_cast hpos)).mpr (by exact_mod_cast hle N)
  calc
    _ = ‖((N : ℂ)⁻¹ * (M N : ℂ)) * ((M N : ℂ)⁻¹ * ∑ n ∈ range (M N), z n)‖ := by
      rw [mul_assoc, ← mul_assoc (M N : ℂ), mul_inv_cancel₀ hne, one_mul]
    _ ≤ _ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hbound

/-- A quadratic phase with irrational leading coefficient has vanishing exponential mean.
Math Workspace anchor: h-329fd045de1b35da -/
theorem irrational_quadratic_weyl_mean {a : ℝ} (ha : Irrational a) (b c : ℝ) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N,
      weylExp (a * ((n + 1 : ℕ) : ℝ) ^ 2 + b * ((n + 1 : ℕ) : ℝ) + c))
      atTop (𝓝 0) := by
  let p (n : ℕ) := a * (n : ℝ) ^ 2 + b * (n : ℝ) + c
  change Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N, weylExp (p (n + 1))) atTop (𝓝 0)
  apply van_der_corput_tendsto_zero (weylExp ∘ p)
    (fun n _ => le_of_eq (weylExp_norm (p n)))
  intro h hh
  let step := a * (2 * (h : ℝ))
  let phase := a * (h : ℝ) ^ 2 + b * (h : ℝ)
  have hi : Irrational step := by
    change Irrational (a * (2 * (h : ℝ)))
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (ha.mul_natCast (m := 2 * h) (by omega))
  have hphase (n : ℕ) :
      p (n + 1 + h) + -p (n + 1) = ((n + 1 : ℕ) : ℝ) * step + phase := by
    dsimp [p, step, phase]
    push_cast
    ring
  simp_rw [Function.comp_apply, weylExp_conj, ← weylExp_add, hphase]
  apply normalized_prefix_tendsto_zero _ (fun N => N - h) ?_ (fun N => Nat.sub_le N h)
    (affine_weyl_mean_tendsto hi phase)
  exact tendsto_atTop_atTop.2 fun m => ⟨m + h, fun N hN => by omega⟩

private theorem sum_range_mul_residues (z : ℕ → ℂ) (q d : ℕ) :
    (∑ n ∈ range (q * d), z n) = ∑ r ∈ range d, ∑ m ∈ range q, z (d * m + r) := by
  calc
    _ = ∑ n : Fin (q * d), z n := (Fin.sum_univ_eq_sum_range z _).symm
    _ = ∑ p : Fin q × Fin d, z (finProdFinEquiv p) :=
      (Equiv.sum_comp finProdFinEquiv (fun n : Fin (q * d) => z n)).symm
    _ = ∑ r : Fin d, ∑ m : Fin q, z (d * (m : ℕ) + (r : ℕ)) := by
      rw [Fintype.sum_prod_type_right]
      change (∑ r : Fin d, ∑ m : Fin q, z ((r : ℕ) + d * (m : ℕ))) = _
      simp only [Nat.add_comm]
    _ = ∑ r ∈ range d, ∑ m : Fin q, z (d * (m : ℕ) + r) :=
      Fin.sum_univ_eq_sum_range (fun r => ∑ m : Fin q, z (d * (m : ℕ) + r)) d
    _ = _ := sum_congr rfl fun r _ => Fin.sum_univ_eq_sum_range (fun m => z (d * m + r)) q

private theorem interleaved_mean_tendsto_zero {d : ℕ} (hd : 0 < d) (z : ℕ → ℂ)
    (hz : ∀ n, ‖z n‖ ≤ 1)
    (hr : ∀ r ∈ range d, Tendsto
      (fun N : ℕ => (N : ℂ)⁻¹ * ∑ m ∈ range N, z (d * m + r)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N, z n) atTop (𝓝 0) := by
  let q (N : ℕ) := N / d
  let tail (N : ℕ) := (N : ℂ)⁻¹ * ∑ j ∈ range (N % d), z (q N * d + j)
  have hq : Tendsto q atTop atTop := Nat.tendsto_div_const_atTop hd.ne'
  have hpiece (r : ℕ) (hrd : r ∈ range d) :
      Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ m ∈ range (q N), z (d * m + r)) atTop (𝓝 0) :=
    normalized_prefix_tendsto_zero _ q hq (fun N => Nat.div_le_self N d) (hr r hrd)
  have hprefix :
      Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range (q N * d), z n) atTop (𝓝 0) := by
    simpa only [sum_range_mul_residues, mul_sum, sum_const_zero] using
      tendsto_finset_sum (range d) hpiece
  have htail : Tendsto tail atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).inv_tendsto_atTop
    refine squeeze_zero_norm (a := fun N : ℕ => (d : ℝ) * (N : ℝ)⁻¹) ?_ ?_
    · intro N
      change ‖(N : ℂ)⁻¹ * ∑ j ∈ range (N % d), z (q N * d + j)‖ ≤ (d : ℝ) * (N : ℝ)⁻¹
      have hrem : ‖∑ j ∈ range (N % d), z (q N * d + j)‖ ≤ (d : ℝ) := by
        calc
          _ ≤ ∑ j ∈ range (N % d), ‖z (q N * d + j)‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ range (N % d), (1 : ℝ) := sum_le_sum (fun j _ => hz _)
          _ = (N % d : ℕ) := by simp
          _ ≤ _ := by exact_mod_cast (Nat.mod_lt N hd).le
      rw [norm_mul, norm_inv, Complex.norm_natCast, mul_comm (d : ℝ)]
      exact mul_le_mul_of_nonneg_left hrem (by positivity)
    · simpa only [mul_zero] using hinv.const_mul (d : ℝ)
  have hexpand (N : ℕ) :
      (N : ℂ)⁻¹ * (∑ n ∈ range (q N * d), z n) + tail N =
        (N : ℂ)⁻¹ * ∑ n ∈ range N, z n := by
    have hs := sum_range_add z (q N * d) (N % d)
    have hn : q N * d + N % d = N := by
      simpa only [q, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div N d
    rw [hn] at hs
    rw [hs, mul_add]
  exact (by simpa only [add_zero] using hprefix.add htail :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * (∑ n ∈ range (q N * d), z n) + tail N)
      atTop (𝓝 0)).congr hexpand

/-- The cubic part of Exercise 12.1 splits into three integer terms and a constant.
Math Workspace anchor: h-329fd045de1b35da -/
theorem cubic_div_six_residue_expansion (m r : ℕ) :
    (((6 * m + r : ℕ) : ℝ) ^ 3) / 6 =
      ((36 * (m : ℤ) ^ 3 + 18 * (r : ℤ) * (m : ℤ) ^ 2 +
        3 * (r : ℤ) ^ 2 * (m : ℤ) : ℤ) : ℝ) + (r : ℝ) ^ 3 / 6 := by
  push_cast
  ring

/-- The cubic phase with an irrational quadratic coefficient, projected modulo one.
Math Workspace anchor: h-329fd045de1b35da -/
def cubicSqrtOrbit (n : ℕ) : UnitAddTorus Unit :=
  fun _ => ((n : ℝ) ^ 3 / 6 + √2 * (n : ℝ) ^ 2 : ℝ)

private theorem cubicSqrtOrbit_mode (k : Unit → ℤ) (n : ℕ) :
    mFourier k (cubicSqrtOrbit n) =
      weylExp (((k () : ℤ) : ℝ) * ((n : ℝ) ^ 3 / 6 + √2 * (n : ℝ) ^ 2)) := by
  change mFourier k (fun _ => (((n : ℝ) ^ 3 / 6 + √2 * (n : ℝ) ^ 2 : ℝ) : UnitAddCircle)) = _
  rw [torusFourier_apply_coe, Fintype.sum_unique]

/-- The Fourier phase on each residue class is quadratic after dropping the integer terms.
Math Workspace anchor: h-329fd045de1b35da -/
theorem cubicSqrtOrbit_residue_mode (k : Unit → ℤ) (m r : ℕ) :
    mFourier k (cubicSqrtOrbit (6 * m + r)) = weylExp
      (((k () : ℤ) : ℝ) * (36 * √2) * (m : ℝ) ^ 2 +
        (((k () : ℤ) : ℝ) * 12 * (r : ℝ) * √2) * (m : ℝ) +
        ((k () : ℤ) : ℝ) * ((r : ℝ) ^ 3 / 6 + √2 * (r : ℝ) ^ 2)) := by
  let integral : ℤ :=
    k () * (36 * (m : ℤ) ^ 3 + 18 * (r : ℤ) * (m : ℤ) ^ 2 +
      3 * (r : ℤ) ^ 2 * (m : ℤ))
  have he :
      ((k () : ℤ) : ℝ) * ((((6 * m + r : ℕ) : ℝ) ^ 3) / 6 +
        √2 * ((6 * m + r : ℕ) : ℝ) ^ 2) = (integral : ℝ) +
        (((k () : ℤ) : ℝ) * (36 * √2) * (m : ℝ) ^ 2 +
          (((k () : ℤ) : ℝ) * 12 * (r : ℝ) * √2) * (m : ℝ) +
          ((k () : ℤ) : ℝ) * ((r : ℝ) ^ 3 / 6 + √2 * (r : ℝ) ^ 2)) := by
    rw [cubic_div_six_residue_expansion]
    dsimp [integral]
    push_cast
    ring
  rw [cubicSqrtOrbit_mode, he, weylExp_add, weylExp_intCast, one_mul]

private theorem cubic_residue_leading_irrational {k : Unit → ℤ} (hk : k ≠ 0) :
    Irrational (((k () : ℤ) : ℝ) * (36 * √2)) := by
  have h₀ : k () ≠ 0 := fun h => hk (funext fun i => by cases i; exact h)
  exact (irrational_sqrt_two.intCast_mul (m := 36) (by decide)).intCast_mul h₀

/-- Every residue class of the cubic orbit is uniformly distributed.
Math Workspace anchor: h-329fd045de1b35da -/
theorem cubicSqrtOrbit_residue_uniform (r : ℕ) :
    TorusUniformlyDistributed (fun m => cubicSqrtOrbit (6 * m + r)) := by
  refine (torus_weyl_criterion _).mpr fun k hk => ?_
  change Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N,
    mFourier k (cubicSqrtOrbit (6 * (n + 1) + r))) atTop (𝓝 0)
  simp_rw [cubicSqrtOrbit_residue_mode]
  exact irrational_quadratic_weyl_mean (cubic_residue_leading_irrational hk) _ _

private theorem irrational_quadratic_weyl_mean_from_zero {a : ℝ} (ha : Irrational a) (b c : ℝ) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N,
      weylExp (a * (n : ℝ) ^ 2 + b * (n : ℝ) + c)) atTop (𝓝 0) := by
  have hshift (n : ℕ) :
      a * ((n + 1 : ℕ) : ℝ) ^ 2 + (b - 2 * a) * ((n + 1 : ℕ) : ℝ) + (a - b + c) =
        a * (n : ℝ) ^ 2 + b * (n : ℝ) + c := by
    push_cast
    ring
  simpa only [hshift] using irrational_quadratic_weyl_mean ha (b - 2 * a) (a - b + c)

/-- Exercise 12.1. Interleaving the six residue classes yields the uniform circle orbit.
Math Workspace anchor: h-329fd045de1b35da -/
theorem cubicSqrtOrbit_uniform : TorusUniformlyDistributed cubicSqrtOrbit := by
  refine (torus_weyl_criterion _).mpr fun k hk => ?_
  let z (n : ℕ) := mFourier k (cubicSqrtOrbit (n + 1))
  change Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N, z n) atTop (𝓝 0)
  apply interleaved_mean_tendsto_zero (d := 6) (by decide) z
  · intro n
    rw [show z n = _ from cubicSqrtOrbit_mode k (n + 1), weylExp_norm]
  · intro r _
    simp_rw [z, Nat.add_assoc, cubicSqrtOrbit_residue_mode]
    exact irrational_quadratic_weyl_mean_from_zero (cubic_residue_leading_irrational hk) _ _

/-- The joint orbit of the linear and quadratic phases with coefficient square root of two.
Math Workspace anchor: h-19b75e5fa8276f3c -/
def sqrtTwoPolynomialOrbit (n : ℕ) : UnitAddTorus (Fin 2) :=
  fun i => ((![√2 * (n : ℝ), √2 * (n : ℝ) ^ 2] : Fin 2 → ℝ) i : UnitAddCircle)

/-- Each frequency reads off the corresponding linear and quadratic coefficients.
Math Workspace anchor: h-19b75e5fa8276f3c -/
theorem sqrtTwoPolynomialOrbit_mode (k : Fin 2 → ℤ) (n : ℕ) :
    mFourier k (sqrtTwoPolynomialOrbit n) =
      weylExp (((k 1 : ℤ) : ℝ) * √2 * (n : ℝ) ^ 2 + ((k 0 : ℤ) : ℝ) * √2 * (n : ℝ)) := by
  change mFourier k (fun i =>
    ((![√2 * (n : ℝ), √2 * (n : ℝ) ^ 2] : Fin 2 → ℝ) i : UnitAddCircle)) = _
  rw [torusFourier_apply_coe, Fin.sum_univ_two]
  congr 1
  simp
  ring

/-- Exercise 12.3. The linear and quadratic phases are jointly uniformly distributed.
Math Workspace anchor: h-19b75e5fa8276f3c -/
theorem sqrtTwoPolynomialOrbit_uniform : TorusUniformlyDistributed sqrtTwoPolynomialOrbit := by
  refine (torus_weyl_criterion _).mpr fun k hk => ?_
  change Tendsto (fun N => torusFourierMean sqrtTwoPolynomialOrbit k N) atTop (𝓝 0)
  by_cases h₁ : k 1 = 0
  · have h₀ : k 0 ≠ 0 := by
      intro he
      apply hk
      funext i
      fin_cases i
      · exact he
      · exact h₁
    have h := affine_weyl_mean_tendsto (irrational_sqrt_two.intCast_mul h₀) 0
    simpa only [torusFourierMean, sqrtTwoPolynomialOrbit_mode, h₁, Int.cast_zero, zero_mul,
      zero_add, add_zero, mul_comm (((k 0 : ℤ) : ℝ) * √2)] using h
  · have h := irrational_quadratic_weyl_mean (irrational_sqrt_two.intCast_mul h₁)
      (((k 0 : ℤ) : ℝ) * √2) 0
    simpa only [torusFourierMean, sqrtTwoPolynomialOrbit_mode, add_zero] using h

/-- The two phase coordinates of the comparison orbit differ by square root of two.
Math Workspace anchor: h-19b75e5fa8276f3c -/
def sqrtTwoShiftedOrbit : ℕ → UnitAddTorus (Fin 2) :=
  linearTorusRotation (fun _ => √2) ![0, √2]

/-- The linear rotation presents the phases in the order stated in Exercise 12.3.
Math Workspace anchor: h-19b75e5fa8276f3c -/
theorem sqrtTwoShiftedOrbit_apply (n : ℕ) :
    sqrtTwoShiftedOrbit n =
      fun i => ((![√2 * (n : ℝ), √2 * ((n + 1 : ℕ) : ℝ)] : Fin 2 → ℝ) i : UnitAddCircle) := by
  funext i
  apply congrArg (fun x : ℝ => (x : UnitAddCircle))
  fin_cases i <;> simp [Nat.cast_succ] <;> ring

/-- Each coordinate of the shifted orbit is uniformly distributed.
Math Workspace anchor: h-19b75e5fa8276f3c -/
theorem sqrtTwoShiftedOrbit_marginals_uniform (i : Fin 2) :
    TorusUniformlyDistributed (d := Unit) (fun n _ => sqrtTwoShiftedOrbit n i) :=
  irrational_circleRotation_uniform irrational_sqrt_two (![0, √2] i)

/-- The frequency (1, −1) gives the constant negative square-root phase.
Math Workspace anchor: h-19b75e5fa8276f3c -/
theorem sqrtTwoShiftedOrbit_difference_mode (n : ℕ) :
    mFourier (![1, -1] : Fin 2 → ℤ) (sqrtTwoShiftedOrbit n) = weylExp (-√2) := by
  rw [sqrtTwoShiftedOrbit, linearTorusRotation_fourier]
  congr 1
  simp [torusDot, Fin.sum_univ_two]

/-- The (1, −1) average is constant and has modulus one on each nonempty sample.
Math Workspace anchor: h-19b75e5fa8276f3c -/
theorem sqrtTwoShiftedOrbit_difference_mean {N : ℕ} (hN : 0 < N) :
    torusFourierMean sqrtTwoShiftedOrbit (![1, -1] : Fin 2 → ℤ) N = weylExp (-√2) ∧
      ‖torusFourierMean sqrtTwoShiftedOrbit (![1, -1] : Fin 2 → ℤ) N‖ = 1 := by
  have hne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : torusFourierMean sqrtTwoShiftedOrbit (![1, -1] : Fin 2 → ℤ) N = weylExp (-√2) := by
    simp [torusFourierMean, sqrtTwoShiftedOrbit_difference_mode, nsmul_eq_mul, hne]
  exact ⟨he, he ▸ weylExp_norm (-√2)⟩

/-- Exercise 12.3. The shifted pair is not jointly uniformly distributed.
Math Workspace anchor: h-19b75e5fa8276f3c -/
theorem sqrtTwoShiftedOrbit_not_uniform : ¬ TorusUniformlyDistributed sqrtTwoShiftedOrbit := by
  intro h
  let k : Fin 2 → ℤ := ![1, -1]
  have hk : k ≠ 0 := by
    intro he
    have hzero := congrFun he (0 : Fin 2)
    change (1 : ℤ) = 0 at hzero
    norm_num at hzero
  have h₀ := (torus_weyl_criterion _).mp h k hk
  have h₁ : Tendsto (torusFourierMean sqrtTwoShiftedOrbit k) atTop (𝓝 (weylExp (-√2))) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun _ hN =>
      (sqrtTwoShiftedOrbit_difference_mean hN).1.symm)
  have hz := tendsto_nhds_unique h₁ h₀
  simpa [hz] using weylExp_norm (-√2)

/-! ## Cubic Weyl means -/

/-- The cubic phase in Exercise 12.5.
Math Workspace anchor: h-fb9ea34981d0bde2 -/
def cubicWeylPhase (θ γ δ x : ℝ) : ℝ := θ * x ^ 3 + γ * x ^ 2 + δ * x

/-- The coefficients of the fixed-shift difference of the cubic phase.
Math Workspace anchor: h-fb9ea34981d0bde2 -/
theorem cubicWeylPhase_difference (θ γ δ x h : ℝ) :
    cubicWeylPhase θ γ δ (x + h) - cubicWeylPhase θ γ δ x =
      (3 * h * θ) * x ^ 2 + (3 * h ^ 2 * θ + 2 * h * γ) * x +
        (θ * h ^ 3 + γ * h ^ 2 + δ * h) := by
  unfold cubicWeylPhase
  ring

/-- An irrational cubic coefficient makes every nonzero Weyl mean tend to zero.
Math Workspace anchor: h-fb9ea34981d0bde2 -/
theorem irrational_cubic_weyl_mean {θ : ℝ} (hθ : Irrational θ) (γ δ : ℝ) {k : ℤ}
    (hk : k ≠ 0) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N,
      weylExp ((k : ℝ) * cubicWeylPhase θ γ δ ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
  let z (n : ℕ) := weylExp ((k : ℝ) * cubicWeylPhase θ γ δ (n : ℝ))
  change Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N, z (n + 1)) atTop (𝓝 0)
  apply van_der_corput_tendsto_zero z (fun n _ => le_of_eq (weylExp_norm _))
  intro h hh
  let a := (k : ℝ) * (3 * (h : ℝ) * θ)
  let b := (k : ℝ) * (3 * (h : ℝ) ^ 2 * θ + 2 * (h : ℝ) * γ)
  let c := (k : ℝ) * (θ * (h : ℝ) ^ 3 + γ * (h : ℝ) ^ 2 + δ * (h : ℝ))
  have hθh : Irrational (3 * (h : ℝ) * θ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hθ.natCast_mul (m := 3 * h) (by omega)
  have ha : Irrational a := hθh.intCast_mul hk
  have hphase (n : ℕ) :
      (k : ℝ) * cubicWeylPhase θ γ δ ((n + 1 + h : ℕ) : ℝ) +
        -((k : ℝ) * cubicWeylPhase θ γ δ ((n + 1 : ℕ) : ℝ)) =
        a * ((n + 1 : ℕ) : ℝ) ^ 2 + b * ((n + 1 : ℕ) : ℝ) + c := by
    calc
      _ = (k : ℝ) * (cubicWeylPhase θ γ δ (((n + 1 : ℕ) : ℝ) + (h : ℝ)) -
          cubicWeylPhase θ γ δ ((n + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_add]
        ring
      _ = _ := by
        rw [cubicWeylPhase_difference]
        dsimp [a, b, c]
        ring
  simp_rw [z, weylExp_conj, ← weylExp_add, hphase]
  apply normalized_prefix_tendsto_zero _ (fun N => N - h) ?_ (fun N => Nat.sub_le N h)
    (irrational_quadratic_weyl_mean ha b c)
  exact tendsto_atTop_atTop.2 fun m => ⟨m + h, fun N hN => by omega⟩

/-- With a rational cubic coefficient, the quadratic coefficient of every difference is rational.
Math Workspace anchor: h-fb9ea34981d0bde2 -/
theorem rational_cubic_difference_not_irrational (θ : ℚ) (h : ℕ) (k : ℤ) :
    ¬ Irrational ((k : ℝ) * (3 * (h : ℝ) * (θ : ℝ))) := by
  intro hi
  apply hi.ne_rat ((k : ℚ) * (3 * (h : ℚ) * θ))
  push_cast
  rfl

/-- On a denominator residue class, the terms from the cubic coefficient are integral
except for the constant part.
Math Workspace anchor: h-fb9ea34981d0bde2 -/
theorem cubicWeylPhase_rational_residue {θ : ℝ} {q : ℕ} {p : ℤ}
    (hp : θ * (q : ℝ) = (p : ℝ)) (γ δ : ℝ) (m r : ℕ) :
    cubicWeylPhase θ γ δ ((q * m + r : ℕ) : ℝ) =
      ((p * (q : ℤ) ^ 2 * (m : ℤ) ^ 3 + 3 * p * (q : ℤ) * (r : ℤ) * (m : ℤ) ^ 2 +
        3 * p * (r : ℤ) ^ 2 * (m : ℤ) : ℤ) : ℝ) +
      (γ * (q : ℝ) ^ 2 * (m : ℝ) ^ 2 +
        (2 * γ * (q : ℝ) * (r : ℝ) + δ * (q : ℝ)) * (m : ℝ) +
        cubicWeylPhase θ γ δ (r : ℝ)) := by
  unfold cubicWeylPhase
  push_cast
  rw [← hp]
  ring

/-- If the cubic coefficient is rational and the quadratic one is irrational,
every nonzero Weyl mean still tends to zero.
Math Workspace anchor: h-fb9ea34981d0bde2 -/
theorem rational_cubic_weyl_mean (θ : ℚ) {γ : ℝ} (hγ : Irrational γ) (δ : ℝ)
    {k : ℤ} (hk : k ≠ 0) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N,
      weylExp ((k : ℝ) * cubicWeylPhase (θ : ℝ) γ δ ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
  let q := θ.den
  have hq : 0 < q := θ.den_pos
  have hp : (θ : ℝ) * (q : ℝ) = (θ.num : ℝ) := by
    change (θ : ℝ) * (θ.den : ℝ) = (θ.num : ℝ)
    exact_mod_cast θ.mul_den_eq_num
  let a := (k : ℝ) * (γ * (q : ℝ) ^ 2)
  let b (r : ℕ) := (k : ℝ) * (2 * γ * (q : ℝ) * (r : ℝ) + δ * (q : ℝ))
  let c (r : ℕ) := (k : ℝ) * cubicWeylPhase (θ : ℝ) γ δ (r : ℝ)
  have hγq : Irrational (γ * (q : ℝ) ^ 2) := by
    simpa only [Nat.cast_pow] using hγ.mul_natCast (m := q ^ 2) (pow_ne_zero _ hq.ne')
  have ha : Irrational a := hγq.intCast_mul hk
  have hmode (m r : ℕ) :
      weylExp ((k : ℝ) * cubicWeylPhase (θ : ℝ) γ δ ((q * m + r : ℕ) : ℝ)) =
        weylExp (a * (m : ℝ) ^ 2 + b r * (m : ℝ) + c r) := by
    rw [cubicWeylPhase_rational_residue hp, mul_add, weylExp_add, ← Int.cast_mul, weylExp_intCast,
      one_mul]
    congr 1
    dsimp [a, b, c]
    ring
  let z (n : ℕ) := weylExp ((k : ℝ) * cubicWeylPhase (θ : ℝ) γ δ ((n + 1 : ℕ) : ℝ))
  change Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N, z n) atTop (𝓝 0)
  apply interleaved_mean_tendsto_zero hq z (fun n => le_of_eq (weylExp_norm _))
  intro r _
  simp_rw [z, Nat.add_assoc, hmode]
  exact irrational_quadratic_weyl_mean_from_zero ha _ _

end

end MathLibrary.ClassicalNumberTheory
