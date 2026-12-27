import MathLibrary.NonarchimedeanGeometry.DiscPoints.RadialDisc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# A quadratic perturbation of the unit in the Tate algebra

The actual geometric inverse has a finite formula in each degree. The
radius-one Gauss norm and the reduction to formal power series both use
the established closed-disc algebra.
-/

open Filter MathLibrary.NonarchimedeanGeometry.Annulus
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.DiscPoints

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

private noncomputable def quadraticPolynomial (b c : K) : Polynomial K :=
  Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2

/-- The quadratic perturbation as an element of the Tate algebra. -/
noncomputable def quadraticPerturbation (b c : K) : DiscAlgebra K :=
  discPolynomial (quadraticPolynomial b c)

theorem quadratic_perturbation_coordinates (b c : K) :
    quadraticPerturbation b c = algebraMap K (DiscAlgebra K) b * discT +
      algebraMap K (DiscAlgebra K) c * discT ^ 2 := by
  simp [quadraticPerturbation, quadraticPolynomial, discT, Polynomial.C_eq_algebraMap]

omit [IsUltrametricDist K] in
private theorem quadratic_polynomial_coeff (b c : K) (n : ℕ) :
    (quadraticPolynomial b c).coeff n = (if 1 = n then b else 0) + (if 2 = n then c else 0) := by
  rw [quadraticPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have toggle : (if n = 2 then (1 : K) else 0) = (if 2 = n then 1 else 0) := by
    by_cases h : n = 2
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [toggle]
  congr 1 <;> split <;> simp_all

/-- The norm of bT + cT² is the maximum of the two coefficient norms. -/
theorem norm_quadratic_perturbation (b c : K) :
    ‖quadraticPerturbation b c‖ = max ‖b‖ ‖c‖ := by
  let f := RestrictedCoefficients.ofPolynomial (quadraticPolynomial b c)
  change ‖discOfCoefficients f‖ = _
  rw [norm_discOfCoefficients]
  apply le_antisymm
  · refine (f.norm_le_iff ((norm_nonneg b).trans (le_max_left _ _))).mpr ?_
    intro n
    change ‖RestrictedCoefficients.ofPolynomial (quadraticPolynomial b c) n‖ ≤ _
    rw [RestrictedCoefficients.ofPolynomial_apply, quadratic_polynomial_coeff]
    by_cases h₁ : 1 = n
    · subst n
      rw [if_pos rfl, if_neg (by decide : (2 : ℕ) ≠ 1), add_zero]
      exact le_max_left _ _
    · by_cases h₂ : 2 = n
      · subst n
        rw [if_neg (by decide : (1 : ℕ) ≠ 2), if_pos rfl, zero_add]
        exact le_max_right _ _
      · simp [h₁, h₂, (norm_nonneg b).trans (le_max_left _ _)]
  · apply max_le
    · have h := f.norm_apply_le_norm 1
      change ‖RestrictedCoefficients.ofPolynomial (quadraticPolynomial b c) 1‖ ≤ ‖f‖ at h
      simpa [quadratic_polynomial_coeff] using h
    · have h := f.norm_apply_le_norm 2
      change ‖RestrictedCoefficients.ofPolynomial (quadraticPolynomial b c) 2‖ ≤ ‖f‖ at h
      simpa [quadratic_polynomial_coeff] using h

private noncomputable def discFormalSeries : DiscAlgebra K →+* PowerSeries K :=
  (PowerSeries.constantCoeff (R := PowerSeries K)).comp
    ((restrictedBidisc (K := K)).val.toRingHom.comp (discSubalgebra (K := K)).val.toRingHom)

private theorem disc_formal_series_polynomial (p : Polynomial K) :
    discFormalSeries (discPolynomial p) = (p : PowerSeries K) := by
  change PowerSeries.constantCoeff (toFormalSeries
    (firstAxisCoefficients (RestrictedCoefficients.ofPolynomial p))) = _
  rw [toFormalSeries_firstAxisCoefficients, PowerSeries.constantCoeff_C,
    RestrictedCoefficients.toPowerSeries_ofPolynomial]

omit [IsUltrametricDist K] in
private theorem quadratic_polynomial_formal_factor (b c : K) :
    (quadraticPolynomial b c : PowerSeries K) =
      (PowerSeries.C b + PowerSeries.C c * PowerSeries.X) * PowerSeries.X := by
  rw [quadraticPolynomial, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_X]
  ring

private def quadraticBinomialTerm (b c : K) (m j : ℕ) : K :=
  (m.choose j : K) * b ^ (m - j) * c ^ j

/-- The explicit finite binomial sum for each coefficient of the inverse. -/
def quadraticBinomialCoefficient (b c : K) (n : ℕ) : K :=
  ∑ j ∈ Finset.range (n / 2 + 1), (n - j).choose j * b ^ (n - 2 * j) * c ^ j

omit [IsUltrametricDist K] in
private theorem quadratic_polynomial_power_coeff (b c : K) (m n : ℕ) :
    (quadraticPolynomial b c ^ m).coeff n =
      ∑ j ∈ Finset.range (m + 1), if m + j = n then quadraticBinomialTerm b c m j else 0 := by
  rw [quadraticPolynomial, add_comm, add_pow, Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : m - j + 2 * j = m + j := by omega
  have hm :
      (Polynomial.C c * Polynomial.X ^ 2) ^ j * (Polynomial.C b * Polynomial.X) ^ (m - j) *
          (m.choose j : Polynomial K) =
        Polynomial.C (quadraticBinomialTerm b c m j) * Polynomial.X ^ (m + j) := by
    calc
      _ = (Polynomial.C (c ^ j) * Polynomial.X ^ (2 * j)) *
          (Polynomial.C (b ^ (m - j)) * Polynomial.X ^ (m - j)) *
          Polynomial.C (m.choose j : K) := by simp only [mul_pow, pow_mul, map_pow, map_natCast]
      _ = (Polynomial.C (m.choose j : K) * Polynomial.C (b ^ (m - j)) *
            Polynomial.C (c ^ j)) * (Polynomial.X ^ (m - j) * Polynomial.X ^ (2 * j)) := by
        ac_rfl
      _ = _ := by rw [← map_mul, ← map_mul, ← pow_add, he, quadraticBinomialTerm]
  rw [hm, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]

omit [IsUltrametricDist K] in
private theorem quadratic_polynomial_sum_coeff (b c : K) (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1), quadraticPolynomial b c ^ m).coeff n =
      quadraticBinomialCoefficient b c n := by
  let term : ℕ → ℕ → K := fun m j =>
    if m + j = n ∧ j ≤ m then quadraticBinomialTerm b c m j else 0
  have padded (m : ℕ) (hm : m ∈ Finset.range (n + 1)) :
      (quadraticPolynomial b c ^ m).coeff n = ∑ j ∈ Finset.range (n + 1), term m j := by
    rw [quadratic_polynomial_power_coeff]
    calc
      _ = ∑ j ∈ Finset.range (m + 1), term m j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjm := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        simp only [term, hjm, and_true]
      _ = _ := Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hm))))
        (fun j _ h => by
          have hjm : ¬ j ≤ m := fun hle => h (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
          simp [term, hjm])
  rw [Polynomial.finset_sum_coeff]
  calc
    _ = ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), term m j :=
      Finset.sum_congr rfl padded
    _ = ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1), term m j :=
      Finset.sum_comm
    _ = ∑ j ∈ Finset.range (n + 1),
          if j ≤ n / 2 then (n - j).choose j * b ^ (n - 2 * j) * c ^ j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hmem : n - j ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n j))
      rw [Finset.sum_eq_single_of_mem (n - j) hmem]
      · have hle : j ≤ n - j ↔ j ≤ n / 2 := by omega
        have hexponent : n - j - j = n - 2 * j := by omega
        simp only [term, Nat.sub_add_cancel hjn, true_and, hle, quadraticBinomialTerm, hexponent]
      · intro m _ hm
        refine if_neg ?_
        intro h
        exact hm (by omega)
    _ = _ := by
      rw [← Finset.sum_filter, quadraticBinomialCoefficient]
      have filter_eq : (Finset.range (n + 1)).filter (fun j => j ≤ n / 2) =
          Finset.range (n / 2 + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [filter_eq]

private theorem quadratic_binomial_bound (b c : K) (hr : max ‖b‖ ‖c‖ ≤ 1) (n : ℕ) :
    ‖quadraticBinomialCoefficient b c n‖ ≤ (max ‖b‖ ‖c‖) ^ ((n + 1) / 2) := by
  let r : ℝ := max ‖b‖ ‖c‖
  have hr0 : 0 ≤ r := (norm_nonneg b).trans (le_max_left _ _)
  have hS : (Finset.range (n / 2 + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  unfold quadraticBinomialCoefficient
  refine (hS.norm_sum_le_sup'_norm _).trans (Finset.sup'_le hS _ ?_)
  intro j hj
  have hdepth : j ≤ n / 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsum : n - 2 * j + j = n - j := by omega
  have hceil : (n + 1) / 2 ≤ n - j := by omega
  have hbinom := IsUltrametricDist.norm_natCast_le_one K ((n - j).choose j)
  have hb := pow_le_pow_left₀ (norm_nonneg b) (le_max_left ‖b‖ ‖c‖) (n - 2 * j)
  have hc := pow_le_pow_left₀ (norm_nonneg c) (le_max_right ‖b‖ ‖c‖) j
  calc
    _ = ‖((n - j).choose j : K)‖ * ‖b‖ ^ (n - 2 * j) * ‖c‖ ^ j := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
    _ ≤ 1 * r ^ (n - 2 * j) * r ^ j :=
      mul_le_mul (mul_le_mul hbinom hb (pow_nonneg (norm_nonneg b) _) zero_le_one)
        hc (pow_nonneg (norm_nonneg c) _) (mul_nonneg zero_le_one (pow_nonneg hr0 _))
    _ = r ^ (n - j) := by rw [one_mul, ← pow_add, hsum]
    _ ≤ _ := pow_le_pow_of_le_one hr0 hr hceil

private theorem quadratic_binomial_tendsto (b c : K) (hr : max ‖b‖ ‖c‖ < 1) :
    Tendsto (quadraticBinomialCoefficient b c) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hr0 : 0 ≤ max ‖b‖ ‖c‖ := (norm_nonneg b).trans (le_max_left _ _)
  have hceil : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    exact eventually_atTop.mpr ⟨2 * N, fun n hn => by omega⟩
  exact squeeze_zero (fun _ => norm_nonneg _) (quadratic_binomial_bound b c hr.le)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).comp hceil)

private theorem disc_formal_series_of_coefficients (g : RestrictedCoefficients K) :
    discFormalSeries (discOfCoefficients g) = g.toPowerSeries := by
  change PowerSeries.constantCoeff (toFormalSeries (firstAxisCoefficients g)) = _
  rw [toFormalSeries_firstAxisCoefficients, PowerSeries.constantCoeff_C]

private theorem disc_formal_series_injective :
    Function.Injective (discFormalSeries : DiscAlgebra K → PowerSeries K) := by
  intro x y hxy
  obtain ⟨f, rfl⟩ := discOfCoefficients_surjective x
  obtain ⟨g, rfl⟩ := discOfCoefficients_surjective y
  rw [disc_formal_series_of_coefficients, disc_formal_series_of_coefficients] at hxy
  exact congrArg discOfCoefficients (RestrictedCoefficients.toPowerSeries_injective hxy)

omit [IsUltrametricDist K] in
private theorem quadratic_formal_tail_zero (b c : K) (g : PowerSeries K) {n m : ℕ}
    (hnm : n < m) :
    PowerSeries.coeff n ((quadraticPolynomial b c : PowerSeries K) ^ m * g) = 0 := by
  rw [quadratic_polynomial_formal_factor, mul_pow, mul_right_comm, PowerSeries.coeff_mul_X_pow',
    if_neg (not_le_of_gt hnm)]

omit [IsUltrametricDist K] in
private theorem quadratic_formal_sum_coeff (b c : K) {n k : ℕ} (hnk : n < k) :
    PowerSeries.coeff n (∑ m ∈ Finset.range k, (quadraticPolynomial b c : PowerSeries K) ^ m) =
      quadraticBinomialCoefficient b c n := by
  have hsubset : Finset.range (n + 1) ⊆ Finset.range k :=
    Finset.range_mono (Nat.succ_le_of_lt hnk)
  have hpad :
      (∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n
        ((quadraticPolynomial b c : PowerSeries K) ^ m)) =
      ∑ m ∈ Finset.range k, PowerSeries.coeff n ((quadraticPolynomial b c : PowerSeries K) ^ m) := by
    apply Finset.sum_subset hsubset
    intro m _ h
    have hnm : n < m := by
      have hm : ¬ m < n + 1 := fun hi => h (Finset.mem_range.mpr hi)
      omega
    simpa only [mul_one] using quadratic_formal_tail_zero b c 1 hnm
  rw [← quadratic_polynomial_sum_coeff b c n, map_sum, ← hpad, Polynomial.finset_sum_coeff]
  simp only [← Polynomial.coe_pow, Polynomial.coeff_coe]

omit [IsUltrametricDist K] in
private theorem quadratic_formal_inverse (b c : K) :
    (1 - (quadraticPolynomial b c : PowerSeries K)) *
      PowerSeries.mk (quadraticBinomialCoefficient b c) = 1 := by
  apply PowerSeries.ext
  intro n
  let P : PowerSeries K := (quadraticPolynomial b c : PowerSeries K)
  have hreplace :
      PowerSeries.coeff n ((1 - P) * PowerSeries.mk (quadraticBinomialCoefficient b c)) =
        PowerSeries.coeff n ((1 - P) * ∑ m ∈ Finset.range (n + 1), P ^ m) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hi₂ : i.2 < n + 1 := by
      have hsum := Finset.mem_antidiagonal.mp hi
      omega
    rw [PowerSeries.coeff_mk, quadratic_formal_sum_coeff b c hi₂]
  change PowerSeries.coeff n ((1 - P) * PowerSeries.mk (quadraticBinomialCoefficient b c)) = _
  rw [hreplace, mul_neg_geom_sum, map_sub]
  have hzero : PowerSeries.coeff n (P ^ (n + 1)) = 0 := by
    simpa only [P, mul_one] using quadratic_formal_tail_zero b c 1 (Nat.lt_succ_self n)
  rw [hzero, sub_zero]

/-- The restricted series produced by the finite coefficients of the geometric inverse. -/
noncomputable def quadraticInverse (b c : K) (hr : max ‖b‖ ‖c‖ < 1) : DiscAlgebra K :=
  discOfCoefficients
    (RestrictedCoefficients.ofPowerSeries (PowerSeries.mk (quadraticBinomialCoefficient b c))
      (by simpa only [PowerSeries.coeff_mk] using quadratic_binomial_tendsto b c hr))

/--
Math Workspace anchor: #h-a3185eb10ec701c1

The restricted series is the actual inverse of the quadratic perturbation.
-/
theorem quadratic_inverse_mul (b c : K) (hr : max ‖b‖ ‖c‖ < 1) :
    (1 - quadraticPerturbation b c) * quadraticInverse b c hr = 1 := by
  apply disc_formal_series_injective
  rw [map_mul, map_sub, map_one, quadraticPerturbation, disc_formal_series_polynomial, quadraticInverse,
    disc_formal_series_of_coefficients, RestrictedCoefficients.toPowerSeries_ofPowerSeries]
  exact quadratic_formal_inverse b c

/--
Math Workspace anchor: #h-a3185eb10ec701c1

The coefficient in every degree agrees with the explicit finite binomial sum.
-/
theorem quadratic_inverse_coeff (b c : K) (hr : max ‖b‖ ‖c‖ < 1) (n : ℕ) :
    disc_coefficients (quadraticInverse b c hr) n = quadraticBinomialCoefficient b c n := by
  simp only [quadraticInverse, disc_coefficients_of_coefficients,
    RestrictedCoefficients.ofPowerSeries_apply, PowerSeries.coeff_mk]

theorem quadratic_inverse_constantCoeff (b c : K) (hr : max ‖b‖ ‖c‖ < 1) :
    disc_coefficients (quadraticInverse b c hr) 0 = 1 := by
  rw [quadratic_inverse_coeff]
  simp [quadraticBinomialCoefficient]

/--
Math Workspace anchor: #h-a3185eb10ec701c1

The coefficient bound uses ⌈n / 2⌉ = (n + 1) / 2 on natural numbers,
including at radius zero.
-/
theorem quadratic_inverse_coeff_bound (b c : K) (hr : max ‖b‖ ‖c‖ < 1) (n : ℕ) :
    ‖disc_coefficients (quadraticInverse b c hr) n‖ ≤ (max ‖b‖ ‖c‖) ^ ((n + 1) / 2) := by
  rw [quadratic_inverse_coeff]
  exact quadratic_binomial_bound b c hr.le n

theorem quadratic_inverse_zero_radius_positive_coeff (b c : K) (hzero : max ‖b‖ ‖c‖ = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    disc_coefficients (quadraticInverse b c (hzero.trans_lt zero_lt_one)) n = 0 := by
  have bound := quadratic_inverse_coeff_bound b c (hzero.trans_lt zero_lt_one) n
  have hpower : (max ‖b‖ ‖c‖) ^ ((n + 1) / 2) = 0 := by
    rw [hzero, zero_pow (show (n + 1) / 2 ≠ 0 by omega)]
  exact norm_eq_zero.mp (le_antisymm (bound.trans_eq hpower) (norm_nonneg _))

/--
Math Workspace anchor: #h-a3185eb10ec701c1

The radius-one Gauss norm of the inverse is exactly one.
-/
theorem norm_quadratic_inverse (b c : K) (hr : max ‖b‖ ‖c‖ < 1) :
    ‖quadraticInverse b c hr‖ = 1 := by
  let g := disc_coefficients (quadraticInverse b c hr)
  have hnorm : ‖g‖ = ‖quadraticInverse b c hr‖ := by
    simp only [g, quadraticInverse, disc_coefficients_of_coefficients, norm_discOfCoefficients]
  rw [← hnorm]
  apply le_antisymm ((g.norm_le_iff zero_le_one).mpr ?_) ?_
  · intro n
    exact (quadratic_inverse_coeff_bound b c hr n).trans
      (pow_le_one₀ ((norm_nonneg b).trans (le_max_left _ _)) hr.le)
  · have lower := g.norm_apply_le_norm 0
    change ‖disc_coefficients (quadraticInverse b c hr) 0‖ ≤ ‖g‖ at lower
    rw [quadratic_inverse_constantCoeff, norm_one] at lower
    exact lower


theorem quadratic_polynomial_isUnit (b c : K) (hr : max ‖b‖ ‖c‖ < 1) :
    IsUnit (1 - algebraMap K (DiscAlgebra K) b * discT -
      algebraMap K (DiscAlgebra K) c * discT ^ 2) := by
  rw [← sub_add_eq_sub_sub, ← quadratic_perturbation_coordinates]
  exact isUnit_iff_exists_inv.mpr ⟨_, quadratic_inverse_mul b c hr⟩

theorem quadratic_inverse_zero_radius (b c : K) (hzero : max ‖b‖ ‖c‖ = 0) :
    quadraticInverse b c (hzero.trans_lt zero_lt_one) = 1 := by
  have hb : b = 0 := norm_eq_zero.mp
    (le_antisymm ((le_max_left ‖b‖ ‖c‖).trans_eq hzero) (norm_nonneg b))
  have hc : c = 0 := norm_eq_zero.mp
    (le_antisymm ((le_max_right ‖b‖ ‖c‖).trans_eq hzero) (norm_nonneg c))
  have hp : quadraticPerturbation b c = 0 := by
    rw [quadratic_perturbation_coordinates, hb, hc]
    simp
  have hinv := quadratic_inverse_mul b c (hzero.trans_lt zero_lt_one)
  rwa [hp, sub_zero, one_mul] at hinv

/-- The geometric partial sums converge to the constructed inverse in the Gauss norm. -/
theorem quadratic_inverse_geometric_convergence (b c : K) (hr : max ‖b‖ ‖c‖ < 1) :
    Tendsto (fun N : ℕ => ‖(∑ m ∈ Finset.range N, quadraticPerturbation b c ^ m) -
      quadraticInverse b c hr‖) atTop (𝓝 0) := by
  let h := quadraticPerturbation b c
  let g := quadraticInverse b c hr
  have small : ‖h‖ < 1 := (norm_quadratic_perturbation b c).trans_lt hr
  have hinv : (1 - h) * g = 1 := quadratic_inverse_mul b c hr
  refine squeeze_zero (g := fun N : ℕ => ‖h‖ ^ N) (fun _ => norm_nonneg _) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) small)
  intro N
  have step := congrArg (fun x : DiscAlgebra K => x * g) (geom_sum_mul_neg h N)
  change ((∑ m ∈ Finset.range N, h ^ m) * (1 - h)) * g = (1 - h ^ N) * g at step
  rw [mul_assoc, hinv, mul_one, sub_mul, one_mul] at step
  change ‖(∑ m ∈ Finset.range N, h ^ m) - g‖ ≤ ‖h‖ ^ N
  rw [step, sub_sub_cancel_left, norm_neg]
  calc
    ‖h ^ N * g‖ ≤ ‖h ^ N‖ * ‖g‖ := norm_mul_le _ _
    _ = ‖h ^ N‖ := by rw [show ‖g‖ = 1 from norm_quadratic_inverse b c hr, mul_one]
    _ ≤ ‖h‖ ^ N := norm_pow_le _ _

end MathLibrary.NonarchimedeanGeometry.DiscPoints
