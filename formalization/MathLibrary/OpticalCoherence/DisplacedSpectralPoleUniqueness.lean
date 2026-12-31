import MathLibrary.OpticalCoherence.DisplacedSpectrumLogDerivative
import Mathlib.Algebra.Polynomial.Roots

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Polynomial
open scoped ProbabilityTheory Topology BigOperators

noncomputable section
namespace MathLibrary.OpticalCoherence

private def poleDenominator (x : ℝ) : ℝ[X] := 1 - X * C x

private theorem poleDenominator_eval (x t : ℝ) : (poleDenominator x).eval t = 1 - t * x := by
  simp only [poleDenominator, eval_sub, eval_one, eval_mul, eval_X, eval_C]

private def clearedPolePolynomial (S : Finset ℝ) (n : ℕ) (a : ℝ → ℝ[X]) (c : ℝ) : ℝ[X] :=
  C c * (∏ x ∈ S, poleDenominator x ^ n) +
    ∑ x ∈ S, a x * ∏ y ∈ S.erase x, poleDenominator y ^ n

private theorem pole_denominators_near_zero (S : Finset ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ S, (poleDenominator x).eval t ≠ 0 := by
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, ∀ x : S, 0 < 1 - t * (x : ℝ) := by
    rw [eventually_all]
    intro x
    have hCont : Continuous (fun t : ℝ => 1 - t * (x : ℝ)) := by fun_prop
    exact (isOpen_lt continuous_const hCont).eventually_mem (by norm_num : 0 ∈ {t : ℝ | 0 < 1 - t * (x : ℝ)})
  filter_upwards [hNear] with t ht x hx
  rw [poleDenominator_eval]
  exact (ht ⟨x, hx⟩).ne'

private theorem clearedPolePolynomial_eval (S : Finset ℝ) (n : ℕ) (a : ℝ → ℝ[X]) (c t : ℝ)
    (hD : ∀ x ∈ S, (poleDenominator x).eval t ≠ 0) :
    (clearedPolePolynomial S n a c).eval t =
      (c + ∑ x ∈ S, (a x).eval t / (poleDenominator x).eval t ^ n) *
        ∏ x ∈ S, (poleDenominator x).eval t ^ n := by
  simp only [clearedPolePolynomial, eval_add, eval_mul, eval_C, eval_prod, eval_pow,
    eval_finset_sum, add_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.prod_erase_mul S (fun y => (poleDenominator y).eval t ^ n) hx]
  field_simp [pow_ne_zero n (hD x hx)]

private theorem clearedPolePolynomial_zero (S : Finset ℝ) (n : ℕ) (a : ℝ → ℝ[X]) (c : ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, c + ∑ x ∈ S, (a x).eval t / (poleDenominator x).eval t ^ n = 0) :
    clearedPolePolynomial S n a c = 0 := by
  have hRoots : {t : ℝ | IsRoot (clearedPolePolynomial S n a c) t} ∈ 𝓝 0 := by
    filter_upwards [pole_denominators_near_zero S, h] with t hD ht
    change (clearedPolePolynomial S n a c).eval t = 0
    rw [clearedPolePolynomial_eval S n a c t hD, ht, zero_mul]
  exact Polynomial.eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds 0 hRoots)

private theorem poleNumerator_root (S : Finset ℝ) (n : ℕ) (a : ℝ → ℝ[X]) (c : ℝ)
    (hn : 0 < n) (hP : clearedPolePolynomial S n a c = 0) {x : ℝ} (hx : x ∈ S) (hx₀ : x ≠ 0) :
    (a x).eval x⁻¹ = 0 := by
  let D (y : ℝ) := (poleDenominator y).eval x⁻¹ ^ n
  have hRoot : D x = 0 := by
    unfold D
    rw [poleDenominator_eval, inv_mul_cancel₀ hx₀, sub_self, zero_pow hn.ne']
  have hOther (y : ℝ) (hy : y ∈ S.erase x) : D y ≠ 0 := by
    unfold D
    rw [poleDenominator_eval]
    apply pow_ne_zero
    intro h
    have hyx := (Finset.mem_erase.mp hy).1
    apply hyx
    field_simp [hx₀] at h
    linarith
  have hP₀ := congrArg (eval x⁻¹) hP
  simp only [clearedPolePolynomial, eval_add, eval_mul, eval_C, eval_prod, eval_pow, eval_finset_sum, eval_zero] at hP₀
  change c * (∏ y ∈ S, D y) + (∑ z ∈ S, (a z).eval x⁻¹ * ∏ y ∈ S.erase z, D y) = 0 at hP₀
  rw [Finset.prod_eq_zero hx hRoot, mul_zero, zero_add] at hP₀
  rw [Finset.sum_eq_single x] at hP₀
  · exact (mul_eq_zero.mp hP₀).resolve_right (Finset.prod_ne_zero_iff.mpr hOther)
  · intro y _ hy
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hy, hx⟩) hRoot, mul_zero]
  · exact fun h => (h hx).elim

/-- A finite rational expression of the form used by the optical log
derivative has unique constant, simple-pole and double-pole coefficients. -/
theorem displaced_rational_pole_coefficients_unique (S : Finset ℝ) (hS : ∀ x ∈ S, 0 < x)
    (a b : ℝ → ℝ) (c : ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, c + ∑ x ∈ S, (a x / (1 - t * x) + b x / (1 - t * x) ^ 2) = 0) :
    c = 0 ∧ ∀ x ∈ S, a x = 0 ∧ b x = 0 := by
  let numerator (x : ℝ) : ℝ[X] := C (a x) * poleDenominator x + C (b x)
  have hDouble : clearedPolePolynomial S 2 numerator c = 0 := by
    apply clearedPolePolynomial_zero
    filter_upwards [pole_denominators_near_zero S, h] with t hD ht
    have hEq (x : ℝ) (hx : x ∈ S) : (numerator x).eval t / (poleDenominator x).eval t ^ 2 =
        a x / (1 - t * x) + b x / (1 - t * x) ^ 2 := by
      have hDen : 1 - t * x ≠ 0 := by simpa only [poleDenominator_eval] using hD x hx
      simp only [numerator, eval_add, eval_mul, eval_C, poleDenominator_eval]
      field_simp [hDen]
    rwa [Finset.sum_congr rfl hEq]
  have hB (x : ℝ) (hx : x ∈ S) : b x = 0 := by
    have hNZ := (hS x hx).ne'
    have hRoot := poleNumerator_root S 2 numerator c (by decide) hDouble hx hNZ
    simpa only [numerator, eval_add, eval_mul, eval_C, poleDenominator_eval, inv_mul_cancel₀ hNZ,
      sub_self, mul_zero, zero_add] using hRoot
  have hSimple : clearedPolePolynomial S 1 (fun x => C (a x)) c = 0 := by
    apply clearedPolePolynomial_zero
    filter_upwards [h] with t ht
    have hEq (x : ℝ) (hx : x ∈ S) : (C (a x)).eval t / (poleDenominator x).eval t ^ 1 =
        a x / (1 - t * x) + b x / (1 - t * x) ^ 2 := by
      simp only [eval_C, poleDenominator_eval, pow_one, hB x hx, zero_div, add_zero]
    rwa [Finset.sum_congr rfl hEq]
  have hA (x : ℝ) (hx : x ∈ S) : a x = 0 := by
    simpa only [eval_C] using poleNumerator_root S 1 (fun x => C (a x)) c (by decide) hSimple hx (hS x hx).ne'
  have hSum : (∑ x ∈ S, (a x / (1 - 0 * x) + b x / (1 - 0 * x) ^ 2)) = 0 := by
    exact Finset.sum_eq_zero fun x hx => by rw [hA x hx, hB x hx, zero_div, zero_div, add_zero]
  have h0 := h.self_of_nhds
  change c + (∑ x ∈ S, (a x / (1 - 0 * x) + b x / (1 - 0 * x) ^ 2)) = 0 at h0
  rw [hSum, add_zero] at h0
  exact ⟨h0, fun x hx => ⟨hA x hx, hB x hx⟩⟩

def displacedRationalSlope (S : Finset ℝ) (a b : ℝ → ℝ) (c t : ℝ) : ℝ :=
  c + ∑ x ∈ S, (a x / (1 - t * x) + b x / (1 - t * x) ^ 2)

private theorem pole_sum_extend {S U : Finset ℝ} (hSU : S ⊆ U) (f : ℝ → ℝ) :
    (∑ x ∈ S, f x) = ∑ x ∈ U, if x ∈ S then f x else 0 := by
  classical
  rw [← Finset.sum_filter]
  have h : U.filter (fun x => x ∈ S) = S := by
    ext x
    exact ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx => Finset.mem_filter.mpr ⟨hSU hx, hx⟩⟩
  rw [h]

theorem displaced_rational_pole_models_identify (S T : Finset ℝ) (hS : ∀ x ∈ S, 0 < x) (hT : ∀ x ∈ T, 0 < x)
    (a b a' b' : ℝ → ℝ) (c c' : ℝ) (ha : ∀ x ∈ S, 0 < a x) (ha' : ∀ x ∈ T, 0 < a' x)
    (hEq : displacedRationalSlope S a b c =ᶠ[𝓝 0] displacedRationalSlope T a' b' c') :
    S = T ∧ c = c' ∧ ∀ x ∈ S, a x = a' x ∧ b x = b' x := by
  classical
  let U := S ∪ T
  let A (x : ℝ) := (if x ∈ S then a x else 0) - (if x ∈ T then a' x else 0)
  let B (x : ℝ) := (if x ∈ S then b x else 0) - (if x ∈ T then b' x else 0)
  have hU (x : ℝ) (hx : x ∈ U) : 0 < x := (Finset.mem_union.mp hx).elim (hS x) (hT x)
  have hZero : ∀ᶠ t : ℝ in 𝓝 0, c - c' + ∑ x ∈ U, (A x / (1 - t * x) + B x / (1 - t * x) ^ 2) = 0 := by
    filter_upwards [hEq] with t ht
    change displacedRationalSlope S a b c t = displacedRationalSlope T a' b' c' t at ht
    unfold displacedRationalSlope at ht
    have hTerm (x : ℝ) : A x / (1 - t * x) + B x / (1 - t * x) ^ 2 =
        (if x ∈ S then a x / (1 - t * x) + b x / (1 - t * x) ^ 2 else 0) -
          (if x ∈ T then a' x / (1 - t * x) + b' x / (1 - t * x) ^ 2 else 0) := by
      by_cases hx : x ∈ S <;> by_cases hy : x ∈ T <;> simp [A, B, hx, hy, sub_div] <;> ring
    simp_rw [hTerm, Finset.sum_sub_distrib]
    rw [← pole_sum_extend (Finset.subset_union_left : S ⊆ U), ← pole_sum_extend (Finset.subset_union_right : T ⊆ U)]
    linarith
  obtain ⟨hConst, hCoeff⟩ := displaced_rational_pole_coefficients_unique U hU A B (c - c') hZero
  have hST : S ⊆ T := by
    intro x hx
    by_contra hy
    have hA := (hCoeff x (Finset.mem_union_left _ hx)).1
    exact (ha x hx).ne' (by simpa [A, hx, hy] using hA)
  have hTS : T ⊆ S := by
    intro x hx
    by_contra hy
    have hA := (hCoeff x (Finset.mem_union_right _ hx)).1
    exact (ha' x hx).ne' (by simpa [A, hx, hy] using hA)
  refine ⟨Finset.Subset.antisymm hST hTS, sub_eq_zero.mp hConst, ?_⟩
  intro x hx
  obtain ⟨hA, hB⟩ := hCoeff x (Finset.mem_union_left _ hx)
  exact ⟨sub_eq_zero.mp (by simpa only [A, hx, hST hx, if_true] using hA),
    sub_eq_zero.mp (by simpa only [B, hx, hST hx, if_true] using hB)⟩

theorem positive_displaced_spectrum_value {ι : Type*} [Fintype ι] (lam : ι → ℝ) {x : ℝ}
    (hx : x ∈ positiveDisplacedSpectrum lam) : 0 < x ∧ 0 < displacedSpectralMultiplicity lam x := by
  classical
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨(Finset.mem_filter.mp hi).2, Finset.card_pos.mpr ⟨i, ?_⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

private def sampleDisplacedSlope (t : ℝ) : ℝ := 5 + 2 / (1 - 2 * t) + 3 / (1 - 2 * t) ^ 2 + 3 / (1 - t)

private theorem sampleDisplacedSlope_deriv_zero : deriv sampleDisplacedSlope 0 = 19 := by
  have hD₂ : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) 0 := by
    simpa using (hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul 2)
  have hD₁ : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
    simpa using (hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)
  have hOne := (hasDerivAt_const 0 (2 : ℝ)).div hD₂ (by norm_num)
  have hTwo := (hasDerivAt_const 0 (3 : ℝ)).div (hD₂.fun_pow 2) (by norm_num)
  have hThree := (hasDerivAt_const 0 (3 : ℝ)).div hD₁ (by norm_num)
  convert ((((hasDerivAt_const 0 (5 : ℝ)).add hOne).add hTwo).add hThree).deriv using 1
  norm_num

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Math Workspace anchor: h-4766aa80db79b3f6.
Math Workspace anchor: h-b633c426af314cde.
Exercise 16.1: the observed rational function fixes the spectral blocks and
the first two actual exposure moments. -/
theorem displaced_exposure_poles_exercise {ι : Type*} [Fintype ι]
    (basis : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (basis i) = (lam i : ℂ) • basis i) (m : H)
    (hObs : deriv (cgf (fun ω => ‖m + A ω‖ ^ 2) μ) =ᶠ[𝓝 0]
      fun t => 5 + 2 / (1 - 2 * t) + 3 / (1 - 2 * t) ^ 2 + 3 / (1 - t)) :
    let r (i : ι) := ‖inner ℂ (basis i) m‖ ^ 2
    let Q := fun ω => ‖m + A ω‖ ^ 2
    positiveDisplacedSpectrum lam = ({1, 2} : Finset ℝ) ∧
    displacedSpectralMultiplicity lam 2 = 1 ∧ displacedSpectralEnergy lam r 2 = 3 ∧
    displacedSpectralMultiplicity lam 1 = 3 ∧ displacedSpectralEnergy lam r 1 = 0 ∧
    displacedSpectralEnergy lam r 0 = 5 ∧ (∫ ω, Q ω ∂μ) = 13 ∧ Var[Q; μ] = 19 := by
  classical
  let r (i : ι) := ‖inner ℂ (basis i) m‖ ^ 2
  let Q := fun ω => ‖m + A ω‖ ^ 2
  let S : Finset ℝ := {1, 2}
  let a' (x : ℝ) : ℝ := if x = 2 then 2 else 3
  let b' (x : ℝ) : ℝ := if x = 2 then 3 else 0
  have hSample (t : ℝ) : displacedRationalSlope S a' b' 5 t = sampleDisplacedSlope t := by
    norm_num [S, a', b', displacedRationalSlope, sampleDisplacedSlope, Finset.sum_pair, mul_comm,
      add_assoc, add_comm, add_left_comm]
  have hPred : deriv (cgf Q μ) =ᶠ[𝓝 0] displacedRationalSlope (positiveDisplacedSpectrum lam)
      (fun x => (displacedSpectralMultiplicity lam x : ℝ) * x) (displacedSpectralEnergy lam r)
      (displacedSpectralEnergy lam r 0) := displaced_exposure_log_derivative_source basis hA lam he m
  have hEqual : displacedRationalSlope (positiveDisplacedSpectrum lam)
      (fun x => (displacedSpectralMultiplicity lam x : ℝ) * x) (displacedSpectralEnergy lam r)
      (displacedSpectralEnergy lam r 0) =ᶠ[𝓝 0] displacedRationalSlope S a' b' 5 :=
    hPred.symm.trans (hObs.trans (Eventually.of_forall fun t => (hSample t).symm))
  have hS (x : ℝ) (hx : x ∈ S) : 0 < x := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num
  have ha' (x : ℝ) (_ : x ∈ S) : 0 < a' x := by unfold a'; split_ifs <;> norm_num
  obtain ⟨hSet, hR₀, hCoeffs⟩ := displaced_rational_pole_models_identify _ S
    (fun _ hx => (positive_displaced_spectrum_value lam hx).1) hS _ _ a' b' _ 5
    (fun x hx => mul_pos (by exact_mod_cast (positive_displaced_spectrum_value lam hx).2)
      (positive_displaced_spectrum_value lam hx).1) ha' hEqual
  obtain ⟨hA₂, hR₂⟩ := hCoeffs 2 (hSet.symm ▸ (by simp [S] : (2 : ℝ) ∈ S))
  obtain ⟨hA₁, hR₁⟩ := hCoeffs 1 (hSet.symm ▸ (by simp [S] : (1 : ℝ) ∈ S))
  have hD₂ : displacedSpectralMultiplicity lam 2 = 1 := by simpa [a'] using hA₂
  have hD₁ : displacedSpectralMultiplicity lam 1 = 3 := by
    have h : (displacedSpectralMultiplicity lam 1 : ℝ) = 3 := by simpa [a'] using hA₁
    exact_mod_cast h
  norm_num [b'] at hR₂ hR₁
  have hInt : 0 ∈ interior (integrableExpSet Q μ) := displaced_gaussian_exposure_integrableExpSet basis hA lam he m
  have hMean : (∫ ω, Q ω ∂μ) = 13 := by
    have hObs₀ : deriv (cgf Q μ) 0 = sampleDisplacedSlope 0 := hObs.self_of_nhds
    rw [deriv_cgf_zero hInt, probReal_univ, div_one] at hObs₀
    norm_num [sampleDisplacedSlope] at hObs₀
    exact hObs₀
  have hVar : iteratedDeriv 2 (cgf Q μ) 0 = Var[Q; μ] := by
    rw [iteratedDeriv_two_cgf_eq_integral hInt, deriv_cgf_zero hInt, probReal_univ, div_one,
      variance_eq_integral (aemeasurable_of_mem_interior_integrableExpSet hInt)]
    simp
  have hDeriv : deriv (deriv (cgf Q μ)) 0 = deriv sampleDisplacedSlope 0 := hObs.deriv_eq
  refine ⟨hSet, hD₂, hR₂, hD₁, hR₁, hR₀, hMean, ?_⟩
  rw [← hVar, show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, hDeriv, sampleDisplacedSlope_deriv_zero]

end MathLibrary.OpticalCoherence
