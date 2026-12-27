import MathLibrary.Analysis.GevreyFourier.TwoPiFourierPartialSum
import MathLibrary.Analysis.GevreyFourier.IntegerStretchedExponentialMoments
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

namespace MathLibrary.Analysis

open AddCircle Filter MeasureTheory Set
open scoped InnerProductSpace

local notation "τ" => (2 * Real.pi)
local notation "C₂π" => (fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi))
local instance : Fact (0 < τ) := ⟨by positivity⟩

private noncomputable def cosineWeight (s r : ℝ) : ℝ := Real.exp (-(r ^ (1 / s)))

/-- The real cosine series with stretched-exponential weights and no constant term. -/
noncomputable def gevreyCosineSeries (s t : ℝ) : ℝ :=
  ∑' n : ℕ, cosineWeight s ((n : ℝ) + 1) * Real.cos (((n : ℝ) + 1) * t)

/-- The predicted real Fourier coefficient of the cosine series at an integer frequency. -/
noncomputable def gevreyCosineCoeff (s : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 0 else cosineWeight s |(k : ℝ)| / 2

private theorem summable_cosineWeight {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ => cosineWeight s ((n : ℝ) + 1)) := by
  have hInt := summable_int_stretched_exp (b := 1) (p := 1 / s) zero_lt_one (one_div_pos.mpr hs)
  have hInj : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) := by
    intro a b h
    exact Nat.succ.inj (Int.ofNat.inj h)
  have hRewrite : (fun n : ℕ => cosineWeight s ((n : ℝ) + 1)) =
      (fun k : ℤ => Real.exp (-1 * |(k : ℝ)| ^ (1 / s))) ∘
        (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) := by
    funext n
    simp [cosineWeight, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  rw [hRewrite]
  exact hInt.comp_injective hInj

private noncomputable def cosineMode (s : ℝ) (n : ℕ) : C(AddCircle τ, ℂ) :=
  ((cosineWeight s ((n : ℝ) + 1) / 2 : ℝ) : ℂ) •
    (fourier (((n + 1 : ℕ) : ℤ)) + fourier (-((n + 1 : ℕ) : ℤ)))

private theorem cosineMode_norm_le (s : ℝ) (n : ℕ) :
    ‖cosineMode s n‖ ≤ cosineWeight s ((n : ℝ) + 1) := by
  have hPos : 0 ≤ cosineWeight s ((n : ℝ) + 1) / 2 := by dsimp [cosineWeight]; positivity
  rw [cosineMode, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hPos]
  calc
    _ ≤ (cosineWeight s ((n : ℝ) + 1) / 2) *
        (‖@fourier τ (((n + 1 : ℕ) : ℤ))‖ + ‖@fourier τ (-((n + 1 : ℕ) : ℤ))‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le ..) hPos
    _ = _ := by rw [fourier_norm, fourier_norm]; ring

private theorem cosineMode_summable {s : ℝ} (hs : 0 < s) : Summable (cosineMode s) :=
  (summable_cosineWeight hs).of_norm_bounded (cosineMode_norm_le s)

private noncomputable def circleCosineSeries (s : ℝ) : C(AddCircle τ, ℂ) := ∑' n, cosineMode s n

private theorem fourier_eval_two_pi (k : ℤ) (t : ℝ) :
    fourier k (t : AddCircle τ) = Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']

private theorem cosineMode_coe_eval (s : ℝ) (n : ℕ) (t : ℝ) :
    cosineMode s n (t : AddCircle τ) =
      ((cosineWeight s ((n : ℝ) + 1) * Real.cos (((n : ℝ) + 1) * t) : ℝ) : ℂ) := by
  have hPos : Complex.I * ((((n + 1 : ℕ) : ℤ) : ℂ)) * (t : ℂ) =
      (((n : ℝ) + 1) * t : ℝ) * Complex.I := by push_cast; ring
  have hNeg : Complex.I * ((-((n + 1 : ℕ) : ℤ)) : ℂ) * (t : ℂ) =
      -((((n : ℝ) + 1) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp only [cosineMode, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul,
    fourier_eval_two_pi, Int.cast_neg, hPos, hNeg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private theorem circleCosineSeries_eval {s : ℝ} (hs : 0 < s) (t : ℝ) :
    circleCosineSeries s (t : AddCircle τ) = (gevreyCosineSeries s t : ℂ) := by
  let ev : C(AddCircle τ, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (t : AddCircle τ)
  change ev (∑' n : ℕ, cosineMode s n) = _
  rw [ev.map_tsum (cosineMode_summable hs), gevreyCosineSeries, Complex.ofReal_tsum]
  exact tsum_congr (fun n => cosineMode_coe_eval s n t)

/-- The complexification of the real series is continuous and `2π`-periodic. -/
theorem gevreyCosineSeries_continuous_periodic {s : ℝ} (hs : 0 < s) :
    Continuous (fun t : ℝ => (gevreyCosineSeries s t : ℂ)) ∧
      Function.Periodic (fun t : ℝ => (gevreyCosineSeries s t : ℂ)) τ := by
  have hFunction : (fun t : ℝ => (gevreyCosineSeries s t : ℂ)) =
      fun t : ℝ => circleCosineSeries s (t : AddCircle τ) :=
    funext (fun t => (circleCosineSeries_eval hs t).symm)
  rw [hFunction]
  refine ⟨(circleCosineSeries s).continuous.comp
    (continuous_quotient_mk' : Continuous fun t : ℝ => (t : AddCircle τ)), fun t => ?_⟩
  change circleCosineSeries s ((t + τ : ℝ) : AddCircle τ) = circleCosineSeries s (t : AddCircle τ)
  rw [AddCircle.coe_add_period]

private theorem circleCosineSeries_fourierCoeff {s : ℝ} (hs : 0 < s) (k : ℤ) :
    fourierCoeff (circleCosineSeries s) k = (gevreyCosineCoeff s k : ℂ) := by
  let J : C(AddCircle τ, ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ ((fourierBasis (T := τ)) k)).comp (ContinuousMap.toLp 2 haarAddCircle ℂ)
  have hJ (f : C(AddCircle τ, ℂ)) : J f = fourierCoeff f k := by
    change (innerSL ℂ (fourierBasis k)) (ContinuousMap.toLp 2 haarAddCircle ℂ f) = _
    rw [innerSL_apply_apply, ← HilbertBasis.repr_apply_apply, fourierBasis_repr, fourierCoeff_toLp]
  have hJmode (n : ℕ) : J (cosineMode s n) =
      if k.natAbs = n + 1 then ((cosineWeight s ((n : ℝ) + 1) / 2 : ℝ) : ℂ) else 0 := by
    have hIndex : k.natAbs = n + 1 ↔ k = ((n + 1 : ℕ) : ℤ) ∨ k = -((n + 1 : ℕ) : ℤ) := by
      simpa only [Int.natAbs_natCast] using
        (Int.natAbs_eq_natAbs_iff (a := k) (b := ((n + 1 : ℕ) : ℤ)))
    have hNotBoth : ((n + 1 : ℕ) : ℤ) ≠ -((n + 1 : ℕ) : ℤ) := by omega
    rw [cosineMode, map_smul, map_add, hJ, hJ, fourierCoeff_fourier, fourierCoeff_fourier]
    simp only [hIndex, Pi.single_apply]
    by_cases hPos : k = ((n + 1 : ℕ) : ℤ)
    · have hNeg : k ≠ -((n + 1 : ℕ) : ℤ) := hPos ▸ hNotBoth
      rw [if_pos hPos, if_neg hNeg, if_pos (Or.inl hPos), add_zero, smul_eq_mul, mul_one]
    · by_cases hNeg : k = -((n + 1 : ℕ) : ℤ)
      · rw [if_neg hPos, if_pos hNeg, if_pos (Or.inr hNeg), zero_add, smul_eq_mul, mul_one]
      · rw [if_neg hPos, if_neg hNeg, if_neg (not_or.mpr ⟨hPos, hNeg⟩), add_zero, smul_zero]
  rw [← hJ, circleCosineSeries, J.map_tsum (cosineMode_summable hs)]
  simp only [hJmode]
  by_cases hk : k = 0
  · subst k
    simp [gevreyCosineCoeff]
  · let n := k.natAbs - 1
    have hIndex : n + 1 = k.natAbs := Nat.sub_add_cancel (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hk))
    rw [tsum_eq_single n, if_pos hIndex.symm, gevreyCosineCoeff, if_neg hk]
    · have hWeight : (n : ℝ) + 1 = |(k : ℝ)| := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs] using
          congrArg (fun a : ℕ => (a : ℝ)) hIndex
      rw [hWeight]
    · intro j hj
      rw [if_neg (by omega)]

/-- The cosine series has the actual half-weight coefficient at each nonzero
frequency, and its constant Fourier coefficient is zero.

Math Workspace anchor: h-539f41a714dfd96a
-/
theorem fourierCoeffOn_gevreyCosineSeries {s : ℝ} (hs : 0 < s) (k : ℤ) :
    C₂π (fun t : ℝ => (gevreyCosineSeries s t : ℂ)) k = (gevreyCosineCoeff s k : ℂ) := by
  let f (t : ℝ) : ℂ := gevreyCosineSeries s t
  have hLift : AddCircle.liftIoc τ 0 f = (circleCosineSeries s : AddCircle τ → ℂ) := by
    apply AddCircle.Ioc_ext τ (0 : ℝ)
    intro t ht
    rw [AddCircle.liftIoc_coe_apply ht, circleCosineSeries_eval hs]
  have hCoeff := fourierCoeff_liftIoc_eq (T := τ) (a := (0 : ℝ)) f k
  rw [hLift, circleCosineSeries_fourierCoeff hs] at hCoeff
  simpa only [f, zero_add] using hCoeff.symm

private theorem sum_gevreyCosineCoeff_eq (s : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), gevreyCosineCoeff s k) =
      ∑ n ∈ Finset.range N, cosineWeight s ((n : ℝ) + 1) := by
  have hEven : (gevreyCosineCoeff s).Even := by
    intro k
    simp [gevreyCosineCoeff]
  have hZero : gevreyCosineCoeff s 0 = 0 := by simp [gevreyCosineCoeff]
  have hPos (n : ℕ) : gevreyCosineCoeff s (((n + 1 : ℕ) : ℤ)) =
      cosineWeight s ((n : ℝ) + 1) / 2 := by
    have hNe : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [gevreyCosineCoeff, if_neg hNe]
    simp [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  rw [Finset.sum_Icc_of_even_eq_range hEven]
  simp only [Finset.sum_range_succ', Nat.cast_zero, hZero, add_zero, sub_zero, nsmul_eq_mul,
    Nat.cast_two, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [hPos]
  ring

private theorem gevreyCosineSeries_fourier_error_zero_eq {s : ℝ} (hs : 0 < s) (N : ℕ) :
    (gevreyCosineSeries s 0 : ℂ) -
      twoPiFourierPartialSum (fun t : ℝ => (gevreyCosineSeries s t : ℂ)) N 0 =
      ((∑' n : ℕ, cosineWeight s ((n : ℝ) + N + 1)) : ℝ) := by
  have hPartial : twoPiFourierPartialSum (fun t : ℝ => (gevreyCosineSeries s t : ℂ)) N 0 =
      ((∑ n ∈ Finset.range N, cosineWeight s ((n : ℝ) + 1)) : ℝ) := by
    rw [twoPiFourierPartialSum, ← sum_gevreyCosineCoeff_eq, Complex.ofReal_sum]
    simp only [fourierCoeffOn_gevreyCosineSeries hs, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
  have hWhole : gevreyCosineSeries s 0 = ∑' n : ℕ, cosineWeight s ((n : ℝ) + 1) := by
    simp only [gevreyCosineSeries, mul_zero, Real.cos_zero, mul_one]
  rw [hPartial, hWhole, ← Complex.ofReal_sub, ← (summable_cosineWeight hs).sum_add_tsum_nat_add N,
    add_sub_cancel_left]
  congr 1
  simp only [Nat.cast_add]

/-- At zero the Fourier truncation error is the full positive tail of the
cosine weights, since both signs of each frequency contribute equally. -/
theorem norm_gevreyCosineSeries_zero_sub_partialSum_eq {s : ℝ} (hs : 0 < s) (N : ℕ) :
    ‖(gevreyCosineSeries s 0 : ℂ) -
      twoPiFourierPartialSum (fun t : ℝ => (gevreyCosineSeries s t : ℂ)) N 0‖ =
      ∑' n : ℕ, Real.exp (-(((n : ℝ) + N + 1) ^ (1 / s))) := by
  have hn : 0 ≤ ∑' n : ℕ, cosineWeight s ((n : ℝ) + N + 1) :=
    tsum_nonneg (fun _ => (Real.exp_pos _).le)
  rw [gevreyCosineSeries_fourier_error_zero_eq hs N, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hn]
  rfl

/-- The first omitted cosine weight gives a pointwise lower bound at zero.

Math Workspace anchor: h-539f41a714dfd96a
-/
theorem gevreyCosineSeries_partialSum_tail_lower {s : ℝ} (hs : 0 < s) (N : ℕ) :
    Real.exp (-(((N : ℝ) + 1) ^ (1 / s))) ≤
      ‖(gevreyCosineSeries s 0 : ℂ) -
        twoPiFourierPartialSum (fun t : ℝ => (gevreyCosineSeries s t : ℂ)) N 0‖ := by
  rw [norm_gevreyCosineSeries_zero_sub_partialSum_eq hs N]
  have hTail : Summable (fun n : ℕ => cosineWeight s ((n : ℝ) + N + 1)) := by
    simpa only [Nat.cast_add] using (summable_nat_add_iff N).mpr (summable_cosineWeight hs)
  simpa only [cosineWeight, Nat.cast_zero, zero_add] using
    hTail.le_tsum 0 (fun _ _ => (Real.exp_pos _).le)

end MathLibrary.Analysis
