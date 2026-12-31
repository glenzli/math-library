import MathLibrary.MathematicalRheology.RelaxationSlope
import Mathlib.Tactic.FunProp

/-! # Relative decay rates for a finite Kelvin creep spectrum -/

namespace MathLibrary.MathematicalRheology

open Filter Set
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The finite Kelvin creep compliance, expressed as its terminal value minus
the finite exponential gap.

Math Workspace anchor: h-6cf70f3dfa7560d2
-/
noncomputable def finiteKelvinCompliance (J₀ : ℝ) (w a : ι → ℝ) (t : ℝ) : ℝ :=
  J₀ + (∑ i, w i) - relaxationMoment w a 0 t

/-- Relative decay rate of the difference from terminal compliance.

Math Workspace anchor: h-6cf70f3dfa7560d2
-/
noncomputable def kelvinGapRate (J₀ : ℝ) (w a : ι → ℝ) (t : ℝ) : ℝ :=
  -deriv (fun s => J₀ + (∑ i, w i) - finiteKelvinCompliance J₀ w a s) t /
    (J₀ + (∑ i, w i) - finiteKelvinCompliance J₀ w a t)

/-- Relative decay rate of the growth rate of compliance.

Math Workspace anchor: h-6cf70f3dfa7560d2
-/
noncomputable def kelvinGrowthRate (J₀ : ℝ) (w a : ι → ℝ) (t : ℝ) : ℝ :=
  -deriv (deriv (finiteKelvinCompliance J₀ w a)) t / deriv (finiteKelvinCompliance J₀ w a) t

omit [Nonempty ι] in
private theorem rate_weighted_moment (w a : ι → ℝ) (n : ℕ) (t : ℝ) :
    relaxationMoment (fun i => w i * a i) a n t = relaxationMoment w a (n + 1) t := by
  unfold relaxationMoment
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

private theorem positive_mass (w a : ι → ℝ) (hw : ∀ i, 0 < w i) (t : ℝ) :
    0 < relaxationMoment w a 0 t := by
  simpa [relaxationMoment] using Finset.sum_pos
    (fun i _ => mul_pos (hw i) (Real.exp_pos (-(a i) * t)))
    (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)

private theorem zeroth_moment_hasDerivAt (w a : ι → ℝ) (hw : ∀ i, 0 < w i) (t : ℝ) :
    HasDerivAt (relaxationMoment w a 0) (-relaxationMoment w a 1 t) t := by
  have hDiff : DifferentiableAt ℝ (relaxationMoment w a 0) t := by
    unfold relaxationMoment
    fun_prop
  have hSlope := relaxation_slope_eq_neg_deriv w a t
  unfold relaxationSlope at hSlope
  have hNum := (div_left_inj' (positive_mass w a hw t).ne').mp hSlope
  exact hDiff.hasDerivAt.congr_deriv (by linarith)

/-- The two relative decay rates are logarithmic slopes of positive finite
exponential sums with the same rates and the indicated two weight families.

Math Workspace anchor: h-6cf70f3dfa7560d2
-/
theorem kelvin_rates_eq_relaxation_slopes (J₀ : ℝ) (w a : ι → ℝ) (hw : ∀ i, 0 < w i) :
    kelvinGapRate J₀ w a = relaxationSlope w a ∧
    kelvinGrowthRate J₀ w a = relaxationSlope (fun i => w i * a i) a := by
  have hGap : (fun s => J₀ + (∑ i, w i) - finiteKelvinCompliance J₀ w a s) =
      relaxationMoment w a 0 := by
    funext t
    unfold finiteKelvinCompliance
    ring
  have hVelocity : deriv (finiteKelvinCompliance J₀ w a) =
      relaxationMoment (fun i => w i * a i) a 0 := by
    funext t
    unfold finiteKelvinCompliance
    rw [deriv_const_sub, (zeroth_moment_hasDerivAt w a hw t).deriv, neg_neg, rate_weighted_moment]
  constructor
  · funext t
    unfold kelvinGapRate
    rw [hGap, congrFun hGap t]
    exact (relaxation_slope_eq_neg_deriv w a t).symm
  · funext t
    unfold kelvinGrowthRate
    rw [hVelocity]
    exact (relaxation_slope_eq_neg_deriv (fun i => w i * a i) a t).symm

/-- The relative growth-rate decay is at least the gap decay rate. Equality
at a finite time is equivalent to every branch rate being the same.

Math Workspace anchor: h-6cf70f3dfa7560d2
-/
theorem kelvin_decay_rate_comparison (J₀ : ℝ) (w a : ι → ℝ)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (t : ℝ) :
    kelvinGapRate J₀ w a t ≤ kelvinGrowthRate J₀ w a t ∧
      (kelvinGapRate J₀ w a t = kelvinGrowthRate J₀ w a t ↔ ∀ i j, a i = a j) := by
  let v := fun i => w i * a i
  let B := relaxationMoment w a 0 t
  let M := relaxationMoment w a 1 t
  let N := relaxationMoment w a 2 t
  let q := relaxationSlope w a t
  let V := ∑ i, w i * Real.exp (-(a i) * t) * (a i - q) ^ 2
  have hVweights : ∀ i, 0 < v i := fun i => mul_pos (hw i) (ha i)
  have hB : 0 < B := positive_mass w a hw t
  have hM : 0 < M := by
    rw [show M = relaxationMoment v a 0 t from (rate_weighted_moment w a 0 t).symm]
    exact positive_mass v a hVweights t
  have hMderiv : HasDerivAt (relaxationMoment w a 1) (-N) t := by
    have hMoment : relaxationMoment v a 0 = relaxationMoment w a 1 :=
      funext (rate_weighted_moment w a 0)
    rw [← hMoment, show N = relaxationMoment v a 1 t from (rate_weighted_moment w a 1 t).symm]
    exact zeroth_moment_hasDerivAt v a hVweights t
  have hQderiv := hMderiv.fun_div (zeroth_moment_hasDerivAt w a hw t) hB.ne'
  have hDeriv : -V / B = ((-N) * B - M * (-M)) / B ^ 2 :=
    (relaxation_slope_derivative w a hw t).unique hQderiv
  have hDiff : N / M - M / B = V / M := calc
    _ = -(((-N) * B - M * (-M)) / B ^ 2) * (B / M) := by
      field_simp [hB.ne', hM.ne']
      ring
    _ = _ := by
      rw [← hDeriv]
      field_simp [hB.ne', hM.ne']
  have hTerm (i : ι) : 0 ≤ w i * Real.exp (-(a i) * t) * (a i - q) ^ 2 :=
    mul_nonneg (mul_pos (hw i) (Real.exp_pos _)).le (sq_nonneg _)
  have hVnonneg : 0 ≤ V := Finset.sum_nonneg fun i _ => hTerm i
  have hZero : V = 0 ↔ ∀ i j, a i = a j := by
    constructor
    · intro h i j
      by_contra hij
      have hSome : ∃ i, a i ≠ q := by
        by_contra! hall
        exact hij ((hall i).trans (hall j).symm)
      obtain ⟨k, hk⟩ := hSome
      have hPos : 0 < V := Finset.sum_pos' (fun i _ => hTerm i) ⟨k, Finset.mem_univ k,
        mul_pos (mul_pos (hw k) (Real.exp_pos _)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩
      exact hPos.ne' h
    · intro hall
      let i₀ : ι := Classical.choice inferInstance
      have hAll : ∀ i, a i = a i₀ := fun i => hall i i₀
      have hQ : q = a i₀ := (relaxation_slope_monotone w a hw).2.1 _ hAll t
      simp [V, hQ, hAll]
  have hRates := kelvin_rates_eq_relaxation_slopes J₀ w a hw
  rw [hRates.1, hRates.2, relaxationSlope, relaxationSlope, rate_weighted_moment,
    rate_weighted_moment]
  change M / B ≤ N / M ∧ (M / B = N / M ↔ ∀ i j, a i = a j)
  refine ⟨by linarith [div_nonneg hVnonneg hM.le], ?_⟩
  constructor
  · intro h
    have hQuot : V / M = 0 := by rw [← hDiff, h, sub_self]
    exact hZero.mp ((div_eq_zero_iff.mp hQuot).resolve_right hM.ne')
  · intro h
    rw [hZero.mpr h, zero_div] at hDiff
    linarith

/-- Both decay rates obey the corresponding Maxwell slope laws and converge to
the same minimum branch rate.

Math Workspace anchor: h-6cf70f3dfa7560d2
-/
theorem kelvin_decay_rate_behavior (J₀ : ℝ) (w a : ι → ℝ)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) :
    AntitoneOn (kelvinGapRate J₀ w a) (Ioi 0) ∧
    AntitoneOn (kelvinGrowthRate J₀ w a) (Ioi 0) ∧
    (∀ r : ℝ, (∀ i, a i = r) → ∀ t, kelvinGapRate J₀ w a t = r ∧ kelvinGrowthRate J₀ w a t = r) ∧
    ((∃ i j, a i ≠ a j) → StrictAntiOn (kelvinGapRate J₀ w a) (Ioi 0) ∧
      StrictAntiOn (kelvinGrowthRate J₀ w a) (Ioi 0)) ∧
    ∃ r, IsLeast (range a) r ∧ Tendsto (kelvinGapRate J₀ w a) atTop (𝓝 r) ∧
      Tendsto (kelvinGrowthRate J₀ w a) atTop (𝓝 r) := by
  obtain ⟨hD, hV⟩ := kelvin_rates_eq_relaxation_slopes J₀ w a hw
  rw [hD, hV]
  have hv : ∀ i, 0 < w i * a i := fun i => mul_pos (hw i) (ha i)
  obtain ⟨hd, hc, hs⟩ := relaxation_slope_monotone w a hw
  obtain ⟨hd', hc', hs'⟩ := relaxation_slope_monotone (fun i => w i * a i) a hv
  obtain ⟨r, hr, ht⟩ := relaxation_slope_limit w a hw
  exact ⟨hd, hd', fun r h t => ⟨hc r h t, hc' r h t⟩, fun h => ⟨hs h, hs' h⟩,
    ⟨r, hr, ht, relaxation_slope_tendsto_min _ _ hv r hr⟩⟩

end MathLibrary.MathematicalRheology
