import MathLibrary.InformationTheory.BernoulliDivergenceCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The exponent in the finite Bernoulli Chernoff bound and its exact minimizer. -/

namespace MathLibrary.InformationTheory

open Set Filter
open scoped Topology

noncomputable section

/-- The exponential moment of a single Bernoulli trial. -/
def bernoulliMoment (p t : ℝ) : ℝ := 1 - p + p * Real.exp t

/-- The logarithm of the moment minus the tail threshold contribution. -/
def bernoulliTailExponent (p q t : ℝ) : ℝ := Real.log (bernoulliMoment p t) - t * q

/-- The Bernoulli exponential moment is positive at any finite parameter. -/
theorem bernoulliMoment_pos {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (t : ℝ) : 0 < bernoulliMoment p t := by
  rcases hp.1.eq_or_lt with hp₀ | hp₀
  · simp [bernoulliMoment, ← hp₀]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2) (mul_pos hp₀ (Real.exp_pos _))

/-- The derivative of the log moment minus the threshold. -/
theorem bernoulliTailExponent_hasDerivAt {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (q t : ℝ) :
    HasDerivAt (bernoulliTailExponent p q) (p * Real.exp t / bernoulliMoment p t - q) t := by
  have hm : HasDerivAt (bernoulliMoment p) (p * Real.exp t) t :=
    ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
  convert (hm.log (bernoulliMoment_pos hp t).ne').sub ((hasDerivAt_id t).mul_const q) using 1
  ring

private theorem bernoulliTiltSlope_hasDerivAt {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (q t : ℝ) :
    HasDerivAt (fun x => p * Real.exp x / bernoulliMoment p x - q)
      (p * (1 - p) * Real.exp t / bernoulliMoment p t ^ 2) t := by
  have hm : HasDerivAt (bernoulliMoment p) (p * Real.exp t) t :=
    ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
  convert (((Real.hasDerivAt_exp t).const_mul p).div hm (bernoulliMoment_pos hp t).ne').sub_const q using 1
  unfold bernoulliMoment
  ring

/-- The first and second derivatives of the exponent appearing in (4.1). -/
theorem bernoulliTailExponent_derivatives {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (q t : ℝ) :
    deriv (bernoulliTailExponent p q) t = p * Real.exp t / bernoulliMoment p t - q ∧
      deriv (deriv (bernoulliTailExponent p q)) t =
        p * (1 - p) * Real.exp t / bernoulliMoment p t ^ 2 := by
  have he : deriv (bernoulliTailExponent p q) = fun x => p * Real.exp x / bernoulliMoment p x - q :=
    funext fun x => (bernoulliTailExponent_hasDerivAt hp q x).deriv
  exact ⟨congrFun he t, by rw [he, (bernoulliTiltSlope_hasDerivAt hp q t).deriv]⟩

private theorem bernoulliTiltSlope_strictMono {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (q : ℝ) :
    StrictMono (fun t => p * Real.exp t / bernoulliMoment p t - q) := by
  have hp' : p ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp
  apply strictMono_of_deriv_pos
  intro t
  rw [(bernoulliTiltSlope_hasDerivAt hp' q t).deriv]
  exact div_pos (mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) (Real.exp_pos t))
    (pow_pos (bernoulliMoment_pos hp' t) _)

private theorem bernoulliTiltMoment_value {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    bernoulliMoment p (bernoulliLogRatioSlope q p) = (1 - p) / (1 - q) := by
  have hpos : 0 < q * (1 - p) / (p * (1 - q)) :=
    div_pos (mul_pos hq.1 (sub_pos.mpr hp.2)) (mul_pos hp.1 (sub_pos.mpr hq.2))
  rw [bernoulliMoment, bernoulliLogRatioSlope, Real.exp_log hpos]
  field_simp [hp.1.ne', (sub_pos.mpr hq.2).ne']
  ring

private theorem bernoulliTiltMoment_tilted_rate {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    p * Real.exp (bernoulliLogRatioSlope q p) / bernoulliMoment p (bernoulliLogRatioSlope q p) = q := by
  have hpos : 0 < q * (1 - p) / (p * (1 - q)) :=
    div_pos (mul_pos hq.1 (sub_pos.mpr hp.2)) (mul_pos hp.1 (sub_pos.mpr hq.2))
  rw [bernoulliTiltMoment_value hp hq, bernoulliLogRatioSlope, Real.exp_log hpos]
  field_simp [hp.1.ne', (sub_pos.mpr hq.2).ne', (sub_pos.mpr hp.2).ne']

private theorem least_of_strict_slope {f df : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (df x) x)
    (hdf : StrictMono df) (x₀ : ℝ) (h₀ : df x₀ = 0) (x : ℝ) (hne : x ≠ x₀) : f x₀ < f x := by
  have hc := fun (x : ℝ) => (hd x).continuousAt
  rcases lt_or_gt_of_ne hne with h | h
  · have hanti : StrictAntiOn f (Icc x x₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc x x₀) (fun y _ => (hc y).continuousWithinAt) ?_
      rw [interior_Icc]
      intro y hy
      rw [(hd y).deriv, ← h₀]
      exact hdf hy.2
    exact hanti ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h
  · have hmono : StrictMonoOn f (Icc x₀ x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc x₀ x) (fun y _ => (hc y).continuousWithinAt) ?_
      rw [interior_Icc]
      intro y hy
      rw [(hd y).deriv, ← h₀]
      exact hdf hy.1
    exact hmono ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h

/-- At the tilt with success rate `q`, the exponent is the negative relative entropy. -/
theorem bernoulliTailExponent_optimal_value {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    bernoulliTailExponent p q (bernoulliLogRatioSlope q p) = - bernoulliLogRatio q p := by
  let t := bernoulliLogRatioSlope q p
  let z := bernoulliMoment p t
  have hz : 0 < z := bernoulliMoment_pos (Ioo_subset_Icc_self hp) t
  have htilt : p * Real.exp t / z = q := bernoulliTiltMoment_tilted_rate hp hq
  have hpos := sub_pos.mpr hp.2
  have h₁ : q / p = Real.exp t / z := by
    rw [← htilt]
    field_simp [hp.1.ne', hz.ne']
  have h₂ : (1 - q) / (1 - p) = 1 / z := by
    change (1 - q) / (1 - p) = 1 / bernoulliMoment p (bernoulliLogRatioSlope q p)
    rw [bernoulliTiltMoment_value hp hq]
    field_simp [hpos.ne', (sub_pos.mpr hq.2).ne']
  change Real.log z - t * q = - (q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)))
  rw [h₁, h₂, Real.log_div (Real.exp_pos t).ne' hz.ne', Real.log_exp,
    Real.log_div one_ne_zero hz.ne', Real.log_one]
  ring

/-- The interior tilt is positive above the mean and uniquely minimizes the exponent. -/
theorem bernoulliTailExponent_unique_minimum {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hpq : p < q) :
    let t := bernoulliLogRatioSlope q p
    0 < t ∧ ∀ s : ℝ, s ≠ t → bernoulliTailExponent p q t < bernoulliTailExponent p q s := by
  have hprod := mul_pos hp.1 (sub_pos.mpr hq.2)
  refine ⟨Real.log_pos ((lt_div_iff₀ hprod).2 (by nlinarith)), ?_⟩
  intro s hne
  exact least_of_strict_slope (bernoulliTailExponent_hasDerivAt (Ioo_subset_Icc_self hp) q)
    (bernoulliTiltSlope_strictMono hp q) _ (by rw [bernoulliTiltMoment_tilted_rate hp hq, sub_self]) _ hne

/-- Below the mean the constrained exponent is minimized at zero, where its value is zero. -/
theorem bernoulliTailExponent_below_mean {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hqp : q < p) :
    bernoulliTailExponent p q 0 = 0 ∧
      ∀ t : ℝ, 0 < t → 0 < bernoulliTailExponent p q t := by
  have hzero : bernoulliTailExponent p q 0 = 0 := by simp [bernoulliTailExponent, bernoulliMoment]
  have hp' : p ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp
  have hmono : StrictMonoOn (bernoulliTailExponent p q) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (bernoulliTailExponent_hasDerivAt hp' q x).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]
    intro x hx
    rw [(bernoulliTailExponent_hasDerivAt hp' q x).deriv]
    have h := bernoulliTiltSlope_strictMono hp q hx
    have hz : p * Real.exp 0 / bernoulliMoment p 0 - q = p - q := by simp [bernoulliMoment]
    change p * Real.exp 0 / bernoulliMoment p 0 - q < p * Real.exp x / bernoulliMoment p x - q at h
    rw [hz] at h
    exact (sub_pos.mpr hqp).trans h
  refine ⟨hzero, fun t ht => ?_⟩
  have hh := hmono (show (0 : ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht.le) ht
  rwa [hzero] at hh

/-- At the all-success threshold the finite-parameter bound still contains a positive extra term. -/
theorem bernoulliTailExponent_at_one {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) (t : ℝ) :
    Real.exp ((n : ℝ) * bernoulliTailExponent p 1 t) = (p + (1 - p) * Real.exp (-t)) ^ n := by
  rw [Real.exp_nat_mul, bernoulliTailExponent, mul_one, Real.exp_sub,
    Real.exp_log (bernoulliMoment_pos hp t), Real.exp_neg]
  congr 1
  rw [bernoulliMoment]
  field_simp [(Real.exp_pos t).ne']
  ring

/-- At an interior reference the all-success log bound is strictly decreasing in the parameter. -/
theorem bernoulliTailExponent_at_one_strictAnti {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    StrictAnti (bernoulliTailExponent p 1) := by
  intro x y hxy
  have h (t : ℝ) : Real.exp (bernoulliTailExponent p 1 t) = p + (1 - p) * Real.exp (-t) := by
    simpa only [Nat.cast_one, one_mul, pow_one] using bernoulliTailExponent_at_one (Ioo_subset_Icc_self hp) 1 t
  apply Real.exp_lt_exp.mp
  rw [h, h]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hxy)) (sub_pos.mpr hp.2)) p

/-- The all-success bound approaches `p^n` without ever reaching it at a finite parameter. -/
theorem bernoulliTailExponent_at_one_limit {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (n : ℕ) (hn : n ≠ 0) :
    (∀ t : ℝ, p ^ n < Real.exp ((n : ℝ) * bernoulliTailExponent p 1 t)) ∧
      Tendsto (fun t : ℝ => Real.exp ((n : ℝ) * bernoulliTailExponent p 1 t)) atTop (𝓝 (p ^ n)) ∧
      IsGLB ((fun t : ℝ => Real.exp ((n : ℝ) * bernoulliTailExponent p 1 t)) '' Ici 0) (p ^ n) := by
  have hstrict (t : ℝ) : p ^ n < Real.exp ((n : ℝ) * bernoulliTailExponent p 1 t) := by
    rw [bernoulliTailExponent_at_one (Ioo_subset_Icc_self hp)]
    exact pow_lt_pow_left₀ (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hp.2) (Real.exp_pos _))) hp.1.le hn
  have htend : Tendsto (fun t : ℝ => Real.exp ((n : ℝ) * bernoulliTailExponent p 1 t)) atTop (𝓝 (p ^ n)) := by
    simp_rw [bernoulliTailExponent_at_one (Ioo_subset_Icc_self hp)]
    have ht := (tendsto_const_nhds (x := p)).add
      (tendsto_const_nhds (x := 1 - p) |>.mul Real.tendsto_exp_neg_atTop_nhds_zero)
    simpa only [mul_zero, add_zero] using ht.pow n
  refine ⟨hstrict, htend, ?_⟩
  constructor
  · rintro _ ⟨t, _, rfl⟩
    exact (hstrict t).le
  · intro b hb
    have hle : ∀ᶠ t in atTop, b ≤ Real.exp ((n : ℝ) * bernoulliTailExponent p 1 t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hb ⟨t, ht, rfl⟩
    exact ge_of_tendsto htend hle

end

end MathLibrary.InformationTheory
