import MathLibrary.MathematicalRheology.KelvinDecayRates
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Complete monotonicity of the Kelvin creep growth rate -/

namespace MathLibrary.MathematicalRheology

open Filter Set
open scoped BigOperators ContDiff Topology

variable {ι : Type*} [Fintype ι]

private theorem kelvin_as_constant_sub (J₀ : ℝ) (w a : ι → ℝ) :
    finiteKelvinCompliance J₀ w a =
      fun t => J₀ + (∑ i, w i) - ∑ i, w i * Real.exp (-(a i) * t) := by
  funext t
  simp [finiteKelvinCompliance, relaxationMoment]

private theorem kelvin_compliance_smooth (J₀ : ℝ) (w a : ι → ℝ) :
    ContDiff ℝ ∞ (finiteKelvinCompliance J₀ w a) := by
  rw [kelvin_as_constant_sub]
  fun_prop

/-- The previously defined finite Kelvin compliance is the step formula
of Section 4.1, with `a i = 1 / τ i`.

Math Workspace anchor: h-b89b424933beb603
-/
theorem finite_kelvin_branch_formula (J₀ : ℝ) (w a : ι → ℝ) (t : ℝ) :
    finiteKelvinCompliance J₀ w a t = J₀ + ∑ i, w i * (1 - Real.exp (-(a i) * t)) := by
  rw [kelvin_as_constant_sub]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

/-- Equation (4.4) for every derivative order, including the empty sum.

Math Workspace anchor: h-b89b424933beb603
-/
theorem finite_kelvin_growth_alternating_deriv (J₀ : ℝ) (w a : ι → ℝ) (m : ℕ) (t : ℝ) :
    (-1 : ℝ) ^ m * iteratedDeriv m (deriv (finiteKelvinCompliance J₀ w a)) t =
      ∑ i, w i * a i ^ (m + 1) * Real.exp (-(a i) * t) := by
  have hSmooth (i : ι) (_ : i ∈ Finset.univ) :
      ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fun s : ℝ => w i * Real.exp (-(a i) * s)) t := by
    fun_prop
  rw [← iteratedDeriv_succ', kelvin_as_constant_sub, iteratedDeriv_const_sub (Nat.succ_pos m)]
  change (-1 : ℝ) ^ m * iteratedDeriv (m + 1)
    (fun s : ℝ => -(∑ i, w i * Real.exp (-(a i) * s))) t = _
  rw [iteratedDeriv_fun_neg, iteratedDeriv_fun_sum hSmooth, ← Finset.sum_neg_distrib, Finset.mul_sum]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hSign : (-1 : ℝ) ^ m * (-(a i)) ^ m = a i ^ m := by
    rw [← mul_pow, neg_one_mul, neg_neg]
  calc
    _ = w i * (((-1 : ℝ) ^ m * (-(a i)) ^ m) * a i) * Real.exp (-(a i) * t) := by
      rw [pow_succ (-(a i))]
      ring
    _ = _ := by rw [hSign, pow_succ]

private theorem kelvin_terminal_limit (J₀ : ℝ) (w a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    Tendsto (finiteKelvinCompliance J₀ w a) atTop (𝓝 (J₀ + ∑ i, w i)) := by
  have hEach (i : ι) : Tendsto (fun t : ℝ => w i * Real.exp (-(a i) * t)) atTop (𝓝 0) := by
    have hExp : Tendsto (fun t : ℝ => Real.exp (-(a i) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (ha i)))
    simpa only [mul_zero] using hExp.const_mul (w i)
  have hGap : Tendsto (fun t : ℝ => ∑ i, w i * Real.exp (-(a i) * t)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => hEach i)
  have hConst : Tendsto (fun _ : ℝ => J₀ + ∑ i, w i) atTop (𝓝 (J₀ + ∑ i, w i)) := tendsto_const_nhds
  rw [kelvin_as_constant_sub]
  simpa only [sub_zero] using hConst.sub hGap

/-- Finite Kelvin creep is nondecreasing from zero. Its growth rate is
smooth and satisfies every sign of complete monotonicity on positive times.

Math Workspace anchor: h-b89b424933beb603
-/
theorem finite_kelvin_growth_regular (J₀ : ℝ) (w a : ι → ℝ) (_hJ₀ : 0 ≤ J₀)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) :
    let J := finiteKelvinCompliance J₀ w a
    MonotoneOn J (Ici 0) ∧ ContDiffOn ℝ ∞ (deriv J) (Ioi 0) ∧
    (∀ m : ℕ, ∀ t > 0, 0 ≤ (-1 : ℝ) ^ m * iteratedDeriv m (deriv J) t) ∧
    Tendsto J atTop (𝓝 (J₀ + ∑ i, w i)) ∧ J 0 = J₀ := by
  have hSmooth := kelvin_compliance_smooth J₀ w a
  have hRate := (contDiff_infty_iff_deriv.mp hSmooth).2
  have hSign (m : ℕ) (t : ℝ) :
      0 ≤ (-1 : ℝ) ^ m * iteratedDeriv m (deriv (finiteKelvinCompliance J₀ w a)) t := by
    rw [finite_kelvin_growth_alternating_deriv]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hw i).le (pow_nonneg (ha i).le _)) (Real.exp_pos _).le
  refine ⟨?_, hRate.contDiffOn, fun m t _ => hSign m t, kelvin_terminal_limit J₀ w a ha, ?_⟩
  · exact monotoneOn_of_deriv_nonneg (convex_Ici 0) hSmooth.continuous.continuousOn
      (contDiff_infty_iff_deriv.mp hSmooth).1.differentiableOn (fun t _ => by simpa using hSign 0 t)
  · simp [finite_kelvin_branch_formula]

/-- A nonempty spectrum has strictly increasing compliance, strictly
decreasing growth rate, and the claimed strict bounds at every positive time.

Math Workspace anchor: h-b89b424933beb603
-/
theorem finite_kelvin_growth_strict [Nonempty ι] (J₀ : ℝ) (w a : ι → ℝ) (hJ₀ : 0 ≤ J₀)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) :
    let J := finiteKelvinCompliance J₀ w a
    StrictMonoOn J (Ici 0) ∧ StrictAntiOn (deriv J) (Ioi 0) ∧
    ∀ t > 0, J₀ < J t ∧ J t < J₀ + ∑ i, w i := by
  let J := finiteKelvinCompliance J₀ w a
  have hSmooth := kelvin_compliance_smooth J₀ w a
  have hRate := (contDiff_infty_iff_deriv.mp hSmooth).2
  have hSign (m : ℕ) (t : ℝ) : 0 < (-1 : ℝ) ^ m * iteratedDeriv m (deriv J) t := by
    unfold J
    rw [finite_kelvin_growth_alternating_deriv]
    exact Finset.sum_pos (fun i _ =>
      mul_pos (mul_pos (hw i) (pow_pos (ha i) _)) (Real.exp_pos _)) Finset.univ_nonempty
  have hIncreasing : StrictMonoOn J (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hSmooth.continuous.continuousOn
      (fun t _ => by simpa using hSign 0 t)
  have hDecreasing : StrictAntiOn (deriv J) (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) hRate.continuous.continuousOn
      (fun t _ => by simpa using hSign 1 t)
  have hStart : J 0 = J₀ := (finite_kelvin_growth_regular J₀ w a hJ₀ hw ha).2.2.2.2
  refine ⟨hIncreasing, hDecreasing, fun t ht => ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_lt hStart.ge (hIncreasing (by simp) (show t ∈ Ici 0 from ht.le) ht)
  · have hGap : 0 < ∑ i, w i * Real.exp (-(a i) * t) :=
      Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) Finset.univ_nonempty
    change J t < _
    rw [show J = finiteKelvinCompliance J₀ w a from rfl, kelvin_as_constant_sub]
    exact sub_lt_self _ hGap

/-- With only the series spring, compliance is constant and its derivative
vanishes.

Math Workspace anchor: h-b89b424933beb603
-/
theorem finite_kelvin_empty [IsEmpty ι] (J₀ : ℝ) (w a : ι → ℝ) (_hJ₀ : 0 < J₀) :
    finiteKelvinCompliance J₀ w a = (fun _ : ℝ => J₀) ∧
      deriv (finiteKelvinCompliance J₀ w a) = (fun _ : ℝ => 0) := by
  have h : finiteKelvinCompliance J₀ w a = (fun _ : ℝ => J₀) := by
    funext t
    simp [finite_kelvin_branch_formula]
  refine ⟨h, ?_⟩
  rw [h]
  funext t
  simp

end MathLibrary.MathematicalRheology
