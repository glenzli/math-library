import MathLibrary.AnalyticCombinatorics.ConditionalPoissonLaw
import MathLibrary.AnalyticCombinatorics.DegreeTwoMeanRate
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology Matrix InnerProductSpace
open Asymptotics
attribute [local instance] pruferFintype
noncomputable section

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def boxPoissonMass (k : ℕ) : ℝ := poissonPMFReal 1 k

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonMass_formula (k : ℕ) :
    boxPoissonMass k=Real.exp (-1)/(k.factorial:ℝ) := by
  simp [boxPoissonMass,poissonPMFReal]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonMass_pos (k : ℕ) : 0<boxPoissonMass k :=
  poissonPMFReal_pos (by norm_num)

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonMass_hasSum : HasSum boxPoissonMass 1 := poissonPMFRealSum 1

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonMass_succ (k : ℕ) :
    boxPoissonMass (k+1)*((k:ℝ)+1)=boxPoissonMass k := by
  rw [boxPoissonMass_formula,boxPoissonMass_formula,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h : (k.factorial:ℝ)≠0 := by positivity
  have hk : (k:ℝ)+1≠0 := by positivity
  field_simp

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonFirst_summable : Summable (fun k : ℕ=>boxPoissonMass k*(k:ℝ)) := by
  apply (summable_nat_add_iff 1).mp
  simp only [Nat.cast_add,Nat.cast_one,boxPoissonMass_succ]
  exact boxPoissonMass_hasSum.summable

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonFirst_tsum : (∑' k : ℕ,boxPoissonMass k*(k:ℝ))=1 := by
  have h := boxPoissonFirst_summable.tsum_eq_zero_add
  simp only [Nat.cast_zero,mul_zero,zero_add,Nat.cast_add,Nat.cast_one,boxPoissonMass_succ] at h
  exact h.trans boxPoissonMass_hasSum.tsum_eq

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonFactorialSecond_summable :
    Summable (fun k : ℕ=>boxPoissonMass k*(k:ℝ)*((k:ℝ)-1)) := by
  apply (summable_nat_add_iff 1).mp
  convert boxPoissonFirst_summable using 1
  ext k
  rw [Nat.cast_add,Nat.cast_one,boxPoissonMass_succ]
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonFactorialSecond_tsum :
    (∑' k : ℕ,boxPoissonMass k*(k:ℝ)*((k:ℝ)-1))=1 := by
  have h := boxPoissonFactorialSecond_summable.tsum_eq_zero_add
  simp only [Nat.cast_zero,mul_zero,zero_mul,zero_add,Nat.cast_add,Nat.cast_one,boxPoissonMass_succ,
    add_sub_cancel_right] at h
  exact h.trans boxPoissonFirst_tsum

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonSecond_summable :
    Summable (fun k : ℕ=>boxPoissonMass k*(k:ℝ)^2) := by
  convert boxPoissonFactorialSecond_summable.add boxPoissonFirst_summable using 1
  ext k
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonSecond_tsum :
    (∑' k : ℕ,boxPoissonMass k*(k:ℝ)^2)=2 := by
  calc
    _ = ∑' k : ℕ, (boxPoissonMass k*(k:ℝ)*((k:ℝ)-1)+boxPoissonMass k*(k:ℝ)) := by
      congr 1; ext k; ring
    _ = _ := by
      rw [boxPoissonFactorialSecond_summable.tsum_add boxPoissonFirst_summable,
        boxPoissonFactorialSecond_tsum,boxPoissonFirst_tsum]; norm_num

/-- The exact integer Fourier selector used to retain the total-occupancy constraint. Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem integerFourierSelector (k : ℤ) :
    (∫ θ : ℝ in -Real.pi..Real.pi, Complex.exp ((k:ℂ)*Complex.I*(θ:ℂ))) =
      if k=0 then (2*Real.pi:ℝ) else 0 := by
  by_cases hk : k=0
  · subst k
    simp only [Int.cast_zero,zero_mul,Complex.exp_zero,intervalIntegral.integral_const]
    push_cast
    change ((Real.pi - -Real.pi : ℝ):ℂ) * 1 = _
    push_cast
    ring
  · rw [if_neg hk,integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero)]
    have he : Complex.exp ((k:ℂ)*Complex.I*(Real.pi:ℂ)) =
        Complex.exp ((k:ℂ)*Complex.I*((-Real.pi:ℝ):ℂ)) := by
      rw [←div_eq_one_iff_eq (Complex.exp_ne_zero _),←Complex.exp_sub]
      rw [show (k:ℂ)*Complex.I*(Real.pi:ℂ)-(k:ℂ)*Complex.I*((-Real.pi:ℝ):ℂ)=
        (k:ℂ)*(2*Real.pi*Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [he]

/-- The mark is zero outside the fixed set; no support restriction on Poisson values. Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def oneBoxMark (J : Finset ℕ) (t : ℕ→ℝ) (k : ℕ) : ℝ := if k∈J then t k else 0

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def oneBoxMarkMean (J : Finset ℕ) (t : ℕ→ℝ) : ℝ := ∑ r∈J,boxPoissonMass r*t r

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def oneBoxMarkLinearCov (J : Finset ℕ) (t : ℕ→ℝ) : ℝ :=
  ∑ r∈J,boxPoissonMass r*t r*((r:ℝ)-1)

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def oneBoxMarkSecond (J : Finset ℕ) (t : ℕ→ℝ) : ℝ := ∑ r∈J,boxPoissonMass r*(t r)^2

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def oneBoxMarkQ (J : Finset ℕ) (t : ℕ→ℝ) : ℝ :=
  oneBoxMarkSecond J t-(oneBoxMarkMean J t)^2

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def oneBoxMarkSigma (J : Finset ℕ) (t : ℕ→ℝ) : ℝ :=
  oneBoxMarkQ J t-(oneBoxMarkLinearCov J t)^2

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxMark_weight_summable (J : Finset ℕ) (t : ℕ→ℝ) :
    Summable (fun k=>boxPoissonMass k*oneBoxMark J t k) := by
  apply summable_of_ne_finset_zero (s:=J)
  intro k hk
  simp [oneBoxMark,hk]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxMark_mean (J : Finset ℕ) (t : ℕ→ℝ) :
    (∑' k,boxPoissonMass k*oneBoxMark J t k)=oneBoxMarkMean J t := by
  rw [tsum_eq_sum (s:=J) (by intro k hk; simp [oneBoxMark,hk]),oneBoxMarkMean]
  apply sum_congr rfl
  intro k hk
  simp [oneBoxMark,hk]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxMark_second_summable (J : Finset ℕ) (t : ℕ→ℝ) :
    Summable (fun k=>boxPoissonMass k*(oneBoxMark J t k)^2) := by
  apply summable_of_ne_finset_zero (s:=J)
  intro k hk
  simp [oneBoxMark,hk]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxMark_second (J : Finset ℕ) (t : ℕ→ℝ) :
    (∑' k,boxPoissonMass k*(oneBoxMark J t k)^2)=oneBoxMarkSecond J t := by
  rw [tsum_eq_sum (s:=J) (by intro k hk; simp [oneBoxMark,hk]),oneBoxMarkSecond]
  apply sum_congr rfl
  intro k hk
  simp [oneBoxMark,hk]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxMark_cross_summable (J : Finset ℕ) (t : ℕ→ℝ) :
    Summable (fun k : ℕ=>boxPoissonMass k*oneBoxMark J t k*((k:ℝ)-1)) := by
  apply summable_of_ne_finset_zero (s:=J)
  intro k hk
  simp [oneBoxMark,hk]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxMark_cross (J : Finset ℕ) (t : ℕ→ℝ) :
    (∑' k : ℕ,boxPoissonMass k*oneBoxMark J t k*((k:ℝ)-1))=oneBoxMarkLinearCov J t := by
  rw [tsum_eq_sum (s:=J) (by intro k hk; simp [oneBoxMark,hk]),oneBoxMarkLinearCov]
  apply sum_congr rfl
  intro k hk
  simp [oneBoxMark,hk]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonCentered_summable :
    Summable (fun k : ℕ=>boxPoissonMass k*((k:ℝ)-1)) := by
  convert boxPoissonFirst_summable.sub boxPoissonMass_hasSum.summable using 1
  ext k
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonCentered_tsum :
    (∑' k : ℕ,boxPoissonMass k*((k:ℝ)-1))=0 := by
  calc
    _ = ∑' k : ℕ, (boxPoissonMass k*(k:ℝ)-boxPoissonMass k) := by
      congr 1; ext k; ring
    _ = _ := by rw [boxPoissonFirst_summable.tsum_sub boxPoissonMass_hasSum.summable,
      boxPoissonFirst_tsum,boxPoissonMass_hasSum.tsum_eq,sub_self]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonCenteredSecond_summable :
    Summable (fun k : ℕ=>boxPoissonMass k*((k:ℝ)-1)^2) := by
  convert (boxPoissonSecond_summable.sub (boxPoissonFirst_summable.mul_left 2)).add
    boxPoissonMass_hasSum.summable using 1
  ext k
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonCenteredSecond_tsum :
    (∑' k : ℕ,boxPoissonMass k*((k:ℝ)-1)^2)=1 := by
  calc
    _ = ∑' k : ℕ, (boxPoissonMass k*(k:ℝ)^2-2*(boxPoissonMass k*(k:ℝ))+boxPoissonMass k) := by
      congr 1; ext k; ring
    _ = _ := by
      rw [((boxPoissonSecond_summable.sub (boxPoissonFirst_summable.mul_left 2)).tsum_add
        boxPoissonMass_hasSum.summable),
        boxPoissonSecond_summable.tsum_sub (boxPoissonFirst_summable.mul_left 2),
        boxPoissonFirst_summable.tsum_mul_left,boxPoissonSecond_tsum,boxPoissonFirst_tsum,
        boxPoissonMass_hasSum.tsum_eq]
      norm_num

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def oneBoxLinearCentered (J : Finset ℕ) (t : ℕ→ℝ) (y : ℝ) (k : ℕ) : ℝ :=
    oneBoxMark J t k-oneBoxMarkMean J t+y*((k:ℝ)-1)

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxLinearCentered_summable (J : Finset ℕ) (t : ℕ→ℝ) (y : ℝ) :
    Summable (fun k=>boxPoissonMass k*oneBoxLinearCentered J t y k) := by
  convert ((oneBoxMark_weight_summable J t).sub
    (boxPoissonMass_hasSum.summable.mul_left (oneBoxMarkMean J t))).add
    (boxPoissonCentered_summable.mul_left y) using 1
  ext k
  simp [oneBoxLinearCentered]
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxLinearCentered_mean (J : Finset ℕ) (t : ℕ→ℝ) (y : ℝ) :
    (∑' k,boxPoissonMass k*oneBoxLinearCentered J t y k)=0 := by
  calc
    _ = ∑' k, (boxPoissonMass k*oneBoxMark J t k-oneBoxMarkMean J t*boxPoissonMass k+
            y*(boxPoissonMass k*((k:ℝ)-1))) := by
      congr 1; ext k; simp [oneBoxLinearCentered]; ring
    _ = _ := by
      rw [((oneBoxMark_weight_summable J t).sub
        (boxPoissonMass_hasSum.summable.mul_left (oneBoxMarkMean J t))).tsum_add
        (boxPoissonCentered_summable.mul_left y),
        (oneBoxMark_weight_summable J t).tsum_sub
        (boxPoissonMass_hasSum.summable.mul_left (oneBoxMarkMean J t)),
        boxPoissonMass_hasSum.summable.tsum_mul_left,boxPoissonCentered_summable.tsum_mul_left,
        oneBoxMark_mean,boxPoissonMass_hasSum.tsum_eq,boxPoissonCentered_tsum]
      ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxLinearCentered_second_summable (J : Finset ℕ) (t : ℕ→ℝ) (y : ℝ) :
    Summable (fun k=>boxPoissonMass k*(oneBoxLinearCentered J t y k)^2) := by
  let μ := oneBoxMarkMean J t
  have h := (((((oneBoxMark_second_summable J t).sub
    ((oneBoxMark_weight_summable J t).mul_left (2*μ))).add
    (boxPoissonMass_hasSum.summable.mul_left (μ^2))).add
    ((oneBoxMark_cross_summable J t).mul_left (2*y))).sub
    (boxPoissonCentered_summable.mul_left (2*y*μ))).add
    (boxPoissonCenteredSecond_summable.mul_left (y^2))
  convert h using 1
  ext k
  dsimp [μ,oneBoxLinearCentered]
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxLinearCentered_second (J : Finset ℕ) (t : ℕ→ℝ) (y : ℝ) :
    (∑' k,boxPoissonMass k*(oneBoxLinearCentered J t y k)^2)=
      oneBoxMarkQ J t+2*y*oneBoxMarkLinearCov J t+y^2 := by
  let μ := oneBoxMarkMean J t
  have h1 := (oneBoxMark_second_summable J t).sub
    ((oneBoxMark_weight_summable J t).mul_left (2*μ))
  have h2 := h1.add (boxPoissonMass_hasSum.summable.mul_left (μ^2))
  have h3 := h2.add ((oneBoxMark_cross_summable J t).mul_left (2*y))
  have h4 := h3.sub (boxPoissonCentered_summable.mul_left (2*y*μ))
  calc
    _ = ∑' k, (boxPoissonMass k*(oneBoxMark J t k)^2-
        (2*μ)*(boxPoissonMass k*oneBoxMark J t k)+μ^2*boxPoissonMass k+
          (2*y)*(boxPoissonMass k*oneBoxMark J t k*((k:ℝ)-1))-
          (2*y*μ)*(boxPoissonMass k*((k:ℝ)-1))+y^2*(boxPoissonMass k*((k:ℝ)-1)^2)) := by
      congr 1; ext k; dsimp [μ,oneBoxLinearCentered]; ring
    _ = _ := by
      rw [h4.tsum_add (boxPoissonCenteredSecond_summable.mul_left (y^2)),
        h3.tsum_sub (boxPoissonCentered_summable.mul_left (2*y*μ)),
        h2.tsum_add ((oneBoxMark_cross_summable J t).mul_left (2*y)),
        h1.tsum_add (boxPoissonMass_hasSum.summable.mul_left (μ^2)),
        (oneBoxMark_second_summable J t).tsum_sub ((oneBoxMark_weight_summable J t).mul_left (2*μ)),
        (oneBoxMark_weight_summable J t).tsum_mul_left,boxPoissonMass_hasSum.summable.tsum_mul_left,
        (oneBoxMark_cross_summable J t).tsum_mul_left,boxPoissonCentered_summable.tsum_mul_left,
        boxPoissonCenteredSecond_summable.tsum_mul_left,
        oneBoxMark_mean,oneBoxMark_second,oneBoxMark_cross,boxPoissonMass_hasSum.tsum_eq,
        boxPoissonCentered_tsum,boxPoissonCenteredSecond_tsum]
      dsimp [oneBoxMarkQ,μ]
      ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxMarkSigma_eq_residual (J : Finset ℕ) (t : ℕ→ℝ) :
    oneBoxMarkSigma J t=∑' k,boxPoissonMass k*(oneBoxLinearCentered J t (-oneBoxMarkLinearCov J t) k)^2 := by
  rw [oneBoxLinearCentered_second,oneBoxMarkSigma]
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxMarkSigma_pos (J : Finset ℕ) (t : ℕ→ℝ)
    (ht : ∃ r∈J,t r≠0) : 0<oneBoxMarkSigma J t := by
  rw [oneBoxMarkSigma_eq_residual]
  let b := oneBoxMarkLinearCov J t
  let f := fun k : ℕ=>boxPoissonMass k*(oneBoxLinearCentered J t (-b) k)^2
  have hsum : Summable f := oneBoxLinearCentered_second_summable J t (-b)
  have hnonneg (k : ℕ) : 0≤f k := mul_nonneg (boxPoissonMass_pos k).le (sq_nonneg _)
  have hpos : ∃ k, 0<f k := by
    by_contra! hz
    have hzero (k : ℕ) : oneBoxLinearCentered J t (-b) k=0 := by
      have he : f k=0 := le_antisymm (hz k) (hnonneg k)
      have h := boxPoissonMass_pos k
      unfold f at he
      rcases mul_eq_zero.mp he with hp|hpow
      · exact (h.ne' hp).elim
      exact eq_zero_of_pow_eq_zero hpow
    obtain ⟨k,hk⟩ := Finset.exists_nat_subset_range J
    have hk0 : k∉J := fun hm => (Nat.lt_irrefl k) (mem_range.mp (hk hm))
    have hk1 : k+1∉J := fun hm => (by
      have hh := mem_range.mp (hk hm); omega)
    have h0 := hzero k
    have h1 := hzero (k+1)
    simp [oneBoxLinearCentered,oneBoxMark,hk0] at h0
    simp [oneBoxLinearCentered,oneBoxMark,hk1,Nat.cast_add] at h1
    have hb : b=0 := by linarith
    have hm : oneBoxMarkMean J t=0 := by simpa [hb] using h0
    obtain ⟨r,hr,hrt⟩ := ht
    exact hrt (by simpa [oneBoxLinearCentered,oneBoxMark,hr,hb,hm] using hzero r)
  obtain ⟨k,hk⟩ := hpos
  have hle := hsum.sum_le_tsum {k} (fun i _=>hnonneg i)
  rw [sum_singleton] at hle
  exact hk.trans_le hle

/-- Entries of the conditional covariance matrix in the original marking convention. Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def oneBoxQEntry (r s : ℕ) : ℝ :=
  (if r=s then boxPoissonMass r else 0)-boxPoissonMass r*boxPoissonMass s

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def oneBoxVEntry (r : ℕ) : ℝ := boxPoissonMass r*((r:ℝ)-1)

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def oneBoxSigmaEntry (r s : ℕ) : ℝ := oneBoxQEntry r s-oneBoxVEntry r*oneBoxVEntry s

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxSigma_quadratic (J : Finset ℕ) (t : ℕ→ℝ) :
    (∑ r∈J, ∑ s∈J, t r*oneBoxSigmaEntry r s*t s) = oneBoxMarkSigma J t := by
  unfold oneBoxSigmaEntry oneBoxQEntry oneBoxVEntry oneBoxMarkSigma oneBoxMarkQ
    oneBoxMarkSecond oneBoxMarkMean oneBoxMarkLinearCov
  have he (r s : ℕ) : t r*((if r=s then boxPoissonMass r else 0)-boxPoissonMass r*boxPoissonMass s-
        boxPoissonMass r*((r:ℝ)-1)*(boxPoissonMass s*((s:ℝ)-1)))*t s =
      (if r=s then boxPoissonMass r*(t r)^2 else 0)-
        (boxPoissonMass r*t r)*(boxPoissonMass s*t s)-
        (boxPoissonMass r*t r*((r:ℝ)-1))*(boxPoissonMass s*t s*((s:ℝ)-1)) := by
    split_ifs with h <;> subst_vars <;> ring
  simp_rw [he,sum_sub_distrib,←mul_sum,←sum_mul]
  have hd (r : ℕ) (hr : r∈J) :
      (∑ s∈J, if r=s then boxPoissonMass r*(t r)^2 else 0)=boxPoissonMass r*(t r)^2 := by
    rw [sum_eq_single r]
    · simp
    · intro s _ hs
      simp [Ne.symm hs]
    · exact fun hh => (hh hr).elim
  rw [sum_congr rfl hd]
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxSigma_positive_definite (J : Finset ℕ) (t : ℕ→ℝ)
    (ht : ∃ r∈J,t r≠0) :
    0<∑ r∈J, ∑ s∈J, t r*oneBoxSigmaEntry r s*t s := by
  rw [oneBoxSigma_quadratic]
  exact oneBoxMarkSigma_pos J t ht

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoissonPMF_toReal (k : ℕ) : (poissonPMF 1 k).toReal=boxPoissonMass k := by
  rw [←poissonPMFReal_ofReal_eq_poissonPMF,ENNReal.toReal_ofReal (poissonPMFReal_nonneg)]
  rfl

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoisson_measure_sum :
    poissonMeasure 1=Measure.sum (fun k : ℕ => (poissonPMF 1 k) • Measure.dirac k) := by
  apply Measure.ext_of_singleton
  intro k
  rw [poissonMeasure,PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    Measure.sum_apply _ (MeasurableSet.singleton _)]
  rw [tsum_eq_single k]
  · simp
  · intro j hj
    simp [hj]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoisson_integrable_of_summable {f : ℕ→ℝ}
    (hf : Summable (fun k=>boxPoissonMass k*f k)) :
    Integrable f (poissonMeasure 1) := by
  rw [boxPoisson_measure_sum]
  apply integrable_sum_dirac (fun _=>PMF.apply_ne_top _ _)
  simp_rw [boxPoissonPMF_toReal,Real.norm_eq_abs]
  convert hf.norm using 1
  ext k
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (boxPoissonMass_pos k)]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem boxPoisson_integral_of_summable {f : ℕ→ℝ}
    (hf : Summable (fun k=>boxPoissonMass k*f k)) :
    (∫ k, f k ∂poissonMeasure 1)=∑' k,boxPoissonMass k*f k := by
  rw [poissonMeasure,PMF.integral_eq_tsum _ _ (boxPoisson_integrable_of_summable hf)]
  simp_rw [boxPoissonPMF_toReal,smul_eq_mul]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def oneBoxPhi (J : Finset ℕ) (t : ℕ→ℝ) (y : ℝ) : ℂ :=
    ∫ k, Complex.exp ((oneBoxLinearCentered J t y k:ℂ)*Complex.I) ∂poissonMeasure 1

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxPhi_eq_charFun (J : Finset ℕ) (t : ℕ→ℝ) (y c : ℝ) :
    oneBoxPhi J (fun r=>c*t r) (c*y) =
      charFun ((poissonMeasure 1).map (oneBoxLinearCentered J t y)) c := by
  rw [oneBoxPhi,charFun_apply_real,integral_map]
  · apply integral_congr_ae
    filter_upwards with k
    congr 1
    have hm : oneBoxMarkMean J (fun r=>c*t r)=c*oneBoxMarkMean J t := by
      unfold oneBoxMarkMean
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    have hk : oneBoxMark J (fun r=>c*t r) k = c*oneBoxMark J t k := by
      unfold oneBoxMark
      split_ifs <;> ring
    rw [oneBoxLinearCentered,hm,hk,oneBoxLinearCentered]
    push_cast
    ring
  · exact Measurable.aemeasurable (measurable_of_countable _)
  · fun_prop

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxPhi_taylor (J : Finset ℕ) (t : ℕ→ℝ) (y : ℝ) :
    (fun c : ℝ=>oneBoxPhi J (fun r=>c*t r) (c*y)-
      (1-(oneBoxMarkQ J t+2*y*oneBoxMarkLinearCov J t+y^2:ℝ)*(c:ℂ)^2/2)) =o[𝓝 0]
      (fun c : ℝ=>c^2) := by
  let X := oneBoxLinearCentered J t y
  let P := poissonMeasure 1
  have hX : Measurable X := measurable_of_countable _
  have h0 : (∫ k, X k ∂P)=0 :=
    (boxPoisson_integral_of_summable (oneBoxLinearCentered_summable J t y)).trans
      (oneBoxLinearCentered_mean J t y)
  have h1 : (∫ k, X k^2 ∂P)=oneBoxMarkQ J t+2*y*oneBoxMarkLinearCov J t+y^2 :=
    (boxPoisson_integral_of_summable (oneBoxLinearCentered_second_summable J t y)).trans
      (oneBoxLinearCentered_second J t y)
  have hLp : MemLp id 2 (P.map X) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    change Integrable (fun z : ℝ=>z^2) (P.map X)
    rw [integrable_map_measure (by fun_prop) hX.aemeasurable]
    exact boxPoisson_integrable_of_summable (oneBoxLinearCentered_second_summable J t y)
  have hTaylor := taylor_isLittleO_univ (x₀:=0) (contDiff_charFun hLp)
  simp_rw [taylorWithinEval_charFun_two_zero hX.aemeasurable hLp] at hTaylor
  simp only [Pi.pow_apply] at hTaylor
  rw [h0,h1] at hTaylor
  simp only [Complex.ofReal_zero,zero_mul,add_zero,sub_zero] at hTaylor
  simpa only [oneBoxPhi_eq_charFun] using hTaylor

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxPhi_scaled_pow_limit (J : Finset ℕ) (t : ℕ→ℝ) (y : ℝ) :
    Tendsto (fun n : ℕ=>oneBoxPhi J (fun r=>(Real.sqrt n)⁻¹*t r) ((Real.sqrt n)⁻¹*y)^n)
      atTop (𝓝 (Complex.exp (-(oneBoxMarkQ J t+2*y*oneBoxMarkLinearCov J t+y^2:ℝ)/2))) := by
  let V := oneBoxMarkQ J t+2*y*oneBoxMarkLinearCov J t+y^2
  apply Complex.tendsto_pow_exp_of_isLittleO_sub_add_div
  have hc : Tendsto (fun n : ℕ=>(Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (oneBoxPhi_taylor J t y).comp_tendsto hc
  have hsq (n : ℕ) : ((Real.sqrt n)⁻¹)^2=(n:ℝ)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt (by positivity)]
  change (fun n : ℕ => oneBoxPhi J (fun r => (Real.sqrt n)⁻¹*t r) ((Real.sqrt n)⁻¹*y) - (1-(V:ℂ)*((Real.sqrt n)⁻¹:ℝ)^2/2)) =o[atTop] (fun n => ((Real.sqrt n)⁻¹)^2) at h
  simp_rw [hsq] at h
  rw [←Asymptotics.isLittleO_norm_right] at h ⊢
  convert h using 2 with n
  · change oneBoxPhi J (fun r=>(Real.sqrt n)⁻¹*t r) ((Real.sqrt n)⁻¹*y)-
        (1+(-(V:ℂ)/2)/(n:ℂ)) = _
    rw [←Complex.ofReal_pow,hsq]
    push_cast
    ring
  · simp

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxPhase_norm (J : Finset ℕ) (t : ℕ→ℝ) (y : ℝ) (k : ℕ) :
    ‖(boxPoissonMass k:ℂ)*Complex.exp ((oneBoxLinearCentered J t y k:ℂ)*Complex.I)‖ =
      boxPoissonMass k := by
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (boxPoissonMass_pos k),mul_one]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxPhi_eq_tsum (J : Finset ℕ) (t : ℕ→ℝ) (y : ℝ) :
    oneBoxPhi J t y=∑' k,(boxPoissonMass k:ℂ)*Complex.exp ((oneBoxLinearCentered J t y k:ℂ)*Complex.I) := by
  have hi : Integrable (fun k=>Complex.exp ((oneBoxLinearCentered J t y k:ℂ)*Complex.I))
      (poissonMeasure 1) := by
    rw [boxPoisson_measure_sum]
    apply integrable_sum_dirac (fun _=>PMF.apply_ne_top _ _)
    simp_rw [boxPoissonPMF_toReal,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact boxPoissonMass_hasSum.summable
  rw [oneBoxPhi,poissonMeasure,PMF.integral_eq_tsum _ _ hi]
  simp_rw [boxPoissonPMF_toReal]
  rfl

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxPhase_summable (J : Finset ℕ) (t : ℕ→ℝ) (y : ℝ) :
    Summable (fun k=>(boxPoissonMass k:ℂ)*Complex.exp ((oneBoxLinearCentered J t y k:ℂ)*Complex.I)) :=
  Summable.of_norm_bounded boxPoissonMass_hasSum.summable (fun k=>(oneBoxPhase_norm J t y k).le)

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem twoPoissonPhase_norm_sq (p q a θ : ℝ) :
    ‖(p:ℂ)*Complex.exp ((a:ℂ)*Complex.I)+(q:ℂ)*Complex.exp (((a+θ:ℝ):ℂ)*Complex.I)‖^2=
      (p+q)^2-2*p*q*(1-Real.cos θ) := by
  rw [Complex.sq_norm,Complex.normSq_add]
  simp_rw [Complex.normSq_mul]
  simp only [←Complex.sq_norm,Complex.norm_exp_ofReal_mul_I,one_pow,
    mul_one,map_mul,Complex.conj_ofReal,←Complex.exp_conj,map_mul,Complex.conj_I]
  have h : ((a:ℂ)*Complex.I)+(((a+θ:ℝ):ℂ)*-Complex.I)=(-(θ:ℂ))*Complex.I := by
    push_cast
    ring
  rw [show (p:ℂ)*Complex.exp ((a:ℂ)*Complex.I)*((q:ℂ)*
      Complex.exp (((a+θ:ℝ):ℂ)*-Complex.I)) =
      ((p*q:ℝ):ℂ)*Complex.exp ((-(θ:ℂ))*Complex.I) by
    rw [←h,Complex.exp_add]
    push_cast
    ring]
  rw [←Complex.ofReal_neg]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.exp_ofReal_mul_I_re,Real.cos_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxPhi_norm_gap (J : Finset ℕ) (t : ℕ→ℝ) (θ : ℝ) (k : ℕ)
    (hk : k∉J) (hk' : k+1∉J) :
    2*boxPoissonMass k*boxPoissonMass (k+1)*(1-Real.cos θ) ≤ 1-‖oneBoxPhi J t θ‖^2 := by
  let F := fun j=>(boxPoissonMass j:ℂ)*Complex.exp ((oneBoxLinearCentered J t θ j:ℂ)*Complex.I)
  let s : Finset ℕ := {k,k+1}
  let p := boxPoissonMass k
  let q := boxPoissonMass (k+1)
  let a := oneBoxLinearCentered J t θ k
  have he : oneBoxLinearCentered J t θ (k+1)=a+θ := by
    dsimp [a,oneBoxLinearCentered]
    rw [oneBoxMark,oneBoxMark,if_neg hk',if_neg hk,Nat.cast_add,Nat.cast_one]
    ring
  have hm := boxPoissonMass_hasSum.summable.sum_add_tsum_subtype_compl s
  -- Keep the two retained summands and bound the complement by its exact mass.
  have hpq : (∑ j∈s,boxPoissonMass j)=p+q := by simp [s,p,q]
  rw [hpq,boxPoissonMass_hasSum.tsum_eq] at hm
  let R := ∑' j : {j // j∉s},boxPoissonMass j
  have hR : 0≤R := tsum_nonneg (fun j=>(boxPoissonMass_pos j).le)
  have hR' : p+q+R=1 := hm
  have hrest : ‖∑' j : {j // j∉s},F j‖ ≤ R := by
    have hnorm : Summable (fun j : {j // j∉s}=>‖F j‖) := by
      simp_rw [F,oneBoxPhase_norm]
      exact boxPoissonMass_hasSum.summable.subtype _
    simpa only [F,oneBoxPhase_norm] using norm_tsum_le_tsum_norm hnorm
  have hpair : (∑ j∈s,F j)=(p:ℂ)*Complex.exp ((a:ℂ)*Complex.I)+
        (q:ℂ)*Complex.exp (((a+θ:ℝ):ℂ)*Complex.I) := by
    simp [s,F,he,p,q,a]
  have hsplit : oneBoxPhi J t θ=(∑ j∈s,F j)+∑' j : {j // j∉s},F j := by
    rw [oneBoxPhi_eq_tsum]
    exact ((oneBoxPhase_summable J t θ).sum_add_tsum_subtype_compl s).symm
  let u := ‖∑ j∈s,F j‖
  have hu : 0≤u := norm_nonneg _
  have hupq : u≤p+q := by
    dsimp [u]
    rw [hpair]
    have h := norm_add_le ((p:ℂ)*Complex.exp ((a:ℂ)*Complex.I))
      ((q:ℂ)*Complex.exp (((a+θ:ℝ):ℂ)*Complex.I))
    rw [norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_exp_ofReal_mul_I,
      mul_one,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (boxPoissonMass_pos k),abs_of_pos (boxPoissonMass_pos (k+1))] at h
    exact h
  have hu2 : u^2=(p+q)^2-2*p*q*(1-Real.cos θ) := by
    dsimp [u]
    rw [hpair,twoPoissonPhase_norm_sq]
  have hphi : ‖oneBoxPhi J t θ‖≤u+R := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add_right hrest _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hphi 2
  have hterm := mul_nonneg hR (sub_nonneg.mpr hupq)
  change 2*p*q*(1-Real.cos θ) ≤ 1-‖oneBoxPhi J t θ‖^2
  nlinarith [congrArg (fun x : ℝ=>x^2) hR']

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem cos_gap_quadratic (θ : ℝ) (hθ : |θ|≤Real.pi) :
    2*θ^2/Real.pi^2 ≤ 1-Real.cos θ := by
  have ha : 0≤|θ|/2 := by positivity
  have hb : |θ|/2≤Real.pi/2 := by linarith
  have hs := Real.mul_le_sin ha hb
  have he : 2/Real.pi*(|θ|/2)=|θ|/Real.pi := by ring
  rw [he] at hs
  have hsq := pow_le_pow_left₀ (by positivity : 0≤|θ|/Real.pi) hs 2
  rw [div_pow,sq_abs] at hsq
  have hc := Real.cos_two_mul (|θ|/2)
  rw [show 2*(|θ|/2)=|θ| by ring,Real.cos_abs] at hc
  have hd := Real.sin_sq (|θ|/2)
  calc
    2*θ^2/Real.pi^2 = 2*(θ^2/Real.pi^2) := by ring
    _ ≤ 2*Real.sin (|θ|/2)^2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = _ := by linarith

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxPhi_gaussian_power_bound (J : Finset ℕ) (t : ℕ→ℝ) (θ : ℝ)
    (k n : ℕ) (hk : k∉J) (hk' : k+1∉J) (hθ : |θ|≤Real.pi) :
    ‖oneBoxPhi J t θ‖^n≤Real.exp (-(2*boxPoissonMass k*boxPoissonMass (k+1)/Real.pi^2)*θ^2*n) := by
  let c := boxPoissonMass k*boxPoissonMass (k+1)
  have hc : 0<c := mul_pos (boxPoissonMass_pos _) (boxPoissonMass_pos _)
  have hgap := oneBoxPhi_norm_gap J t θ k hk hk'
  have hcos := cos_gap_quadratic θ hθ
  have hh := mul_le_mul_of_nonneg_left hcos (show 0≤2*c by positivity)
  have hb : ‖oneBoxPhi J t θ‖^2 ≤ 1-4*c*θ^2/Real.pi^2 := by
    change 2*boxPoissonMass k*boxPoissonMass (k+1)*(1-Real.cos θ)≤_ at hgap
    have hg : 2*c*(1-Real.cos θ)≤1-‖oneBoxPhi J t θ‖^2 := by
      simpa only [c,mul_assoc] using hgap
    have htmp := hh.trans hg
    have hEq : 2*c*(2*θ^2/Real.pi^2)=4*c*θ^2/Real.pi^2 := by ring
    rw [hEq] at htmp
    linarith
  have he := Real.add_one_le_exp (-(4*c*θ^2/Real.pi^2))
  have hex : ‖oneBoxPhi J t θ‖^2 ≤ Real.exp (-(4*c*θ^2/Real.pi^2)) := by linarith
  have ht : Real.exp (-(4*c*θ^2/Real.pi^2)) =
      (Real.exp (-(2*c*θ^2/Real.pi^2)))^2 := by
    rw [←Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [ht] at hex
  have hn : ‖oneBoxPhi J t θ‖ ≤ Real.exp (-(2*c*θ^2/Real.pi^2)) :=
    by nlinarith [norm_nonneg (oneBoxPhi J t θ),Real.exp_pos (-(2*c*θ^2/Real.pi^2))]
  calc
    _ ≤ (Real.exp (-(2*c*θ^2/Real.pi^2)))^n := pow_le_pow_left₀ (norm_nonneg _) hn n
    _ = _ := by rw [←Real.exp_nat_mul]; congr 1; dsimp [c]; ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxPhi_continuous (J : Finset ℕ) (t : ℕ→ℝ) :
    Continuous (oneBoxPhi J t) := by
  simp_rw [funext (oneBoxPhi_eq_tsum J t)]
  apply continuous_tsum (fun k=>?_) boxPoissonMass_hasSum.summable
    (fun k y=>(oneBoxPhase_norm J t y k).le)
  unfold oneBoxLinearCentered
  fun_prop

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def scaledFourierIntegrand (J : Finset ℕ) (t : ℕ→ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  if |y|≤Real.pi*Real.sqrt n then
    Complex.exp ((2*((Real.sqrt n)⁻¹*y):ℝ)*Complex.I)*
      oneBoxPhi J (fun r=>(Real.sqrt n)⁻¹*t r) ((Real.sqrt n)⁻¹*y)^n
  else 0

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem scaledFourierIntegrand_norm (J : Finset ℕ) (t : ℕ→ℝ) (n : ℕ) (y : ℝ)
    (hn : 0<n) (k : ℕ) (hk : k∉J) (hk' : k+1∉J) :
    ‖scaledFourierIntegrand J t n y‖≤Real.exp (-(2*boxPoissonMass k*boxPoissonMass (k+1)/Real.pi^2)*y^2) := by
  unfold scaledFourierIntegrand
  split_ifs with h
  · rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_pow]
    have hs : 0<Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hθ : |(Real.sqrt n)⁻¹*y|≤Real.pi := by
      rw [abs_mul,abs_inv,abs_of_pos hs,←div_eq_inv_mul,div_le_iff₀ hs]
      exact h
    have hb := oneBoxPhi_gaussian_power_bound J (fun r=>(Real.sqrt n)⁻¹*t r)
      ((Real.sqrt n)⁻¹*y) k n hk hk' hθ
    refine hb.trans_eq ?_
    congr 1
    rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
    have hn' : (n:ℝ)≠0 := by positivity
    field_simp
  · simp only [norm_zero]
    exact (Real.exp_pos _).le

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem scaledFourierIntegrand_measurable (J : Finset ℕ) (t : ℕ→ℝ) (n : ℕ) :
    Measurable (scaledFourierIntegrand J t n) := by
  have hφ : Continuous (oneBoxPhi J (fun r=>(Real.sqrt n)⁻¹*t r)) :=
    oneBoxPhi_continuous _ _
  unfold scaledFourierIntegrand
  apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
  · exact Continuous.measurable (by fun_prop)
  · exact measurable_const

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem scaledFourierIntegrand_pointwise_limit (J : Finset ℕ) (t : ℕ→ℝ) (y : ℝ) :
    Tendsto (fun n : ℕ=>scaledFourierIntegrand J t n y) atTop
      (𝓝 (Complex.exp (-(oneBoxMarkQ J t+2*y*oneBoxMarkLinearCov J t+y^2:ℝ)/2))) := by
  have hlarge : Tendsto (fun n : ℕ=>Real.pi*Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop Real.pi_pos
  have hm : ∀ᶠ n : ℕ in atTop, |y|≤Real.pi*Real.sqrt n :=
    hlarge.eventually_ge_atTop |y|
  have hc : Tendsto (fun n : ℕ=>(Real.sqrt n)⁻¹*y) atTop (𝓝 (0:ℝ)) := by
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).mul_const y
  have he : Tendsto (fun n : ℕ=>Complex.exp ((2*((Real.sqrt n)⁻¹*y):ℝ)*Complex.I)) atTop (𝓝 1) := by
    have hce : Continuous (fun x : ℝ=>Complex.exp ((2*x:ℝ)*Complex.I)) := by fun_prop
    convert hce.continuousAt.tendsto.comp hc using 1; simp
  have h := he.mul (oneBoxPhi_scaled_pow_limit J t y)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [hm] with n hn
  simp [scaledFourierIntegrand,hn]

/-- Actual Lebesgue dominated convergence for the Fourier integrals rescaled to ℝ. Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem scaledFourier_integral_limit (J : Finset ℕ) (t : ℕ→ℝ) :
    Tendsto (fun n : ℕ=>∫ y, scaledFourierIntegrand J t n y) atTop
      (𝓝 (∫ y : ℝ, Complex.exp (-(oneBoxMarkQ J t+2*y*oneBoxMarkLinearCov J t+y^2:ℝ)/2))) := by
  obtain ⟨k,hk⟩ := Finset.exists_nat_subset_range J
  have hk0 : k∉J := fun hm => Nat.lt_irrefl k (mem_range.mp (hk hm))
  have hk1 : k+1∉J := fun hm => by have hh := mem_range.mp (hk hm); omega
  let c := 2*boxPoissonMass k*boxPoissonMass (k+1)/Real.pi^2
  have hc : 0<c := div_pos (mul_pos (mul_pos (by norm_num) (boxPoissonMass_pos k)) (boxPoissonMass_pos (k+1))) (pow_pos Real.pi_pos 2)
  -- Shift by one so domination is valid also for the first index.
  have h : Tendsto (fun n : ℕ=>∫ y, scaledFourierIntegrand J t (n+1) y) atTop
      (𝓝 (∫ y : ℝ, Complex.exp (-(oneBoxMarkQ J t+2*y*oneBoxMarkLinearCov J t+y^2:ℝ)/2))) := by
    apply tendsto_integral_of_dominated_convergence (fun y=>Real.exp (-c*y^2))
    · intro n
      exact (scaledFourierIntegrand_measurable J t (n+1)).aestronglyMeasurable
    · exact integrable_exp_neg_mul_sq hc
    · intro n
      exact ae_of_all _ (fun y=>scaledFourierIntegrand_norm J t (n+1) y (by omega) k hk0 hk1)
    · exact ae_of_all _ (fun y=>(scaledFourierIntegrand_pointwise_limit J t y).comp (tendsto_add_atTop_nat 1))
  exact (tendsto_add_atTop_iff_nat 1).mp h

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem gaussian_completion_integral (J : Finset ℕ) (t : ℕ→ℝ) :
    (∫ y : ℝ, Complex.exp (-(oneBoxMarkQ J t+2*y*oneBoxMarkLinearCov J t+y^2:ℝ)/2)) =
      Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2)*(Real.sqrt (2*Real.pi):ℝ) := by
  let b := oneBoxMarkLinearCov J t
  let q := oneBoxMarkQ J t
  have he (y : ℝ) :
      Complex.exp (-(q+2*y*b+y^2:ℝ)/2) =
        Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2)*
          Complex.exp (-(((y+b)^2:ℝ):ℂ)/2) := by
    rw [←Complex.exp_add]
    congr 1
    unfold oneBoxMarkSigma
    dsimp [b,q]
    push_cast
    ring
  change (∫ y : ℝ, Complex.exp (-(q+2*y*b+y^2:ℝ)/2)) = _
  simp_rw [he]
  erw [integral_const_mul (μ:=volume) (Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2)) (fun y : ℝ=>Complex.exp (-(((y+b)^2:ℝ):ℂ)/2)),integral_add_right_eq_self (fun y : ℝ=>Complex.exp (-(y^2:ℝ)/2)) b]
  have h (y : ℝ) : Complex.exp (-(y^2:ℝ)/2)=(Real.exp (-(1/2)*y^2):ℝ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  simp_rw [h]
  erw [integral_ofReal (μ:=volume) (𝕜:=ℂ) (f:=fun x : ℝ=>Real.exp (-(1/2)*x^2)),integral_gaussian]
  norm_num
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem scaledFourier_integral_gaussian (J : Finset ℕ) (t : ℕ→ℝ) :
    Tendsto (fun n : ℕ=>∫ y, scaledFourierIntegrand J t n y) atTop
      (𝓝 (Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2)*(Real.sqrt (2*Real.pi):ℝ))) := by
  rw [←gaussian_completion_integral]
  exact scaledFourier_integral_limit J t

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem oneBoxMarkSigma_zero (J : Finset ℕ) : oneBoxMarkSigma J (fun _=>0)=0 := by
  simp [oneBoxMarkSigma,oneBoxMarkQ,oneBoxMarkMean,oneBoxMarkSecond,oneBoxMarkLinearCov]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem scaledFourier_ratio_limit (J : Finset ℕ) (t : ℕ→ℝ) :
    Tendsto (fun n : ℕ=>(∫ y, scaledFourierIntegrand J t n y)/
          (∫ y, scaledFourierIntegrand J (fun _=>0) n y)) atTop
      (𝓝 (Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2))) := by
  let A : ℂ := Real.sqrt (2*Real.pi)
  have hA : A≠0 := by
    dsimp [A]
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0<2*Real.pi)).ne'
  have h0 := scaledFourier_integral_gaussian J (fun _=>0)
  rw [oneBoxMarkSigma_zero] at h0
  simp only [Complex.ofReal_zero,neg_zero,zero_div,Complex.exp_zero,one_mul] at h0
  have h := (scaledFourier_integral_gaussian J t).div h0 hA
  have hh : Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2)*A/A=Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2) := mul_div_cancel_right₀ _ hA
  change Tendsto (fun n : ℕ => (∫ y, scaledFourierIntegrand J t n y)/(∫ y, scaledFourierIntegrand J (fun _=>0) n y)) atTop (𝓝 (Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2)*A/A)) at h
  rwa [hh] at h

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem jointPoissonMass_product (n : ℕ) (a : Fin n→ℕ) :
    jointPoissonMass n a=∏ i,boxPoissonMass (a i) := by
  rw [jointPoissonMass,jointPoissonWeight,ENNReal.toReal_prod]
  simp_rw [boxPoissonPMF_toReal]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem poissonPhase_product_norm (J : Finset ℕ) (t : ℕ→ℝ) (θ : ℝ) (n : ℕ) (a : Fin n→ℕ) :
    ‖∏ i,(boxPoissonMass (a i):ℂ)*Complex.exp ((oneBoxLinearCentered J t θ (a i):ℂ)*Complex.I)‖ =
      jointPoissonMass n a := by
  rw [norm_prod,jointPoissonMass_product]
  simp_rw [oneBoxPhase_norm]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem poissonPhase_product_summable (J : Finset ℕ) (t : ℕ→ℝ) (θ : ℝ) (n : ℕ) :
    Summable (fun a : Fin n→ℕ=>∏ i,(boxPoissonMass (a i):ℂ)*
      Complex.exp ((oneBoxLinearCentered J t θ (a i):ℂ)*Complex.I)) :=
  Summable.of_norm_bounded (jointPoissonMass_hasSum n).summable
    (fun a=>(poissonPhase_product_norm J t θ n a).le)

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem poissonPhase_product_tsum (J : Finset ℕ) (t : ℕ→ℝ) (θ : ℝ) (n : ℕ) :
    (∑' a : Fin n→ℕ,∏ i,(boxPoissonMass (a i):ℂ)*
      Complex.exp ((oneBoxLinearCentered J t θ (a i):ℂ)*Complex.I)) =
      (oneBoxPhi J t θ)^n := by
  let F := fun k=>(boxPoissonMass k:ℂ)*Complex.exp ((oneBoxLinearCentered J t θ k:ℂ)*Complex.I)
  change (∑' a : Fin n→ℕ,∏ i,F (a i))=_
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1)=>ℕ)
    rw [← e.tsum_eq]
    have hs := e.summable_iff.mpr (poissonPhase_product_summable J t θ (n+1))
    change Summable (fun p : ℕ×(Fin n→ℕ) => ∏ i,F (e p i)) at hs
    rw [Summable.tsum_prod hs]
    simp_rw [show ∀ (p : ℕ×(Fin n→ℕ)), (∏ i,F (e p i))=F p.1*∏ i,F (p.2 i) by
      intro p; rw [Fin.prod_univ_succ]; simp [e,Fin.consEquiv]]
    simp_rw [tsum_mul_left,ih]
    rw [tsum_mul_right,←oneBoxPhi_eq_tsum]
    ring

/-- The actual centered marking functional of a finite occupancy profile. Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def occupancyCenteredMark (J : Finset ℕ) (t : ℕ→ℝ) (n : ℕ) (a : Fin n→ℕ) : ℝ :=
  ∑ i,oneBoxLinearCentered J t 0 (a i)

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem poissonPhase_product_exact (J : Finset ℕ) (t : ℕ→ℝ) (θ : ℝ) (n m : ℕ) (a : Fin n→ℕ) :
    Complex.exp ((((n:ℝ)-(m:ℝ))*θ:ℝ)*Complex.I)*
      (∏ i,(boxPoissonMass (a i):ℂ)*Complex.exp ((oneBoxLinearCentered J t θ (a i):ℂ)*Complex.I)) =
      ((jointPoissonMass n a:ℂ)*Complex.exp ((occupancyCenteredMark J t n a:ℂ)*Complex.I))*
        Complex.exp (((((∑ i,a i:ℕ):ℝ)-(m:ℝ))*θ:ℝ)*Complex.I) := by
  rw [prod_mul_distrib,←Complex.exp_sum]
  have hprod : (∏ i,(boxPoissonMass (a i):ℂ))=(jointPoissonMass n a:ℂ) := by
    rw [jointPoissonMass_product]
    push_cast
    rfl
  rw [hprod]
  rw [←mul_assoc,mul_comm (Complex.exp _) (jointPoissonMass n a:ℂ),mul_assoc,←Complex.exp_add,
    mul_assoc,←Complex.exp_add]
  congr 2
  simp only [occupancyCenteredMark,oneBoxLinearCentered,zero_mul,add_zero]
  push_cast
  simp_rw [add_mul, sum_add_distrib,←sum_mul]
  simp only [sub_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [←mul_sum]
  ring_nf
  simp [sum_add_distrib]
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def unscaledConditionalFourier (J : Finset ℕ) (t : ℕ→ℝ) (n m : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp ((((n:ℝ)-(m:ℝ))*θ:ℝ)*Complex.I)*oneBoxPhi J t θ^n

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def conditionedFourierSummand (J : Finset ℕ) (t : ℕ→ℝ) (n m : ℕ) (a : Fin n→ℕ) (θ : ℝ) : ℂ :=
  ((jointPoissonMass n a:ℂ)*Complex.exp ((occupancyCenteredMark J t n a:ℂ)*Complex.I))*
        Complex.exp (((((∑ i,a i:ℕ):ℝ)-(m:ℝ))*θ:ℝ)*Complex.I)

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem unscaledConditionalFourier_tsum (J : Finset ℕ) (t : ℕ→ℝ) (n m : ℕ) (θ : ℝ) :
    unscaledConditionalFourier J t n m θ=∑' a,conditionedFourierSummand J t n m a θ := by
  unfold unscaledConditionalFourier conditionedFourierSummand
  rw [←poissonPhase_product_tsum,←tsum_mul_left]
  simp_rw [poissonPhase_product_exact]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem conditionedFourierSummand_norm (J : Finset ℕ) (t : ℕ→ℝ) (n m : ℕ) (a : Fin n→ℕ) (θ : ℝ) :
    ‖conditionedFourierSummand J t n m a θ‖=jointPoissonMass n a := by
  unfold conditionedFourierSummand
  rw [norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_exp_ofReal_mul_I,
      mul_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (jointPoissonMass_nonneg _ _)]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem conditionedFourierSummand_integral (J : Finset ℕ) (t : ℕ→ℝ) (n m : ℕ) (a : Fin n→ℕ) :
    (∫ θ : ℝ in -Real.pi..Real.pi, conditionedFourierSummand J t n m a θ)=
      if (∑ i,a i)=m then (2*Real.pi:ℝ)*((jointPoissonMass n a:ℂ)*
        Complex.exp ((occupancyCenteredMark J t n a:ℂ)*Complex.I)) else 0 := by
  unfold conditionedFourierSummand
  let B := (jointPoissonMass n a:ℂ)*Complex.exp ((occupancyCenteredMark J t n a:ℂ)*Complex.I)
  let k : ℤ := (∑ i,a i:ℕ)- (m:ℤ)
  have he (θ : ℝ) : Complex.exp (((((∑ i,a i:ℕ):ℝ)-(m:ℝ))*θ:ℝ)*Complex.I)=
      Complex.exp ((k:ℂ)*Complex.I*(θ:ℂ)) := by
    congr 1
    dsimp [k]
    push_cast
    ring
  simp_rw [he]
  erw [intervalIntegral.integral_const_mul (μ:=volume) B (fun θ : ℝ=>Complex.exp ((k:ℂ)*Complex.I*(θ:ℂ))),integerFourierSelector]
  have hiff : k=0 ↔ (∑ i,a i)=m := by dsimp [k]; omega
  rw [if_congr hiff rfl rfl]
  split_ifs <;> push_cast <;> ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem unscaledConditionalFourier_integral (J : Finset ℕ) (t : ℕ→ℝ) (n m : ℕ) :
    (∫ θ : ℝ in -Real.pi..Real.pi,unscaledConditionalFourier J t n m θ)=
      (2*Real.pi:ℝ)*(∑' a : Fin n→ℕ, if (∑ i,a i)=m then
        ((jointPoissonMass n a:ℂ)*Complex.exp ((occupancyCenteredMark J t n a:ℂ)*Complex.I)) else 0) := by
  have hab : -Real.pi≤Real.pi := by linarith [Real.pi_pos]
  let μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  have hμ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hi (a : Fin n→ℕ) : Integrable (conditionedFourierSummand J t n m a) μ := by
    refine (integrable_const (jointPoissonMass n a)).mono' ?_ ?_
    · have h : Continuous (conditionedFourierSummand J t n m a) := by unfold conditionedFourierSummand; fun_prop
      exact h.measurable.aestronglyMeasurable
    · exact ae_of_all _ (fun θ=>(conditionedFourierSummand_norm J t n m a θ).le)
  have hs : Summable (fun a : Fin n→ℕ=>∫ θ,‖conditionedFourierSummand J t n m a θ‖ ∂μ) := by
    simp_rw [conditionedFourierSummand_norm,integral_const,smul_eq_mul]
    exact (jointPoissonMass_hasSum n).summable.mul_left _
  rw [intervalIntegral.integral_of_le hab]
  change (∫ θ,unscaledConditionalFourier J t n m θ ∂μ)=_
  simp_rw [unscaledConditionalFourier_tsum]
  rw [←integral_tsum_of_summable_integral_norm hi hs]
  have he (a : Fin n→ℕ) : (∫ θ,conditionedFourierSummand J t n m a θ ∂μ)=
      if (∑ i,a i)=m then (2*Real.pi:ℝ)*((jointPoissonMass n a:ℂ)*
        Complex.exp ((occupancyCenteredMark J t n a:ℂ)*Complex.I)) else 0 := by
    rw [←intervalIntegral.integral_of_le hab]
    exact conditionedFourierSummand_integral J t n m a
  rw [←tsum_mul_left]
  congr 1
  ext a
  rw [he]
  split_ifs <;> simp

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem occupancyCenteredMark_zero (J : Finset ℕ) (n : ℕ) (a : Fin n→ℕ) :
    occupancyCenteredMark J (fun _=>0) n a=0 := by
  simp [occupancyCenteredMark,oneBoxLinearCentered,oneBoxMark,oneBoxMarkMean]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem occupancyCenteredMark_smul (J : Finset ℕ) (t : ℕ→ℝ) (c : ℝ) (n : ℕ) (a : Fin n→ℕ) :
    occupancyCenteredMark J (fun r=>c*t r) n a=c*occupancyCenteredMark J t n a := by
  unfold occupancyCenteredMark
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [oneBoxLinearCentered,zero_mul,add_zero]
  have hm : oneBoxMarkMean J (fun r=>c*t r)=c*oneBoxMarkMean J t := by
    unfold oneBoxMarkMean
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    ring
  have hk : oneBoxMark J (fun r=>c*t r) (a i)=c*oneBoxMark J t (a i) := by
    unfold oneBoxMark
    split_ifs <;> ring
  rw [hm,hk]
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def conditionalOccupancyChar (J : Finset ℕ) (t : ℕ→ℝ) (n m : ℕ) : ℂ :=
  ∑' a : Fin n→ℕ,(conditionalPoissonOccupancyMass n m a:ℂ)*
    Complex.exp ((occupancyCenteredMark J t n a:ℂ)*Complex.I)

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem unscaledConditionalFourier_denominator (J : Finset ℕ) (n m : ℕ) :
    (∫ θ : ℝ in -Real.pi..Real.pi, unscaledConditionalFourier J (fun _=>0) n m θ)=
      (2*Real.pi:ℝ)*(actualPoissonTotalMass n m:ℂ) := by
  rw [unscaledConditionalFourier_integral,actualPoissonTotalMass,Complex.ofReal_tsum]
  simp_rw [occupancyCenteredMark_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  congr 2
  ext a
  split_ifs <;> simp

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem conditionalOccupancyChar_ratio (J : Finset ℕ) (t : ℕ→ℝ) (n m : ℕ) :
    conditionalOccupancyChar J t n m =
      (∫ θ : ℝ in -Real.pi..Real.pi, unscaledConditionalFourier J t n m θ)/
      (∫ θ : ℝ in -Real.pi..Real.pi, unscaledConditionalFourier J (fun _=>0) n m θ) := by
  rw [unscaledConditionalFourier_integral,unscaledConditionalFourier_denominator]
  have hpi : ((2*Real.pi:ℝ):ℂ)≠0 := by exact_mod_cast (show (2*Real.pi:ℝ)≠0 by positivity)
  rw [mul_div_mul_left _ _ hpi]
  unfold conditionalOccupancyChar conditionalPoissonOccupancyMass
  rw [div_eq_mul_inv,←tsum_mul_right]
  congr 1
  ext a
  split_ifs with h <;> push_cast <;> ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem scaledFourier_integral_eq_unscaled (J : Finset ℕ) (t : ℕ→ℝ) (n : ℕ) (hn : 2≤n) :
    (∫ y,scaledFourierIntegrand J t n y)=
      (Real.sqrt n:ℝ) •
      (∫ θ : ℝ in -Real.pi..Real.pi, unscaledConditionalFourier J (fun r=>(Real.sqrt n)⁻¹*t r) n (n-2) θ) := by
  let c := Real.sqrt n
  have hc : 0<c := Real.sqrt_pos.2 (by exact_mod_cast (show 0<n by omega))
  have he (y : ℝ) : |y|≤Real.pi*c ↔ y∈Set.Icc (-(Real.pi*c)) (Real.pi*c) := by
    rw [abs_le]
    rfl
  let f := unscaledConditionalFourier J (fun r=>c⁻¹*t r) n (n-2)
  have hs (y : ℝ) : scaledFourierIntegrand J t n y=
      (Set.Icc (-(Real.pi*c)) (Real.pi*c)).indicator (fun y=>f (c⁻¹*y)) y := by
    unfold scaledFourierIntegrand
    change (if |y|≤Real.pi*c then _ else _)=_
    by_cases h : |y|≤Real.pi*c
    · rw [if_pos h,Set.indicator_of_mem ((he y).mp h)]
      unfold f unscaledConditionalFourier
      have hsub : (n:ℝ)-((n-2:ℕ):ℝ)=2 := by rw [Nat.cast_sub hn]; norm_num
      rw [hsub]
    · rw [if_neg h,Set.indicator_of_notMem (fun hh=>h ((he y).mpr hh))]
  simp_rw [hs]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (neg_le_self (mul_nonneg Real.pi_pos.le hc.le))]
  rw [intervalIntegral.integral_comp_mul_left f (inv_ne_zero hc.ne')]
  rw [inv_inv]
  have hleft : c⁻¹ * -(Real.pi*c) = -Real.pi := by field_simp
  have hright : c⁻¹ * (Real.pi*c) = Real.pi := by field_simp
  rw [hleft,hright]
  rfl

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem conditionalOccupancyChar_scaled_ratio (J : Finset ℕ) (t : ℕ→ℝ) (n : ℕ) (hn : 2≤n) :
    conditionalOccupancyChar J (fun r=>(Real.sqrt n)⁻¹*t r) n (n-2) =
      (∫ y,scaledFourierIntegrand J t n y)/(∫ y,scaledFourierIntegrand J (fun _=>0) n y) := by
  rw [conditionalOccupancyChar_ratio J _ n (n-2),
    scaledFourier_integral_eq_unscaled J t n hn,scaledFourier_integral_eq_unscaled J (fun _=>0) n hn]
  simp only [mul_zero]
  have hc : ((Real.sqrt n:ℝ):ℂ)≠0 := by exact_mod_cast
    (Real.sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega) : (0:ℝ)<n)).ne'
  change _ = ((Real.sqrt n:ℝ):ℂ)*_ / (((Real.sqrt n:ℝ):ℂ)*_)
  rw [mul_div_mul_left _ _ hc]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem conditionalOccupancyChar_limit (J : Finset ℕ) (t : ℕ→ℝ) :
    Tendsto (fun n : ℕ=>conditionalOccupancyChar J (fun r=>(Real.sqrt n)⁻¹*t r) n (n-2))
      atTop (𝓝 (Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2))) := by
  apply (scaledFourier_ratio_limit J t).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  exact (conditionalOccupancyChar_scaled_ratio J t n hn).symm

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem jointTreeMass_full_eq_conditioned (n : ℕ) (hn : 2≤n) (a : Fin n→ℕ) :
    jointTreeMass n n a=conditionalPoissonOccupancyMass n (n-2) a := by
  rw [←treeOccupancyMass_eq_conditionalPoisson n hn a,jointTreeMass,dif_pos ⟨hn,le_rfl⟩,
    treeOccupancyMass]
  congr 2
  ext T
  exact funext_iff

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def occupancyMarkCount (n : ℕ) (a : Fin n→ℕ) (r : ℕ) : ℕ :=
  (univ.filter (fun i=>a i=r)).card

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem occupancyCenteredMark_counts (J : Finset ℕ) (t : ℕ→ℝ) (n : ℕ) (a : Fin n→ℕ) :
    occupancyCenteredMark J t n a =
      ∑ r∈J,t r*((occupancyMarkCount n a r:ℝ)-(n:ℝ)*boxPoissonMass r) := by
  have hmark (i : Fin n) : oneBoxMark J t (a i)=∑ r∈J,if a i=r then t r else 0 := by
    rw [sum_ite_eq,oneBoxMark]
  unfold occupancyCenteredMark
  simp only [oneBoxLinearCentered,zero_mul,add_zero,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  simp_rw [hmark]
  rw [sum_comm]
  unfold oneBoxMarkMean
  simp_rw [mul_sub,sum_sub_distrib,mul_sum]
  have he (r : ℕ) :
      (∑ i : Fin n, if a i=r then t r else 0)=t r*(occupancyMarkCount n a r:ℝ) := by
    rw [←sum_filter,occupancyMarkCount,sum_const,nsmul_eq_mul,mul_comm]
  simp_rw [he]
  congr 1
  apply sum_congr rfl
  intro r _
  ring

/-- The actual centered and scaled vector of type counts under the complete tree occupancy law. Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def normalizedOccupancyMark (J : Finset ℕ) (n : ℕ) (a : Fin n→ℕ) : EuclideanSpace ℝ (↥J) :=
  WithLp.toLp 2 (fun r : ↥J=>((occupancyMarkCount n a r:ℝ)-(n:ℝ)*boxPoissonMass r)/(Real.sqrt n))

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def markedTreeProbability (J : Finset ℕ) (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (↥J)) :=
  ⟨((jointTreePMF n n).toMeasure).map (normalizedOccupancyMark J n),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def markSigmaMatrix (J : Finset ℕ) : Matrix (↥J) (↥J) ℝ := fun r s=>oneBoxSigmaEntry r s

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def extendMarkVector (J : Finset ℕ) (x : ↥J→ℝ) (r : ℕ) : ℝ :=
  if h : r∈J then x ⟨r,h⟩ else 0

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem extendMarkVector_apply (J : Finset ℕ) (x : ↥J→ℝ) (r : ↥J) :
    extendMarkVector J x r=x r := by simp [extendMarkVector,r.property]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markSigmaMatrix_quadratic (J : Finset ℕ) (x : ↥J→ℝ) :
    x ⬝ᵥ markSigmaMatrix J *ᵥ x = oneBoxMarkSigma J (extendMarkVector J x) := by
  rw [←oneBoxSigma_quadratic]
  unfold dotProduct Matrix.mulVec markSigmaMatrix
  simp only [dotProduct,mul_sum]
  have h (r : ℕ) (hr : r∈J) :
      ∑ s∈J,extendMarkVector J x r*oneBoxSigmaEntry r s*extendMarkVector J x s =
        ∑ s : ↥J,x ⟨r,hr⟩*(oneBoxSigmaEntry r s*x s) := by
    rw [←sum_attach]
    apply sum_congr rfl
    intro s _
    simp [extendMarkVector,hr,s.property,mul_assoc]
  have hx (r : ↥J) : (∑ s∈J,extendMarkVector J x r*oneBoxSigmaEntry r s*extendMarkVector J x s)=
      ∑ s : ↥J,x r*(oneBoxSigmaEntry r s*x s) := h r r.property
  rw [←sum_attach J]
  apply sum_congr rfl
  intro r _
  exact (hx r).symm

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markSigmaMatrix_posDef (J : Finset ℕ) : (markSigmaMatrix J).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro r s
    simp only [star_trivial,markSigmaMatrix,oneBoxSigmaEntry,oneBoxQEntry]
    by_cases h : (r:ℕ)=(s:ℕ)
    · have he : r=s := Subtype.ext h
      subst s
      simp
    · simp [h,Ne.symm h]
      ring
  · intro x hx
    rw [star_trivial,markSigmaMatrix_quadratic]
    apply oneBoxMarkSigma_pos
    by_contra! h
    apply hx
    funext r
    simpa only [extendMarkVector_apply] using h r r.property

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def centeredMarkGaussian (J : Finset ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (↥J)) :=
  ⟨multivariateGaussian 0 (markSigmaMatrix J), by infer_instance⟩

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem centeredMarkGaussian_char (J : Finset ℕ) (x : EuclideanSpace ℝ (↥J)) :
    charFun (centeredMarkGaussian J : Measure _) x=
      Complex.exp (-(oneBoxMarkSigma J (extendMarkVector J x.ofLp):ℂ)/2) := by
  change charFun (multivariateGaussian 0 (markSigmaMatrix J)) x=_
  rw [charFun_multivariateGaussian (markSigmaMatrix_posDef J).posSemidef]
  simp only [inner_zero_right,Complex.ofReal_zero,zero_mul,zero_sub]
  rw [markSigmaMatrix_quadratic]
  congr 1
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem normalizedOccupancyMark_inner (J : Finset ℕ) (n : ℕ) (a : Fin n→ℕ)
    (x : EuclideanSpace ℝ (↥J)) :
    ⟪normalizedOccupancyMark J n a,x⟫_ℝ=
      occupancyCenteredMark J (fun r=>(Real.sqrt n)⁻¹*extendMarkVector J x.ofLp r) n a := by
  rw [occupancyCenteredMark_counts,PiLp.inner_apply]
  simp only [normalizedOccupancyMark,PiLp.toLp_apply]
  rw [←sum_attach J]
  apply sum_congr rfl
  intro r _
  rw [extendMarkVector_apply]
  change x.ofLp r*(((occupancyMarkCount n a r:ℝ)-(n:ℝ)*boxPoissonMass r)/(Real.sqrt n)) = _
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markedTreeProbability_char (J : Finset ℕ) (n : ℕ) (hn : 2≤n) (x : EuclideanSpace ℝ (↥J)) :
    charFun (markedTreeProbability J n : Measure _) x =
      conditionalOccupancyChar J (fun r=>(Real.sqrt n)⁻¹*extendMarkVector J x.ofLp r) n (n-2) := by
  let P := (jointTreePMF n n).toMeasure
  have hmeas : Measurable (normalizedOccupancyMark J n) := measurable_of_countable _
  change charFun (P.map (normalizedOccupancyMark J n)) x=_
  rw [charFun_apply,integral_map hmeas.aemeasurable (by fun_prop)]
  have hi : Integrable (fun a=>Complex.exp ((⟪normalizedOccupancyMark J n a,x⟫_ℝ:ℝ)*Complex.I)) P := by
    refine (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable ?_
    exact ae_of_all _ (fun a=>(Complex.norm_exp_ofReal_mul_I _).le)
  change (∫ a,Complex.exp ((⟪normalizedOccupancyMark J n a,x⟫_ℝ:ℝ)*Complex.I) ∂P)=_
  rw [PMF.integral_eq_tsum _ _ hi]
  simp_rw [jointTreePMF_real,jointTreeMass_full_eq_conditioned n hn,normalizedOccupancyMark_inner,
    conditionalOccupancyChar]
  rfl

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markedTree_joint_gaussian_limit (J : Finset ℕ) :
    Tendsto (markedTreeProbability J) atTop (𝓝 (centeredMarkGaussian J)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro x
  rw [centeredMarkGaussian_char]
  apply (conditionalOccupancyChar_limit J (extendMarkVector J x.ofLp)).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  exact (markedTreeProbability_char J n hn x).symm

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def markedVertexProbability (n r : ℕ) : ℝ :=
  ((n-2).choose r:ℝ)*(1/(n:ℝ))^r*(1-1/(n:ℝ))^(n-2-r)

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def markedTypeMean (n r : ℕ) : ℝ :=
  realUniformTreeMean n (fun T=>(degreeMarkCount n T r:ℝ))

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markedTypeMean_exact (n r : ℕ) (hn : 2≤n) :
    markedTypeMean n r = (n:ℝ)*markedVertexProbability n r := by
  have he (T : LabelledTree (Fin n)) :
      (degreeMarkCount n T r:ℚ)=∑ i : Fin n,if T.val.degree i-1=r then 1 else 0 := by
    rw [←sum_filter,degreeMarkCount,sum_const,nsmul_eq_mul,mul_one]
  have h := realUniformTreeMean_cast n (fun T=>(degreeMarkCount n T r:ℚ))
  push_cast at h
  rw [markedTypeMean,h]
  have hh : uniformTreeExpect n (fun T=>(degreeMarkCount n T r:ℚ)) =
      (n:ℚ)*(((n-2).choose r:ℚ)*(1/(n:ℚ))^r*(1-1/(n:ℚ))^(n-2-r)) := by
    unfold uniformTreeExpect
    simp_rw [he,finiteUniformMean_sum]
    have hv (i : Fin n) : finiteUniformMean (fun T : LabelledTree (Fin n)=>
        if T.val.degree i-1=r then 1 else 0) =
        ((n-2).choose r:ℚ)*(1/(n:ℚ))^r*(1-1/(n:ℚ))^(n-2-r) := by
      change uniformTreeExpect n _ = _
      rw [uniformTreeExpect_indicator,degreeMinusOne_distribution n hn i r]
    simp_rw [hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hh,markedVertexProbability]
  push_cast
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markedFallingProduct (n r : ℕ) (hn : r+2≤n) :
    ((n-2).descFactorial r:ℝ)/(n:ℝ)^r = ∏ j∈range r, (1-(2+(j:ℝ))/(n:ℝ)) := by
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  rw [show (n:ℝ)^r=(∏ _j∈range r,(n:ℝ)) by simp,←prod_div_distrib]
  have hn0 : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  apply prod_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [Nat.cast_sub (by omega : j≤n-2),Nat.cast_sub (by omega : 2≤n)]
  push_cast
  field_simp
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markedFallingProduct_bound (n r : ℕ) (hn : r+2≤n) :
    0≤((n-2).descFactorial r:ℝ)/(n:ℝ)^r ∧
    ((n-2).descFactorial r:ℝ)/(n:ℝ)^r≤1 ∧
    1-((n-2).descFactorial r:ℝ)/(n:ℝ)^r≤(r:ℝ)*((r:ℝ)+2)/(n:ℝ) := by
  rw [markedFallingProduct n r hn]
  let F := fun j : ℕ=>(1-(2+(j:ℝ))/(n:ℝ))
  change 0≤∏ j∈range r,F j ∧ (∏ j∈range r,F j)≤1 ∧
    1-(∏ j∈range r,F j)≤(r:ℝ)*((r:ℝ)+2)/(n:ℝ)
  have hf (j : ℕ) (hj : j<r) : 0≤F j ∧ F j≤1 := by
    have hjn : (2:ℝ)+(j:ℝ)≤n := by exact_mod_cast (show 2+j≤n by omega)
    have hnn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    constructor
    · dsimp [F]; exact sub_nonneg.mpr ((div_le_one hnn).mpr hjn)
    · dsimp [F]; apply sub_le_self; positivity
  have hp0 : 0≤∏ j∈range r,F j := prod_nonneg fun j hj=>(hf j (mem_range.mp hj)).1
  have hp1 : (∏ j∈range r,F j)≤1 := prod_le_one (fun j hj=>(hf j (mem_range.mp hj)).1)
    (fun j hj=>(hf j (mem_range.mp hj)).2)
  refine ⟨hp0,hp1,?_⟩
  have hb (s : ℕ) (hs : s≤r) : 1-(∏ j∈range s,F j)≤(s:ℝ)*((r:ℝ)+2)/(n:ℝ) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [prod_range_succ,Nat.cast_succ]
      have hP : (∏ j∈range s,F j)≤1 :=
        prod_le_one (fun j hj=>(hf j (by have hh:=mem_range.mp hj; omega)).1)
          (fun j hj=>(hf j (by have hh:=mem_range.mp hj; omega)).2)
      have hs0 := ih (by omega)
      have hF := hf s (by omega)
      have hterm := mul_le_mul_of_nonneg_right hP (sub_nonneg.mpr hF.2)
      have he : 1-(∏ j∈range s,F j)*F s =
          (1-(∏ j∈range s,F j))+(∏ j∈range s,F j)*(1-F s) := by ring
      rw [he]
      have hFac : 1-F s≤((r:ℝ)+2)/(n:ℝ) := by
        dsimp [F]
        rw [sub_sub_cancel]
        apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ)≤n)
        have hsr : (s:ℝ)≤r := by exact_mod_cast (show s≤r by omega)
        linarith
      calc
        _ ≤ (s:ℝ)*((r:ℝ)+2)/(n:ℝ)+(1-F s) := add_le_add hs0 (by simpa using hterm)
        _ ≤ (s:ℝ)*((r:ℝ)+2)/(n:ℝ)+((r:ℝ)+2)/(n:ℝ) := add_le_add_right hFac _
        _ = _ := by ring
  exact hb r le_rfl

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def markedResidualLog (n c : ℕ) : ℝ := ((n-c:ℕ):ℝ)*Real.log (1-1/(n:ℝ))+1

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markedResidualLog_bound (n c : ℕ) (hn : c≤n) (hn2 : 2≤n) :
    |markedResidualLog n c|≤((c:ℝ)+2)/(n:ℝ) := by
  let u := 1/(n:ℝ)
  let m := ((n-c:ℕ):ℝ)
  have hnn : (0:ℝ)<n := by positivity
  have hu : 0≤u := by positivity
  have hu2 : u≤1/2 := by
    dsimp [u]
    apply (div_le_iff₀ hnn).mpr
    have h2 : (2:ℝ)≤n := by exact_mod_cast hn2
    linarith
  have hm0 : 0≤m := by positivity
  have hmn : m≤n := by dsimp [m]; exact_mod_cast Nat.sub_le n c
  have ht := leafLogTaylor_two hu hu2
  have hlog : |Real.log (1-u)+u|≤2*u^2 := by
    calc
      _ = |(Real.log (1-u)+u+u^2/2)-u^2/2| := by congr 1; ring
      _ ≤ |Real.log (1-u)+u+u^2/2|+|u^2/2| := abs_sub _ _
      _ ≤ 2*u^3+u^2/2 := by rw [abs_of_nonneg (by positivity : 0≤u^2/2)]; linarith
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg u) (show 0≤1-2*u by linarith)]
  have he : markedResidualLog n c = m*(Real.log (1-u)+u)+(c:ℝ)*u := by
    unfold markedResidualLog
    dsimp [u,m]
    rw [Nat.cast_sub hn]
    field_simp
    ring
  rw [he]
  calc
    _ ≤ |m*(Real.log (1-u)+u)|+|(c:ℝ)*u| := abs_add_le _ _
    _ ≤ m*(2*u^2)+(c:ℝ)*u := by
      rw [abs_mul,abs_of_nonneg hm0,abs_of_nonneg (by positivity : 0≤(c:ℝ)*u)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hlog hm0) _
    _ ≤ (n:ℝ)*(2*u^2)+(c:ℝ)*u := add_le_add_left
      (mul_le_mul_of_nonneg_right hmn (by positivity : 0≤2*u^2)) _
    _ = _ := by dsimp [u]; field_simp; ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markedResidualPower_bound (n c : ℕ) (hn : c+2≤n) :
    |(1-1/(n:ℝ))^(n-c)-Real.exp (-1)|≤2*((c:ℝ)+2)/(n:ℝ) := by
  let d := markedResidualLog n c
  have hnn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hc : (c:ℝ)+2≤n := by exact_mod_cast hn
  have hd := markedResidualLog_bound n c (by omega) (by omega)
  have hd1 : |d|≤1 := hd.trans ((div_le_one hnn).mpr hc)
  have hbase : 0<1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one hnn).mpr (by exact_mod_cast (show 1<n by omega)))
  have he : (1-1/(n:ℝ))^(n-c)=Real.exp (-1)*Real.exp d := by
    rw [←Real.exp_add]
    unfold d markedResidualLog
    rw [show -1+(((n-c:ℕ):ℝ)*Real.log (1-1/(n:ℝ))+1) =
      ((n-c:ℕ):ℝ)*Real.log (1-1/(n:ℝ)) by ring,Real.exp_nat_mul,Real.exp_log hbase]
  have hdexp : |Real.exp d-1|≤2*|d| := by
    have h := Real.abs_exp_sub_one_sub_id_le hd1
    have hsq : d^2≤|d| := by nlinarith [abs_nonneg d,sq_abs d,mul_nonneg (abs_nonneg d) (sub_nonneg.mpr hd1)]
    calc
      _ = |(Real.exp d-1-d)+d| := by congr 1; ring
      _ ≤ |Real.exp d-1-d|+|d| := abs_add_le _ _
      _ ≤ d^2+|d| := add_le_add_left h _
      _ ≤ _ := by linarith
  rw [he,←mul_sub_one,abs_mul,abs_of_pos (Real.exp_pos (-1))]
  have hExp : Real.exp (-1)≤1 := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  calc
    _ ≤ 1*|Real.exp d-1| := mul_le_mul_of_nonneg_right hExp (abs_nonneg _)
    _ ≤ _ := by simp only [one_mul]; calc
      _ ≤ 2*|d| := hdexp
      _ ≤ _ := by change |d|≤_ at hd; have hh := mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤2); exact hh.trans_eq (by ring)

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markedVertexProbability_factorization (n r : ℕ) :
    markedVertexProbability n r =
      (((n-2).descFactorial r:ℝ)/(n:ℝ)^r)*(1-1/(n:ℝ))^(n-2-r)/(r.factorial:ℝ) := by
  unfold markedVertexProbability
  have hdiv : ((n-2).choose r:ℝ)=((n-2).descFactorial r:ℝ)/(r.factorial:ℝ) := by
    have he := congrArg (fun a : ℕ=>(a:ℝ)) (Nat.descFactorial_eq_factorial_mul_choose (n-2) r)
    push_cast at he
    have hf : (r.factorial:ℝ)≠0 := by positivity
    apply (eq_div_iff hf).mpr
    linarith [he]
  rw [hdiv,div_pow,one_pow]
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markedVertexProbability_error_bound (n r : ℕ) (hn : r+4≤n) :
    |markedVertexProbability n r-boxPoissonMass r|≤
      ((r:ℝ)*((r:ℝ)+2)+2*((r:ℝ)+4))/(n:ℝ) := by
  let A := ((n-2).descFactorial r:ℝ)/(n:ℝ)^r
  let B := (1-1/(n:ℝ))^(n-2-r)
  let E := Real.exp (-1)
  let f := (r.factorial:ℝ)
  have hF := markedFallingProduct_bound n r (by omega)
  have h0 : 0≤A := hF.1
  have h1 : A≤1 := hF.2.1
  have hA : |A-1|≤(r:ℝ)*((r:ℝ)+2)/(n:ℝ) := by rw [abs_of_nonpos (sub_nonpos.mpr h1)]; linarith [hF.2.2]
  have hB : |B-E|≤2*((r:ℝ)+4)/(n:ℝ) := by
    have h := markedResidualPower_bound n (r+2) (by omega)
    dsimp [B,E]
    rw [show n-2-r=n-(r+2) by omega]
    push_cast at h
    convert h using 1; ring
  have hE : 0≤E ∧ E≤1 := ⟨(Real.exp_pos _).le,by
    dsimp [E]; rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)⟩
  have hf : 1≤f := by dsimp [f]; exact_mod_cast (Nat.factorial_pos r)
  have hf0 : 0<f := by linarith
  rw [markedVertexProbability_factorization n r,boxPoissonMass_formula]
  change |A*B/f-E/f|≤_
  rw [←sub_div,abs_div,abs_of_pos hf0]
  have hAB : |A*B-E|≤(r:ℝ)*((r:ℝ)+2)/(n:ℝ)+2*((r:ℝ)+4)/(n:ℝ) := by
    calc
      _ = |A*(B-E)+(A-1)*E| := by congr 1; ring
      _ ≤ |A*(B-E)|+|(A-1)*E| := abs_add_le _ _
      _ ≤ 1*|B-E|+|A-1| * 1 := by
        rw [abs_mul,abs_mul,abs_of_nonneg h0,abs_of_nonneg hE.1]
        exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hE.2 (abs_nonneg _))
      _ ≤ _ := by simp; linarith
  calc
    _ ≤ |A*B-E| := div_le_self (abs_nonneg _) hf
    _ ≤ _ := by convert hAB using 1; ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markedVertexProbability_bigO (r : ℕ) :
    (fun n : ℕ=>markedVertexProbability n r-boxPoissonMass r)=O[atTop](fun n : ℕ=>1/(n:ℝ)) := by
  apply IsBigO.of_bound ((r:ℝ)*((r:ℝ)+2)+2*((r:ℝ)+4))
  filter_upwards [eventually_ge_atTop (r+4)] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/(n:ℝ))]
  simpa only [div_eq_mul_inv,one_mul] using markedVertexProbability_error_bound n r hn

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markedTypeMean_scaled_error_bound (n r : ℕ) (hn : r+4≤n) :
    |((n:ℝ)*boxPoissonMass r-markedTypeMean n r)/Real.sqrt n|≤
      ((r:ℝ)*((r:ℝ)+2)+2*((r:ℝ)+4))/(Real.sqrt n) := by
  rw [markedTypeMean_exact n r (by omega),←mul_sub,abs_div,abs_mul,abs_sub_comm,
    abs_of_nonneg (by positivity : 0≤(n:ℝ)),abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := markedVertexProbability_error_bound n r hn
  have hnn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left h hnn.le).trans_eq ?_) (Real.sqrt_nonneg _)
  field_simp

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markedTypeMean_scaled_error_limit (r : ℕ) :
    Tendsto (fun n : ℕ=>((n:ℝ)*boxPoissonMass r-markedTypeMean n r)/Real.sqrt n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ=>((r:ℝ)*((r:ℝ)+2)+2*((r:ℝ)+4))/Real.sqrt n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul ((r:ℝ)*((r:ℝ)+2)+2*((r:ℝ)+4))
  refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ hlim
  filter_upwards [eventually_ge_atTop (r+4)] with n hn
  exact markedTypeMean_scaled_error_bound n r hn

/-- The deterministic shift from Poisson mean to the true uniform tree mean. Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def markedCenterShift (J : Finset ℕ) (n : ℕ) : EuclideanSpace ℝ (↥J) :=
  WithLp.toLp 2 (fun r : ↥J=>((n:ℝ)*boxPoissonMass r-markedTypeMean n r)/Real.sqrt n)

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def centeredTrueOccupancyMark (J : Finset ℕ) (n : ℕ) (a : Fin n→ℕ) : EuclideanSpace ℝ (↥J) :=
  WithLp.toLp 2 (fun r : ↥J=>((occupancyMarkCount n a r:ℝ)-markedTypeMean n r)/Real.sqrt n)

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem centeredTrueOccupancyMark_translate (J : Finset ℕ) (n : ℕ) (a : Fin n→ℕ) :
    centeredTrueOccupancyMark J n a=normalizedOccupancyMark J n a+markedCenterShift J n := by
  ext r
  simp only [centeredTrueOccupancyMark,normalizedOccupancyMark,markedCenterShift,PiLp.toLp_apply,
    PiLp.add_apply]
  ring

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
def trueCenteredMarkedTreeProbability (J : Finset ℕ) (n : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (↥J)) :=
  ⟨((jointTreePMF n n).toMeasure).map (centeredTrueOccupancyMark J n),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markedCenterShift_inner_limit (J : Finset ℕ) (x : EuclideanSpace ℝ (↥J)) :
    Tendsto (fun n : ℕ=>⟪markedCenterShift J n,x⟫_ℝ) atTop (𝓝 0) := by
  have he (n : ℕ) : ⟪markedCenterShift J n,x⟫_ℝ=∑ r : ↥J,
      x.ofLp r*(((n:ℝ)*boxPoissonMass r-markedTypeMean n r)/Real.sqrt n) := by
    rw [PiLp.inner_apply]
    rfl
  simp_rw [he]
  have h := tendsto_finset_sum (univ : Finset (↥J)) (fun r _=>
    (markedTypeMean_scaled_error_limit (r:ℕ)).const_mul (x.ofLp r))
  simpa using h

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem trueCenteredMarkedTreeProbability_map (J : Finset ℕ) (n : ℕ) :
    (trueCenteredMarkedTreeProbability J n : Measure _)=
      (markedTreeProbability J n : Measure _).map (fun x=>x+markedCenterShift J n) := by
  change ((jointTreePMF n n).toMeasure).map (centeredTrueOccupancyMark J n)=
    (((jointTreePMF n n).toMeasure).map (normalizedOccupancyMark J n)).map (fun x=>x+markedCenterShift J n)
  rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
  congr
  ext a r
  exact congrArg (fun x : EuclideanSpace ℝ (↥J)=>x.ofLp r)
    (centeredTrueOccupancyMark_translate J n a)

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem trueCenteredMarkedTree_joint_gaussian_limit (J : Finset ℕ) :
    Tendsto (trueCenteredMarkedTreeProbability J) atTop (𝓝 (centeredMarkGaussian J)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro x
  have h := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (markedTree_joint_gaussian_limit J) x
  have hphase : Tendsto (fun n : ℕ=>Complex.exp ((⟪markedCenterShift J n,x⟫_ℝ:ℝ)*Complex.I))
      atTop (𝓝 1) := by
    have hc : Continuous (fun u : ℝ=>Complex.exp ((u:ℂ)*Complex.I)) := by fun_prop
    convert hc.continuousAt.tendsto.comp (markedCenterShift_inner_limit J x) using 1; simp
  have ht := h.mul hphase
  simp only [mul_one] at ht
  apply ht.congr
  intro n
  rw [trueCenteredMarkedTreeProbability_map,charFun_map_add_const]

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem degreeMarkCount_actual_occupancy (n : ℕ) (T : LabelledTree (Fin n)) (r : ℕ) :
    degreeMarkCount n T r=occupancyMarkCount n (fun i=>T.val.degree i-1) r := rfl

/-- Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem unscaledConditionalFourier_denominator_ne_zero (J : Finset ℕ) (n m : ℕ) (hn : 0<n) :
    (∫ θ : ℝ in -Real.pi..Real.pi, unscaledConditionalFourier J (fun _=>0) n m θ) ≠ 0 := by
  rw [unscaledConditionalFourier_denominator]
  exact mul_ne_zero (by exact_mod_cast (show (2*Real.pi:ℝ)≠0 by positivity))
    (by exact_mod_cast (actualPoissonTotalMass_positive n m hn).ne')

/-- The theorem's two centerings, and its true positive-definite Gaussian covariance. Math Workspace anchor: h-14e3f2957a5bfbc0 -/
theorem markedTree_conditional_joint_CLT (J : Finset ℕ) :
    (markSigmaMatrix J).PosDef ∧
    Tendsto (markedTreeProbability J) atTop (𝓝 (centeredMarkGaussian J)) ∧
    Tendsto (trueCenteredMarkedTreeProbability J) atTop (𝓝 (centeredMarkGaussian J)) :=
  ⟨markSigmaMatrix_posDef J,markedTree_joint_gaussian_limit J,trueCenteredMarkedTree_joint_gaussian_limit J⟩

end
end MathLibrary.AnalyticCombinatorics
