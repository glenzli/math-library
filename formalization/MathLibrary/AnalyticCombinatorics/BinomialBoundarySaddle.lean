import MathLibrary.AnalyticCombinatorics.PolynomialTiltRadius
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter Set
open scoped Classical Topology Asymptotics
noncomputable section

/-- The actual positive support of the polynomial P=1+X. Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
def bernoulliTiltSupport : PositiveTiltSupport where
  J := {0,1}
  c := fun _=>1
  card_gt_one := by decide
  positive := by intro j hj; norm_num

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem bernoulliTiltPolynomial :
    tiltPolynomial bernoulliTiltSupport=1+Polynomial.X := by
  simp [tiltPolynomial,bernoulliTiltSupport,Finset.sum_insert,Polynomial.monomial_one_one_eq_X]

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem bernoulliTilt_eval (r : ℝ) :
    (tiltPolynomial bernoulliTiltSupport).eval r=1+r := by
  rw [bernoulliTiltPolynomial]
  simp

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem bernoulliTilt_mass_zero (r : ℝ) :
    tiltRadiusMass bernoulliTiltSupport r 0=1/(1+r) := by
  rw [tiltRadiusMass,bernoulliTilt_eval]
  simp [bernoulliTiltSupport]

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem bernoulliTilt_mass_one (r : ℝ) :
    tiltRadiusMass bernoulliTiltSupport r 1=r/(1+r) := by
  rw [tiltRadiusMass,bernoulliTilt_eval]
  simp [bernoulliTiltSupport]

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem bernoulliTilt_mean (r : ℝ) :
    tiltRadiusMean bernoulliTiltSupport r=r/(1+r) := by
  unfold tiltRadiusMean
  change (∑ j∈({0,1}:Finset ℕ),(j:ℝ)*tiltRadiusMass bernoulliTiltSupport r j)=_
  simp [Finset.sum_insert,bernoulliTilt_mass_zero,bernoulliTilt_mass_one]

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem bernoulliTilt_variance (r : ℝ) (hr : 0<r) :
    tiltRadiusVariance bernoulliTiltSupport r=
      (r/(1+r))*(1-r/(1+r)) := by
  unfold tiltRadiusVariance
  change (∑ j∈({0,1}:Finset ℕ),tiltRadiusMass bernoulliTiltSupport r j*
    ((j:ℝ)-tiltRadiusMean bernoulliTiltSupport r)^2)=_
  simp [Finset.sum_insert,bernoulliTilt_mass_zero,bernoulliTilt_mass_one,bernoulliTilt_mean]
  have hd : 1+r≠0 := by linarith
  field_simp [hd]
  ring

/-- Exact coefficient, for every n, rather than a Gaussian
approximation. Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundary_actualCoeff (n : ℕ) :
    ((tiltPolynomial bernoulliTiltSupport)^n).coeff 1=(n:ℝ) := by
  rw [bernoulliTiltPolynomial,Polynomial.coeff_one_add_X_pow,Nat.choose_one_right]

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
def binomialBoundaryRadius (n : ℕ) : ℝ := 1/((n:ℝ)-1)
/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
def binomialBoundaryP (n : ℕ) : ℝ := 1/(n:ℝ)

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundaryRadius_pos (n : ℕ) (hn : 2≤n) : 0<binomialBoundaryRadius n := by
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  unfold binomialBoundaryRadius
  exact div_pos (by norm_num) (by linarith)

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundary_mean (n : ℕ) (hn : 2≤n) :
    tiltRadiusMean bernoulliTiltSupport (binomialBoundaryRadius n)=binomialBoundaryP n := by
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hd : (n:ℝ)-1≠0 := by linarith
  rw [bernoulliTilt_mean,binomialBoundaryRadius,binomialBoundaryP]
  field_simp [hd,show (n:ℝ)≠0 by linarith]
  ring

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundary_matching_unique (n : ℕ) (hn : 2≤n) {r : ℝ}
    (hr : 0<r) (hm : tiltRadiusMean bernoulliTiltSupport r=binomialBoundaryP n) :
    r=binomialBoundaryRadius n := by
  exact (tiltRadiusMean_strictMono bernoulliTiltSupport).injOn hr
    (binomialBoundaryRadius_pos n hn) (hm.trans (binomialBoundary_mean n hn).symm)

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundary_totalVariance (n : ℕ) (hn : 2≤n) :
    (n:ℝ)*tiltRadiusVariance bernoulliTiltSupport (binomialBoundaryRadius n)=1-1/(n:ℝ) := by
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  rw [bernoulliTilt_variance _ (binomialBoundaryRadius_pos n hn),←bernoulliTilt_mean,
    binomialBoundary_mean n hn,binomialBoundaryP]
  field_simp [show (n:ℝ)≠0 by linarith]

/-- The actual lattice span of the Bernoulli support is one. Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem bernoulliTilt_span :
    (({0,1}:Finset ℕ).image (fun j=>j-tiltMin bernoulliTiltSupport)).gcd id=1 := by
  have hmin : tiltMin bernoulliTiltSupport=0 := by
    exact Nat.eq_zero_of_le_zero (tiltMin_le bernoulliTiltSupport (by decide))
  simp [hmin]

/-- The literal leading term of (20.3) evaluated at the matching
radius of the boundary coefficient, with k=1 and h=1. Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
def binomialBoundarySaddleMain (n : ℕ) : ℝ :=
  ((tiltPolynomial bernoulliTiltSupport).eval (binomialBoundaryRadius n))^n *
    (binomialBoundaryRadius n)⁻¹/
      Real.sqrt (2*Real.pi*(n:ℝ)*tiltRadiusVariance bernoulliTiltSupport (binomialBoundaryRadius n))

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundarySaddle_exact (n : ℕ) (hn : 2≤n) :
    binomialBoundarySaddleMain n=
      (1+1/((n:ℝ)-1))^n*((n:ℝ)-1)/Real.sqrt (2*Real.pi*(1-1/(n:ℝ))) := by
  unfold binomialBoundarySaddleMain
  rw [mul_assoc (2*Real.pi),binomialBoundary_totalVariance n hn,bernoulliTilt_eval,
    binomialBoundaryRadius]
  simp

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundaryP_limit : Tendsto binomialBoundaryP atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat 1

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundaryRadius_limit : Tendsto binomialBoundaryRadius atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ=>(n:ℝ)-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ=>1/((n:ℝ)-1)) atTop (𝓝 0)
  simpa [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp h

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundary_totalVariance_limit :
    Tendsto (fun n : ℕ=>(n:ℝ)*tiltRadiusVariance bernoulliTiltSupport (binomialBoundaryRadius n))
      atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ=>1-binomialBoundaryP n) atTop (𝓝 1) := by
    simpa using binomialBoundaryP_limit.const_sub 1
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  exact (binomialBoundary_totalVariance n hn).symm

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundary_nRadius_limit :
    Tendsto (fun n : ℕ=>(n:ℝ)*binomialBoundaryRadius n) atTop (𝓝 1) := by
  have h : Tendsto (fun n=>1+binomialBoundaryRadius n) atTop (𝓝 1) := by
    simpa using binomialBoundaryRadius_limit.const_add 1
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  unfold binomialBoundaryRadius
  field_simp [show (n:ℝ)-1≠0 by linarith]
  ring

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundary_exp_limit :
    Tendsto (fun n : ℕ=>(1+binomialBoundaryRadius n)^n) atTop (𝓝 (Real.exp 1)) :=
  Real.tendsto_one_add_pow_exp_of_tendsto binomialBoundary_nRadius_limit

/-- The spurious saddle main term has a non-unit factor relative to
the true coefficient n. Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundarySaddle_ratio_limit :
    Tendsto (fun n : ℕ=>binomialBoundarySaddleMain n/
      (((tiltPolynomial bernoulliTiltSupport)^n).coeff 1)) atTop
      (𝓝 (Real.exp 1/Real.sqrt (2*Real.pi))) := by
  have hV : Tendsto (fun n : ℕ=>1-binomialBoundaryP n) atTop (𝓝 1) := by
    simpa using binomialBoundaryP_limit.const_sub 1
  have hd : Tendsto (fun n => Real.sqrt (2*Real.pi*(1-binomialBoundaryP n))) atTop
      (𝓝 (Real.sqrt (2*Real.pi))) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp (hV.const_mul (2*Real.pi)))
    simpa [Function.comp_def] using h
  have h := (binomialBoundary_exp_limit.mul hV).div hd (by positivity)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  change (1+binomialBoundaryRadius n)^n*(1-binomialBoundaryP n)/
    Real.sqrt (2*Real.pi*(1-binomialBoundaryP n))=
      binomialBoundarySaddleMain n/(((tiltPolynomial bernoulliTiltSupport)^n).coeff 1)
  rw [binomialBoundarySaddle_exact n hn,binomialBoundary_actualCoeff,
    binomialBoundaryP,binomialBoundaryRadius]
  have hp : 0<1-1/(n:ℝ) := by
    rw [sub_pos,div_lt_one (by linarith : 0<(n:ℝ))]
    linarith
  have hroot : 0<Real.sqrt (2*Real.pi*(1-1/(n:ℝ))) :=
    Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos) hp)
  field_simp [show (n:ℝ)≠0 by linarith,hroot.ne']

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundarySaddle_constant_gt_one :
    1<Real.exp 1/Real.sqrt (2*Real.pi) := by
  have hp : 0<2*Real.pi := by positivity
  have hs : (Real.sqrt (2*Real.pi))^2=2*Real.pi := Real.sq_sqrt hp.le
  have hE : (Real.exp 1)^2>2*Real.pi := by
    nlinarith [Real.exp_one_gt_d9,Real.pi_lt_d2,sq_nonneg (Real.exp 1-2.7182818283)]
  have hlt : Real.sqrt (2*Real.pi)<Real.exp 1 := by
    by_contra! hh
    have hh' := pow_le_pow_left₀ (Real.exp_pos 1).le hh 2
    linarith
  exact (lt_div_iff₀ (Real.sqrt_pos.2 hp)).mpr (by simpa using hlt)

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundarySaddle_exact_asymptotic :
    binomialBoundarySaddleMain ~[atTop]
      (fun n : ℕ=>(Real.exp 1/Real.sqrt (2*Real.pi))*(n:ℝ)) := by
  have hC : Real.exp 1/Real.sqrt (2*Real.pi)≠0 := by positivity
  have h := binomialBoundarySaddle_ratio_limit.div_const (Real.exp 1/Real.sqrt (2*Real.pi))
  rw [div_self hC] at h
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply h.congr'
  exact Filter.Eventually.of_forall (fun n=>by
    simp [binomialBoundary_actualCoeff,div_div,mul_comm])

/-- Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundary_no_positive_uniform_radius :
    ¬∃ L : ℝ,0<L ∧ ∀ᶠ n in atTop,L≤binomialBoundaryRadius n := by
  rintro ⟨L,hL,h⟩
  have hh := binomialBoundaryRadius_limit.eventually (gt_mem_nhds hL)
  obtain ⟨n,hn⟩ := (h.and hh).exists
  exact (not_lt_of_ge hn.1) hn.2

/-- A falsely uniform relative asymptotic would force the ratio to one.
Its actual limit is strictly larger. Math Workspace anchor: h-c0ea30b8e65fb7e7 -/
theorem binomialBoundarySaddle_not_asymptotic :
    ¬(binomialBoundarySaddleMain ~[atTop]
      (fun n : ℕ=>((tiltPolynomial bernoulliTiltSupport)^n).coeff 1)) := by
  intro h
  have hnz : ∀ᶠ n : ℕ in atTop,((tiltPolynomial bernoulliTiltSupport)^n).coeff 1≠0 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [binomialBoundary_actualCoeff]
    exact_mod_cast (show n≠0 by omega)
  have hh := (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp h
  have he : Real.exp 1/Real.sqrt (2*Real.pi)=1 :=
    tendsto_nhds_unique binomialBoundarySaddle_ratio_limit hh
  linarith [binomialBoundarySaddle_constant_gt_one]

end
end MathLibrary.AnalyticCombinatorics
