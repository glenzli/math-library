import MathLibrary.AnalyticCombinatorics.BinomialInteriorSaddle
import Mathlib.Algebra.Polynomial.Expand

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter Set
open scoped Classical Topology
noncomputable section

/-- Actual doubled support, with sizes 0 and 2. Math Workspace anchor: h-c51280e311a9f09d -/
def evenBernoulliTiltSupport : PositiveTiltSupport where
  J := {0,2}
  c := fun _=>1
  card_gt_one := by decide
  positive := by intro j hj; norm_num

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBernoulliTiltPolynomial :
    tiltPolynomial evenBernoulliTiltSupport=1+(Polynomial.X:Polynomial ℝ)^2 := by
  simp [tiltPolynomial,evenBernoulliTiltSupport,Finset.sum_insert,Polynomial.monomial_one_right_eq_X_pow]

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBernoulliTilt_eval (r : ℝ) :
    (tiltPolynomial evenBernoulliTiltSupport).eval r=1+r^2 := by
  rw [evenBernoulliTiltPolynomial]
  simp

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBernoulliTilt_span :
    (({0,2}:Finset ℕ).image (fun j=>j-tiltMin evenBernoulliTiltSupport)).gcd id=2 := by
  have hmin : tiltMin evenBernoulliTiltSupport=0 := by
    exact Nat.eq_zero_of_le_zero (tiltMin_le evenBernoulliTiltSupport (by decide))
  simp [hmin]

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBernoulli_mass_zero (r : ℝ) :
    tiltRadiusMass evenBernoulliTiltSupport r 0=1/(1+r^2) := by
  rw [tiltRadiusMass,evenBernoulliTilt_eval]
  simp [evenBernoulliTiltSupport]

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBernoulli_mass_two (r : ℝ) :
    tiltRadiusMass evenBernoulliTiltSupport r 2=r^2/(1+r^2) := by
  rw [tiltRadiusMass,evenBernoulliTilt_eval]
  simp [evenBernoulliTiltSupport]

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBernoulliTilt_mean (r : ℝ) :
    tiltRadiusMean evenBernoulliTiltSupport r=2*tiltRadiusMean bernoulliTiltSupport (r^2) := by
  unfold tiltRadiusMean
  change (∑ j∈({0,2}:Finset ℕ),(j:ℝ)*tiltRadiusMass evenBernoulliTiltSupport r j)=
    2*∑ j∈({0,1}:Finset ℕ),(j:ℝ)*tiltRadiusMass bernoulliTiltSupport (r^2) j
  simp [Finset.sum_insert,evenBernoulli_mass_zero,evenBernoulli_mass_two,
    bernoulliTilt_mass_zero,bernoulliTilt_mass_one]

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBernoulliTilt_variance (r : ℝ) :
    tiltRadiusVariance evenBernoulliTiltSupport r=
      4*tiltRadiusVariance bernoulliTiltSupport (r^2) := by
  unfold tiltRadiusVariance
  change (∑ j∈({0,2}:Finset ℕ),tiltRadiusMass evenBernoulliTiltSupport r j*
    ((j:ℝ)-tiltRadiusMean evenBernoulliTiltSupport r)^2)=
      4*∑ j∈({0,1}:Finset ℕ),tiltRadiusMass bernoulliTiltSupport (r^2) j*
        ((j:ℝ)-tiltRadiusMean bernoulliTiltSupport (r^2))^2
  rw [evenBernoulliTilt_mean]
  simp [Finset.sum_insert,evenBernoulli_mass_zero,evenBernoulli_mass_two,
    bernoulliTilt_mass_zero,bernoulliTilt_mass_one]
  ring

/-- The genuine coefficient at the original integer degree, including
the forbidden odd degrees. Math Workspace anchor: h-c51280e311a9f09d -/
def evenBinomialActual (n k : ℕ) : ℝ :=
  ((tiltPolynomial evenBernoulliTiltSupport)^n).coeff k

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomial_expand (n : ℕ) :
    (tiltPolynomial evenBernoulliTiltSupport)^n=
      Polynomial.expand ℝ 2 ((tiltPolynomial bernoulliTiltSupport)^n) := by
  rw [map_pow,bernoulliTiltPolynomial,evenBernoulliTiltPolynomial,map_add,map_one,Polynomial.expand_X]

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomial_odd_zero (n k : ℕ) (hk : ¬2∣k) :
    evenBinomialActual n k=0 := by
  rw [evenBinomialActual,evenBinomial_expand,Polynomial.coeff_expand (by decide : 0<2),
    if_neg hk]

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomial_odd_mod_zero (n k : ℕ) (hk : k%2=1) :
    evenBinomialActual n k=0 := by
  apply evenBinomial_odd_zero
  intro hd
  have hm : k%2=0 := Nat.mod_eq_zero_of_dvd hd
  omega

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomial_even_eq (n j : ℕ) :
    evenBinomialActual n (2*j)=binomialInteriorActual n j := by
  rw [evenBinomialActual,evenBinomial_expand,Polynomial.coeff_expand_mul' (by decide : 0<2),
    binomialInteriorActual]

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomial_even_choose (n j : ℕ) :
    evenBinomialActual n (2*j)=(n.choose j:ℝ) := by
  rw [evenBinomial_even_eq,binomialInteriorActual_choose]

/-- Math Workspace anchor: h-c51280e311a9f09d -/
def evenBinomialRadius (n j : ℕ) : ℝ := Real.sqrt (binomialInteriorRadius n j)

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomialRadius_square (n j : ℕ) (hj : 0<j) (hjn : j<n) :
    (evenBinomialRadius n j)^2=binomialInteriorRadius n j :=
  Real.sq_sqrt (binomialInterior_matching n j hj hjn).1.le

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomial_matching (n j : ℕ) (hj : 0<j) (hjn : j<n) :
    0<evenBinomialRadius n j ∧
      tiltRadiusMean evenBernoulliTiltSupport (evenBinomialRadius n j)=2*binomialInteriorP n j := by
  refine ⟨Real.sqrt_pos.2 (binomialInterior_matching n j hj hjn).1,?_⟩
  rw [evenBernoulliTilt_mean,evenBinomialRadius_square n j hj hjn,
    (binomialInterior_matching n j hj hjn).2]

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomialRadius_square_pq (n j : ℕ) (hj : 0<j) (hjn : j<n) :
    (evenBinomialRadius n j)^2=binomialInteriorP n j/binomialInteriorQ n j := by
  rw [evenBinomialRadius_square n j hj hjn,binomialInteriorRadius]

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomial_mean_target (n j : ℕ) (hj : 0<j) (hjn : j<n) :
    tiltRadiusMean evenBernoulliTiltSupport (evenBinomialRadius n j)=((2*j:ℕ):ℝ)/(n:ℝ) := by
  rw [(evenBinomial_matching n j hj hjn).2,binomialInteriorP,Nat.cast_mul,Nat.cast_ofNat,
    mul_div_assoc]

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomial_matching_unique (n j : ℕ) (hj : 0<j) (hjn : j<n)
    (r : ℝ) (hr : 0<r) (hm : tiltRadiusMean evenBernoulliTiltSupport r=2*binomialInteriorP n j) :
    r=evenBinomialRadius n j :=
  (tiltRadiusMean_strictMono evenBernoulliTiltSupport).injOn hr
    (evenBinomial_matching n j hj hjn).1
    (hm.trans (evenBinomial_matching n j hj hjn).2.symm)

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomial_variance (n j : ℕ) (hj : 0<j) (hjn : j<n) :
    tiltRadiusVariance evenBernoulliTiltSupport (evenBinomialRadius n j)=
      4*(binomialInteriorP n j*binomialInteriorQ n j) := by
  rw [evenBernoulliTilt_variance,evenBinomialRadius_square n j hj hjn,
    binomialInterior_variance n j hj hjn]

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomial_sqrtVariance_scale (n j : ℕ) (hj : 0<j) (hjn : j<n) :
    Real.sqrt (2*Real.pi*(n:ℝ)*tiltRadiusVariance evenBernoulliTiltSupport (evenBinomialRadius n j))=
      2*Real.sqrt (2*Real.pi*(n:ℝ)*
        tiltRadiusVariance bernoulliTiltSupport (binomialInteriorRadius n j)) := by
  rw [evenBernoulliTilt_variance,evenBinomialRadius_square n j hj hjn]
  rw [show 2*Real.pi*(n:ℝ)*(4*tiltRadiusVariance bernoulliTiltSupport (binomialInteriorRadius n j))=
    4*(2*Real.pi*(n:ℝ)*tiltRadiusVariance bernoulliTiltSupport (binomialInteriorRadius n j)) by ring]
  rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : 0≤(2:ℝ))]]

/-- Literal coefficient leading term of (20.3), including the actual
lattice-span factor two. Math Workspace anchor: h-c51280e311a9f09d -/
def evenBinomialSaddleMain (n j : ℕ) : ℝ :=
  2*((tiltPolynomial evenBernoulliTiltSupport).eval (evenBinomialRadius n j))^n*
    ((evenBinomialRadius n j)^(2*j))⁻¹ /
      Real.sqrt (2*Real.pi*(n:ℝ)*tiltRadiusVariance evenBernoulliTiltSupport (evenBinomialRadius n j))

/-- Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomialSaddleMain_eq (n j : ℕ) (hj : 0<j) (hjn : j<n) :
    evenBinomialSaddleMain n j=binomialInteriorMain n j := by
  rw [evenBinomialSaddleMain,evenBinomial_sqrtVariance_scale n j hj hjn,
    evenBernoulliTilt_eval,pow_mul,evenBinomialRadius_square n j hj hjn,
    ←bernoulliTilt_eval]
  rw [show 2*((tiltPolynomial bernoulliTiltSupport).eval (binomialInteriorRadius n j))^n*
    ((binomialInteriorRadius n j)^j)⁻¹=
      2*(((tiltPolynomial bernoulliTiltSupport).eval (binomialInteriorRadius n j))^n*
        ((binomialInteriorRadius n j)^j)⁻¹) by ring]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]
  exact binomialInterior_saddleMain_exact n j hj hjn

/-- Dropping the span would reduce the exact leading term by one half,
even before taking any asymptotic limit. Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomial_omit_span_half (n j : ℕ) (hj : 0<j) (hjn : j<n) :
    (((tiltPolynomial evenBernoulliTiltSupport).eval (evenBinomialRadius n j))^n*
      ((evenBinomialRadius n j)^(2*j))⁻¹ /
        Real.sqrt (2*Real.pi*(n:ℝ)*tiltRadiusVariance evenBernoulliTiltSupport (evenBinomialRadius n j)))=
      binomialInteriorMain n j/2 := by
  have h := evenBinomialSaddleMain_eq n j hj hjn
  unfold evenBinomialSaddleMain at h
  rw [mul_assoc,mul_div_assoc] at h
  linarith

/-- Actual even coefficients have the same uniformly quantified binomial
remainder under the fixed interior condition p=j/n. Math Workspace anchor: h-c51280e311a9f09d -/
theorem evenBinomial_uniform_factorization (eps : ℝ) (heps : 0<eps) (n j : ℕ)
    (hj : 0<j) (hjn : j<n) (hpε : eps≤binomialInteriorP n j)
    (hqε : eps≤binomialInteriorQ n j) :
    ∃ E : ℝ,evenBinomialActual n (2*j)=evenBinomialSaddleMain n j*(1+E) ∧
      |E|≤(2*((1+2/eps)/12))/(n:ℝ) := by
  rw [evenBinomial_even_eq,evenBinomialSaddleMain_eq n j hj hjn]
  exact binomialInterior_uniform_factorization eps heps n j hj hjn hpε hqε

end
end MathLibrary.AnalyticCombinatorics
