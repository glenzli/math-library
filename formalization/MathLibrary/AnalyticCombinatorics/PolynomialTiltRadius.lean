import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.ENNReal.BigOperators

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter Set
open scoped Classical Topology ENNReal
noncomputable section

/-- Arbitrary finite support of nonnegative integer sizes with strictly
positive coefficients and at least two distinct sizes. Math Workspace anchor: h-811e479c2b3f3af0 -/
structure PositiveTiltSupport where
  J : Finset ℕ
  c : ℕ→ℝ
  card_gt_one : 1<J.card
  positive : ∀ j∈J,0<c j

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem PositiveTiltSupport.nonempty (S : PositiveTiltSupport) : S.J.Nonempty :=
  Finset.card_pos.mp (by have := S.card_gt_one; omega)

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
def tiltMin (S : PositiveTiltSupport) : ℕ := S.J.min' S.nonempty
/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
def tiltMax (S : PositiveTiltSupport) : ℕ := S.J.max' S.nonempty

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltMin_mem (S : PositiveTiltSupport) : tiltMin S∈S.J := Finset.min'_mem _ _
/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltMax_mem (S : PositiveTiltSupport) : tiltMax S∈S.J := Finset.max'_mem _ _
/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltMin_le (S : PositiveTiltSupport) {j : ℕ} (hj : j∈S.J) : tiltMin S≤j :=
  Finset.min'_le _ _ hj
/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem le_tiltMax (S : PositiveTiltSupport) {j : ℕ} (hj : j∈S.J) : j≤tiltMax S :=
  Finset.le_max' _ _ hj
/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltMin_lt_max (S : PositiveTiltSupport) : tiltMin S<tiltMax S :=
  Finset.min'_lt_max'_of_card S.J S.card_gt_one

/-- The genuine finite polynomial, not simply an arbitrary positive
function. The radius law is a finite actual normalized probability. Math Workspace anchor: h-811e479c2b3f3af0 -/
def tiltPolynomial (S : PositiveTiltSupport) : Polynomial ℝ :=
  ∑ j∈S.J,Polynomial.monomial j (S.c j)

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltPolynomial_eval (S : PositiveTiltSupport) (r : ℝ) :
    (tiltPolynomial S).eval r=∑ j∈S.J,S.c j*r^j := by
  simp [tiltPolynomial,Polynomial.eval_finset_sum,Polynomial.eval_monomial]

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltPolynomial_positive (S : PositiveTiltSupport) (r : ℝ) (hr : 0<r) :
    0<(tiltPolynomial S).eval r := by
  rw [tiltPolynomial_eval]
  exact sum_pos (fun j hj=>mul_pos (S.positive j hj) (pow_pos hr _)) S.nonempty

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
def tiltRadiusMass (S : PositiveTiltSupport) (r : ℝ) (j : ℕ) : ℝ :=
  S.c j*r^j/(tiltPolynomial S).eval r

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltRadiusMass_pos (S : PositiveTiltSupport) (r : ℝ) (hr : 0<r)
    (j : ℕ) (hj : j∈S.J) : 0<tiltRadiusMass S r j :=
  div_pos (mul_pos (S.positive j hj) (pow_pos hr _)) (tiltPolynomial_positive S r hr)

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltRadiusMass_sum (S : PositiveTiltSupport) (r : ℝ) (hr : 0<r) :
    ∑ j∈S.J,tiltRadiusMass S r j=1 := by
  unfold tiltRadiusMass
  rw [←Finset.sum_div,←tiltPolynomial_eval,div_self (tiltPolynomial_positive S r hr).ne']

/-- Actual PMF on the finite support. Its atom masses agree exactly with
the source c_j r^j/P(r). Math Workspace anchor: h-811e479c2b3f3af0 -/
def tiltRadiusPMF (S : PositiveTiltSupport) (r : ℝ) (hr : 0<r) : PMF ↥S.J :=
  PMF.ofFintype (fun j=>ENNReal.ofReal (tiltRadiusMass S r j.val)) (by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>(tiltRadiusMass_pos S r hr j.val j.prop).le)]
    have h : (∑ j : ↥S.J,tiltRadiusMass S r j.val)=∑ j∈S.J,tiltRadiusMass S r j := by
      exact Finset.sum_attach S.J (tiltRadiusMass S r)
    rw [h,tiltRadiusMass_sum S r hr,ENNReal.ofReal_one])

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltRadiusPMF_mass (S : PositiveTiltSupport) (r : ℝ) (hr : 0<r) (j : ↥S.J) :
    (tiltRadiusPMF S r hr j).toReal=tiltRadiusMass S r j.val := by
  rw [tiltRadiusPMF,PMF.ofFintype_apply,ENNReal.toReal_ofReal (tiltRadiusMass_pos S r hr _ j.prop).le]

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
def tiltRadiusMean (S : PositiveTiltSupport) (r : ℝ) : ℝ :=
  ∑ j∈S.J,(j:ℝ)*tiltRadiusMass S r j
/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
def tiltRadiusVariance (S : PositiveTiltSupport) (r : ℝ) : ℝ :=
  ∑ j∈S.J,tiltRadiusMass S r j*((j:ℝ)-tiltRadiusMean S r)^2

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltRadiusMean_actual (S : PositiveTiltSupport) (r : ℝ) (hr : 0<r) :
    (∑ j : ↥S.J,(j.val:ℝ)*(tiltRadiusPMF S r hr j).toReal)=tiltRadiusMean S r := by
  simp_rw [tiltRadiusPMF_mass]
  exact sum_attach S.J (fun j=>(j:ℝ)*tiltRadiusMass S r j)

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltRadiusVariance_actual (S : PositiveTiltSupport) (r : ℝ) (hr : 0<r) :
    (∑ j : ↥S.J,(tiltRadiusPMF S r hr j).toReal*((j.val:ℝ)-tiltRadiusMean S r)^2)=
      tiltRadiusVariance S r := by
  simp_rw [tiltRadiusPMF_mass]
  exact sum_attach S.J (fun j=>tiltRadiusMass S r j*((j:ℝ)-tiltRadiusMean S r)^2)

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltRadiusMean_formula (S : PositiveTiltSupport) (r : ℝ) :
    tiltRadiusMean S r=r*(tiltPolynomial S).derivative.eval r/(tiltPolynomial S).eval r := by
  unfold tiltRadiusMean tiltRadiusMass
  simp_rw [←mul_div_assoc]
  rw [←Finset.sum_div]
  congr 1
  simp only [tiltPolynomial,Polynomial.derivative_sum,Polynomial.derivative_monomial,
    Polynomial.eval_finset_sum,Polynomial.eval_monomial,mul_sum]
  apply sum_congr rfl
  intro j hj
  cases j with
  | zero => simp
  | succ j => simp [pow_succ]; ring

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
def tiltLogWeight (S : PositiveTiltSupport) (t : ℝ) (j : ℕ) : ℝ :=
  S.c j*Real.exp (t*(j:ℝ))
/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
def tiltLogZ (S : PositiveTiltSupport) (t : ℝ) : ℝ := ∑ j∈S.J,tiltLogWeight S t j
/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
def tiltLogN (S : PositiveTiltSupport) (t : ℝ) : ℝ := ∑ j∈S.J,(j:ℝ)*tiltLogWeight S t j
/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
def tiltLogN2 (S : PositiveTiltSupport) (t : ℝ) : ℝ := ∑ j∈S.J,(j:ℝ)^2*tiltLogWeight S t j
/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
def tiltLogMean (S : PositiveTiltSupport) (t : ℝ) : ℝ := tiltLogN S t/tiltLogZ S t

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltLogZ_exp (S : PositiveTiltSupport) (t : ℝ) :
    tiltLogZ S t=(tiltPolynomial S).eval (Real.exp t) := by
  rw [tiltPolynomial_eval,tiltLogZ]
  apply sum_congr rfl
  intro j hj
  unfold tiltLogWeight
  rw [mul_comm t (j:ℝ),Real.exp_nat_mul]

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltLogZ_pos (S : PositiveTiltSupport) (t : ℝ) : 0<tiltLogZ S t := by
  rw [tiltLogZ_exp]
  exact tiltPolynomial_positive S _ (Real.exp_pos _)

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltLogMass_exp (S : PositiveTiltSupport) (t : ℝ) (j : ℕ) :
    tiltLogWeight S t j/tiltLogZ S t=tiltRadiusMass S (Real.exp t) j := by
  rw [tiltLogZ_exp,tiltRadiusMass,tiltLogWeight,mul_comm t (j:ℝ),Real.exp_nat_mul]

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltLogMean_exp (S : PositiveTiltSupport) (t : ℝ) :
    tiltLogMean S t=tiltRadiusMean S (Real.exp t) := by
  rw [tiltLogMean,tiltLogN,Finset.sum_div,tiltRadiusMean]
  apply sum_congr rfl
  intro j hj
  rw [mul_div_assoc,tiltLogMass_exp]

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltRadiusMean_log (S : PositiveTiltSupport) (r : ℝ) (hr : 0<r) :
    tiltRadiusMean S r=tiltLogMean S (Real.log r) := by
  rw [tiltLogMean_exp,Real.exp_log hr]

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltLogWeight_deriv (S : PositiveTiltSupport) (t : ℝ) (j : ℕ) :
    HasDerivAt (fun u=>tiltLogWeight S u j) ((j:ℝ)*tiltLogWeight S t j) t := by
  have h := ((Real.hasDerivAt_exp (t*(j:ℝ))).comp t ((hasDerivAt_id t).mul_const (j:ℝ))).const_mul (S.c j)
  convert h using 1
  simp [tiltLogWeight]
  ring

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltLogZ_deriv (S : PositiveTiltSupport) (t : ℝ) :
    HasDerivAt (tiltLogZ S) (tiltLogN S t) t := by
  have h := HasDerivAt.sum (u:=S.J) (fun j _=>tiltLogWeight_deriv S t j)
  convert h using 1
  · ext u; simp [tiltLogZ,Finset.sum_apply]

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltLogN_deriv (S : PositiveTiltSupport) (t : ℝ) :
    HasDerivAt (tiltLogN S) (tiltLogN2 S t) t := by
  have h := HasDerivAt.sum (u:=S.J) (fun j _=>(tiltLogWeight_deriv S t j).const_mul (j:ℝ))
  convert h using 1
  · ext u; simp [tiltLogN,Finset.sum_apply]
  · unfold tiltLogN2
    apply sum_congr rfl
    intro j hj
    ring

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltVariance_formula (S : PositiveTiltSupport) (t : ℝ) :
    tiltRadiusVariance S (Real.exp t)=
      tiltLogN2 S t/tiltLogZ S t-(tiltLogMean S t)^2 := by
  let r := Real.exp t
  let m := tiltRadiusMean S r
  have hsum := tiltRadiusMass_sum S r (Real.exp_pos t)
  have hm2 : ∑ j∈S.J,(j:ℝ)^2*tiltRadiusMass S r j=tiltLogN2 S t/tiltLogZ S t := by
    unfold tiltLogN2
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j hj
    rw [mul_div_assoc,tiltLogMass_exp]
  calc
    _ = ∑ j∈S.J,((j:ℝ)^2*tiltRadiusMass S r j-
        2*m*((j:ℝ)*tiltRadiusMass S r j)+m^2*tiltRadiusMass S r j) := by
      unfold tiltRadiusVariance
      apply sum_congr rfl
      intro j hj
      dsimp [m,r]
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,hm2,hsum]
      change tiltLogN2 S t/tiltLogZ S t-2*m*m+m^2*1=_
      rw [show m=tiltLogMean S t from (tiltLogMean_exp S t).symm]
      ring

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltVariance_positive (S : PositiveTiltSupport) (r : ℝ) (hr : 0<r) :
    0<tiltRadiusVariance S r := by
  unfold tiltRadiusVariance
  apply sum_pos' (fun j hj=>mul_nonneg (tiltRadiusMass_pos S r hr _ hj).le (sq_nonneg _))
  by_cases ha : (tiltMin S:ℝ)=tiltRadiusMean S r
  · refine ⟨tiltMax S,tiltMax_mem S,mul_pos (tiltRadiusMass_pos S r hr _ (tiltMax_mem S)) (sq_pos_of_ne_zero ?_)⟩
    have hlt : (tiltMin S:ℝ)<tiltMax S := by exact_mod_cast tiltMin_lt_max S
    linarith
  · exact ⟨tiltMin S,tiltMin_mem S,mul_pos (tiltRadiusMass_pos S r hr _ (tiltMin_mem S))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))⟩

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltLogMean_deriv (S : PositiveTiltSupport) (t : ℝ) :
    HasDerivAt (tiltLogMean S) (tiltRadiusVariance S (Real.exp t)) t := by
  have h := (tiltLogN_deriv S t).div (tiltLogZ_deriv S t) (tiltLogZ_pos S t).ne'
  convert h using 1
  rw [tiltVariance_formula,tiltLogMean]
  field_simp [(tiltLogZ_pos S t).ne']

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltRadiusMean_exp_deriv (S : PositiveTiltSupport) (t : ℝ) :
    HasDerivAt (fun u=>tiltRadiusMean S (Real.exp u)) (tiltRadiusVariance S (Real.exp t)) t := by
  rw [show (fun u=>tiltRadiusMean S (Real.exp u))=tiltLogMean S from
    funext fun u=>(tiltLogMean_exp S u).symm]
  exact tiltLogMean_deriv S t

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltLogMean_strictMono (S : PositiveTiltSupport) : StrictMono (tiltLogMean S) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(tiltLogMean_deriv S t).deriv]
  exact tiltVariance_positive S _ (Real.exp_pos _)

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltLogMean_continuous (S : PositiveTiltSupport) : Continuous (tiltLogMean S) :=
  continuous_iff_continuousAt.mpr (fun t=>(tiltLogMean_deriv S t).continuousAt)

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltRadiusMean_strictMono (S : PositiveTiltSupport) :
    StrictMonoOn (tiltRadiusMean S) (Ioi (0:ℝ)) := by
  intro r hr u hu hru
  rw [tiltRadiusMean_log S r hr,tiltRadiusMean_log S u hu]
  exact tiltLogMean_strictMono S (Real.log_lt_log hr hru)

/-- Factoring a reference power from the true polynomial tilt gives
normalized sums of exponentials of the integer differences. Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltShiftedMean (S : PositiveTiltSupport) (t : ℝ) (a : ℕ) :
    tiltLogMean S t=
      (∑ j∈S.J,(j:ℝ)*S.c j*Real.exp (t*((j:ℝ)-(a:ℝ))))/
        (∑ j∈S.J,S.c j*Real.exp (t*((j:ℝ)-(a:ℝ)))) := by
  have hExp (j : ℕ) : Real.exp (t*((j:ℝ)-(a:ℝ)))=
      Real.exp (-t*(a:ℝ))*Real.exp (t*(j:ℝ)) := by
    rw [←Real.exp_add]
    congr 1
    ring
  simp_rw [hExp]
  have hn : (∑ j∈S.J,(j:ℝ)*S.c j*(Real.exp (-t*(a:ℝ))*Real.exp (t*(j:ℝ))))=
      Real.exp (-t*(a:ℝ))*tiltLogN S t := by
    rw [tiltLogN,mul_sum]
    apply sum_congr rfl
    intro j hj
    unfold tiltLogWeight
    ring
  have hd : (∑ j∈S.J,S.c j*(Real.exp (-t*(a:ℝ))*Real.exp (t*(j:ℝ))))=
      Real.exp (-t*(a:ℝ))*tiltLogZ S t := by
    rw [tiltLogZ,mul_sum]
    apply sum_congr rfl
    intro j hj
    unfold tiltLogWeight
    ring
  rw [hn,hd,tiltLogMean]
  exact (mul_div_mul_left _ _ (Real.exp_ne_zero _)).symm

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltShiftedMin_sum (S : PositiveTiltSupport) (g : ℕ→ℝ) :
    Tendsto (fun t : ℝ=>∑ j∈S.J,g j*Real.exp (t*((j:ℝ)-(tiltMin S:ℝ)))) atBot
      (𝓝 (g (tiltMin S))) := by
  have h : ∀ j∈S.J,Tendsto (fun t:ℝ=>g j*Real.exp (t*((j:ℝ)-(tiltMin S:ℝ)))) atBot
      (𝓝 (if j=tiltMin S then g j else 0)) := by
    intro j hj
    by_cases he : j=tiltMin S
    · subst j
      simp
    · have hlt : tiltMin S<j := lt_of_le_of_ne (tiltMin_le S hj) (Ne.symm he)
      have hr : 0<(j:ℝ)-(tiltMin S:ℝ) := sub_pos.mpr (by exact_mod_cast hlt)
      have ht := Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hr)
      simpa [he] using ht.const_mul (g j)
  have hh := tendsto_finset_sum S.J h
  simpa [Finset.sum_ite_eq',tiltMin_mem] using hh

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltShiftedMax_sum (S : PositiveTiltSupport) (g : ℕ→ℝ) :
    Tendsto (fun t : ℝ=>∑ j∈S.J,g j*Real.exp (t*((j:ℝ)-(tiltMax S:ℝ)))) atTop
      (𝓝 (g (tiltMax S))) := by
  have h : ∀ j∈S.J,Tendsto (fun t:ℝ=>g j*Real.exp (t*((j:ℝ)-(tiltMax S:ℝ)))) atTop
      (𝓝 (if j=tiltMax S then g j else 0)) := by
    intro j hj
    by_cases he : j=tiltMax S
    · subst j
      simp
    · have hlt : j<tiltMax S := lt_of_le_of_ne (le_tiltMax S hj) he
      have hr : (j:ℝ)-(tiltMax S:ℝ)<0 := sub_neg.mpr (by exact_mod_cast hlt)
      have ht := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hr)
      simpa [he] using ht.const_mul (g j)
  have hh := tendsto_finset_sum S.J h
  simpa [Finset.sum_ite_eq',tiltMax_mem] using hh

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltLogMean_min_limit (S : PositiveTiltSupport) :
    Tendsto (tiltLogMean S) atBot (𝓝 (tiltMin S:ℝ)) := by
  have h := (tiltShiftedMin_sum S (fun j=>(j:ℝ)*S.c j)).div (tiltShiftedMin_sum S S.c)
    (S.positive _ (tiltMin_mem S)).ne'
  rw [mul_div_cancel_right₀ _ (S.positive _ (tiltMin_mem S)).ne'] at h
  exact h.congr (fun t=>(tiltShiftedMean S t (tiltMin S)).symm)

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltLogMean_max_limit (S : PositiveTiltSupport) :
    Tendsto (tiltLogMean S) atTop (𝓝 (tiltMax S:ℝ)) := by
  have h := (tiltShiftedMax_sum S (fun j=>(j:ℝ)*S.c j)).div (tiltShiftedMax_sum S S.c)
    (S.positive _ (tiltMax_mem S)).ne'
  rw [mul_div_cancel_right₀ _ (S.positive _ (tiltMax_mem S)).ne'] at h
  exact h.congr (fun t=>(tiltShiftedMean S t (tiltMax S)).symm)

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltRadiusMean_min_limit (S : PositiveTiltSupport) :
    Tendsto (tiltRadiusMean S) (𝓝[>] (0:ℝ)) (𝓝 (tiltMin S:ℝ)) := by
  apply ((tiltLogMean_min_limit S).comp Real.tendsto_log_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (tiltRadiusMean_log S r hr).symm

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltRadiusMean_max_limit (S : PositiveTiltSupport) :
    Tendsto (tiltRadiusMean S) atTop (𝓝 (tiltMax S:ℝ)) := by
  apply ((tiltLogMean_max_limit S).comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (tiltRadiusMean_log S r hr).symm

/-- Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltMatchingRadius_unique (S : PositiveTiltSupport) (p : ℝ)
    (hp : (tiltMin S:ℝ)<p ∧ p<(tiltMax S:ℝ)) :
    ∃! r : ℝ,0<r ∧ tiltRadiusMean S r=p := by
  obtain ⟨l,hl⟩ := ((tiltLogMean_min_limit S).eventually (gt_mem_nhds hp.1)).exists
  obtain ⟨u,hu⟩ := ((tiltLogMean_max_limit S).eventually (lt_mem_nhds hp.2)).exists
  have hlu : l≤u := by
    by_contra! h
    have hh := tiltLogMean_strictMono S h
    linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hlu (tiltLogMean_continuous S).continuousOn
    (show p∈Icc (tiltLogMean S l) (tiltLogMean S u) from ⟨hl.le,hu.le⟩)
  refine ⟨Real.exp t,⟨Real.exp_pos _,(tiltLogMean_exp S t).symm.trans he⟩,?_⟩
  intro r hr
  have heq : tiltLogMean S (Real.log r)=tiltLogMean S t := by
    rw [←tiltRadiusMean_log S r hr.1,hr.2,he]
  exact (Real.exp_log hr.1).symm.trans (congrArg Real.exp ((tiltLogMean_strictMono S).injective heq))

/-- Any fixed compact interval strictly inside the size range has all
matching radii in one positive compact interval, uniformly. Math Workspace anchor: h-811e479c2b3f3af0 -/
theorem tiltMatchingRadius_compact (S : PositiveTiltSupport) (p q : ℝ)
    (hp : (tiltMin S:ℝ)<p) (_hpq : p≤q) (hq : q<(tiltMax S:ℝ)) :
    ∃ L U : ℝ,0<L ∧ L≤U ∧ IsCompact (Icc L U) ∧
      ∀ r>0,tiltRadiusMean S r∈Icc p q → r∈Icc L U := by
  obtain ⟨l,hl⟩ := ((tiltLogMean_min_limit S).eventually (gt_mem_nhds hp)).exists
  obtain ⟨u,hu⟩ := ((tiltLogMean_max_limit S).eventually (lt_mem_nhds hq)).exists
  have hlu : l≤u := by
    by_contra! h
    have hh := tiltLogMean_strictMono S h
    linarith
  refine ⟨Real.exp l,Real.exp u,Real.exp_pos _,Real.exp_le_exp.mpr hlu,isCompact_Icc,?_⟩
  intro r hr hm
  rw [tiltRadiusMean_log S r hr] at hm
  have hrl : l≤Real.log r := by
    by_contra! h
    have hh := tiltLogMean_strictMono S h
    linarith [hm.1]
  have hru : Real.log r≤u := by
    by_contra! h
    have hh := tiltLogMean_strictMono S h
    linarith [hm.2]
  exact ⟨(Real.exp_le_exp.mpr hrl).trans_eq (Real.exp_log hr),
    (Real.exp_log hr).symm.trans_le (Real.exp_le_exp.mpr hru)⟩

end
end MathLibrary.AnalyticCombinatorics
