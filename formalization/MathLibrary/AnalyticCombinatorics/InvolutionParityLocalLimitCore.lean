import MathLibrary.AnalyticCombinatorics.PoissonCentralQuantitative
import MathLibrary.AnalyticCombinatorics.InvolutionFivePoissonExercise
import MathLibrary.AnalyticCombinatorics.InvolutionFourCovarianceExercise
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter Equiv ProbabilityTheory Asymptotics
open scoped Classical NNReal ENNReal Topology
noncomputable section

/- Actual matched positive rates from the original square-root saddle. -/

/-- The actual nonnegative radial root of r²+ur=n. Math Workspace anchor: h-305a3696c17add17 -/
def involutionSaddleRadius (u : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ⟨(Real.sqrt ((u:ℝ)^2+4*(n:ℝ))-(u:ℝ))/2,by
    have hs:=Real.sq_sqrt (show 0≤(u:ℝ)^2+4*(n:ℝ) by positivity)
    have hs0:=Real.sqrt_nonneg ((u:ℝ)^2+4*(n:ℝ))
    have hu0 : 0≤(u:ℝ):=u.prop
    have hsge : (u:ℝ)≤Real.sqrt ((u:ℝ)^2+4*(n:ℝ)) := by
      by_contra! hh
      have hp:=mul_pos (sub_pos.mpr hh) (show 0<(u:ℝ)+Real.sqrt ((u:ℝ)^2+4*(n:ℝ)) by linarith)
      nlinarith
    linarith⟩

/-- Math Workspace anchor: h-305a3696c17add17 -/
def involutionSaddleAlpha (u : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  u*involutionSaddleRadius u n

/-- Math Workspace anchor: h-305a3696c17add17 -/
def involutionSaddleBeta (u : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (involutionSaddleRadius u n)^2/2

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem involutionSaddleRadius_balance (u : ℝ≥0) (n : ℕ) :
    ((involutionSaddleRadius u n:ℝ≥0):ℝ)^2+
      (u:ℝ)*(involutionSaddleRadius u n:ℝ)=n := by
  have hs:=Real.sq_sqrt (show 0≤(u:ℝ)^2+4*(n:ℝ) by positivity)
  change ((Real.sqrt ((u:ℝ)^2+4*(n:ℝ))-(u:ℝ))/2)^2+
    (u:ℝ)*((Real.sqrt ((u:ℝ)^2+4*(n:ℝ))-(u:ℝ))/2)=n
  nlinarith

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem involutionSaddleRates_balance (u : ℝ≥0) (n : ℕ) :
    (involutionSaddleAlpha u n:ℝ)+2*(involutionSaddleBeta u n:ℝ)=n := by
  unfold involutionSaddleAlpha involutionSaddleBeta
  push_cast
  have h:=involutionSaddleRadius_balance u n
  nlinarith

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem involutionSaddleRadius_pos (u : ℝ≥0) (n : ℕ) (hn : 0<n) :
    0 < involutionSaddleRadius u n := by
  by_contra! h
  have h0 : involutionSaddleRadius u n=0 := le_antisymm h (zero_le _)
  have hb:=involutionSaddleRadius_balance u n
  rw [h0,NNReal.coe_zero] at hb
  have hnR : 0<(n:ℝ):=by exact_mod_cast hn
  norm_num at hb
  linarith

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem involutionSaddleRadius_atTop (u : ℝ≥0) :
    Tendsto (fun n : ℕ=>(involutionSaddleRadius u n:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  by_cases hB : B≤0
  · exact Filter.Eventually.of_forall (fun n=>hB.trans (involutionSaddleRadius u n).prop)
  · have hBpos : 0<B:=lt_of_not_ge hB
    have hN : ∀ᶠ n : ℕ in atTop, B^2+(u:ℝ)*B<(n:ℝ) :=
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop _)
    filter_upwards [hN] with n hn
    by_contra! hr
    have hb:=involutionSaddleRadius_balance u n
    have hm:=mul_nonneg (show 0≤(u:ℝ) by positivity) (sub_nonneg.mpr hr.le)
    have hp:=mul_nonneg (sub_nonneg.mpr hr.le)
      (show 0≤B+(involutionSaddleRadius u n:ℝ) by positivity)
    nlinarith

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem involutionSaddleAlpha_atTop (u : ℝ≥0) (hu : 0<u) :
    Tendsto (fun n : ℕ=>(involutionSaddleAlpha u n:ℝ)) atTop atTop := by
  have huR : 0<(u:ℝ):=by exact_mod_cast hu
  simpa only [involutionSaddleAlpha,NNReal.coe_mul] using
    (involutionSaddleRadius_atTop u).const_mul_atTop huR

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem involutionSaddleBeta_atTop (u : ℝ≥0) :
    Tendsto (fun n : ℕ=>(involutionSaddleBeta u n:ℝ)) atTop atTop := by
  have ht:=involutionSaddleRadius_atTop u
  have hr2 : Tendsto (fun n : ℕ=>(involutionSaddleRadius u n:ℝ)^2) atTop atTop :=
    by simpa only [pow_two] using ht.atTop_mul_atTop₀ ht
  simpa only [involutionSaddleBeta,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,div_eq_mul_inv] using
    hr2.atTop_mul_const (by norm_num : 0<(2:ℝ)⁻¹)

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem involutionSaddleRadius_ratio (u : ℝ≥0) :
    Tendsto (fun n : ℕ=>(involutionSaddleRadius u n:ℝ)/Real.sqrt (n:ℝ)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ=>(u:ℝ)/(involutionSaddleRadius u n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (involutionSaddleRadius_atTop u))
  have hv : Tendsto (fun n : ℕ=>1+(u:ℝ)/(involutionSaddleRadius u n:ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using hi.const_add 1
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hv
  rw [Real.sqrt_one] at hs
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).div hs (by norm_num : (1:ℝ)≠0)
  change Tendsto (fun n : ℕ=>1/Real.sqrt (1+(u:ℝ)/(involutionSaddleRadius u n:ℝ))) atTop (𝓝 (1/1)) at h
  norm_num only [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hr := involutionSaddleRadius_pos u n (by omega)
  have hrR : 0<(involutionSaddleRadius u n:ℝ):=by exact_mod_cast hr
  let r:ℝ:=involutionSaddleRadius u n
  have hr' : r≠0:=hrR.ne'
  have hb : (n:ℝ)=r^2*(1+(u:ℝ)/r) := by
    calc
      _ = r^2+(u:ℝ)*r := (involutionSaddleRadius_balance u n).symm
      _ = _ := by field_simp [hr']
  change 1/Real.sqrt (1+(u:ℝ)/r)=r/Real.sqrt (n:ℝ)
  rw [hb,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hrR.le]
  have hz : Real.sqrt (1+(u:ℝ)/r)≠0:=by positivity
  field_simp [hr',hz]
  rfl

/-- A window between alpha's standard deviation and beta's standard
deviation. We use alpha^(3/4) rather than the source's alpha^(2/3);
both separate the same two scales, with this exact square-root form. Math Workspace anchor: h-305a3696c17add17 -/
def involutionSaddleWindow (u : ℝ≥0) (n : ℕ) : ℝ :=
  Real.sqrt (involutionSaddleAlpha u n:ℝ)*
    Real.sqrt (Real.sqrt (involutionSaddleAlpha u n:ℝ))

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem involutionSaddleWindow_beta_ratio (u : ℝ≥0) (hu : 0<u) :
    Tendsto (fun n : ℕ=>involutionSaddleWindow u n/
      Real.sqrt (involutionSaddleBeta u n:ℝ)) atTop (𝓝 0) := by
  have ha := involutionSaddleAlpha_atTop u hu
  have hs : Tendsto (fun n : ℕ=>Real.sqrt (Real.sqrt (involutionSaddleAlpha u n:ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp ha)
  have hi := tendsto_inv_atTop_zero.comp hs
  have hh := hi.const_mul ((u:ℝ)*Real.sqrt 2)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hr := involutionSaddleRadius_pos u n (by omega)
  have hrR : 0<(involutionSaddleRadius u n:ℝ):=by exact_mod_cast hr
  have huR : 0<(u:ℝ):=by exact_mod_cast hu
  let r:ℝ:=involutionSaddleRadius u n
  let a:ℝ:=involutionSaddleAlpha u n
  let q:=Real.sqrt a
  let w:=Real.sqrt q
  have ha' : a=(u:ℝ)*r:=by simp [a,involutionSaddleAlpha,r]
  have hapos : 0<a:=by rw [ha']; positivity
  have hqpos : 0<q:=Real.sqrt_pos.2 hapos
  have hwpos : 0<w:=Real.sqrt_pos.2 hqpos
  have hq : q^2=a:=Real.sq_sqrt hapos.le
  have hw : w^2=q:=Real.sq_sqrt hqpos.le
  have hb : (involutionSaddleBeta u n:ℝ)=r^2/2:=by simp [involutionSaddleBeta,r]
  have hB : Real.sqrt (involutionSaddleBeta u n:ℝ)=r/Real.sqrt 2:=by
    rw [hb,Real.sqrt_div (sq_nonneg r),Real.sqrt_sq hrR.le]
  change ((u:ℝ)*Real.sqrt 2)*w⁻¹=q*w/Real.sqrt (involutionSaddleBeta u n:ℝ)
  rw [hB]
  have h2 : Real.sqrt (2:ℝ)≠0:=by positivity
  have hA : (u:ℝ)*r=q*w^2 := by rw [hw,←pow_two,hq,ha']
  have hr' : r≠0:=hrR.ne'
  field_simp [hr',hwpos.ne',h2]
  linear_combination hA

/- Actual general Poisson parity mass and centered moments. -/

/-- Math Workspace anchor: h-305a3696c17add17 -/
def poissonParityMass (r : ℝ≥0) (n : ℕ) : ℝ :=
  ∑' k : ℕ,if k%2=n%2 then poissonPMFReal r k else 0

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem poissonAlternating_hasSum (r : ℝ≥0) :
    HasSum (fun k : ℕ=>(-1:ℝ)^k*poissonPMFReal r k)
      (Real.exp (-2*(r:ℝ))) := by
  have h : HasSum (fun k : ℕ=>(-(r:ℝ))^k/(k.factorial:ℝ)) (Real.exp (-(r:ℝ))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hh:=h.mul_left (Real.exp (-(r:ℝ)))
  convert hh using 1
  · funext k
    unfold poissonPMFReal
    rw [neg_eq_neg_one_mul,mul_pow]
    ring
  · rw [←Real.exp_add]
    congr 1
    ring

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem poissonParity_indicator (k n : ℕ) :
    (if k%2=n%2 then (1:ℝ) else 0)=(1+(-1:ℝ)^n*(-1:ℝ)^k)/2 := by
  simp only [neg_one_pow_eq_ite,Nat.even_iff]
  by_cases h₁ : n%2=0 <;> by_cases h₂ : k%2=0
  · rw [if_pos (by omega),if_pos h₁,if_pos h₂]
    norm_num
  · rw [if_neg (by omega),if_pos h₁,if_neg h₂]
    norm_num
  · rw [if_neg (by omega),if_neg h₁,if_pos h₂]
    norm_num
  · rw [if_pos (by omega),if_neg h₁,if_neg h₂]
    norm_num

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem poissonParityMass_formula (r : ℝ≥0) (n : ℕ) :
    poissonParityMass r n=(1+(-1:ℝ)^n*Real.exp (-2*(r:ℝ)))/2 := by
  have hs:=((poissonPMFRealSum r).add ((poissonAlternating_hasSum r).mul_left ((-1:ℝ)^n))).div_const 2
  have he : (fun k : ℕ=>if k%2=n%2 then poissonPMFReal r k else 0)=
      (fun k : ℕ=>(poissonPMFReal r k+(-1:ℝ)^n*((-1:ℝ)^k*poissonPMFReal r k))/2) := by
    funext k
    have h:=poissonParity_indicator k n
    rw [show (if k%2=n%2 then poissonPMFReal r k else 0)=
      (if k%2=n%2 then (1:ℝ) else 0)*poissonPMFReal r k by split <;> simp]
    rw [h]
    ring
  unfold poissonParityMass
  rw [he]
  exact hs.tsum_eq

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem poissonParityMass_pos (r : ℝ≥0) (hr : 0<r) (n : ℕ) :
    0<poissonParityMass r n := by
  rw [poissonParityMass_formula,neg_one_pow_eq_ite]
  have hrR : 0<(r:ℝ):=by exact_mod_cast hr
  have hE : Real.exp (-2*(r:ℝ))<1:=Real.exp_lt_one_iff.mpr (by linarith)
  split <;> nlinarith [Real.exp_pos (-2*(r:ℝ))]

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem involutionParityMass_limit (u : ℝ≥0) (hu : 0<u) :
    Tendsto (fun n : ℕ=>poissonParityMass (involutionSaddleAlpha u n) n) atTop (𝓝 (1/2)) := by
  have ha:=involutionSaddleAlpha_atTop u hu
  have hb : Tendsto (fun n : ℕ=>-(2:ℝ)*(involutionSaddleAlpha u n:ℝ)) atTop atBot :=
    ha.const_mul_atTop_of_neg (by norm_num)
  have he:=Real.tendsto_exp_atBot.comp hb
  have hd : Tendsto (fun n : ℕ=>(-1:ℝ)^n*Real.exp (-2*(involutionSaddleAlpha u n:ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ he
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (Real.exp_pos _).le]
    exact le_rfl
  have h := (hd.const_add 1).div_const 2
  simpa only [poissonParityMass_formula,add_zero] using h

/-- Math Workspace anchor: h-305a3696c17add17 -/
def poissonDescendingMass (r : ℝ≥0) (j k : ℕ) : ℝ :=
  poissonPMFReal r k*(k.descFactorial j:ℝ)

/-- Exact factorial moment of an actual Poisson at every order.
The shifted nonnegative summands use the genuine PMF recurrence. Math Workspace anchor: h-305a3696c17add17 -/
theorem poissonDescending_hasSum (r : ℝ≥0) (j : ℕ) :
    HasSum (poissonDescendingMass r j) ((r:ℝ)^j) := by
  induction j with
  | zero =>
    change HasSum (fun k=>poissonDescendingMass r 0 k) ((r:ℝ)^0)
    simpa [poissonDescendingMass] using poissonPMFRealSum r
  | succ j ih =>
    have he (k : ℕ) : poissonDescendingMass r (j+1) (k+1)=
        (r:ℝ)*poissonDescendingMass r j k := by
      unfold poissonDescendingMass
      rw [Nat.succ_descFactorial_succ,poissonCentral_mass_succ]
      push_cast
      field_simp [show (k:ℝ)+1≠0 by positivity]
    have hs : Summable (poissonDescendingMass r (j+1)) := by
      apply (summable_nat_add_iff 1).mp
      simpa only [he] using ih.summable.mul_left (r:ℝ)
    have ht := hs.tsum_eq_zero_add
    have hz : poissonDescendingMass r (j+1) 0=0:=by
      simp [poissonDescendingMass]
    rw [hz,zero_add] at ht
    simp_rw [he] at ht
    rw [tsum_mul_left,ih.tsum_eq,←pow_succ'] at ht
    exact ht ▸ hs.hasSum

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem poisson_descFactorial_three_cast (k : ℕ) :
    (k.descFactorial 3:ℝ)=(k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2) := by
  cases k with
  | zero => norm_num [Nat.descFactorial]
  | succ k =>
    rw [Nat.succ_descFactorial_succ,Nat.cast_mul,Nat.cast_descFactorial_two]
    push_cast
    ring

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem poisson_descFactorial_four_cast (k : ℕ) :
    (k.descFactorial 4:ℝ)=(k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)*((k:ℝ)-3) := by
  cases k with
  | zero => norm_num [Nat.descFactorial]
  | succ k =>
    rw [Nat.succ_descFactorial_succ,Nat.cast_mul,poisson_descFactorial_three_cast]
    push_cast
    ring

/-- Exact genuine centered second moment at arbitrary Poisson rate. Math Workspace anchor: h-305a3696c17add17 -/
theorem poissonCenteredSecond_hasSum (r : ℝ≥0) :
    HasSum (fun k : ℕ=>poissonPMFReal r k*((k:ℝ)-(r:ℝ))^2) (r:ℝ) := by
  let a:ℝ:=r
  have h:=((poissonDescending_hasSum r 2).add
    ((poissonDescending_hasSum r 1).mul_left (1-2*a))).add
    ((poissonDescending_hasSum r 0).mul_left (a^2))
  convert h using 1
  · funext k
    simp only [poissonDescendingMass,Nat.cast_descFactorial_two,Nat.descFactorial_one,
      Nat.descFactorial_zero,Nat.cast_one,mul_one]
    dsimp [a]
    ring
  · dsimp [a]
    ring

/-- Exact genuine fourth centered moment, derived algebraically from
the actual Poisson factorial moments. Math Workspace anchor: h-305a3696c17add17 -/
theorem poissonCenteredFourth_hasSum (r : ℝ≥0) :
    HasSum (fun k : ℕ=>poissonPMFReal r k*((k:ℝ)-(r:ℝ))^4)
      (3*(r:ℝ)^2+(r:ℝ)) := by
  let a:ℝ:=r
  have h:=((((poissonDescending_hasSum r 4).add
    ((poissonDescending_hasSum r 3).mul_left (6-4*a))).add
    ((poissonDescending_hasSum r 2).mul_left (7-12*a+6*a^2))).add
    ((poissonDescending_hasSum r 1).mul_left (1-4*a+6*a^2-4*a^3))).add
    ((poissonDescending_hasSum r 0).mul_left (a^4))
  convert h using 1
  · funext k
    simp only [poissonDescendingMass,poisson_descFactorial_four_cast,poisson_descFactorial_three_cast,
      Nat.cast_descFactorial_two,Nat.descFactorial_one,Nat.descFactorial_zero,Nat.cast_one,mul_one]
    dsimp [a]
    ring
  · dsimp [a]
    ring

/-- Math Workspace anchor: h-305a3696c17add17 -/
def poissonCenteredTail (r : ℝ≥0) (w : ℝ) : ℝ :=
  ∑' k : ℕ,if w < |(k:ℝ)-(r:ℝ)| then poissonPMFReal r k else 0

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem poissonCenteredTail_second_bound (r : ℝ≥0) (w : ℝ) (hw : 0<w) :
    poissonCenteredTail r w≤(r:ℝ)/w^2 := by
  unfold poissonCenteredTail
  have h:= (poissonCenteredSecond_hasSum r).div_const (w^2)
  rw [←h.tsum_eq]
  apply Summable.tsum_le_tsum
  · intro k
    split
    · rename_i hk
      have hp : (w:ℝ)^2≤((k:ℝ)-(r:ℝ))^2 := by
        exact (pow_le_pow_left₀ hw.le hk.le 2).trans_eq (sq_abs _)
      apply (le_div_iff₀ (sq_pos_of_ne_zero hw.ne')).mpr
      exact mul_le_mul_of_nonneg_left hp poissonPMFReal_nonneg
    · exact div_nonneg (mul_nonneg poissonPMFReal_nonneg (by positivity)) (by positivity)
  · apply Summable.of_nonneg_of_le (fun k=>by split <;> simp [poissonPMFReal_nonneg])
      (fun k=>by by_cases hk : w < |(k:ℝ)-(r:ℝ)| <;> simp [hk,poissonPMFReal_nonneg])
      (poissonPMFRealSum r).summable
  · exact h.summable

/-- Direct fourth-moment tail bound, without using any normal limit. Math Workspace anchor: h-305a3696c17add17 -/
theorem poissonCenteredTail_fourth_bound (r : ℝ≥0) (w : ℝ) (hw : 0<w) :
    poissonCenteredTail r w≤(3*(r:ℝ)^2+(r:ℝ))/w^4 := by
  unfold poissonCenteredTail
  have h:= (poissonCenteredFourth_hasSum r).div_const (w^4)
  rw [←h.tsum_eq]
  apply Summable.tsum_le_tsum
  · intro k
    split
    · rename_i hk
      have hp := pow_le_pow_left₀ hw.le hk.le 4
      rw [←abs_pow,abs_of_nonneg (by positivity : 0≤((k:ℝ)-(r:ℝ))^4)] at hp
      apply (le_div_iff₀ (pow_pos hw 4)).mpr
      exact mul_le_mul_of_nonneg_left hp poissonPMFReal_nonneg
    · exact div_nonneg (mul_nonneg poissonPMFReal_nonneg (by positivity)) (by positivity)
  · apply Summable.of_nonneg_of_le (fun k=>by split <;> simp [poissonPMFReal_nonneg])
      (fun k=>by by_cases hk : w < |(k:ℝ)-(r:ℝ)| <;> simp [hk,poissonPMFReal_nonneg])
      (poissonPMFRealSum r).summable
  · exact h.summable

/- Actual conditional marginal; parity and support are genuine events. -/

/-- Math Workspace anchor: h-305a3696c17add17 -/
def involutionPoissonCompanionMass (n : ℕ) (r : ℝ≥0) (f : ℕ) : ℝ :=
  if f≤n ∧ f%2=n%2 then poissonPMFReal (r^2/2) ((n-f)/2) else 0

/-- Math Workspace anchor: h-305a3696c17add17 -/
def involutionPoissonMarginalNumerator (n : ℕ) (u r : ℝ≥0) (f : ℕ) : ℝ :=
  poissonPMFReal (u*r) f*involutionPoissonCompanionMass n r f

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem involutionPoissonMass_real_product (u r : ℝ≥0) (f h : ℕ) :
    involutionPoissonMass u r (f,h)=poissonPMFReal (u*r) f*poissonPMFReal (r^2/2) h := by
  change (poissonPMF (u*r) f*poissonPMF (r^2/2) h).toReal=_
  rw [ENNReal.toReal_mul,poissonCentralMass_pmf,poissonCentralMass_pmf]

/-- Math Workspace anchor: h-305a3696c17add17 -/
theorem involutionConditionalFixedMass_numerator (n : ℕ) (u r : ℝ≥0) (f : ℕ) :
    involutionConditionalFixedMass n f u r=
      involutionPoissonMarginalNumerator n u r f/involutionPoissonTotal n u r := by
  by_cases hf : f≤n ∧ f%2=n%2
  · have hh : f+2*((n-f)/2)=n:=by omega
    rw [involutionConditionalFixedMass_unique n f ((n-f)/2) u r hh,
      involutionPoissonConditional,if_pos hh,involutionPoissonMarginalNumerator,
      involutionPoissonCompanionMass,if_pos hf,involutionPoissonMass_real_product]
  · unfold involutionConditionalFixedMass involutionPoissonMarginalNumerator involutionPoissonCompanionMass
    rw [if_neg hf,mul_zero,zero_div]
    have hz (h : ℕ) : involutionPoissonConditional n u r (f,h)=0 := by
      rw [involutionPoissonConditional,if_neg (by
        change f+2*h≠n
        omega)]
    simp_rw [hz,tsum_zero]

/-- Actual fixed-count event agrees with the true Poisson conditional
marginal for every count, with no excluded parity classes omitted. Math Workspace anchor: h-305a3696c17add17 -/
theorem involutionFixedCountMass_conditional_marginal (n : ℕ) (u r : ℝ≥0)
    (hu : 0<u) (hr : 0<r) (f : ℕ) :
    involutionFixedCountMass n f u=involutionConditionalFixedMass n f u r := by
  by_cases hf : f≤n ∧ f%2=n%2
  · have hh : f+2*((n-f)/2)=n:=by omega
    rw [involutionFixedCountMass_unique n f ((n-f)/2) u hh,
      involutionConditionalFixedMass_unique n f ((n-f)/2) u r hh,
      involutionPoisson_conditional_law n u r hu hr]
  · rw [involutionConditionalFixedMass_numerator,involutionPoissonMarginalNumerator,
      involutionPoissonCompanionMass,if_neg hf,mul_zero,zero_div]
    unfold involutionFixedCountMass involutionProbability involutionEventWeight
    haveI : IsEmpty {σ : WeightedInvolution (Fin n)//cycleProfile σ.val 1=f}:=
      ⟨fun σ=>by
        have hb := involution_fixed_pair_balance n σ.val.val σ.val.prop
        have he:=σ.prop
        change cycleProfile σ.val.val 1=f at he
        omega⟩
    simp

/-- In particular all the actual wrong-parity point probabilities vanish
exactly, not merely in the limit. Math Workspace anchor: h-305a3696c17add17 -/
theorem involutionFixedCountMass_wrong_parity (n : ℕ) (u r : ℝ≥0)
    (hu : 0<u) (hr : 0<r) (f : ℕ) (hf : f%2≠n%2) :
    involutionFixedCountMass n f u=0 := by
  rw [involutionFixedCountMass_conditional_marginal n u r hu hr,
    involutionConditionalFixedMass_numerator,involutionPoissonMarginalNumerator,
    involutionPoissonCompanionMass,if_neg (fun h=>hf h.2),mul_zero,zero_div]

/-- The real total event probability is exactly the actual marginal
numerator summed over all possible first coordinates. Math Workspace anchor: h-305a3696c17add17 -/
theorem involutionPoissonTotal_numerator_sum (n : ℕ) (u r : ℝ≥0) :
    involutionPoissonTotal n u r =
      ∑' f : ℕ,involutionPoissonMarginalNumerator n u r f := by
  rw [involutionPoissonTotal_finite]
  rw [tsum_eq_sum (s:=range (n+1)) (by
    intro f hf
    have hnf : ¬f≤n := by
      intro he
      exact hf (mem_range.mpr (by omega))
    simp [involutionPoissonMarginalNumerator,involutionPoissonCompanionMass,hnf])]
  have he : (range (n/2+1)).image (fun h=>n-2*h)=
      (range (n+1)).filter (fun f=>f≤n ∧ f%2=n%2) := by
    ext f
    simp only [mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨h,hh,rfl⟩
      omega
    · rintro ⟨hf,hf',hp⟩
      exact ⟨(n-f)/2,by omega,by omega⟩
  simp_rw [involutionPoissonMarginalNumerator,involutionPoissonCompanionMass,mul_ite,mul_zero]
  rw [←Finset.sum_filter,←he,Finset.sum_image (fun a ha b hb hab=>by
    have ha':=mem_range.mp ha
    have hb':=mem_range.mp hb
    omega)]
  apply Finset.sum_congr rfl
  intro h hh
  have hh':=mem_range.mp hh
  rw [show (n-(n-2*h))/2=h by omega,involutionPoissonMass_real_product]

end
end MathLibrary.AnalyticCombinatorics
