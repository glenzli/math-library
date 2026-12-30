import MathLibrary.AnalyticCombinatorics.BinomialInteriorSaddle
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter Set ProbabilityTheory
open scoped Classical NNReal ENNReal Topology
noncomputable section

/-- The actual real mass of a genuine Mathlib Poisson random
variable, whose nonnegative real rate ranges over all positive reals. Math Workspace anchor: h-343b5b726c556de3 -/
theorem poissonCentralMass_pmf (r : ℝ≥0) (j : ℕ) :
    (poissonPMF r j).toReal=poissonPMFReal r j := by
  rw [←poissonPMFReal_ofReal_eq_poissonPMF,ENNReal.toReal_ofReal poissonPMFReal_nonneg]

/-- Direct uniform logarithm Taylor remainder, from the standard
Mathlib real expansion bound, on |x|≤1/2. Math Workspace anchor: h-343b5b726c556de3 -/
theorem poisson_log_quadratic_bound (x : ℝ) (hx : |x|≤1/2) :
    |Real.log (1+x)-(x-x^2/2)|≤2*|x|^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x:= -x)
    (by rw [abs_neg]; linarith) 2
  have hsum : (∑ i∈range 2,(-x)^(i+1)/((i:ℝ)+1))=-x+(-x)^2/2 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum,abs_neg,sub_neg_eq_add] at h
  have he : (-x+(-x)^2/2+Real.log (1+x))=
      Real.log (1+x)-(x-x^2/2) := by ring
  rw [he] at h
  change |Real.log (1+x)-(x-x^2/2)|≤|x|^3/(1-|x|) at h
  apply h.trans
  apply (div_le_iff₀ (by linarith : 0<1-|x|)).mpr
  have hh : 0≤|x|^3:=by positivity
  nlinarith [mul_nonneg hh (show 0≤1-2*|x| by linarith)]

/-- Math Workspace anchor: h-343b5b726c556de3 -/
theorem poisson_log_linear_bound (x : ℝ) (hx : |x|≤1/2) :
    |Real.log (1+x)|≤2*|x| := by
  have h := Real.abs_log_sub_add_sum_range_le (x:= -x)
    (by rw [abs_neg]; linarith) 0
  simp only [Finset.range_zero,Finset.sum_empty,zero_add,abs_neg,sub_neg_eq_add,pow_one] at h
  apply h.trans
  apply (div_le_iff₀ (by linarith : 0<1-|x|)).mpr
  nlinarith [mul_nonneg (abs_nonneg x) (show 0≤1-2*|x| by linarith)]

/-- Math Workspace anchor: h-343b5b726c556de3 -/
theorem poisson_abs_sub_triangle (a b : ℝ) : |a-b|≤|a|+|b| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)

/-- Actual Poisson mass scaled by sqrt(2 pi r), as in the source. Math Workspace anchor: h-343b5b726c556de3 -/
def poissonCentralScaled (r : ℝ≥0) (j : ℕ) : ℝ :=
  Real.sqrt (2*Real.pi*(r:ℝ))*poissonPMFReal r j

/-- Math Workspace anchor: h-343b5b726c556de3 -/
def poissonCentralLogError (r : ℝ≥0) (j : ℕ) : ℝ :=
  Real.log (poissonCentralScaled r j)+((j:ℝ)-(r:ℝ))^2/(2*(r:ℝ))

/-- The exact logarithmic expression, retaining the genuine quantitative
log-Stirling gap rather than replacing it by an unproved error. Math Workspace anchor: h-343b5b726c556de3 -/
theorem poissonCentralLog_exact (r : ℝ≥0) (hr : 0<r) (j : ℕ) (hj : 0<j) :
    poissonCentralLogError r j=
      ((j:ℝ)-(r:ℝ))-(j:ℝ)*Real.log (1+((j:ℝ)-(r:ℝ))/(r:ℝ))-
      Real.log (1+((j:ℝ)-(r:ℝ))/(r:ℝ))/2-stirlingLogGap j+
      ((j:ℝ)-(r:ℝ))^2/(2*(r:ℝ)) := by
  have hjR : 0<(j:ℝ):=by exact_mod_cast hj
  have hrR : 0<(r:ℝ):=by exact_mod_cast hr
  have hlog : Real.log (1+((j:ℝ)-(r:ℝ))/(r:ℝ))=
      Real.log (j:ℝ)-Real.log (r:ℝ) := by
    rw [show 1+((j:ℝ)-(r:ℝ))/(r:ℝ)=(j:ℝ)/(r:ℝ) by field_simp [hrR.ne']; ring,
      Real.log_div hjR.ne' hrR.ne']
  unfold poissonCentralLogError poissonCentralScaled poissonPMFReal
  rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) hrR.ne',Real.log_mul (by norm_num) Real.pi_ne_zero,
    Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_pow,hlog,stirlingLogGap_formula j hj]
  ring

/-- Explicit central logarithm error constant depending only on K. Math Workspace anchor: h-343b5b726c556de3 -/
def poissonCentralConstant (K : ℝ) : ℝ := 4*K^3+K+1

/-- Uniform log estimate on the full K sqrt(r) window, for a concrete
large-rate cutoff ensuring log arguments lie in the Taylor domain. Math Workspace anchor: h-343b5b726c556de3 -/
theorem poissonCentralLog_uniform (K : ℝ) (hK : 0<K)
    (r : ℝ≥0) (hr1 : 1≤(r:ℝ)) (hrK : 2*K≤Real.sqrt (r:ℝ))
    (j : ℕ) (hj : |(j:ℝ)-(r:ℝ)|≤K*Real.sqrt (r:ℝ)) :
    |poissonCentralLogError r j|≤poissonCentralConstant K/Real.sqrt (r:ℝ) := by
  let l:ℝ:=r
  let w:=Real.sqrt l
  let x:=((j:ℝ)-l)/l
  have hl : 0<l:=by dsimp [l]; linarith
  have hw : 0<w:=Real.sqrt_pos.2 hl
  have hwsq : w^2=l:=Real.sq_sqrt hl.le
  have hw1 : 1≤w:=by
    by_contra! hh
    have hh2:=mul_nonneg hw.le (show 0≤1-w by linarith)
    dsimp [l] at hwsq
    nlinarith
  have hK2 : 2*K≤w:=hrK
  have hcenter : |(j:ℝ)-l|≤K*w:=hj
  have hdiv : |x|≤K/w := by
    unfold x
    rw [abs_div,abs_of_pos hl]
    calc
      _ ≤ (K*w)/l := div_le_div_of_nonneg_right hcenter hl.le
      _ = _ := by rw [←hwsq]; field_simp [hw.ne']
  have hxhalf : |x|≤1/2 := hdiv.trans ((div_le_iff₀ hw).mpr (by linarith))
  have hjL : l/2≤(j:ℝ) := by
    have hxlow: -(1/2:ℝ)≤x := (abs_le.mp hxhalf).1
    have hxl : -(l/2)≤(j:ℝ)-l := by
      have h:=mul_le_mul_of_nonneg_right hxlow hl.le
      have hex : x*l=(j:ℝ)-l := by unfold x; field_simp [hl.ne']
      rw [hex] at h
      linarith
    linarith
  have hjU : (j:ℝ)≤3*l/2 := by
    have hxup : x≤1/2 := (abs_le.mp hxhalf).2
    have h:=mul_le_mul_of_nonneg_right hxup hl.le
    have hex : x*l=(j:ℝ)-l := by unfold x; field_simp [hl.ne']
    rw [hex] at h
    linarith
  have hjpos : 0<j:=by
    have hjR : 0<(j:ℝ):=by linarith
    exact_mod_cast hjR
  have hr : 0<r:=by exact_mod_cast hl
  let R:=Real.log (1+x)-(x-x^2/2)
  have hR : |R|≤2*|x|^3:=poisson_log_quadratic_bound x hxhalf
  have hlog : |Real.log (1+x)|≤2*|x|:=poisson_log_linear_bound x hxhalf
  have hxpow : |x|^3≤(K/w)^3:=pow_le_pow_left₀ (abs_nonneg x) hdiv 3
  have hcube : l*|x|^3≤K^3/w := by
    calc
      _ ≤ l*(K/w)^3 := mul_le_mul_of_nonneg_left hxpow hl.le
      _ = _ := by rw [←hwsq]; field_simp [hw.ne']
  have he : poissonCentralLogError r j=
      l*x^3/2-(j:ℝ)*R-Real.log (1+x)/2-stirlingLogGap j := by
    rw [poissonCentralLog_exact r hr j hjpos]
    change ((j:ℝ)-l)-(j:ℝ)*Real.log (1+x)-Real.log (1+x)/2-stirlingLogGap j+
      ((j:ℝ)-l)^2/(2*l)=_
    unfold R x
    field_simp [hl.ne']
    ring
  have hgap_nonneg:=stirlingLogGap_nonneg j hjpos
  have hgap:=stirlingLogGap_upper j hjpos
  have hgap' : stirlingLogGap j≤1/(6*l) := by
    apply hgap.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith
  have hwl : w≤l := by
    rw [←hwsq]
    nlinarith [mul_nonneg hw.le (show 0≤w-1 by linarith)]
  have hgap'' : stirlingLogGap j≤1/w := by
    apply hgap'.trans
    apply div_le_div_of_nonneg_left (by norm_num) hw
    linarith
  have ht1 : |l*x^3/2|≤K^3/(2*w) := by
    rw [abs_div,abs_mul,abs_of_pos hl,abs_pow,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    have he' : K^3/(2*w)=K^3/w/2:=by ring
    rw [he']
    exact div_le_div_of_nonneg_right hcube (by norm_num)
  have ht2 : |(j:ℝ)*R|≤3*K^3/w := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(j:ℝ))]
    calc
      _ ≤ (j:ℝ)*(2*|x|^3) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ ≤ (3*l/2)*(2*|x|^3) := mul_le_mul_of_nonneg_right hjU (by positivity)
      _ = 3*(l*|x|^3) := by ring
      _ ≤ 3*(K^3/w) := mul_le_mul_of_nonneg_left hcube (by norm_num)
      _ = _ := by ring
  have ht3 : |Real.log (1+x)/2|≤K/w := by
    rw [abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    apply (div_le_iff₀ (by norm_num : 0<(2:ℝ))).mpr
    linarith
  have ht4 : |stirlingLogGap j|≤1/w:=by rwa [abs_of_nonneg hgap_nonneg]
  have heabs : |poissonCentralLogError r j|≤
      |l*x^3/2|+|(j:ℝ)*R|+|Real.log (1+x)/2|+|stirlingLogGap j| := by
    rw [he]
    calc
      _ ≤ |l*x^3/2-(j:ℝ)*R-Real.log (1+x)/2|+|stirlingLogGap j| :=
        poisson_abs_sub_triangle _ _
      _ ≤ (|l*x^3/2-(j:ℝ)*R|+|Real.log (1+x)/2|)+|stirlingLogGap j| := by
        exact add_le_add (poisson_abs_sub_triangle _ _) le_rfl
      _ ≤ _ := by
        exact add_le_add (add_le_add (poisson_abs_sub_triangle _ _) le_rfl) le_rfl
  calc
    _ ≤ K^3/(2*w)+3*K^3/w+K/w+1/w := by linarith
    _ ≤ poissonCentralConstant K/w := by
      unfold poissonCentralConstant
      have hz : 0≤K^3/w:=by positivity
      calc
        _ = K^3/w/2+3*(K^3/w)+K/w+1/w := by ring
        _ ≤ 4*(K^3/w)+K/w+1/w := by linarith only [hz]
        _ = _ := by ring

/-- The exact positive multiplicative relation between central mass and
the Gaussian scale, before bounding the relative error. Math Workspace anchor: h-343b5b726c556de3 -/
theorem poissonCentral_scaled_exp (r : ℝ≥0) (hr : 0<r) (j : ℕ) :
    poissonCentralScaled r j=
      Real.exp (-((j:ℝ)-(r:ℝ))^2/(2*(r:ℝ)))*
      Real.exp (poissonCentralLogError r j) := by
  have hp : 0<poissonCentralScaled r j := by
    have hrR : 0<(r:ℝ):=by exact_mod_cast hr
    unfold poissonCentralScaled
    exact mul_pos (by positivity) (poissonPMFReal_pos hr)
  rw [←Real.exp_add]
  have he : -((j:ℝ)-(r:ℝ))^2/(2*(r:ℝ))+poissonCentralLogError r j=
      Real.log (poissonCentralScaled r j) := by unfold poissonCentralLogError; ring
  rw [he,Real.exp_log hp]

/-- Literal uniform multiplicative O_K(r^(-1/2)) estimate, with a
concrete rate threshold depending only on K. Math Workspace anchor: h-343b5b726c556de3 -/
theorem poissonCentral_uniform_factorization (K : ℝ) (hK : 0<K) :
    ∃ C T : ℝ,0<C ∧ 0<T ∧ ∀ r : ℝ≥0,(T≤(r:ℝ))→
      ∀ j : ℕ,|(j:ℝ)-(r:ℝ)|≤K*Real.sqrt (r:ℝ)→
      ∃ E : ℝ,
        poissonCentralScaled r j=Real.exp (-((j:ℝ)-(r:ℝ))^2/(2*(r:ℝ)))*(1+E) ∧
        |E|≤C/Real.sqrt (r:ℝ) := by
  let c:=poissonCentralConstant K
  let t:=2*K+c+1
  have hc : 0<c:=by unfold c poissonCentralConstant; positivity
  have ht : 0<t:=by dsimp [t]; positivity
  refine ⟨2*c,t^2,by positivity,by positivity,?_⟩
  intro r hr j hj
  have hrposR : 0<(r:ℝ):=(sq_pos_of_ne_zero ht.ne').trans_le hr
  have hrpos : 0<r:=by exact_mod_cast hrposR
  have hrt : t≤Real.sqrt (r:ℝ) := by
    have hs:=Real.sq_sqrt hrposR.le
    by_contra! hh
    have hnon:=mul_pos (sub_pos.mpr hh) (show 0<t+Real.sqrt (r:ℝ) by positivity)
    nlinarith
  have hr1 : 1≤(r:ℝ):=by
    have ht1 : 1≤t:=by dsimp [t]; linarith
    have ht2 : (1:ℝ)≤t^2 := by
      calc
        _ = (1:ℝ)^2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) ht1 2
    exact ht2.trans hr
  have hrK : 2*K≤Real.sqrt (r:ℝ):=by dsimp [t] at hrt; linarith
  have hrc : c≤Real.sqrt (r:ℝ):=by dsimp [t] at hrt; linarith
  have hd:=poissonCentralLog_uniform K hK r hr1 hrK j hj
  change |poissonCentralLogError r j|≤c/Real.sqrt (r:ℝ) at hd
  have hd1 : |poissonCentralLogError r j|≤1:=hd.trans
    ((div_le_iff₀ (Real.sqrt_pos.2 hrposR)).mpr (by linarith))
  refine ⟨Real.exp (poissonCentralLogError r j)-1,?_,?_⟩
  · rw [show 1+(Real.exp (poissonCentralLogError r j)-1)=Real.exp (poissonCentralLogError r j) by ring]
    exact poissonCentral_scaled_exp r hrpos j
  · apply (Real.abs_exp_sub_one_le hd1).trans
    calc
      _ ≤ 2*(c/Real.sqrt (r:ℝ)):=mul_le_mul_of_nonneg_left hd (by norm_num)
      _ = _ := by ring

/-- The ratio of adjacent actual mass values. Math Workspace anchor: h-343b5b726c556de3 -/
theorem poissonCentral_mass_succ (r : ℝ≥0) (j : ℕ) :
    poissonPMFReal r (j+1)=((r:ℝ)/((j:ℝ)+1))*poissonPMFReal r j := by
  rw [poissonPMFReal,poissonPMFReal,Nat.factorial_succ,pow_succ]
  push_cast
  have hF : (j.factorial:ℝ)≠0:=by positivity
  have hj : ((j:ℝ)+1)≠0:=by positivity
  field_simp [hF,hj]

/-- A genuine global maximum is attained at the natural floor of the
rate, including the case of the two tied modes at integral rates. Math Workspace anchor: h-343b5b726c556de3 -/
theorem poissonCentral_mode (r : ℝ≥0) (j : ℕ) :
    poissonPMFReal r j≤poissonPMFReal r ⌊(r:ℝ)⌋₊ := by
  let m:=⌊(r:ℝ)⌋₊
  have hm1 : (m:ℝ)≤(r:ℝ):=Nat.floor_le (by positivity)
  have hm2 : (r:ℝ)<(m:ℝ)+1:=Nat.lt_floor_add_one _
  have hbefore (k : ℕ) (hk : k+1≤m) :
      poissonPMFReal r k≤poissonPMFReal r (k+1) := by
    have hkR : (k:ℝ)+1≤(m:ℝ):=by exact_mod_cast hk
    rw [poissonCentral_mass_succ]
    have h : 1≤(r:ℝ)/((k:ℝ)+1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h poissonPMFReal_nonneg
  have hafter (k : ℕ) (hk : m≤k) :
      poissonPMFReal r (k+1)≤poissonPMFReal r k := by
    have hkR : (m:ℝ)≤(k:ℝ):=by exact_mod_cast hk
    rw [poissonCentral_mass_succ]
    have h : (r:ℝ)/((k:ℝ)+1)≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h poissonPMFReal_nonneg
  change poissonPMFReal r j≤poissonPMFReal r m
  by_cases hj : j≤m
  · have h : ∀ b : ℕ,j≤b→b≤m→poissonPMFReal r j≤poissonPMFReal r b := by
      intro b hb
      induction b,hb using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ b hb ih =>
        intro hbm
        exact (ih (by omega)).trans (hbefore b hbm)
    exact h m hj le_rfl
  · have hj' : m≤j:=by omega
    clear hj
    induction j,hj' using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hafter k hk).trans ih

/-- Actual supremum of all Poisson mass values is the floor-mode mass. Math Workspace anchor: h-343b5b726c556de3 -/
theorem poissonCentral_sup_mode (r : ℝ≥0) :
    sSup (Set.range (poissonPMFReal r))=poissonPMFReal r ⌊(r:ℝ)⌋₊ := by
  have hb : BddAbove (Set.range (poissonPMFReal r)) :=
    ⟨_,by rintro x ⟨j,rfl⟩; exact poissonCentral_mode r j⟩
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro x ⟨j,rfl⟩
    exact poissonCentral_mode r j
  · exact le_csSup hb ⟨_,rfl⟩

/-- The global O(r^(-1/2)) bound from the actual maximizing mode and the
uniform central estimate for K=1. Math Workspace anchor: h-343b5b726c556de3 -/
theorem poissonCentral_global_bound :
    ∃ C T : ℝ,0<C ∧ 0<T ∧ ∀ r : ℝ≥0,T≤(r:ℝ)→
      sSup (Set.range (poissonPMFReal r))≤C/Real.sqrt (r:ℝ) := by
  rcases poissonCentral_uniform_factorization 1 (by norm_num) with
    ⟨C,T,hC,hT,hU⟩
  let d:=Real.sqrt (2*Real.pi)
  have hd : 0<d:=by unfold d; positivity
  refine ⟨(1+C)/d,max T 1,by positivity,(by positivity),?_⟩
  intro r hr
  have hTr : T≤(r:ℝ):=(le_max_left _ _).trans hr
  have hr1 : 1≤(r:ℝ):=(le_max_right _ _).trans hr
  have hrR : 0<(r:ℝ):=by linarith
  let w:=Real.sqrt (r:ℝ)
  have hw : 0<w:=Real.sqrt_pos.2 hrR
  have hwsq : w^2=(r:ℝ):=Real.sq_sqrt hrR.le
  have hw1 : 1≤w:=by
    by_contra! hh
    nlinarith [mul_nonneg hw.le (show 0≤1-w by linarith)]
  let m:=⌊(r:ℝ)⌋₊
  have hmlo : (m:ℝ)≤(r:ℝ):=Nat.floor_le hrR.le
  have hmhi : (r:ℝ)<(m:ℝ)+1:=Nat.lt_floor_add_one _
  have hcenter : |(m:ℝ)-(r:ℝ)|≤1*Real.sqrt (r:ℝ) := by
    change |(m:ℝ)-(r:ℝ)|≤1*w
    rw [abs_of_nonpos (by linarith)]
    linarith
  obtain ⟨E,hE,hEb⟩:=hU r hTr m hcenter
  have hEb' : |E|≤C := hEb.trans ((div_le_iff₀ hw).mpr
    (by nlinarith [mul_nonneg hC.le (show 0≤w-1 by linarith)]))
  have hGauss : Real.exp (-((m:ℝ)-(r:ℝ))^2/(2*(r:ℝ)))≤1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hscale : poissonCentralScaled r m≤1+C := by
    rw [hE]
    calc
      _ ≤ Real.exp (-((m:ℝ)-(r:ℝ))^2/(2*(r:ℝ)))*(1+|E|) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self E]) (by positivity)
      _ ≤ 1*(1+|E|) := mul_le_mul_of_nonneg_right hGauss (by positivity)
      _ ≤ _ := by linarith
  rw [poissonCentral_sup_mode]
  unfold poissonCentralScaled at hscale
  rw [Real.sqrt_mul (by positivity : 0≤2*Real.pi)] at hscale
  change d*w*poissonPMFReal r m≤1+C at hscale
  apply (le_div_iff₀ hw).mpr
  apply (le_div_iff₀ hd).mpr
  convert hscale using 1
  ring

end
end MathLibrary.AnalyticCombinatorics
