import MathLibrary.AnalyticCombinatorics.BinomialBoundarySaddle
import Mathlib.Analysis.SpecialFunctions.Stirling

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter Set
open scoped Classical Topology
noncomputable section

/-- Exact logarithmic relative Stirling error, using Mathlib's actual
normalization and its proved Robbins step bound. Math Workspace anchor: h-e1a2869d99e57815 -/
def stirlingLogGap (n : ℕ) : ℝ :=
  Real.log (Stirling.stirlingSeq n)-Real.log (Real.sqrt Real.pi)

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem stirlingLogGap_nonneg (n : ℕ) (hn : 0<n) : 0≤stirlingLogGap n := by
  unfold stirlingLogGap
  exact sub_nonneg.mpr (Real.log_le_log (by positivity)
    (Stirling.sqrt_pi_le_stirlingSeq hn.ne'))

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem stirlingLogGap_tendsto : Tendsto stirlingLogGap atTop (𝓝 0) := by
  have h := (Real.continuousAt_log (x:=Real.sqrt Real.pi) (by positivity)).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  simpa [stirlingLogGap,Function.comp_def] using h.sub_const (Real.log (Real.sqrt Real.pi))

/-- Telescoping the sharp step bound, rather than inferring an order
estimate from an asymptotic equivalent. Math Workspace anchor: h-e1a2869d99e57815 -/
theorem stirlingLogGap_telescoped (n d : ℕ) (hn : 0<n) :
    stirlingLogGap n-stirlingLogGap (n+d)≤1/(12*(n:ℝ))-1/(12*((n+d:ℕ):ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Stirling.log_stirlingSeq_diff_le (n+d)
    have he : stirlingLogGap (n+d)-stirlingLogGap (n+(d+1))≤
        1/(12*((n+d:ℕ):ℝ))-1/(12*((n+(d+1):ℕ):ℝ)) := by
      have hm : 0<((n+d:ℕ):ℝ) := by exact_mod_cast (show 0<n+d by omega)
      have hstep : (1:ℝ)/(12*((n+d:ℕ):ℝ)*(((n+d:ℕ):ℝ)+1))=
          1/(12*((n+d:ℕ):ℝ))-1/(12*(((n+d:ℕ):ℝ)+1)) := by
        field_simp [hm.ne',show ((n+d:ℕ):ℝ)+1≠0 by positivity]
        ring
      rw [hstep] at h
      rw [←Nat.add_assoc]
      simp only [Nat.cast_add,Nat.cast_one] at h ⊢
      unfold stirlingLogGap
      linarith
    linarith

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem stirlingLogGap_upper (n : ℕ) (hn : 0<n) :
    stirlingLogGap n≤1/(12*(n:ℝ)) := by
  have hlim : Tendsto (fun d : ℕ=>stirlingLogGap n-stirlingLogGap (n+d)) atTop
      (𝓝 (stirlingLogGap n)) := by
    have hd : Tendsto (fun d : ℕ=>n+d) atTop atTop := by
      simpa [Nat.add_comm] using tendsto_add_atTop_nat n
    simpa [Function.comp_def] using (stirlingLogGap_tendsto.comp hd).const_sub (stirlingLogGap n)
  apply le_of_tendsto hlim
  exact Filter.Eventually.of_forall (fun d=>(stirlingLogGap_telescoped n d hn).trans
    (sub_le_self _ (by positivity)))

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem stirlingLogGap_formula (n : ℕ) (hn : 0<n) :
    stirlingLogGap n=Real.log (n.factorial:ℝ)-
      (Real.log 2+Real.log (n:ℝ))/2-(n:ℝ)*(Real.log (n:ℝ)-1)-Real.log Real.pi/2 := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  unfold stirlingLogGap
  rw [Stirling.log_stirlingSeq_formula,Real.log_mul (by norm_num : (2:ℝ)≠0) hnR.ne',
    Real.log_div hnR.ne' (Real.exp_ne_zero _),Real.log_exp,Real.log_sqrt Real.pi_pos.le]
  ring

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
def binomialInteriorP (n k : ℕ) : ℝ := (k:ℝ)/(n:ℝ)
/-- Math Workspace anchor: h-e1a2869d99e57815 -/
def binomialInteriorQ (n k : ℕ) : ℝ := 1-binomialInteriorP n k
/-- Math Workspace anchor: h-e1a2869d99e57815 -/
def binomialInteriorRadius (n k : ℕ) : ℝ := binomialInteriorP n k/binomialInteriorQ n k

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem binomialInterior_q_formula (n k : ℕ) (hn : 0<n) (hk : k≤n) :
    binomialInteriorQ n k=((n-k:ℕ):ℝ)/(n:ℝ) := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold binomialInteriorQ binomialInteriorP
  rw [Nat.cast_sub hk]
  field_simp [hnR]

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem binomialInterior_pq_pos (n k : ℕ) (hk : 0<k) (hkn : k<n) :
    0<binomialInteriorP n k ∧ 0<binomialInteriorQ n k := by
  have hn : 0<n := by omega
  constructor
  · unfold binomialInteriorP
    positivity
  · rw [binomialInterior_q_formula n k hn hkn.le]
    apply div_pos
    · exact_mod_cast (show 0<n-k by omega)
    · exact_mod_cast hn

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem binomialInterior_matching (n k : ℕ) (hk : 0<k) (hkn : k<n) :
    0<binomialInteriorRadius n k ∧
      tiltRadiusMean bernoulliTiltSupport (binomialInteriorRadius n k)=binomialInteriorP n k := by
  obtain ⟨hp,hq⟩ := binomialInterior_pq_pos n k hk hkn
  refine ⟨div_pos hp hq,?_⟩
  rw [bernoulliTilt_mean,binomialInteriorRadius]
  have hsum : binomialInteriorP n k+binomialInteriorQ n k=1 := by
    unfold binomialInteriorQ; ring
  have hd : 1+binomialInteriorP n k/binomialInteriorQ n k≠0 := by positivity
  field_simp [hq.ne',hd]
  nlinarith

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem binomialInterior_variance (n k : ℕ) (hk : 0<k) (hkn : k<n) :
    tiltRadiusVariance bernoulliTiltSupport (binomialInteriorRadius n k)=
      binomialInteriorP n k*binomialInteriorQ n k := by
  have h := binomialInterior_matching n k hk hkn
  rw [bernoulliTilt_variance _ h.1,←bernoulliTilt_mean,h.2,←binomialInteriorQ]

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem binomialInterior_matching_unique (n k : ℕ) (hk : 0<k) (hkn : k<n)
    (r : ℝ) (hr : 0<r) (hm : tiltRadiusMean bernoulliTiltSupport r=binomialInteriorP n k) :
    r=binomialInteriorRadius n k :=
  (tiltRadiusMean_strictMono bernoulliTiltSupport).injOn hr
    (binomialInterior_matching n k hk hkn).1
    (hm.trans (binomialInterior_matching n k hk hkn).2.symm)

/-- Actual leading term p^{-k}(1-p)^{-(n-k)} divided by the Gaussian
normalizer. The negative integer powers are written as one inverse. Math Workspace anchor: h-e1a2869d99e57815 -/
def binomialInteriorMain (n k : ℕ) : ℝ :=
  ((binomialInteriorP n k)^k*(binomialInteriorQ n k)^(n-k)*
    Real.sqrt (2*Real.pi*(n:ℝ)*binomialInteriorP n k*binomialInteriorQ n k))⁻¹

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem binomialInteriorMain_written (n k : ℕ) :
    binomialInteriorMain n k=
      ((binomialInteriorP n k)^k)⁻¹*((binomialInteriorQ n k)^(n-k))⁻¹/
        Real.sqrt (2*Real.pi*(n:ℝ)*binomialInteriorP n k*binomialInteriorQ n k) := by
  unfold binomialInteriorMain
  simp [div_eq_mul_inv]
  ring

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
def binomialInteriorActual (n k : ℕ) : ℝ :=
  ((tiltPolynomial bernoulliTiltSupport)^n).coeff k

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem binomialInteriorActual_choose (n k : ℕ) : binomialInteriorActual n k=(n.choose k:ℝ) := by
  rw [binomialInteriorActual,bernoulliTiltPolynomial,Polynomial.coeff_one_add_X_pow]

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem binomialInteriorMain_pos (n k : ℕ) (hk : 0<k) (hkn : k<n) :
    0<binomialInteriorMain n k := by
  obtain ⟨hp,hq⟩ := binomialInterior_pq_pos n k hk hkn
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  unfold binomialInteriorMain
  positivity

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem binomialInterior_saddleMain_exact (n k : ℕ) (hk : 0<k) (hkn : k<n) :
    ((tiltPolynomial bernoulliTiltSupport).eval (binomialInteriorRadius n k))^n *
      ((binomialInteriorRadius n k)^k)⁻¹ /
      Real.sqrt (2*Real.pi*(n:ℝ)*tiltRadiusVariance bernoulliTiltSupport (binomialInteriorRadius n k))=
      binomialInteriorMain n k := by
  obtain ⟨hp,hq⟩ := binomialInterior_pq_pos n k hk hkn
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let p := binomialInteriorP n k
  let q := binomialInteriorQ n k
  have hsum : p+q=1 := by dsimp [p,q,binomialInteriorQ]; ring
  have hq0 : q≠0 := hq.ne'
  have hp0 : p≠0 := hp.ne'
  have hr : 1+p/q=q⁻¹ := by field_simp [hq0]; linarith
  rw [bernoulliTilt_eval,binomialInterior_variance n k hk hkn,binomialInteriorRadius,
    binomialInteriorMain]
  change (1+p/q)^n*((p/q)^k)⁻¹/Real.sqrt (2*Real.pi*(n:ℝ)*(p*q))=
    (p^k*q^(n-k)*Real.sqrt (2*Real.pi*(n:ℝ)*p*q))⁻¹
  rw [hr,inv_pow,div_pow,inv_div,show 2*Real.pi*(n:ℝ)*(p*q)=2*Real.pi*(n:ℝ)*p*q by ring]
  have hnEq : n=k+(n-k) := by omega
  nth_rw 1 [hnEq,pow_add]
  have hs : 0<Real.sqrt (2*Real.pi*(n:ℝ)*p*q) := by
    apply Real.sqrt_pos.2
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hnR) hp) hq
  have hpPow : p^k≠0 := pow_ne_zero _ hp0
  have hqPow : q^k≠0 := pow_ne_zero _ hq0
  have hqOther : q^(n-k)≠0 := pow_ne_zero _ hq0
  field_simp [hpPow,hqPow,hqOther,hs.ne']

/-- True coefficient from the factorial identity; no use of a saddle-point
asymptotic. Math Workspace anchor: h-e1a2869d99e57815 -/
theorem binomialInterior_choose_factorial (n k : ℕ) (hkn : k≤n) :
    (n.choose k:ℝ)=(n.factorial:ℝ)/((k.factorial:ℝ)*((n-k).factorial:ℝ)) := by
  have h := congrArg (fun a : ℕ=>(a:ℝ)) (Nat.choose_mul_factorial_mul_factorial hkn)
  push_cast at h
  apply (eq_div_iff (by positivity)).mpr
  linarith

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem binomialInterior_log_ratio (n k : ℕ) (hk : 0<k) (hkn : k<n) :
    Real.log (binomialInteriorActual n k/binomialInteriorMain n k)=
      stirlingLogGap n-stirlingLogGap k-stirlingLogGap (n-k) := by
  have hn : 0<n := by omega
  have hl : 0<n-k := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hlR : 0<((n-k:ℕ):ℝ) := by exact_mod_cast hl
  have hnl : (n:ℝ)=(k:ℝ)+((n-k:ℕ):ℝ) := by rw [Nat.cast_sub hkn.le]; ring
  obtain ⟨hp,hq⟩ := binomialInterior_pq_pos n k hk hkn
  have hcp : 0<binomialInteriorActual n k := by
    rw [binomialInteriorActual_choose,binomialInterior_choose_factorial n k hkn.le]
    positivity
  have hmp := binomialInteriorMain_pos n k hk hkn
  rw [Real.log_div hcp.ne' hmp.ne',binomialInteriorActual_choose,
    binomialInterior_choose_factorial n k hkn.le,
    Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    stirlingLogGap_formula n hn,stirlingLogGap_formula k hk,stirlingLogGap_formula (n-k) hl]
  unfold binomialInteriorMain
  have hnorm : 0<2*Real.pi*(n:ℝ)*binomialInteriorP n k*binomialInteriorQ n k := by
    positivity
  rw [Real.log_inv,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_sqrt hnorm.le,
    Real.log_mul (by positivity) hq.ne',Real.log_mul (by positivity) hp.ne',
    Real.log_mul (by positivity) hnR.ne',Real.log_mul (by norm_num) Real.pi_ne_zero]
  have hpLog : Real.log (binomialInteriorP n k)=Real.log (k:ℝ)-Real.log (n:ℝ) := by
    unfold binomialInteriorP
    rw [Real.log_div hkR.ne' hnR.ne']
  have hqLog : Real.log (binomialInteriorQ n k)=Real.log ((n-k:ℕ):ℝ)-Real.log (n:ℝ) := by
    rw [binomialInterior_q_formula n k hn hkn.le,Real.log_div hlR.ne' hnR.ne']
  rw [hpLog,hqLog,hnl]
  ring

/-- Math Workspace anchor: h-e1a2869d99e57815 -/
theorem binomialInterior_ratio_exp (n k : ℕ) (hk : 0<k) (hkn : k<n) :
    binomialInteriorActual n k/binomialInteriorMain n k=
      Real.exp (stirlingLogGap n-stirlingLogGap k-stirlingLogGap (n-k)) := by
  have hcp : 0<binomialInteriorActual n k := by
    rw [binomialInteriorActual_choose,binomialInterior_choose_factorial n k hkn.le]
    positivity
  rw [←binomialInterior_log_ratio n k hk hkn,Real.exp_log (div_pos hcp
    (binomialInteriorMain_pos n k hk hkn))]

/-- The original uniform O(n^{-1}) relative error, with an explicit
constant for each fixed interior lower bound eps. Math Workspace anchor: h-e1a2869d99e57815 -/
theorem binomialInterior_uniform_error (eps : ℝ) (heps : 0<eps) (n k : ℕ)
    (hn : 0<n) (hkn : k≤n) (hpε : eps≤binomialInteriorP n k)
    (hqε : eps≤binomialInteriorQ n k) :
    |binomialInteriorActual n k/binomialInteriorMain n k-1|≤
      (2*((1+2/eps)/12))/(n:ℝ) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hp : 0<binomialInteriorP n k := heps.trans_le hpε
  have hq : 0<binomialInteriorQ n k := heps.trans_le hqε
  have hk : 0<k := by
    by_contra! h
    have hk0 : k=0 := by omega
    simp [binomialInteriorP,hk0] at hp
  have hlt : k<n := by
    by_contra! hn'
    have he : k=n := le_antisymm hkn hn'
    rw [binomialInterior_q_formula n k hn hkn,he,Nat.sub_self,Nat.cast_zero,zero_div] at hq
    linarith
  have hl : 0<n-k := by omega
  have hknR : eps*(n:ℝ)≤(k:ℝ) := by
    unfold binomialInteriorP at hpε
    exact (le_div_iff₀ hnR).mp hpε
  have hlnR : eps*(n:ℝ)≤((n-k:ℕ):ℝ) := by
    rw [binomialInterior_q_formula n k hn hkn] at hqε
    exact (le_div_iff₀ hnR).mp hqε
  let d := stirlingLogGap n-stirlingLogGap k-stirlingLogGap (n-k)
  have h0 := stirlingLogGap_nonneg n hn
  have h1 := stirlingLogGap_nonneg k hk
  have h2 := stirlingLogGap_nonneg (n-k) hl
  have hnB := stirlingLogGap_upper n hn
  have hkB := stirlingLogGap_upper k hk
  have hlB := stirlingLogGap_upper (n-k) hl
  have hd : |d|≤1/(12*(n:ℝ))+1/(12*(k:ℝ))+1/(12*((n-k:ℕ):ℝ)) := by
    apply abs_le.mpr
    dsimp [d]
    constructor <;> linarith
  have hsmall (m : ℕ) (hm : 0<m) : (1:ℝ)/(12*(m:ℝ))≤1/12 := by
    have hmR : (1:ℝ)≤m := by exact_mod_cast (show 1≤m by omega)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hd1 : |d|≤1 := by
    have hnn := hsmall n hn
    have hkk := hsmall k hk
    have hll := hsmall (n-k) hl
    linarith
  rw [binomialInterior_ratio_exp n k hk hlt]
  change |Real.exp d-1|≤_
  apply (Real.abs_exp_sub_one_le hd1).trans
  have hku : (1:ℝ)/(12*(k:ℝ))≤1/(12*(eps*(n:ℝ))) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hlu : (1:ℝ)/(12*((n-k:ℕ):ℝ))≤1/(12*(eps*(n:ℝ))) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    _ ≤ 2*(1/(12*(n:ℝ))+1/(12*(eps*(n:ℝ)))+1/(12*(eps*(n:ℝ)))) := by linarith
    _ = _ := by field_simp [heps.ne',hnR.ne']; ring
/-- Exact multiplicative form of the uniform expansion: the relative
remainder is bounded by one constant times 1/n throughout the prescribed
interior interval. Math Workspace anchor: h-e1a2869d99e57815 -/
theorem binomialInterior_uniform_factorization (eps : ℝ) (heps : 0<eps) (n k : ℕ)
    (hk : 0<k) (hkn : k<n) (hpε : eps≤binomialInteriorP n k)
    (hqε : eps≤binomialInteriorQ n k) :
    ∃ E : ℝ,binomialInteriorActual n k=binomialInteriorMain n k*(1+E) ∧
      |E|≤(2*((1+2/eps)/12))/(n:ℝ) := by
  refine ⟨binomialInteriorActual n k/binomialInteriorMain n k-1,?_,
    binomialInterior_uniform_error eps heps n k (by omega) hkn.le hpε hqε⟩
  have hp := binomialInteriorMain_pos n k hk hkn
  field_simp [hp.ne']
  ring


end
end MathLibrary.AnalyticCombinatorics
