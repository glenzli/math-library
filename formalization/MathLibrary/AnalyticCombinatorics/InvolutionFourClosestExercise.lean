import MathLibrary.AnalyticCombinatorics.InvolutionParityGaussianLimit

namespace MathLibrary.AnalyticCombinatorics
open Finset Set Filter ProbabilityTheory Asymptotics
open scoped Classical NNReal ENNReal Topology
noncomputable section

/-- The true matched alpha at u=4, not an approximate saddle. Math Workspace anchor: h-6977eb0c3866b97f -/
theorem involutionFourAlpha_exact (n : ℕ) :
    (involutionSaddleAlpha 4 n:ℝ)=4*Real.sqrt ((n:ℝ)+4)-8 := by
  unfold involutionSaddleAlpha involutionSaddleRadius
  push_cast
  change (4:ℝ)*((Real.sqrt ((4:ℝ)^2+4*(n:ℝ))-4)/2)=_
  rw [show (4:ℝ)^2+4*(n:ℝ)=4*((n:ℝ)+4) by ring,Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),
    show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  ring

/-- The exact two leading terms with a concrete O(n^(-1/2)) remainder,
from rationalizing the difference of square roots. Math Workspace anchor: h-6977eb0c3866b97f -/
theorem involutionFourAlpha_error (n : ℕ) (hn : 0< n) :
    |(involutionSaddleAlpha 4 n:ℝ)-(4*Real.sqrt (n:ℝ)-8)|≤8/Real.sqrt (n:ℝ) := by
  let v:=Real.sqrt (n:ℝ)
  let w:=Real.sqrt ((n:ℝ)+4)
  have hv : 0< v:=by unfold v; positivity
  have hw : 0< w:=by unfold w; positivity
  have hle : v≤ w:=Real.sqrt_le_sqrt (by linarith)
  have hv2 : v^2=(n:ℝ):=Real.sq_sqrt (by positivity)
  have hw2 : w^2=(n:ℝ)+4:=Real.sq_sqrt (by positivity)
  have he : (w-v)*(w+v)=4:=by nlinarith
  rw [involutionFourAlpha_exact]
  change |4*w-8-(4*v-8)|≤8/v
  rw [show 4*w-8-(4*v-8)=4*(w-v) by ring,abs_of_nonneg (by linarith)]
  apply (le_div_iff₀ hv).mpr
  have hh := mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hle)
  nlinarith

/-- Math Workspace anchor: h-6977eb0c3866b97f -/
theorem involutionFourAlpha_bigO :
    (fun n : ℕ=>(involutionSaddleAlpha 4 n:ℝ)-(4*Real.sqrt (n:ℝ)-8)) =O[atTop]
      (fun n : ℕ=>(n:ℝ)^(-1/2:ℝ)) := by
  apply isBigO_iff.2
  refine ⟨8,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have h := involutionFourAlpha_error n (by omega)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg (by positivity : 0≤(n:ℝ)),←Real.sqrt_eq_rpow]
  simpa only [div_eq_mul_inv] using h

/-- A concrete closest parity choice for every n, rounding the
shifted lattice coordinate to the nearest nonnegative integer. Math Workspace anchor: h-6977eb0c3866b97f -/
def involutionFourClosest (n : ℕ) : ℕ :=
  2*⌊((involutionSaddleAlpha 4 n:ℝ)+1-((n%2:ℕ):ℝ))/2⌋₊+n%2

/-- Math Workspace anchor: h-6977eb0c3866b97f -/
theorem involutionFourClosest_parity (n : ℕ) : involutionFourClosest n%2=n%2 := by
  unfold involutionFourClosest
  omega

/-- Math Workspace anchor: h-6977eb0c3866b97f -/
theorem involutionFourClosest_distance (n : ℕ) :
    |(involutionFourClosest n:ℝ)-(involutionSaddleAlpha 4 n:ℝ)|≤1 := by
  let a:ℝ:=involutionSaddleAlpha 4 n
  let p:ℝ:=(n%2:ℕ)
  let t:ℝ:=(a+1-p)/2
  have ha : 0≤ a:=by positivity
  have hp : p≤1:=by change ((n%2:ℕ):ℝ)≤1; exact_mod_cast (show n%2≤1 by omega)
  have ht : 0≤ t:=by unfold t; linarith
  have hL:=Nat.floor_le ht
  have hU:=Nat.lt_floor_add_one t
  change |((2*⌊t⌋₊+n%2:ℕ):ℝ)-a|≤1
  push_cast
  change |2*(⌊t⌋₊:ℝ)+p-a|≤1
  rw [abs_le]
  dsimp [t] at hL hU
  constructor <;> linarith

/-- The rounded point really is a minimizer over all nonnegative
correct-parity counts, including the possible ties. Math Workspace anchor: h-6977eb0c3866b97f -/
theorem involutionFourClosest_minimal (n b : ℕ) (hb : b%2=n%2) :
    |(involutionFourClosest n:ℝ)-(involutionSaddleAlpha 4 n:ℝ)|≤
      |(b:ℝ)-(involutionSaddleAlpha 4 n:ℝ)| := by
  let f:=involutionFourClosest n
  let a:ℝ:=involutionSaddleAlpha 4 n
  have hp:=involutionFourClosest_parity n
  change f%2=n%2 at hp
  change |(f:ℝ)-a|≤ |(b:ℝ)-a|
  have hd: |(f:ℝ)-a|≤1:=involutionFourClosest_distance n
  by_cases he : b=f
  · rw [he]
  · apply hd.trans
    rcases lt_or_gt_of_ne he with h | h
    · have hgap : b+2≤ f:=by omega
      have hgapR : (b:ℝ)+2≤(f:ℝ):=by exact_mod_cast hgap
      have hbR : 1≤ -((b:ℝ)-a):=by linarith [(abs_le.mp hd).2]
      exact hbR.trans (neg_le_abs _)
    · have hgap : f+2≤ b:=by omega
      have hgapR : (f:ℝ)+2≤(b:ℝ):=by exact_mod_cast hgap
      have hbR : 1≤(b:ℝ)-a:=by linarith [(abs_le.mp hd).1]
      exact hbR.trans (le_abs_self _)

/-- Any closest correct parity choice, not merely the canonical rounded
one, has standardized distance tending to zero. Math Workspace anchor: h-6977eb0c3866b97f -/
theorem involutionFourClosest_choice_distance (b : ℕ→ℕ)
    (hmin : ∀ᶠ n : ℕ in atTop, b n%2=n%2 ∧
      ∀ k : ℕ,k%2=n%2→|(b n:ℝ)-(involutionSaddleAlpha 4 n:ℝ)|≤
        |(k:ℝ)-(involutionSaddleAlpha 4 n:ℝ)|) :
    ∀ᶠ n : ℕ in atTop,|(b n:ℝ)-(involutionSaddleAlpha 4 n:ℝ)|≤1 := by
  filter_upwards [hmin] with n hn
  exact (hn.2 _ (involutionFourClosest_parity n)).trans (involutionFourClosest_distance n)

/-- Math Workspace anchor: h-6977eb0c3866b97f -/
theorem involutionFourClosest_standardized (b : ℕ→ℕ)
    (hmin : ∀ᶠ n : ℕ in atTop, b n%2=n%2 ∧
      ∀ k : ℕ,k%2=n%2→|(b n:ℝ)-(involutionSaddleAlpha 4 n:ℝ)|≤
        |(k:ℝ)-(involutionSaddleAlpha 4 n:ℝ)|) :
    Tendsto (fun n=>involutionSaddleZ 4 n (b n)) atTop (𝓝 0) := by
  have hi:=tendsto_inv_atTop_zero.comp (involutionSaddleDeviation_atTop 4 (by norm_num))
  apply squeeze_zero_norm' _ hi
  filter_upwards [involutionFourClosest_choice_distance b hmin,eventually_ge_atTop (1:ℕ)] with n hn hn1
  have hv:=involutionSaddleDeviation_pos 4 (by norm_num) n (by omega)
  rw [Real.norm_eq_abs,involutionSaddleZ,abs_div]
  change |(b n:ℝ)-(involutionSaddleAlpha 4 n:ℝ)|/|involutionSaddleDeviation 4 n|≤(involutionSaddleDeviation 4 n)⁻¹
  rw [abs_of_pos hv,←one_div]
  exact div_le_div_of_nonneg_right hn hv.le

/-- The exact normalizing scale sqrt(alpha) / n^(1/4) tends to 2. Math Workspace anchor: h-6977eb0c3866b97f -/
theorem involutionFourDeviation_ratio :
    Tendsto (fun n : ℕ=>involutionSaddleDeviation 4 n/(n:ℝ)^(1/4:ℝ)) atTop (𝓝 2) := by
  have h := (involutionSaddleRadius_ratio 4).const_mul (4:ℝ)
  norm_num at h
  have hA : Tendsto (fun n : ℕ=>(involutionSaddleAlpha 4 n:ℝ)/Real.sqrt (n:ℝ)) atTop (𝓝 4) := by
    simpa only [involutionSaddleAlpha,NNReal.coe_mul,NNReal.coe_ofNat,←mul_div_assoc] using h
  have hS:=Real.continuous_sqrt.continuousAt.tendsto.comp hA
  rw [show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hS
  apply hS.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  change Real.sqrt ((involutionSaddleAlpha 4 n:ℝ)/Real.sqrt (n:ℝ))=
    Real.sqrt (involutionSaddleAlpha 4 n:ℝ)/(n:ℝ)^(1/4:ℝ)
  rw [Real.sqrt_div (by positivity : 0≤(involutionSaddleAlpha 4 n:ℝ))]
  have he : Real.sqrt (Real.sqrt (n:ℝ))=(n:ℝ)^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity : 0≤(n:ℝ))]
    norm_num
  rw [he]

/-- Uniform local theorem at the truly nearest count gives twice phi(0)
after multiplying the original mass by sqrt(alpha). Math Workspace anchor: h-6977eb0c3866b97f -/
theorem involutionFourClosest_scaledMass (b : ℕ→ℕ)
    (hmin : ∀ᶠ n : ℕ in atTop, b n%2=n%2 ∧
      ∀ k : ℕ,k%2=n%2→|(b n:ℝ)-(involutionSaddleAlpha 4 n:ℝ)|≤
        |(k:ℝ)-(involutionSaddleAlpha 4 n:ℝ)|) :
    Tendsto (fun n=>involutionSaddleDeviation 4 n*involutionFixedCountMass n (b n) 4) atTop
      (𝓝 (2*gaussianPDFReal 0 1 0)) := by
  let p:=gaussianPDFReal 0 1
  have hp : Continuous p:=by
    rw [show p=(fun x=>Real.exp (-x^2/2)/Real.sqrt (2*Real.pi)) from funext involutionGaussian_phi]
    fun_prop
  have hφ:=(hp.continuousAt.tendsto.comp (involutionFourClosest_standardized b hmin)).const_mul (2:ℝ)
  have hE : Tendsto (fun n=>involutionSaddleDeviation 4 n*involutionFixedCountMass n (b n) 4-
      2*p (involutionSaddleZ 4 n (b n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hU:=involutionSaddle_localUniform 4 (by norm_num) 1 ε (by norm_num) hε
    filter_upwards [hU,hmin,involutionFourClosest_choice_distance b hmin,
      (involutionSaddleDeviation_atTop 4 (by norm_num)).eventually (eventually_ge_atTop (1:ℝ))] with n hU hn hd hv
    rw [Real.dist_eq,sub_zero]
    exact hU (b n) hn.1 (by simpa only [one_mul] using hd.trans hv)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hE.add hφ

/-- The source's exact limit for every closest-parity choice, including
ties; probability is the true finite involution mass. Math Workspace anchor: h-6977eb0c3866b97f -/
theorem involutionFourClosest_source_limit (b : ℕ→ℕ)
    (hmin : ∀ᶠ n : ℕ in atTop, b n%2=n%2 ∧
      ∀ k : ℕ,k%2=n%2→|(b n:ℝ)-(involutionSaddleAlpha 4 n:ℝ)|≤
        |(k:ℝ)-(involutionSaddleAlpha 4 n:ℝ)|) :
    Tendsto (fun n : ℕ=>(n:ℝ)^(1/4:ℝ)*involutionFixedCountMass n (b n) 4) atTop
      (𝓝 (1/Real.sqrt (2*Real.pi))) := by
  have h:=(involutionFourClosest_scaledMass b hmin).div involutionFourDeviation_ratio (by norm_num : (2:ℝ)≠0)
  have he : 2*gaussianPDFReal 0 1 0/2=1/Real.sqrt (2*Real.pi) := by
    rw [involutionGaussian_phi]
    norm_num
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hv := involutionSaddleDeviation_pos 4 (by norm_num) n (by omega)
  have hN : 0<(n:ℝ)^(1/4:ℝ):=Real.rpow_pos_of_pos (by positivity) _
  change (involutionSaddleDeviation 4 n*involutionFixedCountMass n (b n) 4)/(involutionSaddleDeviation 4 n/(n:ℝ)^(1/4:ℝ))=
    (n:ℝ)^(1/4:ℝ)*involutionFixedCountMass n (b n) 4
  field_simp [hv.ne',hN.ne']

/-- Math Workspace anchor: h-6977eb0c3866b97f -/
theorem involutionFourClosest_actual_limit :
    Tendsto (fun n : ℕ=>(n:ℝ)^(1/4:ℝ)*involutionFixedCountMass n (involutionFourClosest n) 4) atTop
      (𝓝 (1/Real.sqrt (2*Real.pi))) :=
  involutionFourClosest_source_limit involutionFourClosest
    (Eventually.of_forall (fun n=>⟨involutionFourClosest_parity n,involutionFourClosest_minimal n⟩))

end
end MathLibrary.AnalyticCombinatorics
