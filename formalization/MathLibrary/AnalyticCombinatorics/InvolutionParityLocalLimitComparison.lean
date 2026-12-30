import MathLibrary.AnalyticCombinatorics.InvolutionParityLocalLimitCore

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter Equiv ProbabilityTheory Asymptotics
open scoped Classical NNReal ENNReal Topology
noncomputable section

/-- The Poisson second-coordinate normalizing scale at the actual
matched saddle. Math Workspace anchor: h-c3f54be5bc6efdcf -/
def involutionSaddleScale (u : ℝ≥0) (n : ℕ) : ℝ :=
  Real.sqrt (2*Real.pi*(involutionSaddleBeta u n:ℝ))

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
def involutionSaddlePoissonA (u : ℝ≥0) (n f : ℕ) : ℝ :=
  poissonPMFReal (involutionSaddleAlpha u n) f

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
def involutionSaddleCompanionScaled (u : ℝ≥0) (n f : ℕ) : ℝ :=
  involutionSaddleScale u n*
    involutionPoissonCompanionMass n (involutionSaddleRadius u n) f

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
def involutionSaddleParityUnnormalized (u : ℝ≥0) (n f : ℕ) : ℝ :=
  if f%2=n%2 then involutionSaddlePoissonA u n f else 0

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
def involutionSaddleRawScaled (u : ℝ≥0) (n f : ℕ) : ℝ :=
  involutionSaddlePoissonA u n f*involutionSaddleCompanionScaled u n f

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
def involutionSaddleScaledTotal (u : ℝ≥0) (n : ℕ) : ℝ :=
  involutionSaddleScale u n*involutionPoissonTotal n u (involutionSaddleRadius u n)

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
def involutionSaddleParityTotal (u : ℝ≥0) (n : ℕ) : ℝ :=
  poissonParityMass (involutionSaddleAlpha u n) n

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
def involutionSaddleDifference (u : ℝ≥0) (n : ℕ) : ℝ :=
  ∑' f : ℕ,|involutionSaddleRawScaled u n f-involutionSaddleParityUnnormalized u n f|

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem poissonReal_mass_le_one (r : ℝ≥0) (j : ℕ) : poissonPMFReal r j≤1 := by
  rw [←poissonCentralMass_pmf]
  simpa using ENNReal.toReal_mono (show (1:ℝ≥0∞)≠⊤ by simp) ((poissonPMF r).coe_le_one j)

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleA_nonneg (u : ℝ≥0) (n f : ℕ) :
    0≤ involutionSaddlePoissonA u n f := poissonPMFReal_nonneg

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleCompanion_bounds (u : ℝ≥0) (n f : ℕ) :
    0≤ involutionSaddleCompanionScaled u n f ∧
      involutionSaddleCompanionScaled u n f≤ involutionSaddleScale u n := by
  unfold involutionSaddleCompanionScaled involutionPoissonCompanionMass
  split
  · refine ⟨mul_nonneg (Real.sqrt_nonneg _) poissonPMFReal_nonneg,?_⟩
    unfold involutionSaddleScale
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (poissonReal_mass_le_one _ _) (Real.sqrt_nonneg _)
  · constructor
    · rw [mul_zero]
    · rw [mul_zero]
      exact Real.sqrt_nonneg _

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleParity_bounds (u : ℝ≥0) (n f : ℕ) :
    0≤ involutionSaddleParityUnnormalized u n f ∧
      involutionSaddleParityUnnormalized u n f≤ involutionSaddlePoissonA u n f := by
  unfold involutionSaddleParityUnnormalized
  split <;> simp [involutionSaddleA_nonneg]

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleRaw_bounds (u : ℝ≥0) (n f : ℕ) :
    0≤ involutionSaddleRawScaled u n f ∧
      involutionSaddleRawScaled u n f≤ involutionSaddleScale u n*involutionSaddlePoissonA u n f := by
  unfold involutionSaddleRawScaled
  refine ⟨mul_nonneg (involutionSaddleA_nonneg u n f) (involutionSaddleCompanion_bounds u n f).1,?_⟩
  rw [mul_comm (involutionSaddleScale u n)]
  exact mul_le_mul_of_nonneg_left (involutionSaddleCompanion_bounds u n f).2
    (involutionSaddleA_nonneg u n f)

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleParity_summable (u : ℝ≥0) (n : ℕ) :
    Summable (involutionSaddleParityUnnormalized u n) :=
  Summable.of_nonneg_of_le (fun f=>(involutionSaddleParity_bounds u n f).1)
    (fun f=>(involutionSaddleParity_bounds u n f).2) (poissonPMFRealSum _).summable

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleRaw_summable (u : ℝ≥0) (n : ℕ) :
    Summable (involutionSaddleRawScaled u n) :=
  Summable.of_nonneg_of_le (fun f=>(involutionSaddleRaw_bounds u n f).1)
    (fun f=>(involutionSaddleRaw_bounds u n f).2)
    ((poissonPMFRealSum _).summable.mul_left (involutionSaddleScale u n))

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleDiff_summable (u : ℝ≥0) (n : ℕ) :
    Summable (fun f : ℕ=>|involutionSaddleRawScaled u n f-involutionSaddleParityUnnormalized u n f|) := by
  simpa only [Real.norm_eq_abs] using
    ((involutionSaddleRaw_summable u n).sub (involutionSaddleParity_summable u n)).norm

/-- Exact identities with actual total probabilities, not a replacement
normalizer chosen for a desired limit. Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleRaw_sum (u : ℝ≥0) (n : ℕ) :
    (∑' f : ℕ,involutionSaddleRawScaled u n f)=involutionSaddleScaledTotal u n := by
  rw [involutionSaddleScaledTotal,involutionPoissonTotal_numerator_sum]
  rw [←tsum_mul_left]
  apply tsum_congr
  intro f
  unfold involutionSaddleRawScaled involutionSaddlePoissonA involutionSaddleCompanionScaled
    involutionPoissonMarginalNumerator involutionSaddleAlpha
  ring

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleParity_sum (u : ℝ≥0) (n : ℕ) :
    (∑' f : ℕ,involutionSaddleParityUnnormalized u n f)=involutionSaddleParityTotal u n := rfl

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleDifference_nonneg (u : ℝ≥0) (n : ℕ) :
    0≤ involutionSaddleDifference u n := tsum_nonneg (fun _=>abs_nonneg _)

/-- Global boundedness of the genuinely scaled companion mass, at all
counts, obtained from the actual Poisson global supremum bound. Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleCompanion_eventually_bound (u : ℝ≥0) :
    ∃ M : ℝ,0< M ∧ ∀ᶠ n : ℕ in atTop,∀ f : ℕ,
        involutionSaddleCompanionScaled u n f≤ M := by
  rcases poissonCentral_global_bound with ⟨C,T,hC,hT,hB⟩
  let d:=Real.sqrt (2*Real.pi)
  have hd : 0< d:=by unfold d; positivity
  refine ⟨d*C,by positivity,?_⟩
  filter_upwards [(involutionSaddleBeta_atTop u).eventually (eventually_ge_atTop T)] with n hn
  have hb : 0<(involutionSaddleBeta u n:ℝ):=hT.trans_le hn
  have hw : 0< Real.sqrt (involutionSaddleBeta u n:ℝ):=Real.sqrt_pos.2 hb
  have hglob:=hB (involutionSaddleBeta u n) hn
  intro f
  unfold involutionSaddleCompanionScaled involutionPoissonCompanionMass
  split
  · have hmode:=poissonCentral_mode (involutionSaddleBeta u n) ((n-f)/2)
    rw [←poissonCentral_sup_mode] at hmode
    have hh:=hmode.trans hglob
    unfold involutionSaddleScale
    rw [Real.sqrt_mul (by positivity : 0≤2*Real.pi)]
    change d*Real.sqrt (involutionSaddleBeta u n:ℝ)*
      poissonPMFReal (involutionSaddleBeta u n) ((n-f)/2)≤ d*C
    calc
      _ ≤ d*Real.sqrt (involutionSaddleBeta u n:ℝ)*
          (C/Real.sqrt (involutionSaddleBeta u n:ℝ)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp [hw.ne']
  · rw [mul_zero]
    positivity

/-- The selected central window has actual Poisson A tail tending to
zero by its genuine centered second moment, without normal limits. Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleWindow_tail_limit (u : ℝ≥0) (hu : 0< u) :
    Tendsto (fun n : ℕ=>poissonCenteredTail (involutionSaddleAlpha u n)
      (involutionSaddleWindow u n)) atTop (𝓝 0) := by
  have ha:=involutionSaddleAlpha_atTop u hu
  have hs:=Real.tendsto_sqrt_atTop.comp ha
  have hi:=tendsto_inv_atTop_zero.comp hs
  apply squeeze_zero' (Eventually.of_forall (fun _=>tsum_nonneg (fun _=>by split <;> simp [poissonPMFReal_nonneg]))) _ hi
  filter_upwards [ha.eventually (eventually_ge_atTop (1:ℝ))] with n hn
  let a:ℝ:=involutionSaddleAlpha u n
  let q:=Real.sqrt a
  let w:=Real.sqrt q
  have ha0 : 0< a:=by change 0<(involutionSaddleAlpha u n:ℝ); linarith
  have hq : 0< q:=Real.sqrt_pos.2 ha0
  have hw : 0< w:=Real.sqrt_pos.2 hq
  have hqs : q^2=a:=Real.sq_sqrt ha0.le
  have hws : w^2=q:=Real.sq_sqrt hq.le
  have ht:=poissonCenteredTail_second_bound (involutionSaddleAlpha u n)
    (involutionSaddleWindow u n) (show 0< q*w by positivity)
  change poissonCenteredTail (involutionSaddleAlpha u n) (q*w)≤ q⁻¹
  apply ht.trans
  change a/(q*w)^2≤ q⁻¹
  apply le_of_eq
  rw [mul_pow,hqs.symm,hws]
  field_simp [hq.ne']

/-- Explicit vanishing error for the scaled companion Poisson beta
central mass throughout the selected A-window. Math Workspace anchor: h-c3f54be5bc6efdcf -/
def involutionSaddleCompanionError (C : ℝ) (u : ℝ≥0) (n : ℕ) : ℝ :=
  (involutionSaddleWindow u n/Real.sqrt (involutionSaddleBeta u n:ℝ))^2+
    C/Real.sqrt (involutionSaddleBeta u n:ℝ)

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleCompanionError_limit (C : ℝ) (u : ℝ≥0) (hu : 0< u) :
    Tendsto (involutionSaddleCompanionError C u) atTop (𝓝 0) := by
  have h:= (involutionSaddleWindow_beta_ratio u hu).pow 2
  have hi:=tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (involutionSaddleBeta_atTop u))
  have hc := hi.const_mul C
  simpa [involutionSaddleCompanionError,div_eq_mul_inv] using h.add hc

/-- Uniform approximation of the scaled companion mass by one on every
correct-parity count in the whole separating window. Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleCompanion_window (u : ℝ≥0) (hu : 0< u) :
    ∃ C : ℝ,0< C ∧ ∀ᶠ n : ℕ in atTop,∀ f : ℕ,
      f%2=n%2→|(f:ℝ)-(involutionSaddleAlpha u n:ℝ)|≤ involutionSaddleWindow u n→
      f≤ n ∧ |involutionSaddleCompanionScaled u n f-1|≤ involutionSaddleCompanionError C u n := by
  rcases poissonCentral_uniform_factorization 1 (by norm_num) with ⟨C,T,hC,hT,hU⟩
  refine ⟨C,hC,?_⟩
  have hb := involutionSaddleBeta_atTop u
  have hW := involutionSaddleWindow_beta_ratio u hu
  filter_upwards [hb.eventually (eventually_ge_atTop T),hb.eventually (eventually_ge_atTop (1:ℝ)),
    hW.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))] with n hn hn1 hWn
  let a:ℝ:=involutionSaddleAlpha u n
  let b:ℝ:=involutionSaddleBeta u n
  let v:=Real.sqrt b
  let W:=involutionSaddleWindow u n
  have hb0 : 0< b:=by change 0<(involutionSaddleBeta u n:ℝ); linarith
  have hv : 0< v:=Real.sqrt_pos.2 hb0
  have hvs : v^2=b:=Real.sq_sqrt hb0.le
  have hv1 : 1≤ v:=by
    by_contra! hh
    have hn1' : 1≤ b:=hn1
    nlinarith [mul_nonneg hv.le (show 0≤1-v by linarith)]
  have hW0 : 0≤ W:=by unfold W involutionSaddleWindow; positivity
  have hWle : W≤ v := by
    have hh := (div_lt_iff₀ hv).mp hWn
    linarith
  have hvb : v≤ b:=by rw [←hvs]; nlinarith [mul_nonneg hv.le (show 0≤ v-1 by linarith)]
  have hab : a+2*b=n:=involutionSaddleRates_balance u n
  intro f hf hfw
  have hfw' : |(f:ℝ)-a|≤ W:=hfw
  have hfnR : (f:ℝ)≤ n:=by linarith [(abs_le.mp hfw').2]
  have hfn : f≤ n:=by exact_mod_cast hfnR
  refine ⟨hfn,?_⟩
  let k:ℕ:=(n-f)/2
  have hk : f+2*k=n:=by unfold k; omega
  have hkR : (f:ℝ)+2*(k:ℝ)=n:=by exact_mod_cast hk
  have hrel : (k:ℝ)-b=(a-(f:ℝ))/2 :=by linarith
  have hcenter : |(k:ℝ)-b|≤1*v := by
    rw [hrel,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_sub_comm]
    linarith
  rcases hU (involutionSaddleBeta u n) hn k hcenter with ⟨E,hE,hEb⟩
  have hscale : involutionSaddleCompanionScaled u n f=
      poissonCentralScaled (involutionSaddleBeta u n) k := by
    unfold involutionSaddleCompanionScaled involutionPoissonCompanionMass
    rw [if_pos ⟨hfn,hf⟩]
    rfl
  let z:= -((k:ℝ)-b)^2/(2*b)
  have hznon : z≤0:=by dsimp [z]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hzabs : |z|≤(W/v)^2/2 := by
    rw [abs_of_nonpos hznon]
    have hs : |(k:ℝ)-b|≤ W:=by
      rw [hrel,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_sub_comm]
      linarith
    have hs2 := pow_le_pow_left₀ (abs_nonneg ((k:ℝ)-b)) hs 2
    rw [sq_abs] at hs2
    calc
      _ = ((k:ℝ)-b)^2/(2*b) := by unfold z; ring
      _ ≤ W^2/(2*b) := div_le_div_of_nonneg_right hs2 (by positivity)
      _ = _ := by rw [←hvs]; field_simp [hv.ne']
  have hz1 : |z|≤1 := by
    have hq : 0≤ W/v:=by positivity
    have hq1 : W/v≤1:=(div_le_iff₀ hv).mpr (by linarith)
    have hsq:=pow_le_pow_left₀ hq hq1 2
    have hsq1 : (W/v)^2≤1 := hsq.trans_eq (by norm_num)
    linarith
  have hExp := Real.abs_exp_sub_one_le hz1
  have hExp' : |Real.exp z-1|≤(W/v)^2 := by linarith
  have hG : Real.exp z≤1:=Real.exp_le_one_iff.mpr hznon
  rw [hscale,hE]
  change |Real.exp z*(1+E)-1|≤(W/v)^2+C/v
  have he : Real.exp z*(1+E)-1=(Real.exp z-1)+Real.exp z*E:=by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (Real.exp_pos _).le]
  have hh : Real.exp z*|E|≤ C/v := by
    refine (mul_le_mul_of_nonneg_right hG (abs_nonneg E)).trans ?_
    simpa only [one_mul] using hEb
  linarith

/-- True L1 discrepancy between the scaled joint marginal and the
unnormalized parity-restricted Poisson law goes to zero. Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleDifference_limit (u : ℝ≥0) (hu : 0< u) :
    Tendsto (involutionSaddleDifference u) atTop (𝓝 0) := by
  rcases involutionSaddleCompanion_eventually_bound u with ⟨M,hM,hglobal⟩
  rcases involutionSaddleCompanion_window u hu with ⟨C,hC,hwindow⟩
  let e:=involutionSaddleCompanionError C u
  let tail:=fun n : ℕ=>poissonCenteredTail (involutionSaddleAlpha u n) (involutionSaddleWindow u n)
  have hlim : Tendsto (fun n=>e n+(M+1)*tail n) atTop (𝓝 0) := by
    have he:=involutionSaddleCompanionError_limit C u hu
    have ht:=involutionSaddleWindow_tail_limit u hu
    simpa only [mul_zero,add_zero] using he.add (ht.const_mul (M+1))
  apply squeeze_zero' (Eventually.of_forall (involutionSaddleDifference_nonneg u)) _ hlim
  filter_upwards [hglobal,hwindow] with n hglob hwin
  let p:=involutionSaddlePoissonA u n
  let q:=fun f : ℕ=>if involutionSaddleWindow u n < |(f:ℝ)-(involutionSaddleAlpha u n:ℝ)|
        then p f else 0
  have hp : Summable p := (poissonPMFRealSum _).summable
  have hq : Summable q := Summable.of_nonneg_of_le
    (fun f=>by unfold q; split <;> simp [p,involutionSaddleA_nonneg])
    (fun f=>by unfold q; split <;> simp [p,involutionSaddleA_nonneg]) hp
  have he0 : 0≤ e n:=by unfold e involutionSaddleCompanionError; positivity
  have hpt (f : ℕ) :
      |involutionSaddleRawScaled u n f-involutionSaddleParityUnnormalized u n f|≤
        e n*p f+(M+1)*q f := by
    by_cases hw : |(f:ℝ)-(involutionSaddleAlpha u n:ℝ)|≤ involutionSaddleWindow u n
    · by_cases hpar : f%2=n%2
      · have hB:=(hwin f hpar hw).2
        unfold involutionSaddleRawScaled involutionSaddleParityUnnormalized q
        rw [if_pos hpar,if_neg (not_lt_of_ge hw),mul_zero,add_zero]
        change |p f*involutionSaddleCompanionScaled u n f-p f|≤ e n*p f
        rw [←mul_sub_one,abs_mul,abs_of_nonneg (involutionSaddleA_nonneg u n f),mul_comm (e n)]
        exact mul_le_mul_of_nonneg_left hB (involutionSaddleA_nonneg u n f)
      · have hz : involutionSaddleCompanionScaled u n f=0 := by
          unfold involutionSaddleCompanionScaled involutionPoissonCompanionMass
          rw [if_neg (fun h=>hpar h.2),mul_zero]
        unfold involutionSaddleRawScaled involutionSaddleParityUnnormalized q
        rw [hz,if_neg hpar,if_neg (not_lt_of_ge hw),mul_zero,sub_zero,abs_zero,
          mul_zero,add_zero]
        exact mul_nonneg he0 (involutionSaddleA_nonneg u n f)
    · have hqf : q f=p f:=by unfold q; rw [if_pos (lt_of_not_ge hw)]
      have hb := involutionSaddleRaw_bounds u n f
      have hraw : involutionSaddleRawScaled u n f≤ M*p f :=
        (mul_le_mul_of_nonneg_left (hglob f) (involutionSaddleA_nonneg u n f)).trans_eq (mul_comm _ _)
      have hpar:=involutionSaddleParity_bounds u n f
      rw [hqf]
      calc
        _ ≤ |involutionSaddleRawScaled u n f|+|involutionSaddleParityUnnormalized u n f| :=
          poisson_abs_sub_triangle _ _
        _ ≤ M*p f+p f := by rw [abs_of_nonneg hb.1,abs_of_nonneg hpar.1]; exact add_le_add hraw hpar.2
        _ ≤ _ := by nlinarith [mul_nonneg he0 (involutionSaddleA_nonneg u n f)]
  unfold involutionSaddleDifference
  calc
    _ ≤ (∑' f : ℕ,(e n*p f+(M+1)*q f)) :=
      Summable.tsum_le_tsum hpt (involutionSaddleDiff_summable u n)
        ((hp.mul_left _).add (hq.mul_left _))
    _ = _ := by
      rw [(hp.mul_left _).tsum_add (hq.mul_left _),tsum_mul_left,tsum_mul_left]
      have h1 : (∑' f,p f)=1:=(poissonPMFRealSum _).tsum_eq
      rw [h1,mul_one]
      rfl

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleScaledTotal_error (u : ℝ≥0) (n : ℕ) :
    |involutionSaddleScaledTotal u n-involutionSaddleParityTotal u n|≤
      involutionSaddleDifference u n := by
  rw [←involutionSaddleRaw_sum,←involutionSaddleParity_sum,
    ←(involutionSaddleRaw_summable u n).tsum_sub (involutionSaddleParity_summable u n),
    ←Real.norm_eq_abs]
  have h : Summable (fun f : ℕ => ‖involutionSaddleRawScaled u n f-involutionSaddleParityUnnormalized u n f‖) := by
    simpa only [Real.norm_eq_abs] using involutionSaddleDiff_summable u n
  exact (norm_tsum_le_tsum_norm h).trans_eq (by simp only [involutionSaddleDifference,Real.norm_eq_abs])

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleScaledTotal_limit (u : ℝ≥0) (hu : 0< u) :
    Tendsto (involutionSaddleScaledTotal u) atTop (𝓝 (1/2)) := by
  have hE : Tendsto (fun n=>involutionSaddleScaledTotal u n-involutionSaddleParityTotal u n)
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun n=>by simpa only [Real.norm_eq_abs] using involutionSaddleScaledTotal_error u n)
      (involutionSaddleDifference_limit u hu)
  have hp := involutionParityMass_limit u hu
  have h := hE.add hp
  simpa only [involutionSaddleParityTotal,sub_add_cancel,zero_add] using h

/-- First asymptotic conclusion of Theorem25.2, in true equivalence
notation, with the exact conditioning event and actual radial rates. Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleTotal_asymptotic (u : ℝ≥0) (hu : 0< u) :
    (fun n : ℕ=>involutionPoissonTotal n u (involutionSaddleRadius u n)) ~[atTop]
      (fun n=>1/(2*involutionSaddleScale u n)) := by
  apply isEquivalent_of_tendsto_one
  have h:=(involutionSaddleScaledTotal_limit u hu).const_mul (2:ℝ)
  rw [show (2:ℝ)*(1/2)=1 by norm_num] at h
  apply h.congr'
  filter_upwards [(involutionSaddleBeta_atTop u).eventually (eventually_ge_atTop (1:ℝ))] with n hn
  have hs : involutionSaddleScale u n≠0:=by
    unfold involutionSaddleScale
    have hb : 0<(involutionSaddleBeta u n:ℝ):=by linarith
    positivity
  change 2*(involutionSaddleScale u n*involutionPoissonTotal n u (involutionSaddleRadius u n)) = involutionPoissonTotal n u (involutionSaddleRadius u n)/(1/(2*involutionSaddleScale u n))
  field_simp [hs]

/-- Exact equality of the two displayed asymptotic scalings, not merely
an order comparison. Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleScale_radial (u : ℝ≥0) (n : ℕ) :
    involutionSaddleScale u n=Real.sqrt Real.pi*(involutionSaddleRadius u n:ℝ) := by
  unfold involutionSaddleScale involutionSaddleBeta
  push_cast
  rw [show 2*Real.pi*((involutionSaddleRadius u n:ℝ)^2/2)=
    Real.pi*(involutionSaddleRadius u n:ℝ)^2 by ring,
    Real.sqrt_mul Real.pi_pos.le,Real.sqrt_sq (by positivity)]

/-- True Poisson A law conditioned on the actual proper parity class. Math Workspace anchor: h-c3f54be5bc6efdcf -/
def involutionSaddleParityConditional (u : ℝ≥0) (n f : ℕ) : ℝ :=
  involutionSaddleParityUnnormalized u n f/involutionSaddleParityTotal u n

/-- Actual total variation of the finite involution fixed-count law and
the true independent Poisson law after parity conditioning. Math Workspace anchor: h-c3f54be5bc6efdcf -/
def involutionSaddleTV (u : ℝ≥0) (n : ℕ) : ℝ :=
  (∑' f : ℕ,|involutionFixedCountMass n f u-involutionSaddleParityConditional u n f|)/2

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleNormalizer_pos (u : ℝ≥0) (hu : 0< u) (n : ℕ) (hn : 0< n) :
    0 < involutionSaddleScaledTotal u n ∧ 0 < involutionSaddleParityTotal u n := by
  have hr:=involutionSaddleRadius_pos u n hn
  have hrR : 0<(involutionSaddleRadius u n:ℝ):=by exact_mod_cast hr
  have hs : 0< involutionSaddleScale u n:=by rw [involutionSaddleScale_radial]; positivity
  refine ⟨mul_pos hs (involutionPoissonTotal_pos n u (involutionSaddleRadius u n) hu hr),?_⟩
  exact poissonParityMass_pos _ (mul_pos hu hr) n

/-- Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleActual_normalized (u : ℝ≥0) (hu : 0< u) (n : ℕ) (hn : 0< n) (f : ℕ) :
    involutionFixedCountMass n f u=involutionSaddleRawScaled u n f/involutionSaddleScaledTotal u n := by
  have hr:=involutionSaddleRadius_pos u n hn
  have hrR : 0<(involutionSaddleRadius u n:ℝ):=by exact_mod_cast hr
  have hs : involutionSaddleScale u n≠0:=by rw [involutionSaddleScale_radial]; positivity
  have ht:=(involutionPoissonTotal_pos n u (involutionSaddleRadius u n) hu hr).ne'
  rw [involutionFixedCountMass_conditional_marginal n u (involutionSaddleRadius u n) hu hr,
    involutionConditionalFixedMass_numerator]
  unfold involutionSaddleRawScaled involutionSaddlePoissonA involutionSaddleCompanionScaled
    involutionSaddleScaledTotal involutionPoissonMarginalNumerator involutionSaddleAlpha
  field_simp [ht,hs]

/-- Exact L1 estimate for the two true normalized distributions. Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleTV_bound (u : ℝ≥0) (hu : 0< u) (n : ℕ) (hn : 0< n) :
    0≤ involutionSaddleTV u n ∧
    involutionSaddleTV u n≤(involutionSaddleDifference u n/involutionSaddleScaledTotal u n+
      involutionSaddleParityTotal u n*
        |(involutionSaddleScaledTotal u n)⁻¹-(involutionSaddleParityTotal u n)⁻¹|)/2 := by
  rcases involutionSaddleNormalizer_pos u hu n hn with ⟨hs,hp⟩
  let s:=involutionSaddleScaledTotal u n
  let p:=involutionSaddleParityTotal u n
  let D:=involutionSaddleDifference u n
  let b:=|s⁻¹-p⁻¹|
  let v:=involutionSaddleRawScaled u n
  let w:=involutionSaddleParityUnnormalized u n
  let d:=fun f : ℕ=>|involutionFixedCountMass n f u-involutionSaddleParityConditional u n f|
  have hpt (f : ℕ) : d f≤|v f-w f|/s+w f*b := by
    unfold d
    rw [involutionSaddleActual_normalized u hu n hn]
    change |v f/s-w f/p|≤_
    have he : v f/s-w f/p=(v f-w f)/s+w f*(s⁻¹-p⁻¹):=by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos hs,abs_mul,abs_of_nonneg (involutionSaddleParity_bounds u n f).1]
  have hR : Summable (fun f : ℕ=>|v f-w f|/s+w f*b) :=
    ((involutionSaddleDiff_summable u n).div_const s).add
      ((involutionSaddleParity_summable u n).mul_right b)
  have hd : Summable d:=Summable.of_nonneg_of_le (fun _=>abs_nonneg _) hpt hR
  unfold involutionSaddleTV
  change 0≤(∑' f,d f)/2 ∧ (∑' f,d f)/2≤(D/s+p*b)/2
  refine ⟨div_nonneg (tsum_nonneg (fun _=>abs_nonneg _)) (by norm_num),?_⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hsum := Summable.tsum_le_tsum hpt hd hR
  rw [((involutionSaddleDiff_summable u n).div_const s).tsum_add
    ((involutionSaddleParity_summable u n).mul_right b),tsum_div_const,tsum_mul_right] at hsum
  change (∑' f,d f)≤ D/s+(∑' f,w f)*b at hsum
  rw [involutionSaddleParity_sum] at hsum
  exact hsum

/-- Second conclusion of Theorem25.2: the total variation distance
between those actual two discrete distributions tends to zero. Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleTV_limit (u : ℝ≥0) (hu : 0< u) :
    Tendsto (involutionSaddleTV u) atTop (𝓝 0) := by
  have hD:=involutionSaddleDifference_limit u hu
  have hs:=involutionSaddleScaledTotal_limit u hu
  have hp:=involutionParityMass_limit u hu
  change Tendsto (involutionSaddleParityTotal u) atTop (𝓝 (1/2)) at hp
  have hS : (1/2:ℝ)≠0:=by norm_num
  have h1:=hD.div hs hS
  have h2:=(hs.inv₀ hS).sub (hp.inv₀ hS)
  have h3:=continuous_abs.continuousAt.tendsto.comp h2
  have h4:=hp.mul h3
  have h := (h1.add h4).div_const 2
  norm_num at h
  apply squeeze_zero' _ _ h
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact (involutionSaddleTV_bound u hu n (by omega)).1
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact (involutionSaddleTV_bound u hu n (by omega)).2

/-- A global genuine mass bound for the true involution fixed count by
the original Poisson A mass, uniform in f for all sufficiently large n. Math Workspace anchor: h-c3f54be5bc6efdcf -/
theorem involutionSaddleActual_mass_domination (u : ℝ≥0) (hu : 0< u) :
    ∃ M : ℝ,0< M ∧ ∀ᶠ n : ℕ in atTop,∀ f : ℕ,
      involutionFixedCountMass n f u≤ M*involutionSaddlePoissonA u n f := by
  rcases involutionSaddleCompanion_eventually_bound u with ⟨M,hM,hB⟩
  have hs:=involutionSaddleScaledTotal_limit u hu
  refine ⟨4*M,by positivity,?_⟩
  filter_upwards [hB,hs.eventually (eventually_gt_nhds (show (1/4:ℝ)<1/2 by norm_num)),
    eventually_ge_atTop (1:ℕ)] with n hbound hs1 hn
  have hsn : 0 < involutionSaddleScaledTotal u n:=by linarith
  intro f
  rw [involutionSaddleActual_normalized u hu n (by omega)]
  apply (div_le_iff₀ hsn).mpr
  unfold involutionSaddleRawScaled
  have hp:=involutionSaddleA_nonneg u n f
  have hb:=mul_le_mul_of_nonneg_left (hbound f) hp
  have hm:=mul_nonneg (mul_nonneg hM.le hp) (show 0≤4*involutionSaddleScaledTotal u n-1 by linarith)
  nlinarith

end
end MathLibrary.AnalyticCombinatorics
