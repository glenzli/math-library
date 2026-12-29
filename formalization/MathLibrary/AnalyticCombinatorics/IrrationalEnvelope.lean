import MathLibrary.AnalyticCombinatorics.DominantLayers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
open scoped Topology BigOperators ComplexConjugate
open Filter Polynomial Set
namespace MathLibrary.AnalyticCombinatorics

def envelopeLambda : ℂ := 3+4*Complex.I
def envelopeTheta : ℝ := Complex.arg envelopeLambda
def envelopeInt : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | n+2 => 6*envelopeInt (n+1)-25*envelopeInt n

private theorem envelope_norm_lambda : ‖envelopeLambda‖=5 := by
  norm_num [envelopeLambda,Complex.norm_def,Complex.normSq_apply]

/-- The source angle is the actual first-quadrant argument of 3+4i.
Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_first_quadrant :
    0 < envelopeTheta ∧ envelopeTheta < Real.pi/2 ∧
      envelopeLambda = 5*Complex.exp ((envelopeTheta:ℂ)*Complex.I) := by
  refine ⟨?_,?_,?_⟩
  · have h : 0 ≤ envelopeTheta := Complex.arg_nonneg_iff.mpr (by norm_num [envelopeLambda])
    refine lt_of_le_of_ne h ?_
    intro he
    have hz := Complex.arg_eq_zero_iff.mp he.symm
    norm_num [envelopeLambda] at hz
  · exact Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by norm_num [envelopeLambda]))
  · have h := Complex.norm_mul_exp_arg_mul_I envelopeLambda
    simpa [envelopeTheta,envelope_norm_lambda] using h.symm

private theorem envelope_conj_lambda : starRingEnd ℂ envelopeLambda = 3-4*Complex.I := by
  apply Complex.ext <;> norm_num [envelopeLambda]

def envelopePower (n : ℕ) : ℂ :=
  (envelopeLambda^n+(starRingEnd ℂ envelopeLambda)^n)/2

private theorem lambda_characteristic :
    envelopeLambda^2=6*envelopeLambda-25 ∧
    (starRingEnd ℂ envelopeLambda)^2=6*(starRingEnd ℂ envelopeLambda)-25 := by
  constructor
  · unfold envelopeLambda
    linear_combination 16*Complex.I_sq
  · rw [envelope_conj_lambda]
    linear_combination 16*Complex.I_sq

private theorem envelopePower_recurrence (n : ℕ) :
    envelopePower (n+2)=6*envelopePower (n+1)-25*envelopePower n := by
  simp only [envelopePower,pow_add,lambda_characteristic.1,lambda_characteristic.2,pow_one]
  ring

/-- Actual integer recurrence equals the two complex characteristic powers.
Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_integer_power (n : ℕ) : (envelopeInt n:ℂ)=envelopePower n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [envelopeInt,envelopePower]
  | one =>
      simp only [envelopeInt,envelopePower,pow_one,envelope_conj_lambda]
      unfold envelopeLambda
      norm_num
  | more n ih₁ ih₂ =>
      rw [envelopeInt,envelopePower_recurrence]
      push_cast
      rw [ih₁,ih₂]

/-- Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_mod_five (n : ℕ) : envelopeInt (n+1)%5=3 := by
  induction n with
  | zero => norm_num [envelopeInt]
  | succ n ih =>
      rw [show n+1+1=n+2 by rfl,envelopeInt]
      omega

/-- Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_ne_zero (n : ℕ) : envelopeInt n ≠ 0 := by
  cases n with
  | zero => norm_num [envelopeInt]
  | succ n =>
    intro he
    have h := envelope_mod_five n
    rw [he] at h
    norm_num at h

private theorem envelope_lambda_conj_polar :
    starRingEnd ℂ envelopeLambda = 5*Complex.exp (-(envelopeTheta:ℂ)*Complex.I) := by
  rw [envelope_first_quadrant.2.2]
  have h5 : (starRingEnd ℂ) (5:ℂ) = 5 := by apply Complex.ext <;> norm_num
  simp [← Complex.exp_conj, map_mul,h5]
  
/-- Exact cosine formula, with the same angle and integer recurrence.
Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_cos_exact (n : ℕ) : (envelopeInt n:ℝ)=5^n*Real.cos ((n:ℝ)*envelopeTheta) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_cos,
    envelope_integer_power,envelopePower,envelope_lambda_conj_polar,envelope_first_quadrant.2.2]
  push_cast
  rw [mul_pow,mul_pow,← Complex.exp_nat_mul,← Complex.exp_nat_mul,Complex.cos]
  have h₁ : (n:ℂ)*((envelopeTheta:ℂ)*Complex.I)=(n:ℂ)*(envelopeTheta:ℂ)*Complex.I := by ring
  have h₂ : (n:ℂ)*(-(envelopeTheta:ℂ)*Complex.I)=-((n:ℂ)*(envelopeTheta:ℂ))*Complex.I := by ring
  rw [h₁,h₂]
  ring

/-- The phase is genuinely irrational: a rational turn would force a
positive recurrence value to equal a power of five, contradicting mod 5.
Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_irrational_angle : Irrational (envelopeTheta/(2*Real.pi)) := by
  rintro ⟨q,hq⟩
  have hp : 0 < q.den := q.pos
  have hπ : (2*Real.pi:ℝ) ≠ 0 := by positivity
  have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q.num:ℝ)/(q.den:ℝ) = envelopeTheta/(2*Real.pi) := by
    simpa [Rat.cast_def] using hq
  have hmul : (q.den:ℝ)*envelopeTheta = (q.num:ℝ)*(2*Real.pi) := by
    field_simp [hd,hπ] at hq'
    linarith
  have hc : Real.cos ((q.den:ℝ)*envelopeTheta)=1 := by
    rw [hmul]
    have he : (q.num:ℝ)*(2*Real.pi) = (2*q.num:ℤ)*Real.pi := by push_cast; ring
    rw [he,Real.cos_int_mul_pi]
    rw [zpow_mul]
    norm_num
  have ha := envelope_cos_exact q.den
  rw [hc,mul_one] at ha
  have ha' : envelopeInt q.den=(5:ℤ)^q.den := by exact_mod_cast ha
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hm := envelope_mod_five k
  change q.den=k+1 at hk
  rw [← hk,ha',hk,pow_succ] at hm
  omega

private theorem circle_re_exp (t : ℝ) : ((Circle.exp t : Circle):ℂ).re = Real.cos t := by
  rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]

/-- Every tail of every positive-step arithmetic progression of the
actual cosine sequence is dense in the entire interval [-1,1].
Math Workspace anchor: h-ae4fa7529a440a3c -/
theorem envelope_progression_dense (p r L : ℕ) (hp : 0 < p)
    (x ε : ℝ) (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) (hε : 0 < ε) :
    ∃ j : ℕ, L ≤ j ∧ |Real.cos (((p*j+r:ℕ):ℝ)*envelopeTheta)-x| < ε := by
  let α : ℝ := envelopeTheta/(2*Real.pi)
  let shift : ℝ := (r:ℝ)*envelopeTheta
  have hirr : Irrational ((p:ℝ)*α) :=
    irrational_natCast_mul_iff.mpr ⟨hp.ne',envelope_irrational_angle⟩
  let f : Circle → ℝ := fun z => (((z*Circle.exp shift : Circle):ℂ)).re
  have hf : Continuous f := Complex.continuous_re.comp
    (continuous_subtype_val.comp (continuous_id.mul continuous_const))
  let U : Set Circle := {z | |f z-x| < ε}
  have hU : IsOpen U := isOpen_lt ((hf.sub continuous_const).abs) continuous_const
  let z₀ := Circle.exp (Real.arccos x-shift)
  have hz₀ : z₀ ∈ U := by
    have he : f z₀ = x := by
      change ((↑(Circle.exp (Real.arccos x-shift)*Circle.exp shift) : ℂ)).re=x
      rw [← Circle.exp_add,sub_add_cancel,circle_re_exp,Real.cos_arccos hx₁ hx₂]
    simp [U,he,hε]
  obtain ⟨j,hj,hz⟩ := irrational_rotation_tail ((p:ℝ)*α) hirr L U hU ⟨z₀,hz₀⟩
  refine ⟨j,hj,?_⟩
  change |(((Circle.exp (2*Real.pi*j*((p:ℝ)*α))*Circle.exp shift : Circle):ℂ)).re-x| < ε at hz
  rw [← Circle.exp_add,circle_re_exp] at hz
  have hπ : (2*Real.pi:ℝ) ≠ 0 := by positivity
  have he : 2*Real.pi*j*((p:ℝ)*α)+shift = (((p*j+r:ℕ):ℝ))*envelopeTheta := by
    dsimp [α,shift]
    push_cast
    field_simp
  rwa [he] at hz

private theorem exact_endpoints_of_tail_approx (f : ℕ → ℝ) (a b : ℝ)
    (hbound : ∀ n, a ≤ f n ∧ f n ≤ b)
    (htop : ∀ L ε, 0 < ε → ∃ n≥L, |f n-b| < ε)
    (hbot : ∀ L ε, 0 < ε → ∃ n≥L, |f n-a| < ε) :
    Filter.limsup f atTop = b ∧ Filter.liminf f atTop = a := by
  have hu : IsBoundedUnder (· ≤ ·) atTop f := ⟨b,eventually_map.mpr (Eventually.of_forall fun n : ℕ => (hbound n).2)⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop f := ⟨a,eventually_map.mpr (Eventually.of_forall fun n : ℕ => (hbound n).1)⟩
  refine ⟨le_antisymm (limsup_le_of_le hl.isCoboundedUnder_le
    (Eventually.of_forall fun n => (hbound n).2)) (le_limsup_of_le hu ?_),
    le_antisymm (liminf_le_of_le hl ?_) (le_liminf_of_le hu.isCoboundedUnder_ge
    (Eventually.of_forall fun n => (hbound n).1))⟩
  · intro c hc
    by_contra! hc'
    obtain ⟨L,hL⟩ := eventually_atTop.mp hc
    obtain ⟨n,hn,he⟩ := htop L (b-c) (by linarith)
    have hh := (abs_lt.mp he).1
    linarith [hL n hn]
  · intro c hc
    by_contra! hc'
    obtain ⟨L,hL⟩ := eventually_atTop.mp hc
    obtain ⟨n,hn,he⟩ := hbot L (c-a) (by linarith)
    have hh := (abs_lt.mp he).2
    linarith [hL n hn]

/-- Math Workspace anchor: h-ae4fa7529a440a3c -/
theorem envelope_progression_limits (p r : ℕ) (hp : 0 < p) :
    Filter.limsup (fun j : ℕ => Real.cos (((p*j+r:ℕ):ℝ)*envelopeTheta)) atTop = 1 ∧
    Filter.liminf (fun j : ℕ => Real.cos (((p*j+r:ℕ):ℝ)*envelopeTheta)) atTop = -1 := by
  apply exact_endpoints_of_tail_approx
  · exact fun j => ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  · intro L ε hε
    exact envelope_progression_dense p r L hp 1 ε (by norm_num) (by norm_num) hε
  · intro L ε hε
    exact envelope_progression_dense p r L hp (-1) ε (by norm_num) (by norm_num) hε

/-- Scaled geometric germ, using the genuine Mathlib geometric series
and a continuous linear input substitution. -/
private theorem actual_scaled_geometric (u : ℂ) :
    HasFPowerSeriesAt (fun z : ℂ => 1/(1-u*z))
      (FormalMultilinearSeries.ofScalars ℂ (fun n => u^n)) 0 := by
  let L : ℂ →L[ℂ] ℂ := u • ContinuousLinearMap.id ℂ ℂ
  have h := (hasFPowerSeriesOnBall_inv_one_sub ℂ ℂ).hasFPowerSeriesAt
  rw [formalMultilinearSeries_geometric_eq_ofScalars] at h
  have h' : HasFPowerSeriesAt (fun z : ℂ => (1-z)⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ (fun _=> (1:ℂ))) (L 0) := by simpa using h
  have hs := h'.compContinuousLinearMap (u:=L)
  convert hs using 1
  · funext z; simp [L,smul_eq_mul,one_div]
  · funext n
    rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self
      (FormalMultilinearSeries.ofScalars ℂ (fun n => u^n) n),
      ← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self
      ((FormalMultilinearSeries.ofScalars ℂ (fun _=> (1:ℂ))).compContinuousLinearMap L n)]
    apply congrArg (ContinuousMultilinearMap.mkPiRing ℂ (Fin n))
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
    simp [L,Function.comp_def,smul_eq_mul]

def envelopeFunction (z : ℂ) : ℂ := (1-3*z)/(1-6*z+25*z^2)

private theorem envelope_denominator_product (z : ℂ) :
    1-6*z+25*z^2 = (1-envelopeLambda*z)*(1-(starRingEnd ℂ envelopeLambda)*z) := by
  rw [envelope_conj_lambda]
  unfold envelopeLambda
  linear_combination 16*z^2*Complex.I_sq

/-- Actual partial fraction decomposition on the quotient's domain.
Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_partial_fractions (z : ℂ) (hz : 1-6*z+25*z^2 ≠ 0) :
    envelopeFunction z = (1/2:ℂ)*(1/(1-envelopeLambda*z)+1/(1-(starRingEnd ℂ envelopeLambda)*z)) := by
  have hp := envelope_denominator_product z
  have hprod : (1-envelopeLambda*z)*(1-(starRingEnd ℂ envelopeLambda)*z) ≠ 0 := hp ▸ hz
  have h₁ := (mul_ne_zero_iff.mp hprod).1
  have h₂ := (mul_ne_zero_iff.mp hprod).2
  unfold envelopeFunction
  rw [hp]
  have hg (a b c : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hs : a+b=2*c) :
      c/(a*b)=(1/2:ℂ)*(1/a+1/b) := by
    field_simp
    linear_combination -hs
  apply hg _ _ _ h₁ h₂
  rw [envelope_conj_lambda]
  unfold envelopeLambda
  ring

/-- The exact analytic Taylor expansion of the actual quotient.
Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_true_series :
    HasFPowerSeriesAt envelopeFunction
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (envelopeInt n:ℂ))) 0 := by
  have h₁ := actual_scaled_geometric envelopeLambda
  have h₂ := actual_scaled_geometric (starRingEnd ℂ envelopeLambda)
  have hs := (h₁.add h₂).const_smul (c:=(1/2:ℂ))
  rw [← FormalMultilinearSeries.ofScalars_add,← FormalMultilinearSeries.ofScalars_smul] at hs
  have he : ((1/2:ℂ) • ((fun n : ℕ => envelopeLambda^n) +
      (fun n : ℕ => (starRingEnd ℂ envelopeLambda)^n))) =
        (fun n => (envelopeInt n:ℂ)) := by
    funext n
    rw [envelope_integer_power]
    simp [envelopePower,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he] at hs
  have hcont : ContinuousAt (fun z : ℂ => 1-6*z+25*z^2) (0:ℂ) := by fun_prop
  have hz : 1-6*(0:ℂ)+25*0^2 ≠ 0 := by norm_num
  apply hs.congr
  filter_upwards [hcont.eventually_ne hz] with z hz
  change (1/2:ℂ)*(1/(1-envelopeLambda*z)+1/(1-(starRingEnd ℂ envelopeLambda)*z))=envelopeFunction z
  exact (envelope_partial_fractions z hz).symm

def envelopeNormalized (n : ℕ) : ℝ := (envelopeInt n:ℝ)/(5:ℝ)^n

/-- Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_normalized_cos (n : ℕ) :
    envelopeNormalized n = Real.cos ((n:ℝ)*envelopeTheta) := by
  rw [envelopeNormalized,envelope_cos_exact]
  have h : (5:ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_integer_bounds (n : ℕ) : -(5:ℤ)^n ≤ envelopeInt n ∧ envelopeInt n ≤ (5:ℤ)^n := by
  have h₁ := Real.neg_one_le_cos ((n:ℝ)*envelopeTheta)
  have h₂ := Real.cos_le_one ((n:ℝ)*envelopeTheta)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (5:ℝ)^n)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (5:ℝ)^n)
  rw [← envelope_cos_exact] at h₃ h₄
  constructor
  · exact_mod_cast (by simpa using h₃ : -(5:ℝ)^n ≤ (envelopeInt n:ℝ))
  · exact_mod_cast (by simpa using h₄ : (envelopeInt n:ℝ) ≤ (5:ℝ)^n)

/-- Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_normalized_tail_dense (L : ℕ) (x ε : ℝ) (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1)
    (hε : 0 < ε) : ∃ n ≥ L, |envelopeNormalized n-x| < ε := by
  obtain ⟨n,hn,hx⟩ := envelope_progression_dense 1 0 L (by norm_num) x ε hx₁ hx₂ hε
  exact ⟨n,hn,by simpa [envelope_normalized_cos] using hx⟩

/-- Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_exact_limits :
    Filter.limsup envelopeNormalized atTop = 1 ∧
      Filter.liminf envelopeNormalized atTop = -1 := by
  have he : envelopeNormalized = (fun n : ℕ => Real.cos ((n:ℝ)*envelopeTheta)) := funext envelope_normalized_cos
  rw [he]
  simpa using envelope_progression_limits 1 0 (by norm_num)

/-- Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_not_eventually_periodic :
    ¬ ∃ N p : ℕ, 0<p ∧ ∀ n≥N, envelopeNormalized (n+p)=envelopeNormalized n := by
  rintro ⟨N,p,hp,hperiod⟩
  have hc (j : ℕ) : envelopeNormalized (p*j+N)=envelopeNormalized N := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hperiod (p*j+N) (by omega)
      rw [Nat.mul_succ]
      have he : p*j+p+N = p*j+N+p := by omega
      rw [he,h,ih]
  obtain ⟨j,_,hj⟩ := envelope_progression_dense p N 0 hp 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨k,_,hk⟩ := envelope_progression_dense p N 0 hp (-1) (1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [← envelope_normalized_cos,hc j] at hj
  rw [← envelope_normalized_cos,hc k] at hk
  linarith [(abs_lt.mp hj).1,(abs_lt.mp hk).2]

def envelopeP : ℂ[X] := 1-C 3*X
def envelopeQ : ℂ[X] := 1-C 6*X+C 25*X^2
def envelopeUpperPole : ℂ := (3+4*Complex.I)/25
def envelopeLowerPole : ℂ := (3-4*Complex.I)/25

private theorem envelope_poles_distinct : envelopeUpperPole ≠ envelopeLowerPole := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [envelopeUpperPole,envelopeLowerPole,Complex.div_im] at hi

private theorem envelope_denominator_fact :
    envelopeQ=C 25*((X-C envelopeUpperPole)*(X-C envelopeLowerPole)) := by
  apply Polynomial.funext
  intro z
  simp [envelopeQ,envelopeUpperPole,envelopeLowerPole]
  linear_combination ((16/25:ℂ))*Complex.I_sq

private theorem envelope_roots_exact : envelopeQ.roots = {envelopeUpperPole}+{envelopeLowerPole} := by
  rw [envelope_denominator_fact,roots_C_mul _ (by norm_num),
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C,roots_X_sub_C]

private theorem envelope_num_at_roots :
    envelopeP.eval envelopeUpperPole ≠ 0 ∧ envelopeP.eval envelopeLowerPole ≠ 0 := by
  constructor <;> intro h <;> have hi := congrArg Complex.im h <;>
    norm_num [envelopeP,envelopeUpperPole,envelopeLowerPole,Complex.div_im] at hi

/-- Exactly two actual, nonreal, equally distant simple poles of the
reduced quotient in example 5.7.
Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_actual_poles :
    (∀ z, envelopeP.eval z ≠ 0 ∨ envelopeQ.eval z ≠ 0) ∧
    poleSet envelopeQ={envelopeUpperPole,envelopeLowerPole} ∧
      poleMultiplicity envelopeQ envelopeUpperPole=1 ∧
      poleMultiplicity envelopeQ envelopeLowerPole=1 ∧
      ‖envelopeUpperPole‖=1/5 ∧ ‖envelopeLowerPole‖=1/5 ∧
      envelopeUpperPole.im ≠ 0 ∧ envelopeLowerPole.im ≠ 0 := by
  classical
  have hset : poleSet envelopeQ={envelopeUpperPole,envelopeLowerPole} := by
    rw [poleSet,envelope_roots_exact]; ext z; simp
  have hQ : envelopeQ ≠ 0 := by
    intro hQ
    have h := congrArg (Polynomial.eval (0:ℂ)) hQ
    norm_num [envelopeQ] at h
  refine ⟨?_,hset,?_,?_,?_,?_,?_,?_⟩
  · intro z
    by_cases hz : envelopeQ.eval z = 0
    · left
      have he : z ∈ poleSet envelopeQ := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr hz)
      rw [hset] at he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact envelope_num_at_roots.1
      · exact envelope_num_at_roots.2
    · exact Or.inr hz
  · rw [poleMultiplicity,← Polynomial.count_roots,envelope_roots_exact]
    simp [envelope_poles_distinct]
  · rw [poleMultiplicity,← Polynomial.count_roots,envelope_roots_exact]
    simp [Ne.symm envelope_poles_distinct]
  · norm_num [envelopeUpperPole,norm_div,Complex.norm_def,Complex.normSq_apply]
  · norm_num [envelopeLowerPole,norm_div,Complex.norm_def,Complex.normSq_apply]
  · norm_num [envelopeUpperPole,Complex.div_im]
  · norm_num [envelopeLowerPole,Complex.div_im]

/-- The polynomial quotient itself is the function in example 5.7.
Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_rational_identity (z : ℂ) :
    rationalFunction envelopeP envelopeQ z = envelopeFunction z := by
  simp [rationalFunction,envelopeP,envelopeQ,envelopeFunction]

def envelopeB (n : ℕ) : ℤ := (5:ℤ)^n+envelopeInt n

/-- Exercise 5.3: the genuine Taylor expansion of the exact given
generating function.
Math Workspace anchor: h-ae4fa7529a440a3c -/
theorem exercise53_generating_function :
    HasFPowerSeriesAt (fun z : ℂ => 1/(1-5*z)+envelopeFunction z)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (envelopeB n:ℂ))) 0 := by
  have hs := (actual_scaled_geometric 5).add envelope_true_series
  rw [← FormalMultilinearSeries.ofScalars_add] at hs
  convert hs using 1
  apply (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ _ _).mpr
  funext n
  simp [envelopeB,Pi.add_apply]

/-- Math Workspace anchor: h-ae4fa7529a440a3c -/
theorem exercise53_nonnegative_integer (n : ℕ) : 0 ≤ envelopeB n := by
  unfold envelopeB
  linarith [(envelope_integer_bounds n).1]

/-- Math Workspace anchor: h-ae4fa7529a440a3c -/
theorem exercise53_normalized (n : ℕ) :
    (envelopeB n:ℝ)/(5:ℝ)^n = 1+Real.cos ((n:ℝ)*envelopeTheta) := by
  rw [envelopeB,Int.cast_add,Int.cast_pow,Int.cast_ofNat,envelope_cos_exact]
  have h : (5:ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- On every arithmetic progression required in the question, the
limits are genuinely the endpoints, not only pointwise bounds.
Math Workspace anchor: h-ae4fa7529a440a3c -/
theorem exercise53_progression_limits (p r : ℕ) (hp : 0<p) (_hr : r<p) :
    Filter.limsup (fun j : ℕ => (envelopeB (p*j+r):ℝ)/(5:ℝ)^(p*j+r)) atTop = 2 ∧
    Filter.liminf (fun j : ℕ => (envelopeB (p*j+r):ℝ)/(5:ℝ)^(p*j+r)) atTop = 0 := by
  apply exact_endpoints_of_tail_approx
  · intro j
    rw [exercise53_normalized]
    constructor <;> linarith [Real.neg_one_le_cos (((p*j+r:ℕ):ℝ)*envelopeTheta),
      Real.cos_le_one (((p*j+r:ℕ):ℝ)*envelopeTheta)]
  · intro L ε hε
    obtain ⟨j,hj,he⟩ := envelope_progression_dense p r L hp 1 ε (by norm_num) (by norm_num) hε
    refine ⟨j,hj,?_⟩
    rw [exercise53_normalized]
    convert he using 2; ring
  · intro L ε hε
    obtain ⟨j,hj,he⟩ := envelope_progression_dense p r L hp (-1) ε (by norm_num) (by norm_num) hε
    refine ⟨j,hj,?_⟩
    rw [exercise53_normalized]
    convert he using 2; ring

def exercise54W (n : ℕ) : ℝ :=
    Real.cos ((n:ℝ)*envelopeTheta)-Real.cos (2*(n:ℝ)*envelopeTheta)

def exercise54G (x : ℝ) : ℝ := 1+x-2*x^2

/-- Math Workspace anchor: h-515406d5ea89a8cb -/
theorem exercise54_quadratic (n : ℕ) :
    exercise54W n = exercise54G (Real.cos ((n:ℝ)*envelopeTheta)) ∧
    exercise54W n = 9/8-2*(Real.cos ((n:ℝ)*envelopeTheta)-1/4)^2 := by
  have h : 2*(n:ℝ)*envelopeTheta = 2*((n:ℝ)*envelopeTheta) := by ring
  rw [exercise54W,h,Real.cos_two_mul]
  constructor
  · unfold exercise54G; ring
  · ring

private theorem exercise54_point_bounds (x : ℝ) (h₁ : -1 ≤ x) (h₂ : x ≤ 1) :
    -2 ≤ exercise54G x ∧ exercise54G x ≤ 9/8 := by
  unfold exercise54G
  constructor
  · nlinarith [mul_nonneg (show 0≤x+1 by linarith) (show 0≤1-x by linarith)]
  · nlinarith [sq_nonneg (x-1/4)]

private theorem exercise54_lipschitz (x y : ℝ) (hx₁ : -1≤x) (hx₂ : x≤1) (hy₁ : -1≤y) (hy₂ : y≤1) :
    |exercise54G x-exercise54G y| ≤ 5*|x-y| := by
  have h : exercise54G x-exercise54G y=(x-y)*(1-2*(x+y)) := by unfold exercise54G; ring
  have hb : |1-2*(x+y)|≤5 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [h,abs_mul,mul_comm 5]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-- Both endpoints of the quadratic envelope are attained arbitrarily
closely along genuine late indices, so 9/8 and -2 are exact.
Math Workspace anchor: h-515406d5ea89a8cb -/
theorem exercise54_limits :
    Filter.limsup exercise54W atTop = 9/8 ∧
      Filter.liminf exercise54W atTop = -2 := by
  apply exact_endpoints_of_tail_approx
  · intro n
    rw [(exercise54_quadratic n).1]
    exact exercise54_point_bounds _ (Real.neg_one_le_cos _) (Real.cos_le_one _)
  · intro L ε hε
    obtain ⟨n,hn,h⟩ := envelope_normalized_tail_dense L (1/4) (ε/5) (by norm_num) (by norm_num) (by positivity)
    rw [envelope_normalized_cos] at h
    refine ⟨n,hn,?_⟩
    rw [(exercise54_quadratic n).1,← show exercise54G (1/4)=9/8 by norm_num [exercise54G]]
    have hl := exercise54_lipschitz (Real.cos ((n:ℝ)*envelopeTheta)) (1/4)
      (Real.neg_one_le_cos _) (Real.cos_le_one _) (by norm_num) (by norm_num)
    linarith
  · intro L ε hε
    obtain ⟨n,hn,h⟩ := envelope_normalized_tail_dense L (-1) (ε/5) (by norm_num) (by norm_num) (by positivity)
    rw [envelope_normalized_cos] at h
    refine ⟨n,hn,?_⟩
    rw [(exercise54_quadratic n).1,← show exercise54G (-1)=-2 by norm_num [exercise54G]]
    have hl := exercise54_lipschitz (Real.cos ((n:ℝ)*envelopeTheta)) (-1)
      (Real.neg_one_le_cos _) (Real.cos_le_one _) (by norm_num) (by norm_num)
    linarith

/-- The two contributions cannot be maximized independently: if the
first tends to +1 along any chosen subsequence, the second tends to -1.
Math Workspace anchor: h-515406d5ea89a8cb -/
theorem exercise54_phase_coupling (s : ℕ → ℕ)
    (h : Tendsto (fun j => Real.cos ((s j:ℝ)*envelopeTheta)) atTop (𝓝 1)) :
    Tendsto (fun j => -Real.cos (2*(s j:ℝ)*envelopeTheta)) atTop (𝓝 (-1)) := by
  have ht := (h.pow 2).const_mul (2:ℝ)
  have ht' := (tendsto_const_nhds (x:=(1:ℝ))).sub ht
  norm_num at ht'
  apply ht'.congr'
  exact Eventually.of_forall fun j => by
    dsimp only
    rw [mul_assoc,Real.cos_two_mul]
    ring

/-- Math Workspace anchor: h-ae4fa7529a440a3c -/
theorem exercise53_not_eventually_periodic :
    ¬ ∃ N p : ℕ, 0<p ∧ ∀ n≥N,
      (envelopeB (n+p):ℝ)/(5:ℝ)^(n+p)=(envelopeB n:ℝ)/(5:ℝ)^n := by
  rintro ⟨N,p,hp,h⟩
  apply envelope_not_eventually_periodic
  refine ⟨N,p,hp,?_⟩
  intro n hn
  have he := h n hn
  rw [exercise53_normalized,exercise53_normalized] at he
  rw [envelope_normalized_cos,envelope_normalized_cos]
  linarith

/-- Math Workspace anchor: h-515406d5ea89a8cb -/
theorem exercise54_actual_bounds (n : ℕ) :
    -2 ≤ exercise54W n ∧ exercise54W n ≤ 9/8 := by
  rw [(exercise54_quadratic n).1]
  exact exercise54_point_bounds _ (Real.neg_one_le_cos _) (Real.cos_le_one _)

/-- Exact integral recurrence and its initial data.
Math Workspace anchor: h-09837c42972adfbb -/
theorem envelope_integer_recurrence :
    envelopeInt 0 = 1 ∧ envelopeInt 1 = 3 ∧
      ∀ n : ℕ, envelopeInt (n+2)=6*envelopeInt (n+1)-25*envelopeInt n := by
  exact ⟨rfl,rfl,fun _ => rfl⟩

end MathLibrary.AnalyticCombinatorics
