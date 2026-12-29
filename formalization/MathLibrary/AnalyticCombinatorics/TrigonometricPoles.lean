import MathLibrary.AnalyticCombinatorics.DominantLayers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

noncomputable section
open scoped Topology BigOperators ComplexConjugate
open Filter Asymptotics Polynomial
namespace MathLibrary.AnalyticCombinatorics

private theorem trig_scaled_binomial (u C₀ : ℂ) (hu : u ≠ 0) (j : ℕ) :
    HasFPowerSeriesAt (fun z : ℂ => C₀/(1-u*z)^(j+1))
      (FormalMultilinearSeries.ofScalars ℂ fun n => C₀*((n+j).choose j:ℂ)*u^n) 0 := by
  have h := (Complex.one_div_sub_pow_hasFPowerSeriesOnBall_zero j (inv_ne_zero hu)).hasFPowerSeriesAt
  have hp := h.const_smul (c:=C₀*(u⁻¹)^(j+1))
  rw [← FormalMultilinearSeries.ofScalars_smul] at hp
  have he : ((C₀*(u⁻¹)^(j+1)) • (fun n : ℕ => ((u⁻¹)^(n+j+1))⁻¹*((j+n).choose j:ℂ))) =
      (fun n : ℕ => C₀*((n+j).choose j:ℂ)*u^n) := by
    funext n
    simp only [Pi.smul_apply,smul_eq_mul,Nat.add_comm j n,inv_pow,inv_inv]
    have hh : u^(n+j+1)=u^n*u^(j+1) := by rw [show n+j+1=n+(j+1) by omega,pow_add]
    rw [hh]
    field_simp
  rw [he] at hp
  convert hp using 1
  funext z
  change C₀/(1-u*z)^(j+1) = (C₀*(u⁻¹)^(j+1))*(1/(u⁻¹-z)^(j+1))
  have hz : 1-u*z = u*(u⁻¹-z) := by rw [mul_sub,mul_inv_cancel₀ hu]
  rw [hz,mul_pow,inv_pow]
  field

private theorem trig_scaled_geometric (u C₀ : ℂ) (hu : u ≠ 0) :
    HasFPowerSeriesAt (fun z : ℂ => C₀/(1-u*z))
      (FormalMultilinearSeries.ofScalars ℂ fun n => C₀*u^n) 0 := by
  simpa using trig_scaled_binomial u C₀ hu 0

def trigPairFunction (z : ℂ) : ℂ := 1/(1+4*z^2)
def trigPairCoeff (n : ℕ) : ℂ := (2:ℂ)^n*(Real.cos ((n:ℝ)*Real.pi/2):ℝ)

/-- Math Workspace anchor: h-dbed742f5e8b0466 -/
theorem trig_pair_partial_fractions (z : ℂ) (hz : 1+4*z^2 ≠ 0) :
    trigPairFunction z = (1/2:ℂ)/(1-2*Complex.I*z)+(1/2:ℂ)/(1+2*Complex.I*z) := by
  have hprod : 1+4*z^2=(1-2*Complex.I*z)*(1+2*Complex.I*z) := by
    linear_combination 4*z^2*Complex.I_sq
  have hne : (1-2*Complex.I*z)*(1+2*Complex.I*z) ≠ 0 := hprod ▸ hz
  have h₁ := (mul_ne_zero_iff.mp hne).1
  have h₂ := (mul_ne_zero_iff.mp hne).2
  rw [trigPairFunction,hprod]
  have hg (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hs : a+b=2) :
      1/(a*b)=(1/2:ℂ)/a+(1/2:ℂ)/b := by
    field_simp
    linear_combination -hs
  exact hg _ _ h₁ h₂ (by ring)

private theorem half_turn_power (n : ℕ) :
    Complex.exp ((n:ℂ)*(Real.pi:ℂ)/2*Complex.I)=Complex.I^n := by
  calc
    _ = Complex.exp ((n:ℂ)*((Real.pi:ℂ)/2*Complex.I)) := by congr 1; ring
    _ = _ := by rw [Complex.exp_nat_mul,Complex.exp_pi_div_two_mul_I]

private theorem half_turn_power_neg (n : ℕ) :
    Complex.exp (-((n:ℂ)*(Real.pi:ℂ)/2)*Complex.I)=(-Complex.I)^n := by
  rw [← Complex.inv_I,inv_pow,← half_turn_power n,← Complex.exp_neg]
  congr 1
  ring

private theorem pair_coeff_powers (n : ℕ) :
    (1/2:ℂ)*(2*Complex.I)^n+(1/2:ℂ)*(-2*Complex.I)^n=trigPairCoeff n := by
  rw [trigPairCoeff,Complex.ofReal_cos,Complex.cos]
  push_cast
  rw [half_turn_power,half_turn_power_neg]
  rw [show (-2:ℂ)*Complex.I=2*(-Complex.I) by ring,mul_pow,mul_pow]
  ring

/-- Actual Taylor coefficients of the quadratic reciprocal, not merely a
formal sequence guessed from its recurrence.
Math Workspace anchor: h-dbed742f5e8b0466 -/
theorem trig_pair_series :
    HasFPowerSeriesAt trigPairFunction (FormalMultilinearSeries.ofScalars ℂ trigPairCoeff) 0 := by
  have h₁ := trig_scaled_geometric (2*Complex.I) (1/2) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have h₂ := trig_scaled_geometric (-2*Complex.I) (1/2) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hs := h₁.add h₂
  rw [← FormalMultilinearSeries.ofScalars_add] at hs
  have he : ((fun n : ℕ => (1/2:ℂ)*(2*Complex.I)^n)+(fun n => (1/2:ℂ)*(-2*Complex.I)^n)) = trigPairCoeff := by
    funext n
    exact pair_coeff_powers n
  rw [he] at hs
  have hcont : ContinuousAt (fun z : ℂ => 1+4*z^2) (0:ℂ) := by fun_prop
  have hz : 1+4*(0:ℂ)^2 ≠ 0 := by norm_num
  apply hs.congr
  filter_upwards [hcont.eventually_ne hz] with z hz
  change (1/2:ℂ)/(1-2*Complex.I*z)+(1/2:ℂ)/(1-(-2*Complex.I)*z) = trigPairFunction z
  rw [show 1-(-2*Complex.I)*z=1+2*Complex.I*z by ring]
  exact (trig_pair_partial_fractions z hz).symm

/-- Math Workspace anchor: h-dbed742f5e8b0466 -/
theorem trig_pair_even_odd (j : ℕ) :
    trigPairCoeff (2*j)=(2:ℂ)^(2*j)*(-1:ℂ)^j ∧ trigPairCoeff (2*j+1)=0 := by
  constructor
  · rw [trigPairCoeff]
    have he : ((2*j:ℕ):ℝ)*Real.pi/2=(j:ℝ)*Real.pi := by push_cast; ring
    rw [he,Real.cos_nat_mul_pi]
    push_cast
    rfl
  · rw [trigPairCoeff]
    have he : ((2*j+1:ℕ):ℝ)*Real.pi/2=(j:ℝ)*Real.pi+Real.pi/2 := by push_cast; ring
    rw [he,Real.cos_add,Real.cos_pi_div_two,Real.sin_nat_mul_pi]
    simp

def trigUpper : ℂ := Complex.I/2
def trigLower : ℂ := -Complex.I/2
def trigQuad : ℂ[X] := 1+C 4*X^2
def trigLinear (c : ℂ) : ℂ[X] := 1-C c*X
def trigVariantP (c : ℂ) (k : ℕ) : ℂ[X] := (trigLinear c)^k+trigQuad
def trigVariantQ (c : ℂ) (k : ℕ) : ℂ[X] := (trigLinear c)^k*trigQuad

private theorem trig_distinct : trigUpper ≠ trigLower := by
  intro he
  have h := congrArg Complex.im he
  norm_num [trigUpper,trigLower,Complex.div_im] at h

private theorem trig_quad_fact :
    trigQuad=C 4*((X-C trigUpper)*(X-C trigLower)) := by
  apply Polynomial.funext
  intro z
  simp [trigQuad,trigUpper,trigLower]
  linear_combination Complex.I_sq

private theorem trig_linear_fact (c : ℂ) (hc : c≠0) :
    trigLinear c = C (-c)*(X-C c⁻¹) := by
  apply Polynomial.funext
  intro z
  simp [trigLinear]
  field_simp
  ring

private theorem trig_variant_Q0 (c : ℂ) (k : ℕ) : (trigVariantQ c k).eval 0 ≠ 0 := by
  simp [trigVariantQ,trigLinear,trigQuad]

private theorem trig_variant_Qne (c : ℂ) (k : ℕ) : trigVariantQ c k ≠ 0 := by
  intro h
  exact trig_variant_Q0 c k (by simp [h])

private theorem trig_variant_root_multiset (c : ℂ) (k : ℕ) (hc : c ≠ 0) :
    (trigVariantQ c k).roots = k • ({c⁻¹}:Multiset ℂ) + ({trigUpper}+{trigLower}) := by
  rw [trigVariantQ,roots_mul (trig_variant_Qne c k),roots_pow,trig_linear_fact c hc,
    roots_C_mul _ (neg_ne_zero.mpr hc),roots_X_sub_C,trig_quad_fact,
    roots_C_mul _ (by norm_num),roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C,roots_X_sub_C]

private theorem trig_variant_roots (c : ℂ) (k : ℕ) (hc : c ≠ 0) (hk : 0<k)
    (h₁ : c⁻¹ ≠ trigUpper) (h₂ : c⁻¹ ≠ trigLower) :
    poleSet (trigVariantQ c k)={c⁻¹,trigUpper,trigLower} ∧
      poleMultiplicity (trigVariantQ c k) c⁻¹=k ∧
      poleMultiplicity (trigVariantQ c k) trigUpper=1 ∧
      poleMultiplicity (trigVariantQ c k) trigLower=1 := by
  classical
  rw [poleSet,trig_variant_root_multiset c k hc]
  refine ⟨?_,?_,?_,?_⟩
  · ext a
    simp [hk.ne']; tauto
  all_goals rw [poleMultiplicity,← Polynomial.count_roots,trig_variant_root_multiset c k hc]
  · simp [h₁,h₂]
  · simp [Ne.symm h₁,trig_distinct]
  · simp [Ne.symm h₂,Ne.symm trig_distinct]

private theorem trig_variant_reduced (c : ℂ) (k : ℕ) (hc : c ≠ 0) (hk : 0<k)
    (h₁ : c⁻¹ ≠ trigUpper) (h₂ : c⁻¹ ≠ trigLower) :
    ∀ z, (trigVariantP c k).eval z ≠ 0 ∨ (trigVariantQ c k).eval z ≠ 0 := by
  classical
  intro z
  by_cases hz : (trigVariantQ c k).eval z=0
  · left
    have h : z ∈ poleSet (trigVariantQ c k) :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (trig_variant_Qne c k)).mpr hz)
    rw [(trig_variant_roots c k hc hk h₁ h₂).1] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · have hzero : (trigLinear c).eval c⁻¹=0 := by simp [trig_linear_fact c hc]
      simp only [trigVariantP,eval_add,eval_pow,hzero,zero_pow hk.ne',zero_add]
      rw [trig_quad_fact]
      simp [h₁,h₂,sub_ne_zero]
    · have hzero : trigQuad.eval trigUpper=0 := by simp [trig_quad_fact]
      simp only [trigVariantP,eval_add,eval_pow,hzero,add_zero]
      rw [trig_linear_fact c hc]
      simp [hc,Ne.symm h₁,sub_ne_zero]
    · have hzero : trigQuad.eval trigLower=0 := by simp [trig_quad_fact]
      simp only [trigVariantP,eval_add,eval_pow,hzero,add_zero]
      rw [trig_linear_fact c hc]
      simp [hc,Ne.symm h₂,sub_ne_zero]
  · exact Or.inr hz

private theorem trig_real_distinct (c : ℂ) (h : (c⁻¹).im=0) :
    c⁻¹ ≠ trigUpper ∧ c⁻¹ ≠ trigLower := by
  constructor <;> intro he <;> have hh := congrArg Complex.im he <;>
    rw [h] at hh <;> norm_num [trigUpper,trigLower,Complex.div_im] at hh

private theorem trig_variant_quotient (c : ℂ) (k : ℕ) (z : ℂ)
    (hz : (trigVariantQ c k).eval z ≠ 0) :
    rationalFunction (trigVariantP c k) (trigVariantQ c k) z =
      1/(1+4*z^2)+1/(1-c*z)^k := by
  have h₁ : (trigLinear c).eval z ^ k ≠ 0 := by
    intro he
    apply hz; simp [trigVariantQ,he]
  have h₂ : trigQuad.eval z ≠ 0 := by
    intro he; apply hz; simp [trigVariantQ,he]
  simp only [rationalFunction,trigVariantP,trigVariantQ,eval_add,eval_pow,eval_mul,
    ← show (trigLinear c).eval z = 1-c*z by simp [trigLinear],
    ← show trigQuad.eval z = 1+4*z^2 by simp [trigQuad]]
  have hg (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
      (a+b)/(a*b)=1/b+1/a := by field_simp
  exact hg _ _ h₁ h₂

private theorem trig_pair_norms : ‖trigUpper‖=1/2 ∧ ‖trigLower‖=1/2 := by
  norm_num [trigUpper,trigLower,norm_div,Complex.norm_I,norm_neg]

/-- In example 5.4 all actual roots are simple: two principal poles
and one strictly farther pole at 1.
Math Workspace anchor: h-dbed742f5e8b0466 -/
theorem example54_actual_poles :
    (∀ z, (trigVariantP 1 1).eval z ≠ 0 ∨ (trigVariantQ 1 1).eval z ≠ 0) ∧
      poleSet (trigVariantQ 1 1)={1,trigUpper,trigLower} ∧
      poleMultiplicity (trigVariantQ 1 1) 1=1 ∧
      poleMultiplicity (trigVariantQ 1 1) trigUpper=1 ∧
      poleMultiplicity (trigVariantQ 1 1) trigLower=1 ∧
      IsDominantLayer (trigVariantQ 1 1) (1/2) 0 ∧
      highestRing (trigVariantQ 1 1) (1/2) 0={trigUpper,trigLower} := by
  classical
  obtain ⟨h₁,h₂⟩ := trig_real_distinct 1 (by norm_num)
  obtain ⟨hs,hm₁,hm₂,hm₃⟩ := trig_variant_roots 1 1 (by norm_num) (by norm_num) h₁ h₂
  simp only [inv_one] at hs hm₁
  have hf : primaryRing (trigVariantQ 1 1) (1/2)={trigUpper,trigLower} := by
    rw [primaryRing,hs]
    ext a
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl|rfl|rfl),hh⟩
      · norm_num at hh
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact ⟨Or.inr (Or.inl rfl),trig_pair_norms.1⟩
      · exact ⟨Or.inr (Or.inr rfl),trig_pair_norms.2⟩
  have hhighest : highestRing (trigVariantQ 1 1) (1/2) 0={trigUpper,trigLower} := by
    rw [highestRing,hf]
    ext a
    by_cases h : a=trigUpper
    · subst a; simp [hm₂]
    · by_cases h' : a=trigLower
      · subst a; simp [hm₃]
      · simp [h,h']
  refine ⟨trig_variant_reduced 1 1 (by norm_num) (by norm_num) h₁ h₂,hs,hm₁,hm₂,hm₃,?_,hhighest⟩
  refine ⟨by norm_num,?_,?_,by rw [hhighest]; simp⟩
  · intro a ha
    rw [hs] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> norm_num [trig_pair_norms]
  · intro a ha
    rw [hf] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl <;> simp [hm₂,hm₃]

/-- In counterexample 5.5 the actual three roots are all principal,
but only 1/2 has the highest multiplicity two.
Math Workspace anchor: h-d7ebcf94bda5f1c8 -/
theorem counterexample55_actual_poles :
    (∀ z, (trigVariantP 2 2).eval z ≠ 0 ∨ (trigVariantQ 2 2).eval z ≠ 0) ∧
      poleSet (trigVariantQ 2 2)={1/2,trigUpper,trigLower} ∧
      poleMultiplicity (trigVariantQ 2 2) (1/2)=2 ∧
      poleMultiplicity (trigVariantQ 2 2) trigUpper=1 ∧
      poleMultiplicity (trigVariantQ 2 2) trigLower=1 ∧
      primaryRing (trigVariantQ 2 2) (1/2)={1/2,trigUpper,trigLower} ∧
      IsDominantLayer (trigVariantQ 2 2) (1/2) 1 ∧
      highestRing (trigVariantQ 2 2) (1/2) 1={1/2} := by
  classical
  obtain ⟨h₁,h₂⟩ := trig_real_distinct 2 (by norm_num)
  obtain ⟨hs,hm₁,hm₂,hm₃⟩ := trig_variant_roots 2 2 (by norm_num) (by norm_num) h₁ h₂
  rw [← one_div] at hs hm₁
  have hf : primaryRing (trigVariantQ 2 2) (1/2)={1/2,trigUpper,trigLower} := by
    rw [primaryRing,hs]
    ext a
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    refine ⟨And.left,?_⟩
    rintro (rfl|rfl|rfl) <;> norm_num [trig_pair_norms]
  have hhighest : highestRing (trigVariantQ 2 2) (1/2) 1={1/2} := by
    rw [highestRing,hf]
    ext a
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl|rfl|rfl),hh⟩
      · rfl
      · rw [hm₂] at hh; omega
      · rw [hm₃] at hh; omega
    · rintro rfl
      exact ⟨Or.inl rfl,hm₁⟩
  refine ⟨trig_variant_reduced 2 2 (by norm_num) (by norm_num) h₁ h₂,hs,hm₁,hm₂,hm₃,hf,?_,hhighest⟩
  refine ⟨by norm_num,?_,?_,by rw [hhighest]; simp⟩
  · intro a ha
    rw [hs] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> norm_num [trig_pair_norms]
  · intro a ha
    rw [hf] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> simp only [hm₁,hm₂,hm₃] <;> norm_num

def example54Function (z : ℂ) : ℂ := trigPairFunction z+1/(1-z)
def example54Coeff (n : ℕ) : ℝ := (2:ℝ)^n*Real.cos ((n:ℝ)*Real.pi/2)+1

/-- Math Workspace anchor: h-dbed742f5e8b0466 -/
theorem example54_rational_identity (z : ℂ) (hz : (trigVariantQ 1 1).eval z ≠ 0) :
    rationalFunction (trigVariantP 1 1) (trigVariantQ 1 1) z=example54Function z := by
  simpa [example54Function,trigPairFunction] using trig_variant_quotient 1 1 z hz

/-- Math Workspace anchor: h-dbed742f5e8b0466 -/
theorem example54_true_series :
    HasFPowerSeriesAt example54Function
      (FormalMultilinearSeries.ofScalars ℂ fun n => (example54Coeff n:ℂ)) 0 := by
  have h := trig_scaled_geometric 1 1 (by norm_num)
  have hs := trig_pair_series.add h
  rw [← FormalMultilinearSeries.ofScalars_add] at hs
  convert hs using 1
  · funext z; simp [example54Function]
  · apply (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ _ _).mpr
    funext n
    simp [trigPairCoeff,example54Coeff,Pi.add_apply]

/-- The two nonreal pole contributions cancel identically on odd
indices, leaving the isolated farther simple pole.
Math Workspace anchor: h-dbed742f5e8b0466 -/
theorem example54_odd_and_even (j : ℕ) :
    trigPairCoeff (2*j+1)=0 ∧ example54Coeff (2*j+1)=1 ∧
    example54Coeff (2*j)=(2:ℝ)^(2*j)*(-1:ℝ)^j+1 := by
  refine ⟨(trig_pair_even_odd j).2,?_,?_⟩
  · rw [example54Coeff]
    have he : ((2*j+1:ℕ):ℝ)*Real.pi/2=(j:ℝ)*Real.pi+Real.pi/2 := by push_cast; ring
    rw [he,Real.cos_add,Real.cos_pi_div_two,Real.sin_nat_mul_pi]
    simp
  · rw [example54Coeff]
    have he : ((2*j:ℕ):ℝ)*Real.pi/2=(j:ℝ)*Real.pi := by push_cast; ring
    rw [he,Real.cos_nat_mul_pi]

def counterexample55Function (z : ℂ) : ℂ := 1/(1-2*z)^2+trigPairFunction z
def counterexample55Coeff (n : ℕ) : ℝ := (2:ℝ)^n*((n:ℝ)+1+Real.cos ((n:ℝ)*Real.pi/2))

/-- Math Workspace anchor: h-d7ebcf94bda5f1c8 -/
theorem counterexample55_rational_identity (z : ℂ) (hz : (trigVariantQ 2 2).eval z ≠ 0) :
    rationalFunction (trigVariantP 2 2) (trigVariantQ 2 2) z=counterexample55Function z := by
  simpa [counterexample55Function,trigPairFunction,add_comm] using trig_variant_quotient 2 2 z hz

private theorem counterexample55_double_series :
    HasFPowerSeriesAt (fun z : ℂ => 1/(1-2*z)^2)
      (FormalMultilinearSeries.ofScalars ℂ fun n => ((n:ℂ)+1)*(2:ℂ)^n) 0 := by
  simpa [Nat.choose_one_right,Nat.cast_add] using trig_scaled_binomial 2 1 (by norm_num) 1

/-- The genuine Taylor series of the double-pole and simple-pole sum
has the exact closed coefficient of the counterexample.
Math Workspace anchor: h-d7ebcf94bda5f1c8 -/
theorem counterexample55_true_series :
    HasFPowerSeriesAt counterexample55Function
      (FormalMultilinearSeries.ofScalars ℂ fun n => (counterexample55Coeff n:ℂ)) 0 := by
  have hs := counterexample55_double_series.add trig_pair_series
  rw [← FormalMultilinearSeries.ofScalars_add] at hs
  convert hs using 1
  apply (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ _ _).mpr
  funext n
  simp [counterexample55Coeff,trigPairCoeff,Pi.add_apply]
  ring

private theorem cos_shift_over_nat_zero (c : ℝ) :
    Tendsto (fun n : ℕ => (c+Real.cos ((n:ℝ)*Real.pi/2))/(n:ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hb : (fun n : ℕ => (c+Real.cos ((n:ℝ)*Real.pi/2))/(n:ℝ))
      =O[atTop] (fun n : ℕ => (n:ℝ)⁻¹) := by
    apply IsBigO.of_bound (|c|+1)
    exact Eventually.of_forall fun n => by
      simp only [Real.norm_eq_abs,abs_div,abs_inv]
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (abs_nonneg _))
      exact (abs_add_le _ _).trans (add_le_add_right (Real.abs_cos_le_one _) _)
  exact (isLittleO_one_iff ℝ).mp (hb.trans_isLittleO ((isLittleO_one_iff ℝ).mpr hinv))

/-- Math Workspace anchor: h-d7ebcf94bda5f1c8 -/
theorem counterexample55_lower_layer_vanishes :
    Tendsto (fun n : ℕ => Real.cos ((n:ℝ)*Real.pi/2)/(n:ℝ)) atTop (𝓝 0) := by
  simpa using cos_shift_over_nat_zero 0

/-- The genuine normalized coefficient tends to one. The same-radius
nonreal contribution is lower order, despite its unchanged exponential scale.
Math Workspace anchor: h-d7ebcf94bda5f1c8 -/
theorem counterexample55_normalized_limit :
    Tendsto (fun n : ℕ => counterexample55Coeff n/((n:ℝ)*(2:ℝ)^n)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add (cos_shift_over_nat_zero 1)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpow : (2:ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  dsimp [counterexample55Coeff]
  field_simp
  ring

def ex51Lambda : ℂ := 1+(Real.sqrt 3:ℝ)*Complex.I
def ex51Mu : ℂ := 1-(Real.sqrt 3:ℝ)*Complex.I

private theorem ex51_sqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
private theorem ex51_sqrt_sq : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)

/-- Math Workspace anchor: h-d879cb1c1c33cf8e -/
theorem exercise51_polar :
    ex51Lambda = 2*Complex.exp ((Real.pi:ℂ)/3*Complex.I) ∧
    ex51Mu = starRingEnd ℂ ex51Lambda ∧
    ex51Mu = 2*Complex.exp (-(Real.pi:ℂ)/3*Complex.I) := by
  have hcos : Complex.cos ((Real.pi:ℂ)/3)=1/2 := by
    rw [show ((Real.pi:ℂ)/3) = ((Real.pi/3:ℝ):ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos,Real.cos_pi_div_three]
    norm_num
  have hsin : Complex.sin ((Real.pi:ℂ)/3) = (Real.sqrt 3:ℝ)/2 := by
    rw [show ((Real.pi:ℂ)/3) = ((Real.pi/3:ℝ):ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin,Real.sin_pi_div_three]
    push_cast
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [Complex.exp_mul_I,hcos,hsin]
    unfold ex51Lambda
    ring
  · simp [ex51Lambda,ex51Mu,sub_eq_add_neg]
  · have harg : -(Real.pi:ℂ)/3= -((Real.pi:ℂ)/3) := by ring
    rw [harg,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,hcos,hsin]
    unfold ex51Mu
    ring

private theorem ex51_lambda_ne : ex51Lambda ≠ 0 := by
  intro h; have he := congrArg Complex.re h; norm_num [ex51Lambda] at he
private theorem ex51_mu_ne : ex51Mu ≠ 0 := by
  intro h; have he := congrArg Complex.re h; norm_num [ex51Mu] at he
private theorem ex51_delta_ne : ex51Lambda-ex51Mu ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp [ex51Lambda,ex51Mu] at he

private theorem ex51_product : ex51Lambda*ex51Mu=4 := by
  have hs : ((Real.sqrt 3:ℝ):ℂ)^2 = 3 := by exact_mod_cast ex51_sqrt_sq
  unfold ex51Lambda ex51Mu
  linear_combination -((Real.sqrt 3:ℝ):ℂ)^2*Complex.I_sq+hs

private theorem ex51_sum : ex51Lambda+ex51Mu=2 := by unfold ex51Lambda ex51Mu; ring

def ex51Function (z : ℂ) : ℂ := 1/(1-2*z+4*z^2)
def ex51Coeff (n : ℕ) : ℂ :=
  (ex51Lambda^(n+1)-ex51Mu^(n+1))/(ex51Lambda-ex51Mu)

/-- Math Workspace anchor: h-d879cb1c1c33cf8e -/
theorem exercise51_partial_fractions (z : ℂ) (hz : 1-2*z+4*z^2 ≠ 0) :
    1-2*z+4*z^2=(1-ex51Lambda*z)*(1-ex51Mu*z) ∧
    ex51Function z = (1/(ex51Lambda-ex51Mu))*
      (ex51Lambda/(1-ex51Lambda*z)-ex51Mu/(1-ex51Mu*z)) := by
  have hp : 1-2*z+4*z^2=(1-ex51Lambda*z)*(1-ex51Mu*z) := by
    calc
      _ = 1-(ex51Lambda+ex51Mu)*z+(ex51Lambda*ex51Mu)*z^2 := by rw [ex51_sum,ex51_product]
      _ = _ := by ring
  refine ⟨hp,?_⟩
  have hne : (1-ex51Lambda*z)*(1-ex51Mu*z) ≠ 0 := hp ▸ hz
  have h₁ := (mul_ne_zero_iff.mp hne).1
  have h₂ := (mul_ne_zero_iff.mp hne).2
  have hg (u v : ℂ) (ha : 1-u*z ≠ 0) (hb : 1-v*z ≠ 0) (hc : u-v ≠ 0) :
      1/((1-u*z)*(1-v*z))=1/(u-v)*(u/(1-u*z)-v/(1-v*z)) := by
    have ha' : 1-z*u ≠ 0 := by simpa [mul_comm] using ha
    have hb' : 1-z*v ≠ 0 := by simpa [mul_comm] using hb
    field_simp [ha,hb,hc,ha',hb']
    ring
  rw [ex51Function,hp]
  exact hg _ _ h₁ h₂ ex51_delta_ne

/-- True Taylor coefficients from the exact specified partial fractions.
Math Workspace anchor: h-d879cb1c1c33cf8e -/
theorem exercise51_true_series :
    HasFPowerSeriesAt ex51Function (FormalMultilinearSeries.ofScalars ℂ ex51Coeff) 0 := by
  have h₁ := trig_scaled_geometric ex51Lambda (ex51Lambda/(ex51Lambda-ex51Mu)) ex51_lambda_ne
  have h₂ := trig_scaled_geometric ex51Mu (ex51Mu/(ex51Lambda-ex51Mu)) ex51_mu_ne
  have hs := h₁.sub h₂
  rw [← FormalMultilinearSeries.ofScalars_sub] at hs
  have he : ((fun n : ℕ => ex51Lambda/(ex51Lambda-ex51Mu)*ex51Lambda^n) -
    (fun n : ℕ => ex51Mu/(ex51Lambda-ex51Mu)*ex51Mu^n)) = ex51Coeff := by
    funext n
    simp only [Pi.sub_apply,ex51Coeff,pow_succ]
    ring
  rw [he] at hs
  have hcont : ContinuousAt (fun z : ℂ => 1-2*z+4*z^2) (0:ℂ) := by fun_prop
  have hz : 1-2*(0:ℂ)+4*0^2 ≠ 0 := by norm_num
  apply hs.congr
  filter_upwards [hcont.eventually_ne hz] with z hz
  change
    (ex51Lambda/(ex51Lambda-ex51Mu))/(1-ex51Lambda*z)-
      (ex51Mu/(ex51Lambda-ex51Mu))/(1-ex51Mu*z)=ex51Function z
  rw [(exercise51_partial_fractions z hz).2]
  ring

/-- The exact sine formula specified by the paired solution.
Math Workspace anchor: h-d879cb1c1c33cf8e -/
theorem exercise51_sine_exact (n : ℕ) :
    ex51Coeff n=(2:ℂ)^n*(Real.sin (((n+1:ℕ):ℝ)*Real.pi/3):ℂ)/(Real.sin (Real.pi/3):ℂ) := by
  let t : ℂ := ((n+1:ℕ):ℂ)*(Real.pi:ℂ)/3
  let S : ℂ := (Real.sin (Real.pi/3):ℂ)
  have hsin : S ≠ 0 := by
    dsimp [S]
    rw [Real.sin_pi_div_three]
    exact_mod_cast (div_ne_zero ex51_sqrt_pos.ne' (by norm_num : (2:ℝ)≠0))
  have hΔ : ex51Lambda-ex51Mu=4*Complex.I*S := by
    dsimp [S]
    rw [Real.sin_pi_div_three]
    unfold ex51Lambda ex51Mu
    push_cast
    ring
  have hp : ex51Lambda^(n+1)=(2:ℂ)^(n+1)*Complex.exp (t*Complex.I) := by
    rw [exercise51_polar.1,mul_pow,← Complex.exp_nat_mul]
    congr 2
    dsimp [t]
    ring
  have hm : ex51Mu^(n+1)=(2:ℂ)^(n+1)*Complex.exp (-t*Complex.I) := by
    rw [exercise51_polar.2.2,mul_pow,← Complex.exp_nat_mul]
    congr 2
    dsimp [t]
    ring
  have hst : (Real.sin (((n+1:ℕ):ℝ)*Real.pi/3):ℂ) =
      (Complex.exp (-t*Complex.I)-Complex.exp (t*Complex.I))*Complex.I/2 := by
    rw [Complex.ofReal_sin,Complex.sin]
    dsimp [t]
    push_cast
    rfl
  change ex51Coeff n=(2:ℂ)^n*(Real.sin (((n+1:ℕ):ℝ)*Real.pi/3):ℂ)/S
  rw [ex51Coeff,hΔ,hp,hm,hst,pow_succ]
  have hg (T E F S : ℂ) (hS : S≠0) :
      (T*2*E-T*2*F)/(4*Complex.I*S)=T*((F-E)*Complex.I/2)/S := by
    field_simp [Complex.I_ne_zero,hS]
    ring_nf
    simp [Complex.I_sq]
    ring
  exact hg _ _ _ _ hsin

private theorem ex51_characteristic :
    ex51Lambda^2=2*ex51Lambda-4 ∧ ex51Mu^2=2*ex51Mu-4 := by
  constructor
  · calc
      _ = (ex51Lambda+ex51Mu)*ex51Lambda-ex51Lambda*ex51Mu := by ring
      _ = _ := by rw [ex51_sum,ex51_product]
  · calc
      _ = (ex51Lambda+ex51Mu)*ex51Mu-ex51Lambda*ex51Mu := by ring
      _ = _ := by rw [ex51_sum,ex51_product]

private theorem ex51_coeff_recurrence (n : ℕ) :
    ex51Coeff (n+2)=2*ex51Coeff (n+1)-4*ex51Coeff n := by
  unfold ex51Coeff
  rw [show n+2+1=n+1+2 by omega,pow_add ex51Lambda (n+1) 2,pow_add ex51Mu (n+1) 2,
    ex51_characteristic.1,ex51_characteristic.2,pow_succ ex51Lambda (n+1),pow_succ ex51Mu (n+1)]
  ring

def ex51Norm (n : ℕ) : ℂ := ex51Coeff n/(2:ℂ)^n

/-- Math Workspace anchor: h-d879cb1c1c33cf8e -/
theorem exercise51_normalized_recurrence (n : ℕ) :
    ex51Norm (n+2)=ex51Norm (n+1)-ex51Norm n := by
  rw [ex51Norm,ex51Norm,ex51Norm,ex51_coeff_recurrence,pow_succ (2:ℂ) (n+1),pow_succ (2:ℂ) n]
  have h : (2:ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring

private theorem ex51_norm_zero : ex51Norm 0=1 := by
  simp [ex51Norm,ex51Coeff,ex51_delta_ne]

private theorem ex51_norm_one : ex51Norm 1=1 := by
  have he : ex51Lambda^2-ex51Mu^2=(ex51Lambda-ex51Mu)*(ex51Lambda+ex51Mu) := by ring
  simp only [ex51Norm,ex51Coeff,Nat.reduceAdd,pow_one]
  rw [he,ex51_sum]
  field_simp [ex51_delta_ne]

/-- The exact six-cycle, with the first two indices of the next period.
Math Workspace anchor: h-d879cb1c1c33cf8e -/
theorem exercise51_cycle_values :
    ex51Norm 0=1 ∧ ex51Norm 1=1 ∧ ex51Norm 2=0 ∧
      ex51Norm 3=-1 ∧ ex51Norm 4=-1 ∧ ex51Norm 5=0 ∧
      ex51Norm 6=1 ∧ ex51Norm 7=1 := by
  have h₀ := ex51_norm_zero
  have h₁ := ex51_norm_one
  have h₂ : ex51Norm 2=0 := by rw [show 2=0+2 by rfl,exercise51_normalized_recurrence]; norm_num [h₀,h₁]
  have h₃ : ex51Norm 3=-1 := by rw [show 3=1+2 by rfl,exercise51_normalized_recurrence]; norm_num [h₁,h₂]
  have h₄ : ex51Norm 4=-1 := by rw [show 4=2+2 by rfl,exercise51_normalized_recurrence]; norm_num [h₂,h₃]
  have h₅ : ex51Norm 5=0 := by rw [show 5=3+2 by rfl,exercise51_normalized_recurrence]; norm_num [h₃,h₄]
  have h₆ : ex51Norm 6=1 := by rw [show 6=4+2 by rfl,exercise51_normalized_recurrence]; norm_num [h₄,h₅]
  have h₇ : ex51Norm 7=1 := by rw [show 7=5+2 by rfl,exercise51_normalized_recurrence]; norm_num [h₅,h₆]
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

/-- Six is a period for every index, and no smaller positive period
can satisfy the actual coefficient equalities.
Math Workspace anchor: h-d879cb1c1c33cf8e -/
theorem exercise51_minimal_period :
    Function.Periodic ex51Norm 6 ∧
      ∀ p : ℕ, 0<p → Function.Periodic ex51Norm p → 6≤p := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := exercise51_cycle_values
  refine ⟨?_,?_⟩
  · intro n
    induction n using Nat.twoStepInduction with
    | zero => simpa using h₆.trans h₀.symm
    | one => simpa using h₇.trans h₁.symm
    | more n ih₁ ih₂ =>
      rw [show n+2+6=n+6+2 by omega,exercise51_normalized_recurrence,
        show n+6+1=n+1+6 by omega,ih₂,ih₁,← exercise51_normalized_recurrence]
  · intro p hp h
    by_contra! hh
    have hzero := h 0
    have hone := h 1
    interval_cases p
    · norm_num [h₁,h₂] at hone
    · norm_num [h₀,h₂] at hzero
    · norm_num [h₀,h₃] at hzero
    · norm_num [h₀,h₄] at hzero
    · norm_num [h₀,h₅] at hzero

/-- Math Workspace anchor: h-d879cb1c1c33cf8e -/
theorem exercise51_all_indices (n : ℕ) : ex51Norm n=ex51Norm (n%6) := by
  have h := (exercise51_minimal_period.1.nat_mul (n/6)) (n%6)
  have he : n%6+n/6*6=n := by omega
  change ex51Norm (n%6+n/6*6)=ex51Norm (n%6) at h
  rw [he] at h
  exact h

/-- Exact vanishing criterion for the original Taylor coefficient,
including the index zero boundary.
Math Workspace anchor: h-d879cb1c1c33cf8e -/
theorem exercise51_zero_iff (n : ℕ) : ex51Coeff n=0 ↔ n%3=2 := by
  have hn : (2:ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have he : ex51Norm n=0 ↔ ex51Coeff n=0 := by simp [ex51Norm,hn]
  rw [← he,exercise51_all_indices]
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,_,_⟩ := exercise51_cycle_values
  have hr : n%6<6 := Nat.mod_lt _ (by norm_num)
  have hh (r : ℕ) (hr : r<6) : ex51Norm r=0 ↔ r%3=2 := by
    interval_cases r <;> norm_num [h₀,h₁,h₂,h₃,h₄,h₅]
  rw [hh _ hr]
  omega

/-- At the farther pole of the second summand, the first summand is
itself genuinely analytic.
Math Workspace anchor: h-dbed742f5e8b0466 -/
theorem example54_pair_analytic_at_one : AnalyticAt ℂ trigPairFunction 1 := by
  unfold trigPairFunction
  have h : AnalyticAt ℂ (fun z : ℂ => 1+4*z^2) 1 := by fun_prop
  exact (analyticAt_const (v := (1:ℂ))).div h (by norm_num)

end MathLibrary.AnalyticCombinatorics
