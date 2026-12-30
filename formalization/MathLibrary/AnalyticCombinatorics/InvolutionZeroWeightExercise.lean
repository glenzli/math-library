import MathLibrary.AnalyticCombinatorics.InvolutionMixedMoments
import Mathlib.Analysis.SpecialFunctions.Stirling

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv Filter Asymptotics
open scoped Classical Topology
noncomputable section

/-- Zero weight really selects the actual fixed-point-free involutions,
with 0⁰=1 and all other powers of zero equal to zero. Math Workspace anchor: h-cbc0cbd74508195d -/
theorem involutionZero_true_count (n : ℕ) :
    involutionZreal n 0 =
      (Fintype.card {σ : WeightedInvolution (Fin n)//∀ a,σ.val a≠a}:ℝ) := by
  rw [←involutionWeightSum_fin]
  unfold involutionWeightSum
  have he (σ : WeightedInvolution (Fin n)) :
      involutionWeight 0 σ=(if (∀ a,σ.val a≠a) then 1 else 0) := by
    have hcard : Fintype.card (Function.fixedPoints σ.val)=0 ↔ (∀ a,σ.val a≠a) := by
      rw [Fintype.card_eq_zero_iff]
      constructor
      · intro h a ha
        exact h.false ⟨a,ha⟩
      · intro h
        exact ⟨fun a=>h a.val a.prop⟩
    unfold involutionWeight
    by_cases h : (∀ a,σ.val a≠a)
    · rw [if_pos h,hcard.mpr h,pow_zero]
    · rw [if_neg h,zero_pow (fun he=>h (hcard.mp he))]
  simp_rw [he]
  rw [←Finset.sum_filter,Finset.sum_subtype (p:=fun σ : WeightedInvolution (Fin n)=>∀ a,σ.val a≠a)
    (F:=inferInstanceAs (Fintype {σ : WeightedInvolution (Fin n)//∀ a,σ.val a≠a}))
    _ (by intro σ; simp)]
  simp

/-- On odd label counts no complete pairing is possible, so the actual
zero-weight normalizer is exactly zero. Math Workspace anchor: h-cbc0cbd74508195d -/
theorem involutionZero_odd (m : ℕ) : involutionZreal (2*m+1) 0=0 := by
  rw [involutionZreal_group]
  apply Finset.sum_eq_zero
  intro h hh
  have hk:=mem_range.mp hh
  have hp : 2*m+1-2*h≠0:=by omega
  unfold involutionPairWeight
  rw [zero_pow hp,mul_zero]

/-- On even label counts the only contributing fiber is the actual
all-transposition fiber, counted by the standard labelled factorial formula. Math Workspace anchor: h-cbc0cbd74508195d -/
theorem involutionZero_even (m : ℕ) :
    involutionZreal (2*m) 0=((2*m).factorial:ℝ)/((2:ℝ)^m*m.factorial) := by
  rw [involutionZreal_group,Finset.sum_eq_single m]
  · simp [involutionPairWeight]
  · intro h hh hne
    have hk:=mem_range.mp hh
    have hp : 2*m-2*h≠0:=by omega
    unfold involutionPairWeight
    rw [zero_pow hp,mul_zero]
  · intro hn
    exact False.elim (hn (mem_range.mpr (by omega)))

/-- Unified exact parity formula for all n, including zero labels. Math Workspace anchor: h-cbc0cbd74508195d -/
theorem involutionZero_parity (n : ℕ) :
    involutionZreal n 0 =
      if n%2=0 then (n.factorial:ℝ)/((2:ℝ)^(n/2)*(n/2).factorial) else 0 := by
  by_cases he : n%2=0
  · rw [if_pos he]
    have hn : n=2*(n/2):=by omega
    conv_lhs=>rw [hn]
    rw [involutionZero_even,←hn]
  · rw [if_neg he]
    have hn : n=2*(n/2)+1:=by omega
    conv_lhs=>rw [hn]
    exact involutionZero_odd _

/-- Along n=2m, the actual asymptotic main expression in the exercise:
sqrt(2) n^(n/2) exp(−n/2). Math Workspace anchor: h-cbc0cbd74508195d -/
def involutionZeroEvenMain (m : ℕ) : ℝ :=
  Real.sqrt 2*(2*(m:ℝ))^m*Real.exp (-(m:ℝ))

/-- Only a formal substitution into the positive-u expression from
Corollary 25.3, not an assertion it remains an asymptotic at u=0. Math Workspace anchor: h-cbc0cbd74508195d -/
def involutionZeroFormalMain (m : ℕ) : ℝ :=
  (1/Real.sqrt 2)*(2*(m:ℝ))^m*Real.exp (-(m:ℝ))

/-- Exact cancellation of the two Stirling scale factors, with the
remaining ratio precisely the genuine Mathlib Stirling sequences. Math Workspace anchor: h-cbc0cbd74508195d -/
theorem involutionZeroEven_stirling_ratio (m : ℕ) (hm : 0<m) :
    involutionZreal (2*m) 0/involutionZeroEvenMain m =
      Stirling.stirlingSeq (2*m)/Stirling.stirlingSeq m := by
  have hmR : 0<(m:ℝ):=by exact_mod_cast hm
  have hroot : Real.sqrt (2*(2*(m:ℝ)))=Real.sqrt 2*Real.sqrt (2*(m:ℝ)) :=
    Real.sqrt_mul (by norm_num) _
  have he : Real.exp (-(m:ℝ))=((Real.exp 1)^m)⁻¹ := by
    rw [Real.exp_neg,←Real.exp_nat_mul,mul_one]
  have hpow : ((2*(m:ℝ))/Real.exp 1)^(2*m) =
      (2:ℝ)^m*((m:ℝ)/Real.exp 1)^m*
        ((2*(m:ℝ))^m*Real.exp (-(m:ℝ))) := by
    rw [show 2*m=m+m by omega,pow_add,he]
    simp only [div_pow,mul_pow]
    ring
  rw [involutionZero_even,involutionZeroEvenMain]
  simp only [Stirling.stirlingSeq,Nat.cast_mul,Nat.cast_ofNat]
  rw [hroot,hpow]
  have h1 : Real.sqrt (2*(m:ℝ))≠0:=by positivity
  have h2 : Real.sqrt (2:ℝ)≠0:=by positivity
  have h3 : ((m:ℝ)/Real.exp 1)^m≠0:=by positivity
  have h4 : (2*(m:ℝ))^m≠0:=by positivity
  have h5 : Real.exp (-(m:ℝ))≠0:=Real.exp_ne_zero _
  have h6 : (m.factorial:ℝ)≠0:=by positivity
  have h7 : (2:ℝ)^m≠0:=by positivity
  field_simp [h1,h2,h3,h4,h5,h6,h7]

/-- Stirling's theorem on both m and 2m, hence the genuine normalized
ratio of the actual even zero-weight total to its main expression
tends to one. Math Workspace anchor: h-cbc0cbd74508195d -/
theorem involutionZeroEven_ratio_limit :
    Tendsto (fun m : ℕ=>involutionZreal (2*m) 0/involutionZeroEvenMain m)
      atTop (𝓝 1) := by
  have hdouble : Tendsto (fun m : ℕ=>2*m) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨b,?_⟩
    intro a ha
    omega
  have hn : Tendsto (fun m : ℕ=>Stirling.stirlingSeq (2*m)) atTop
      (𝓝 (Real.sqrt Real.pi)) := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hdouble
  have hd : Real.sqrt Real.pi≠0:=by positivity
  have h:=hn.div Stirling.tendsto_stirlingSeq_sqrt_pi hd
  rw [div_self hd] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  exact (involutionZeroEven_stirling_ratio m (by omega)).symm

/-- The original even-subsequence asymptotic in equivalence notation. Math Workspace anchor: h-cbc0cbd74508195d -/
theorem involutionZeroEven_asymptotic :
    (fun m : ℕ=>involutionZreal (2*m) 0) ~[atTop] involutionZeroEvenMain :=
  isEquivalent_of_tendsto_one involutionZeroEven_ratio_limit

/-- The formal u=0 substitution differs by precisely a factor two
before taking limits; positive-u assumptions are essential. Math Workspace anchor: h-cbc0cbd74508195d -/
theorem involutionZeroEven_main_twice_formal (m : ℕ) :
    involutionZeroEvenMain m=2*involutionZeroFormalMain m := by
  unfold involutionZeroEvenMain involutionZeroFormalMain
  have hs : Real.sqrt (2:ℝ)≠0:=by positivity
  have hs2 : Real.sqrt (2:ℝ)*Real.sqrt (2:ℝ)=2:=by
    rw [←pow_two,Real.sq_sqrt (by norm_num)]
  have h : Real.sqrt (2:ℝ)=2/Real.sqrt 2:=(eq_div_iff hs).mpr hs2
  calc
    _ = (2/Real.sqrt 2)*(2*(m:ℝ))^m*Real.exp (-(m:ℝ)) := by rw [←h]
    _ = _ := by ring

/-- In the actual even sequence the ratio to the expression obtained by
blindly setting u=0 in the positive-u formula tends to two, not one. Math Workspace anchor: h-cbc0cbd74508195d -/
theorem involutionZeroEven_formal_ratio :
    Tendsto (fun m : ℕ=>involutionZreal (2*m) 0/involutionZeroFormalMain m)
      atTop (𝓝 2) := by
  have h:=(tendsto_const_nhds : Tendsto (fun _ : ℕ=>(2:ℝ)) atTop (𝓝 2)).mul involutionZeroEven_ratio_limit
  change Tendsto (fun m : ℕ=>(2:ℝ)*
    (involutionZreal (2*m) 0/involutionZeroEvenMain m)) atTop (𝓝 (2*1)) at h
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  rw [involutionZeroEven_main_twice_formal]
  have hpos : 0 < involutionZeroFormalMain m := by
    have hmR : 0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
    unfold involutionZeroFormalMain
    positivity
  field_simp [hpos.ne']

end
end MathLibrary.AnalyticCombinatorics
