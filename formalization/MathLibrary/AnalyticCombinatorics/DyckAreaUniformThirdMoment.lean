import MathLibrary.AnalyticCombinatorics.DyckAreaThirdMomentAsymptoticExercise
import Mathlib.Topology.Order.LiminfLimsup

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter
open scoped BigOperators Topology
noncomputable section

/-- The actual finite uniform ordinary cube, not the third falling factorial. Math Workspace anchor: h-ae867db12caeba04 -/
def dyckAreaCubeMean (n:ℕ) : ℚ :=
  dyckUniformMean n (fun p=>(dyckPathArea p.val:ℚ)^3)

/-- Math Workspace anchor: h-ae867db12caeba04 -/
def dyckAreaThirdFallingMean (n:ℕ) : ℚ :=
  dyckUniformMean n (fun p=>(dyckPathReducedArea p.val*(dyckPathReducedArea p.val-1)*(dyckPathReducedArea p.val-2):ℕ))

/-- Math Workspace anchor: h-ae867db12caeba04 -/
def dyckAreaSecondFallingMean (n:ℕ) : ℚ :=
  dyckUniformMean n (fun p=>(dyckPathReducedArea p.val*(dyckPathReducedArea p.val-1):ℕ))

/-- Exact conversion at every path, including B=0,1,2: the full ordinary cube
uses both lower factorial moments and the n terms from A=2B+n. Math Workspace anchor: h-ae867db12caeba04 -/
theorem dyckArea_cube_conversion (n:ℕ) (p:DyckAreaSized n) :
    (dyckPathArea p.val:ℚ)^3 =
      8*(dyckPathReducedArea p.val*(dyckPathReducedArea p.val-1)*(dyckPathReducedArea p.val-2):ℕ)+
      (24+12*(n:ℚ))*(dyckPathReducedArea p.val*(dyckPathReducedArea p.val-1):ℕ)+
      (8+12*(n:ℚ)+6*(n:ℚ)^2)*(dyckPathReducedArea p.val:ℚ)+(n:ℚ)^3 := by
  let b:=dyckPathReducedArea p.val
  have ha:(dyckPathArea p.val:ℚ)=2*(b:ℚ)+(n:ℚ):=by
    have h:=dyckPathArea_exactNormalization p.val
    rw [p.prop] at h
    exact_mod_cast (show dyckPathArea p.val=2*b+n by simpa [b,add_comm] using h)
  rw [ha]
  change (2*(b:ℚ)+(n:ℚ))^3=8*(b*(b-1)*(b-2):ℕ)+(24+12*(n:ℚ))*(b*(b-1):ℕ)+
    (8+12*(n:ℚ)+6*(n:ℚ)^2)*(b:ℚ)+(n:ℚ)^3
  by_cases h0:b=0
  · simp [h0]
  · by_cases h1:b=1
    · simp [h1]; ring
    · have hb1:1≤b:=by omega
      have hb2:2≤b:=by omega
      push_cast
      rw [Nat.cast_sub hb1,Nat.cast_sub hb2]
      ring

/-- The actual first reduced-area mean in terms of the true area mean. Math Workspace anchor: h-ae867db12caeba04 -/
theorem dyckArea_reduced_mean_conversion (n:ℕ) :
    2*dyckUniformMean n (fun p=>(dyckPathReducedArea p.val:ℚ))=dyckAreaMean n-(n:ℚ) := by
  unfold dyckAreaMean
  rw [dyckAreaTotal_normalization]
  have hc:(Fintype.card (DyckAreaSized n):ℚ)≠0:=by
    rw [DyckWord.card_dyckWord_semilength_eq_catalan n]
    exact_mod_cast (dyckAreaCatalan_pos n).ne'
  rw [dyckUniformMean_reduced]
  push_cast
  field_simp [hc]
  ring

/-- Actual exact ordinary cube moment expressed in true lower factorial moments. Math Workspace anchor: h-ae867db12caeba04 -/
theorem dyckAreaCubeMean_exact (n:ℕ) :
    dyckAreaCubeMean n=8*dyckAreaThirdFallingMean n+(24+12*(n:ℚ))*dyckAreaSecondFallingMean n+
      (4+6*(n:ℚ)+3*(n:ℚ)^2)*dyckAreaMean n-(2*(n:ℚ)^3+6*(n:ℚ)^2+4*(n:ℚ)) := by
  classical
  have hb:=dyckArea_reduced_mean_conversion n
  have hc:(Fintype.card (DyckAreaSized n):ℚ)≠0:=by
    rw [DyckWord.card_dyckWord_semilength_eq_catalan n]
    exact_mod_cast (dyckAreaCatalan_pos n).ne'
  have he:dyckAreaCubeMean n=8*dyckAreaThirdFallingMean n+
        (24+12*(n:ℚ))*dyckAreaSecondFallingMean n+
        (8+12*(n:ℚ)+6*(n:ℚ)^2)*dyckUniformMean n (fun p=>(dyckPathReducedArea p.val:ℚ))+(n:ℚ)^3:=by
    unfold dyckAreaCubeMean dyckAreaThirdFallingMean dyckAreaSecondFallingMean dyckUniformMean
    simp_rw [dyckArea_cube_conversion n]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp [hc]
  linear_combination he+(4+6*(n:ℚ)+3*(n:ℚ)^2)*hb

/-- Math Workspace anchor: h-ae867db12caeba04 -/
theorem dyckAreaCubeMean_exact_real (n:ℕ) :
    (dyckAreaCubeMean n:ℝ)=8*(dyckAreaThirdFallingMean n:ℝ)+(24+12*(n:ℝ))*(dyckAreaSecondFallingMean n:ℝ)+
      (4+6*(n:ℝ)+3*(n:ℝ)^2)*(dyckAreaMean n:ℝ)-(2*(n:ℝ)^3+6*(n:ℝ)^2+4*(n:ℝ)) := by
  have h:=congrArg (fun q:ℚ=>(q:ℝ)) (dyckAreaCubeMean_exact n)
  push_cast at h
  exact h

/-- Actual normalized nonnegative area variable X_n=A/n^(3/2). Math Workspace anchor: h-ae867db12caeba04 -/
def dyckAreaScaledVariable (n:ℕ) (p:DyckAreaSized n) : ℝ :=
  (dyckPathArea p.val:ℝ)/(n:ℝ)^(3/2:ℝ)

/-- Literal real average of the actual scaled variable cubed. Math Workspace anchor: h-ae867db12caeba04 -/
def dyckAreaScaledCubeMean (n:ℕ) : ℝ :=
  (∑ p:DyckAreaSized n,(dyckAreaScaledVariable n p)^3)/(Fintype.card (DyckAreaSized n):ℝ)

/-- Math Workspace anchor: h-ae867db12caeba04 -/
theorem dyckAreaScaledVariable_nonneg (n:ℕ) (p:DyckAreaSized n) :
    0≤dyckAreaScaledVariable n p:=by unfold dyckAreaScaledVariable; positivity

/-- Math Workspace anchor: h-ae867db12caeba04 -/
theorem dyckAreaScaledCubeMean_eq (n:ℕ) (hn:0<n) :
    dyckAreaScaledCubeMean n=(dyckAreaCubeMean n:ℝ)/(n:ℝ)^(9/2:ℝ) := by
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hr:((n:ℝ)^(3/2:ℝ))^3=(n:ℝ)^(9/2:ℝ):=by
    rw [←Real.rpow_natCast,←Real.rpow_mul hnR.le]
    norm_num
  unfold dyckAreaScaledCubeMean dyckAreaScaledVariable dyckAreaCubeMean dyckUniformMean
  push_cast
  simp_rw [div_pow,hr,←Finset.sum_div]
  ring

/-- Stronger than (29.7): actual scaled ordinary third moment converges
to 15√π/4. The falling-factorial to ordinary moment conversion is explicit. Math Workspace anchor: h-ae867db12caeba04 -/
theorem dyckAreaScaledCubeMean_tendsto :
    Tendsto dyckAreaScaledCubeMean atTop (𝓝 (15*Real.sqrt Real.pi/4)) := by
  have hN:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hS:Tendsto (fun n:ℕ=>(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hpoly (a b c:ℝ):Tendsto (fun n:ℕ=>a+b*(n:ℝ)⁻¹+c*((n:ℝ)⁻¹)^2) atTop (𝓝 a):=by
    simpa using ((tendsto_const_nhds (x:=a)).add (hN.const_mul b)).add ((hN.pow 2).const_mul c)
  have hF3:Tendsto (fun n:ℕ=> (dyckAreaThirdFallingMean n:ℝ)/(n:ℝ)^(9/2:ℝ)) atTop
      (𝓝 (15*Real.sqrt Real.pi/32)):=dyckAreaThirdFactorialMean_scaled
  have hF2:Tendsto (fun n:ℕ=>(dyckAreaSecondFallingMean n:ℝ)/(n:ℝ)^3) atTop
      (𝓝 (5/6:ℝ)):=dyckAreaFactorialTwoMean_scaled
  have h2:=((hpoly 12 24 0).mul hS).mul hF2
  have hM:=((hpoly 3 6 4).mul hN).mul dyckAreaMean_scaled_tendsto
  have hL:=((hpoly 2 6 4).mul hN).mul hS
  have h:=(((hF3.const_mul 8).add h2).add hM).sub hL
  have ht:Tendsto (fun n:ℕ=>8*((dyckAreaThirdFallingMean n:ℝ)/(n:ℝ)^(9/2:ℝ))+
      ((12+24*(n:ℝ)⁻¹)*(Real.sqrt (n:ℝ))⁻¹)*((dyckAreaSecondFallingMean n:ℝ)/(n:ℝ)^3)+
      ((3+6*(n:ℝ)⁻¹+4*((n:ℝ)⁻¹)^2)*(n:ℝ)⁻¹)*((dyckAreaMean n:ℝ)/((n:ℝ)*Real.sqrt (n:ℝ)))-
      ((2+6*(n:ℝ)⁻¹+4*((n:ℝ)⁻¹)^2)*(n:ℝ)⁻¹)*(Real.sqrt (n:ℝ))⁻¹)
    atTop (𝓝 (15*Real.sqrt Real.pi/4)):=by
    have hlim:8*(15*Real.sqrt Real.pi/32)=15*Real.sqrt Real.pi/4:=by ring
    simpa only [mul_zero,zero_mul,add_zero,sub_zero,hlim] using h
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hs:=Real.sqrt_pos.2 hnR
  have hp:(n:ℝ)^(9/2:ℝ)=(n:ℝ)^4*Real.sqrt (n:ℝ):=by
    have hp4:(n:ℝ)^(4:ℝ)=(n:ℝ)^4:=Real.rpow_natCast (n:ℝ) 4
    rw [show (9/2:ℝ)=4+1/2 by norm_num,Real.rpow_add hnR,hp4,←Real.sqrt_eq_rpow]
  rw [dyckAreaScaledCubeMean_eq n hn,dyckAreaCubeMean_exact_real,hp]
  field_simp [hnR.ne',hs.ne']
  ring

/-- Formula (29.7), genuine uniform boundedness over all positive semilengths. Math Workspace anchor: h-ae867db12caeba04 -/
theorem dyckAreaScaledCubeMean_uniform_bound :
    ∃ K:ℝ,0≤K ∧ ∀ n:ℕ,0<n→dyckAreaScaledCubeMean n≤K := by
  obtain ⟨B,hB⟩:=dyckAreaScaledCubeMean_tendsto.bddAbove_range
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro n hn
  exact (hB ⟨n,rfl⟩).trans (le_max_left _ _)

/-- Literal truncated square expectation of the actual scaled finite areas. Math Workspace anchor: h-ae867db12caeba04 -/
def dyckAreaScaledSquareTail (n:ℕ) (t:ℝ) : ℝ :=
  (∑ p:DyckAreaSized n,if t<dyckAreaScaledVariable n p then (dyckAreaScaledVariable n p)^2 else 0)/
    (Fintype.card (DyckAreaSized n):ℝ)

/-- Math Workspace anchor: h-ae867db12caeba04 -/
theorem dyckAreaScaledSquareTail_le (n:ℕ) (t:ℝ) (ht:0<t) :
    dyckAreaScaledSquareTail n t≤dyckAreaScaledCubeMean n/t := by
  unfold dyckAreaScaledSquareTail dyckAreaScaledCubeMean
  have hc:(0:ℝ)<Fintype.card (DyckAreaSized n):=by
    rw [DyckWord.card_dyckWord_semilength_eq_catalan n]
    exact_mod_cast dyckAreaCatalan_pos n
  calc
    _ ≤ (∑ p:DyckAreaSized n,(dyckAreaScaledVariable n p)^3/t)/(Fintype.card (DyckAreaSized n):ℝ):=by
      apply div_le_div_of_nonneg_right _ hc.le
      apply Finset.sum_le_sum
      intro p _
      have hp:=dyckAreaScaledVariable_nonneg n p
      by_cases h:t<dyckAreaScaledVariable n p
      · rw [if_pos h]
        apply (le_div_iff₀ ht).2
        calc
          _≤(dyckAreaScaledVariable n p)^2*dyckAreaScaledVariable n p:=
            mul_le_mul_of_nonneg_left h.le (sq_nonneg _)
          _=_:=by ring
      · rw [if_neg h]
        positivity
    _ = _:=by rw [←Finset.sum_div]; ring

/-- Actual finite uniformly integrable squares, in the concrete tail-expectation
sense used in the chapter, with a single threshold for every n>0. Math Workspace anchor: h-ae867db12caeba04 -/
theorem dyckAreaScaledSquareTail_uniform :
    ∀ ε:ℝ,0<ε→∃ t:ℝ,0<t ∧ ∀ n:ℕ,0<n→dyckAreaScaledSquareTail n t<ε := by
  obtain ⟨K,hK,h⟩:=dyckAreaScaledCubeMean_uniform_bound
  intro ε hε
  let t:ℝ:=(K+1)/ε
  have ht:0<t:=by unfold t; positivity
  refine ⟨t,ht,?_⟩
  intro n hn
  calc
    _≤dyckAreaScaledCubeMean n/t:=dyckAreaScaledSquareTail_le n t ht
    _≤K/t:=div_le_div_of_nonneg_right (h n hn) ht.le
    _<ε:=by apply (div_lt_iff₀ ht).2; unfold t; field_simp [hε.ne']; linarith

end
end MathLibrary.AnalyticCombinatorics
