import MathLibrary.AnalyticCombinatorics.DyckAreaThirdMomentSeries
import MathLibrary.AnalyticCombinatorics.DyckAreaSharpVariance

namespace MathLibrary.AnalyticCombinatorics
open Finset PowerSeries Filter
open scoped BigOperators Topology
noncomputable section
local notation "PS" => PowerSeries ℚ
local notation "z₀" => (PowerSeries.X : PS)
local notation "dX" => PowerSeries.derivative ℚ
local notation "C₀" => binaryTreeOGF
local notation "S" => dyckAreaS
local notation "T" => dyckAreaCentralSeries
local notation "M" => dyckAreaMomentSeries
local notation "Q" => dyckAreaFactorialTwoSeries
local notation "R₀" => dyckAreaFactorialThreeSeries
local notation "V₀" => (5*T^4-12*T^3+6*T^2+4*T-3)
local notation "P₀" => (50*T^4-96*T^3+36*T^2+16*T-6)

/-- Math Workspace anchor: h-c20f1bff69186e1e -/
theorem dyckAreaQ_derivative_exact :
    8*dX Q=T^3*P₀ := by
  have h:=congrArg (fun f:PS=>dX f) dyckAreaQ_closed
  have hnum (k:ℕ):dX (k:PS)=0:=(dX).map_natCast k
  have hz3:dX (3:PS)=0:=hnum 3
  have hz4:dX (4:PS)=0:=hnum 4
  have hz5:dX (5:PS)=0:=hnum 5
  have hz6:dX (6:PS)=0:=hnum 6
  have hz8:dX (8:PS)=0:=hnum 8
  have hz12:dX (12:PS)=0:=hnum 12
  simp only [map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,hz3,hz4,hz5,hz6,hz8,hz12,
    dyckAreaT_derivative_exact,smul_eq_mul,nsmul_eq_mul] at h
  norm_num at h
  linear_combination h

/-- Exact formal decomposition of the actual R₀. In particular its eighth-pole
coefficient is 180/64=45/16; all lower powers are explicit. Math Workspace anchor: h-c20f1bff69186e1e -/
theorem dyckAreaR_closed :
    64*R₀=180*T^8-450*T^7+180*T^6+270*T^5-132*T^4-54*T^3-36*T^2+42*T := by
  have hMC:2*M=T^2-3*T+2*C₀:=by
    rw [dyckAreaCentralSquared]
    exact dyckAreaMomentSeries_closed
  have hQC:8*Q=T*V₀:=by rw [dyckAreaQ_closed]; ring
  have hQp:=dyckAreaQ_derivative_exact
  have hA:z₀*dX C₀=T-C₀:=by unfold dyckAreaCentralSeries; ring
  have hnum (k:ℕ):dX (k:PS)=0:=(dX).map_natCast k
  have hz2:dX (2:PS)=0:=hnum 2
  have hz3:dX (3:PS)=0:=hnum 3
  have hz4:dX (4:PS)=0:=hnum 4
  have hz6:dX (6:PS)=0:=hnum 6
  have hC2:z₀^2*dX (dX C₀)=2*z₀*T^3-2*z₀*dX C₀:=by
    have h:=congrArg (fun f:PS=>dX f) (show T=C₀+z₀*dX C₀ by rfl)
    simp only [map_add,Derivation.leibniz,PowerSeries.derivative_X,dyckAreaT_derivative_exact,smul_eq_mul] at h
    linear_combination (-z₀)*h
  have hM1:2*dX M=4*T^4-6*T^3+2*dX C₀:=by
    have h:=congrArg (fun f:PS=>dX f) hMC
    simp only [map_add,map_sub,pow_two,Derivation.leibniz,hz2,hz3,dyckAreaT_derivative_exact,smul_eq_mul] at h
    linear_combination h
  have hC3:z₀^3*dX (dX (dX C₀))=12*z₀^2*T^5-6*z₀*T^3+6*z₀*dX C₀:=by
    have h:=congrArg (fun f:PS=>dX f) hC2
    simp only [map_sub,Derivation.leibniz,Derivation.leibniz_pow,hz2,
      PowerSeries.derivative_X,dyckAreaT_derivative_exact,smul_eq_mul,nsmul_eq_mul] at h
    norm_num at h
    linear_combination z₀*h-4*hC2
  have h2:(2:PS)≠0:=by
    intro he
    have hc:=congrArg (constantCoeff : PS →+* ℚ) he
    simp only [map_ofNat,map_zero] at hc
    norm_num at hc
  have hM2:dX (dX M)=16*T^6-18*T^5+dX (dX C₀):=by
    have h:=congrArg (fun f:PS=>dX f) hM1
    simp only [map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,hz2,hz4,hz6,
      dyckAreaT_derivative_exact,smul_eq_mul,nsmul_eq_mul] at h
    norm_num at h
    apply mul_left_cancel₀ h2
    linear_combination h
  have hL3:z₀^3*dX (dX (dX C₀))+3*(z₀^2*dX (dX M))=z₀^2*(48*T^6-42*T^5):=by
    linear_combination hC3+3*z₀^2*hM2+3*hC2
  have hL2:z₀^2*dX (dX C₀)+2*(z₀*dX M)=4*z₀*(T^4-T^3):=by
    linear_combination hC2+z₀*hM1
  have hL1:2*(z₀*dX C₀+M)=T^2-T:=by
    linear_combination 2*hA+hMC
  have hXC:2*z₀*C₀=1-S:=by unfold dyckAreaS; ring
  have hST:(1-S)*T=T-1:=by linear_combination -dyckAreaS_mul_central
  have h4:4*z₀*T^2=T^2-1:=by
    calc
      _ = T^2-(S*T)^2:=by rw [show (S*T)^2=S^2*T^2 by ring,dyckAreaS_squared]; ring
      _ = _:=by rw [dyckAreaS_mul_central,one_pow]
  calc
    _ = z₀*T*(C₀*(64*z₀^2*(48*T^6-42*T^5)+24*z₀*(8*dX Q))+
        3*(128*z₀*(T^4-T^3)+4*(8*Q))*(2*M)+12*(2*(z₀*dX C₀+M))*(8*Q)):=by
      rw [dyckAreaR_formula,hL3,hL2]
      ring
    _ = (2*z₀*C₀)*T*(32*z₀^2*(48*T^6-42*T^5)+12*z₀*(T^3*P₀)+384*z₀*(T^4-T^3)+12*(T*V₀))+
        384*z₀^2*T*(T^4-T^3)*(T^2-3*T)+12*z₀*T*(T*V₀)*(2*T^2-4*T):=by
      rw [hQp,hQC,hMC,hL1]
      ring
    _ = (T-1)*(2*(4*z₀*T^2)^2*(48*T^2-42*T)+3*(4*z₀*T^2)*T*P₀+
        96*(4*z₀*T^2)*(T^2-T)+12*T*V₀)+24*(4*z₀*T^2)^2*T*(T-1)*(T-3)+
        3*(4*z₀*T^2)*V₀*(2*T^2-4*T):=by
      rw [hXC,hST]
      ring
    _ = _:=by rw [h4]; ring

/-- Explicit scaled Laurent polynomial in T=S⁻¹ with correct leading coefficient. Math Workspace anchor: h-c20f1bff69186e1e -/
def dyckAreaRScaledPolePolynomial : Polynomial ℚ :=
  Polynomial.C (180:ℚ)*Polynomial.X^8-Polynomial.C (450:ℚ)*Polynomial.X^7+
    Polynomial.C (180:ℚ)*Polynomial.X^6+Polynomial.C (270:ℚ)*Polynomial.X^5-
    Polynomial.C (132:ℚ)*Polynomial.X^4-Polynomial.C (54:ℚ)*Polynomial.X^3-
    Polynomial.C (36:ℚ)*Polynomial.X^2+Polynomial.C (42:ℚ)*Polynomial.X

/-- Math Workspace anchor: h-c20f1bff69186e1e -/
theorem dyckAreaRScaledPolePolynomial_eval :
    dyckAreaRScaledPolePolynomial.eval₂ (PowerSeries.C : ℚ→+*PS) T=64*R₀ := by
  unfold dyckAreaRScaledPolePolynomial
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
    Polynomial.eval₂_X,Polynomial.eval₂_ofNat,map_ofNat]
  exact dyckAreaR_closed.symm

/-- Math Workspace anchor: h-c20f1bff69186e1e -/
theorem dyckAreaR_pole_eight_coefficient :
    dyckAreaRScaledPolePolynomial.coeff 8/64=45/16 := by
  unfold dyckAreaRScaledPolePolynomial
  norm_num [Polynomial.coeff_add,Polynomial.coeff_sub,
    Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X]

/-- Exact remaining powers needed for the genuine R₀ coefficient extraction. Math Workspace anchor: h-c20f1bff69186e1e -/
theorem dyckAreaT_four_coeff (n:ℕ) :
    coeff n (T^4)=((n:ℚ)+1)*4^n := by
  rw [←dyckAreaS_inverse,dyckAreaS_inv_four_coeff]

/-- Math Workspace anchor: h-c20f1bff69186e1e -/
theorem dyckAreaT_six_coeff (n:ℕ) :
    coeff n (T^6)=((n:ℚ)+1)*((n:ℚ)+2)*4^n/2 := by
  have hd:dX (T^4)=8*T^6:=by
    rw [Derivation.leibniz_pow,dyckAreaT_derivative_exact]
    simp only [show (4:ℕ)-1=3 by decide,nsmul_eq_mul,smul_eq_mul]
    ring
  have h:=congrArg (PowerSeries.coeff n) hd
  rw [PowerSeries.coeff_derivative,dyckAreaT_four_coeff,
    ←map_ofNat (PowerSeries.C : ℚ→+*PS) 8,PowerSeries.coeff_C_mul,Nat.cast_succ,pow_succ] at h
  linear_combination (-1/8:ℚ)*h

/-- Math Workspace anchor: h-c20f1bff69186e1e -/
theorem dyckAreaT_eight_coeff (n:ℕ) :
    coeff n (T^8)=((n:ℚ)+1)*((n:ℚ)+2)*((n:ℚ)+3)*4^n/6 := by
  have hd:dX (T^6)=12*T^8:=by
    rw [Derivation.leibniz_pow,dyckAreaT_derivative_exact]
    simp only [show (6:ℕ)-1=5 by decide,nsmul_eq_mul,smul_eq_mul]
    ring
  have h:=congrArg (PowerSeries.coeff n) hd
  rw [PowerSeries.coeff_derivative,dyckAreaT_six_coeff,
    ←map_ofNat (PowerSeries.C : ℚ→+*PS) 12,PowerSeries.coeff_C_mul,Nat.cast_succ,pow_succ] at h
  linear_combination (-1/12:ℚ)*h

/-- Math Workspace anchor: h-c20f1bff69186e1e -/
theorem dyckAreaT_seven_coeff (n:ℕ) :
    coeff n (T^7)=(2*(n:ℚ)+1)*(2*(n:ℚ)+3)*(2*(n:ℚ)+5)*(n.centralBinom:ℚ)/15 := by
  have hd:dX (T^5)=10*T^7:=by
    rw [Derivation.leibniz_pow,dyckAreaT_derivative_exact]
    simp only [show (5:ℕ)-1=4 by decide,nsmul_eq_mul,smul_eq_mul]
    ring
  have h:=congrArg (PowerSeries.coeff n) hd
  rw [PowerSeries.coeff_derivative,dyckAreaT_five_coeff,
    ←map_ofNat (PowerSeries.C : ℚ→+*PS) 10,PowerSeries.coeff_C_mul,Nat.cast_succ] at h
  have hb:=congrArg (fun k:ℕ=>(k:ℚ)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at hb
  linear_combination (-1/10:ℚ)*h+(1/30:ℚ)*(2*(n:ℚ)+3)*(2*(n:ℚ)+5)*hb

/-- True exact coefficient for the finite sample third factorial moment. Math Workspace anchor: h-c20f1bff69186e1e -/
theorem dyckAreaR_count_exact (n:ℕ) :
    64*(dyckAreaFactorialThreeTotal n:ℚ)=
      (30*n^3+270*n^2+468*n+192:ℚ)*4^n-
      (240*n^3+720*n^2+768*n+192:ℚ)*(n.centralBinom:ℚ) := by
  have h:=congrArg (PowerSeries.coeff n) dyckAreaR_closed
  have h2:coeff n (T^2)=(4:ℚ)^n:=by rw [dyckAreaCentralSquared,dyckAreaGeomSeries,PowerSeries.coeff_mk]
  rw [←map_ofNat (PowerSeries.C : ℚ→+*PS) 64,←map_ofNat (PowerSeries.C : ℚ→+*PS) 180,
    ←map_ofNat (PowerSeries.C : ℚ→+*PS) 450,←map_ofNat (PowerSeries.C : ℚ→+*PS) 270,
    ←map_ofNat (PowerSeries.C : ℚ→+*PS) 132,←map_ofNat (PowerSeries.C : ℚ→+*PS) 54,
    ←map_ofNat (PowerSeries.C : ℚ→+*PS) 36,←map_ofNat (PowerSeries.C : ℚ→+*PS) 42] at h
  simp only [map_add,map_sub,PowerSeries.coeff_C_mul,dyckAreaFactorialThreeSeries,PowerSeries.coeff_mk,
    dyckAreaT_eight_coeff,dyckAreaT_seven_coeff,dyckAreaT_six_coeff,dyckAreaT_five_coeff,
    dyckAreaT_four_coeff,dyckAreaT_cube_coeff,h2,dyckAreaCentralSeries_coeff,←Nat.centralBinom_eq_two_mul_choose] at h
  linear_combination h

/-- The central binomial coefficient divided by 4^n tends to zero, with its
actual Catalan normalization rather than an assumed singular transfer. Math Workspace anchor: h-c20f1bff69186e1e -/
theorem dyckAreaCentralBinom_div_four_tendsto :
    Tendsto (fun n:ℕ=>(n.centralBinom:ℝ)/(4:ℝ)^n) atTop (𝓝 0) := by
  have hN:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hS:Tendsto (fun n:ℕ=>(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have h:=((dyckCatalanNorm_tendsto.mul ((tendsto_const_nhds (x:=(1:ℝ))).add hN)).mul hS)
  have hl:Tendsto (fun n:ℕ=>dyckCatalanNorm n*(1+(n:ℝ)⁻¹)*(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=by
    simpa using h
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hs:=Real.sqrt_pos.2 hnR
  have hb:=congrArg (fun k:ℕ=>(k:ℝ)) (succ_mul_catalan_eq_centralBinom n)
  push_cast at hb
  rw [←hb]
  unfold dyckCatalanNorm
  field_simp [hnR.ne',hs.ne']

/-- The exact all-n count implies the leading R₀ coefficient 15/32 on scale 4^n n³. Math Workspace anchor: h-c20f1bff69186e1e -/
theorem dyckAreaR_count_scaled :
    Tendsto (fun n:ℕ=>(dyckAreaFactorialThreeTotal n:ℝ)/((4:ℝ)^n*(n:ℝ)^3)) atTop (𝓝 (15/32:ℝ)) := by
  have hN:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hpoly (a b c d:ℝ):Tendsto (fun n:ℕ=>a+b*(n:ℝ)⁻¹+c*((n:ℝ)⁻¹)^2+d*((n:ℝ)⁻¹)^3) atTop (𝓝 a):=by
    simpa using (((tendsto_const_nhds (x:=a)).add (hN.const_mul b)).add ((hN.pow 2).const_mul c)).add ((hN.pow 3).const_mul d)
  have h:=((hpoly 30 270 468 192).sub ((hpoly 240 720 768 192).mul dyckAreaCentralBinom_div_four_tendsto)).div_const 64
  have hl:Tendsto (fun n:ℕ=>((30+270*(n:ℝ)⁻¹+468*((n:ℝ)⁻¹)^2+192*((n:ℝ)⁻¹)^3)-
        (240+720*(n:ℝ)⁻¹+768*((n:ℝ)⁻¹)^2+192*((n:ℝ)⁻¹)^3)*((n.centralBinom:ℝ)/(4:ℝ)^n))/64)
      atTop (𝓝 (15/32:ℝ)):=by
    norm_num at h ⊢
    exact h
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have he:=congrArg (fun q:ℚ=>(q:ℝ)) (dyckAreaR_count_exact n)
  push_cast at he
  have hcount:(dyckAreaFactorialThreeTotal n:ℝ)=
      ((30*n^3+270*n^2+468*n+192:ℝ)*4^n-
      (240*n^3+720*n^2+768*n+192:ℝ)*(n.centralBinom:ℝ))/64:=by linarith
  rw [hcount]
  field_simp [hnR.ne']

/-- The exact true uniform third factorial moment, with its natural n^(9/2) scale. Math Workspace anchor: h-c20f1bff69186e1e -/
theorem dyckAreaUniformMean_factorial_three (n:ℕ) :
    dyckUniformMean n (fun p=>(dyckPathReducedArea p.val*(dyckPathReducedArea p.val-1)*(dyckPathReducedArea p.val-2):ℕ))=
      (dyckAreaFactorialThreeTotal n:ℚ)/(Fintype.card (DyckAreaSized n):ℚ) := by
  unfold dyckUniformMean dyckAreaFactorialThreeTotal
  push_cast
  rfl

/-- Math Workspace anchor: h-c20f1bff69186e1e -/
theorem dyckAreaThirdFactorialMean_scaled :
    Tendsto (fun n:ℕ=>(dyckUniformMean n (fun p=>(dyckPathReducedArea p.val*(dyckPathReducedArea p.val-1)*(dyckPathReducedArea p.val-2):ℕ)):ℝ)/
      (n:ℝ)^(9/2:ℝ)) atTop (𝓝 (15*Real.sqrt Real.pi/32)) := by
  have h:=dyckAreaR_count_scaled.div dyckCatalanNorm_tendsto (by positivity : (1/Real.sqrt Real.pi:ℝ)≠0)
  have hc:(15/32:ℝ)/(1/Real.sqrt Real.pi)=15*Real.sqrt Real.pi/32:=by field_simp
  rw [hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hs:=Real.sqrt_pos.2 hnR
  have hcat:(0:ℝ)<catalan n:=by exact_mod_cast dyckAreaCatalan_pos n
  change ((dyckAreaFactorialThreeTotal n:ℝ)/((4:ℝ)^n*(n:ℝ)^3))/dyckCatalanNorm n = _
  rw [dyckAreaUniformMean_factorial_three,DyckWord.card_dyckWord_semilength_eq_catalan n]
  push_cast
  unfold dyckCatalanNorm
  have hp:(n:ℝ)^(9/2:ℝ)=(n:ℝ)^4*Real.sqrt (n:ℝ):=by
    have hp4:(n:ℝ)^(4:ℝ)=(n:ℝ)^4:=Real.rpow_natCast (n:ℝ) 4
    rw [show (9/2:ℝ)=4+1/2 by norm_num,Real.rpow_add hnR,hp4,←Real.sqrt_eq_rpow]
  rw [hp]
  field_simp [hnR.ne',hs.ne',hcat.ne']

end
end MathLibrary.AnalyticCombinatorics
