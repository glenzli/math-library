import MathLibrary.AnalyticCombinatorics.DyckAreaSecondMomentSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Central

namespace MathLibrary.AnalyticCombinatorics
open PowerSeries Filter
open scoped BigOperators Topology
noncomputable section
local notation "PS" => PowerSeries ℚ
local notation "dX" => PowerSeries.derivative ℚ
local notation "T" => dyckAreaCentralSeries
local notation "Q" => dyckAreaFactorialTwoSeries

/-- The genuine coefficient of the inverse square-root's third power. Math Workspace anchor: h-bc8da7ef2f82c2c8 -/
theorem dyckAreaT_cube_coeff (n:ℕ) :
    coeff n (T^3)=(2*(n:ℚ)+1)*(n.centralBinom:ℚ) := by
  have h:=congrArg (PowerSeries.coeff n) dyckAreaT_derivative_exact
  rw [PowerSeries.coeff_derivative,dyckAreaCentralSeries_coeff,
    ←map_ofNat (PowerSeries.C : ℚ→+*PS) 2,PowerSeries.coeff_C_mul] at h
  have hb:=congrArg (fun m:ℕ=>(m:ℚ)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at hb
  rw [←Nat.centralBinom_eq_two_mul_choose] at h
  linear_combination (-1/2:ℚ)*h+(1/2:ℚ)*hb

/-- The genuine coefficient of the inverse square-root's fifth power. Math Workspace anchor: h-bc8da7ef2f82c2c8 -/
theorem dyckAreaT_five_coeff (n:ℕ) :
    coeff n (T^5)=(2*(n:ℚ)+1)*(2*(n:ℚ)+3)*(n.centralBinom:ℚ)/3 := by
  have hD:dX (T^3)=6*T^5:=by
    rw [Derivation.leibniz_pow,dyckAreaT_derivative_exact]
    simp only [show (3:ℕ)-1=2 by decide,nsmul_eq_mul,smul_eq_mul]
    ring
  have h:=congrArg (PowerSeries.coeff n) hD
  rw [PowerSeries.coeff_derivative,dyckAreaT_cube_coeff,
    ←map_ofNat (PowerSeries.C : ℚ→+*PS) 6,PowerSeries.coeff_C_mul,Nat.cast_succ] at h
  have hb:=congrArg (fun m:ℕ=>(m:ℚ)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at hb
  linear_combination (-1/6:ℚ)*h+(1/6:ℚ)*(2*(n:ℚ)+3)*hb

/-- Exact all-n second falling-factorial count from the actual verified partial fractions. Math Workspace anchor: h-bc8da7ef2f82c2c8 -/
theorem dyckAreaFactorialTwoTotal_exact (n:ℕ) :
    (dyckAreaFactorialTwoTotal n:ℚ)=
      ((5/6:ℚ)*n^2+(19/6:ℚ)*n+1)*(n.centralBinom:ℚ)-((3/2:ℚ)*n+1)*4^n := by
  have h:=congrArg (PowerSeries.coeff n) dyckAreaQ_closed
  have h4:coeff n (T^4)=((n:ℚ)+1)*4^n:=by
    rw [←dyckAreaS_inverse,dyckAreaS_inv_four_coeff]
  have h2:coeff n (T^2)=(4:ℚ)^n:=by rw [dyckAreaCentralSquared,dyckAreaGeomSeries,PowerSeries.coeff_mk]
  rw [←map_ofNat (PowerSeries.C : ℚ→+*PS) 8,←map_ofNat (PowerSeries.C : ℚ→+*PS) 5,
    ←map_ofNat (PowerSeries.C : ℚ→+*PS) 12,←map_ofNat (PowerSeries.C : ℚ→+*PS) 6,
    ←map_ofNat (PowerSeries.C : ℚ→+*PS) 4,←map_ofNat (PowerSeries.C : ℚ→+*PS) 3] at h
  simp only [map_add,map_sub,PowerSeries.coeff_C_mul,dyckAreaFactorialTwoSeries,PowerSeries.coeff_mk,
    dyckAreaT_five_coeff,h4,dyckAreaT_cube_coeff,h2,dyckAreaCentralSeries_coeff,
    ←Nat.centralBinom_eq_two_mul_choose] at h
  linear_combination (1/8:ℚ)*h

/-- Actual finite uniform factorial second moment expressed in the exact mean. Math Workspace anchor: h-bc8da7ef2f82c2c8 -/
theorem dyckAreaFactorialTwoMean_exact (n:ℕ) :
    dyckUniformMean n (fun p=>(dyckPathReducedArea p.val*(dyckPathReducedArea p.val-1):ℕ))=
      (5/6:ℚ)*n^3+n^2+(2/3:ℚ)*n-((3/2:ℚ)*n+1)*dyckAreaMean n := by
  rw [dyckUniformMean_factorial_two,DyckWord.card_dyckWord_semilength_eq_catalan n,
    dyckAreaFactorialTwoTotal_exact,dyckAreaMean_exact]
  have hc:(catalan n:ℚ)≠0:=by exact_mod_cast (dyckAreaCatalan_pos n).ne'
  have hb:=congrArg (fun k:ℕ=>(k:ℚ)) (succ_mul_catalan_eq_centralBinom n)
  push_cast at hb
  rw [←hb]
  field_simp [hc]
  ring

/-- Exact ordinary square mean, with B(B−1) converted using B² and A=2B+n. Math Workspace anchor: h-bc8da7ef2f82c2c8 -/
theorem dyckAreaSquareMean_exact (n:ℕ) :
    dyckUniformMean n (fun p=>(dyckPathArea p.val:ℚ)^2)=
      (10/3:ℚ)*n^3+3*n^2+(2/3:ℚ)*n-(4*(n:ℚ)+2)*dyckAreaMean n := by
  have hc:(catalan n:ℚ)≠0:=by exact_mod_cast (dyckAreaCatalan_pos n).ne'
  have hF:=dyckAreaFactorialTwoMean_exact n
  rw [dyckUniformMean_factorial_two,DyckWord.card_dyckWord_semilength_eq_catalan n] at hF
  have hM : 2*(dyckAreaReducedTotal n:ℚ)/(catalan n:ℚ)=dyckAreaMean n-(n:ℚ):=by
    unfold dyckAreaMean
    rw [dyckAreaTotal_normalization,DyckWord.card_dyckWord_semilength_eq_catalan n]
    push_cast
    field_simp [hc]
    ring
  calc
    _ = 4*((dyckAreaFactorialTwoTotal n:ℚ)/(catalan n:ℚ))+
        2*((n:ℚ)+1)*(2*(dyckAreaReducedTotal n:ℚ)/(catalan n:ℚ))+(n:ℚ)^2 := by
      rw [dyckUniformMean_area_square,dyckAreaSquareTotal_eq,dyckAreaReducedSquareTotal_eq,
        DyckWord.card_dyckWord_semilength_eq_catalan n]
      push_cast
      field_simp [hc]
      ring
    _ = _ := by rw [hF,hM]; ring

/-- Actual ordinary area square mean as a real number, with the exact finite expression. Math Workspace anchor: h-bc8da7ef2f82c2c8 -/
theorem dyckAreaSquareMean_exact_real (n:ℕ) :
    (dyckUniformMean n (fun p=>(dyckPathArea p.val:ℚ)^2):ℝ)=
      (10/3:ℝ)*n^3+3*n^2+(2/3:ℝ)*n-(4*(n:ℝ)+2)*(dyckAreaMean n:ℝ) := by
  have h:=congrArg (fun q:ℚ=>(q:ℝ)) (dyckAreaSquareMean_exact n)
  push_cast at h
  exact h

/-- Math Workspace anchor: h-bc8da7ef2f82c2c8 -/
theorem dyckAreaFactorialTwoMean_exact_real (n:ℕ) :
    (dyckUniformMean n (fun p=>(dyckPathReducedArea p.val*(dyckPathReducedArea p.val-1):ℕ)):ℝ)=
      (5/6:ℝ)*n^3+n^2+(2/3:ℝ)*n-((3/2:ℝ)*n+1)*(dyckAreaMean n:ℝ) := by
  have h:=congrArg (fun q:ℚ=>(q:ℝ)) (dyckAreaFactorialTwoMean_exact n)
  push_cast at h
  simpa only [Nat.cast_mul] using h

/-- A small real normalization lemma, applicable to the actual exact moment expressions. Math Workspace anchor: h-bc8da7ef2f82c2c8 -/
theorem dyckArea_moment_polynomial_scaled (a b c d e:ℝ) :
    Tendsto (fun n:ℕ=>(a*(n:ℝ)^3+b*(n:ℝ)^2+c*(n:ℝ)-(d*(n:ℝ)+e)*(dyckAreaMean n:ℝ))/(n:ℝ)^3)
      atTop (𝓝 a) := by
  have hN : Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hS : Tendsto (fun n:ℕ=>(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hB:=hN.const_mul b
  have hC:=(hN.pow 2).const_mul c
  have hD:=(tendsto_const_nhds (x:=d)).add (hN.const_mul e)
  have hE:=(hD.mul hS).mul dyckAreaMean_scaled_tendsto
  have hl:=(((tendsto_const_nhds (x:=a)).add hB).add hC).sub hE
  have hlim:Tendsto (fun n:ℕ=>a+b*(n:ℝ)⁻¹+c*((n:ℝ)⁻¹)^2-
      (d+e*(n:ℝ)⁻¹)*(Real.sqrt (n:ℝ))⁻¹*((dyckAreaMean n:ℝ)/((n:ℝ)*Real.sqrt (n:ℝ))))
      atTop (𝓝 a):=by simpa using hl
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hs:=Real.sqrt_pos.2 hnR
  have hsquare : (Real.sqrt (n:ℝ))^2=(n:ℝ):=Real.sq_sqrt hnR.le
  have he : (d+e*(n:ℝ)⁻¹)*(Real.sqrt (n:ℝ))⁻¹*((dyckAreaMean n:ℝ)/((n:ℝ)*Real.sqrt (n:ℝ)))=
      (d*(n:ℝ)+e)*(dyckAreaMean n:ℝ)/(n:ℝ)^3:=by
    calc
      _ = (d*(n:ℝ)+e)*(dyckAreaMean n:ℝ)/((n:ℝ)^2*(Real.sqrt (n:ℝ))^2) := by
        field_simp [hnR.ne',hs.ne']
      _ = _:=by rw [hsquare]; ring
  rw [he]
  field_simp [hnR.ne']

/-- Actual factorial moment constant, derived using the tighter exact finite identity. Math Workspace anchor: h-bc8da7ef2f82c2c8 -/
theorem dyckAreaFactorialTwoMean_scaled :
    Tendsto (fun n:ℕ=>(dyckUniformMean n (fun p=>(dyckPathReducedArea p.val*(dyckPathReducedArea p.val-1):ℕ)):ℝ)/(n:ℝ)^3)
      atTop (𝓝 (5/6:ℝ)) := by
  apply (dyckArea_moment_polynomial_scaled (5/6) 1 (2/3) (3/2) 1).congr
  intro n
  rw [dyckAreaFactorialTwoMean_exact_real]
  ring

/-- The true generating coefficient's leading equivalence, from the actual mean
and the exact Catalan normalization, not just a formal singularity calculation. Math Workspace anchor: h-bc8da7ef2f82c2c8 -/
theorem dyckAreaQ_coeff_scaled :
    Tendsto (fun n:ℕ=>(dyckAreaFactorialTwoTotal n:ℝ)/dyckAreaCoeffLeadingScale n)
      atTop (𝓝 (5/(6*Real.sqrt Real.pi))) := by
  have h:=dyckAreaFactorialTwoMean_scaled.mul dyckCatalanNorm_tendsto
  have hc:(5/6:ℝ)*(1/Real.sqrt Real.pi)=5/(6*Real.sqrt Real.pi):=by
    field_simp
  rw [hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hs:=Real.sqrt_pos.2 hnR
  have hcat:(0:ℝ)<catalan n:=by exact_mod_cast dyckAreaCatalan_pos n
  rw [dyckUniformMean_factorial_two,DyckWord.card_dyckWord_semilength_eq_catalan n]
  push_cast
  unfold dyckCatalanNorm dyckAreaCoeffLeadingScale
  have hsq : ((n:ℝ)*Real.sqrt (n:ℝ))^2=(n:ℝ)^3 := by
    rw [mul_pow,Real.sq_sqrt hnR.le]; ring
  calc
    _ = (dyckAreaFactorialTwoTotal n:ℝ)*((n:ℝ)*Real.sqrt (n:ℝ))/((4:ℝ)^n*(n:ℝ)^3):=by
      field_simp [hcat.ne',hnR.ne']
    _ = _ := by rw [←hsq]; field_simp [hnR.ne',hs.ne']

/-- First limit of the original Theorem 29.1: actual finite uniform area square mean. Math Workspace anchor: h-bc8da7ef2f82c2c8 -/
theorem dyckAreaSquareMean_scaled :
    Tendsto (fun n:ℕ=>(dyckUniformMean n (fun p=>(dyckPathArea p.val:ℚ)^2):ℝ)/(n:ℝ)^3)
      atTop (𝓝 (10/3:ℝ)) := by
  apply (dyckArea_moment_polynomial_scaled (10/3) 3 (2/3) 4 2).congr
  intro n
  rw [dyckAreaSquareMean_exact_real]

/-- Second limit of Theorem 29.1: genuine centered variance, not an assumed formula. Math Workspace anchor: h-bc8da7ef2f82c2c8 -/
theorem dyckAreaVariance_scaled :
    Tendsto (fun n:ℕ=>(dyckUniformVariance n (fun p=>(dyckPathArea p.val:ℚ)):ℝ)/(n:ℝ)^3)
      atTop (𝓝 (10/3-Real.pi)) := by
  have h:=dyckAreaSquareMean_scaled.sub (dyckAreaMean_scaled_tendsto.pow 2)
  rw [Real.sq_sqrt Real.pi_nonneg] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hs:=Real.sqrt_pos.2 hnR
  rw [dyckUniformVariance_eq,dyckUniformMean_area]
  push_cast
  have hsq : ((n:ℝ)*Real.sqrt (n:ℝ))^2=(n:ℝ)^3 := by
    rw [mul_pow,Real.sq_sqrt hnR.le]; ring
  rw [div_pow,hsq,sub_div]

/-- In particular the variance constant is genuinely positive. Math Workspace anchor: h-bc8da7ef2f82c2c8 -/
theorem dyckAreaVariance_constant_pos : 0<(10/3:ℝ)-Real.pi := by
  linarith [Real.pi_lt_d2]

end
end MathLibrary.AnalyticCombinatorics
