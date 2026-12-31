import MathLibrary.AnalyticCombinatorics.DyckAreaThreeMeanExercise
import MathLibrary.AnalyticCombinatorics.LagrangeApplications
import MathLibrary.AnalyticCombinatorics.DyckHeightScalingCore
import Mathlib.RingTheory.PowerSeries.Derivative

namespace MathLibrary.AnalyticCombinatorics
open Finset PowerSeries Filter
open scoped BigOperators Topology
noncomputable section
local notation "PS" => PowerSeries ℚ
local notation "x" => (PowerSeries.X : PS)
local notation "dX" => PowerSeries.derivative ℚ
local notation "C₀" => binaryTreeOGF

/-- The actual first moment recurrence, obtained by formally differentiating
our true finite area polynomial recurrence, not assumed as a sequence relation. Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaReducedTotal_succ (n:ℕ) :
    dyckAreaReducedTotal (n+1)=∑ k∈range (n+1),
      (k*catalan k*catalan (n-k)+dyckAreaReducedTotal k*catalan (n-k)+
        catalan k*dyckAreaReducedTotal (n-k)) := by
  have hw:=dyckAreaWeight_succ (Polynomial.X : Polynomial ℕ) n
  change dyckAreaPolynomial (n+1)=∑ k∈range (n+1),Polynomial.X^k*dyckAreaPolynomial k*dyckAreaPolynomial (n-k) at hw
  rw [←dyckAreaReducedTotal_derivative,hw,map_sum,Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Polynomial.derivative_mul,Polynomial.derivative_X_pow,Polynomial.eval_mul,Polynomial.eval_add,
    dyckAreaPolynomial_eval,dyckAreaReducedTotal_derivative,dyckAreaWeight_at_one]
  ring

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaReducedTotal_zero : dyckAreaReducedTotal 0=0 := by
  rw [←dyckAreaReducedTotal_derivative,dyckAreaPolynomial,dyckAreaWeight_zero]
  simp

/-- Genuine ordinary generating series of uniform-model numerator totals. Math Workspace anchor: h-62a10bc5582ddb2a -/
def dyckAreaMomentSeries : PS := PowerSeries.mk (fun n=>(dyckAreaReducedTotal n:ℚ))

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
def dyckAreaS : PS := 1-2*x*C₀

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
def dyckAreaCentralSeries : PS := C₀+x*dX C₀

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
def dyckAreaGeomSeries : PS := PowerSeries.mk (fun n=>(4:ℚ)^n)

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaCatalanCoeff (n:ℕ) : coeff n C₀=(catalan n:ℚ) := by
  rw [binaryTreeOGF,PowerSeries.coeff_map,catalanSeries_coeff]
  rfl

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaCatalanDerivativeShift_coeff (n:ℕ) :
    coeff n (x*dX C₀)=(n:ℚ)*(catalan n:ℚ) := by
  cases n with
  | zero=>simp
  | succ n=>rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,dyckAreaCatalanCoeff,Nat.cast_succ]; ring

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaCentralSeries_coeff (n:ℕ) :
    coeff n dyckAreaCentralSeries=((2*n).choose n:ℚ) := by
  rw [dyckAreaCentralSeries,map_add,dyckAreaCatalanCoeff,dyckAreaCatalanDerivativeShift_coeff]
  have h:=congrArg (fun t:ℕ=>(t:ℚ)) (succ_mul_catalan_eq_centralBinom n)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.centralBinom] at h
  linarith

/-- The true M equation of (28.5), obtained coefficientwise using the actual moment recurrence. Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaMomentSeries_equation : dyckAreaMomentSeries=
    x*((x*dX C₀)*C₀+dyckAreaMomentSeries*C₀+C₀*dyckAreaMomentSeries) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero=>
    rw [dyckAreaMomentSeries,PowerSeries.coeff_mk,dyckAreaReducedTotal_zero,Nat.cast_zero,PowerSeries.coeff_zero_X_mul]
  | succ n=>
    rw [PowerSeries.coeff_succ_X_mul,map_add,map_add]
    have hconv : coeff n ((x*dX C₀)*C₀)=
        ∑ k∈range (n+1),((k:ℚ)*(catalan k:ℚ)*(catalan (n-k):ℚ)) := by
      rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [dyckAreaCatalanDerivativeShift_coeff,dyckAreaCatalanCoeff]
    rw [hconv]
    simp only [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,dyckAreaCatalanCoeff]
    unfold dyckAreaMomentSeries
    simp only [PowerSeries.coeff_mk,dyckAreaReducedTotal_succ,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Finset.sum_add_distrib]

/-- Differentiate the actual Catalan equation. Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaS_derivative : dyckAreaS*dX C₀=C₀^2 := by
  have hh:=congrArg (fun f:PS=>dX f) binaryTreeOGF_equation
  simp only [map_add,Derivation.map_one_eq_zero,zero_add,Derivation.leibniz,
    Derivation.leibniz_pow,PowerSeries.derivative_X,smul_eq_mul] at hh
  unfold dyckAreaS
  linear_combination hh

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaS_mul_central : dyckAreaS*dyckAreaCentralSeries=1 := by
  calc
    _ = dyckAreaS*C₀+x*(dyckAreaS*dX C₀) := by unfold dyckAreaCentralSeries; ring
    _ = C₀-x*C₀^2 := by rw [dyckAreaS_derivative]; unfold dyckAreaS; ring
    _ = _ := by linear_combination binaryTreeOGF_equation

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaS_squared : dyckAreaS^2=1-4*x := by
  unfold dyckAreaS
  linear_combination (-4*x)*binaryTreeOGF_equation

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaGeomSeries_eq : (1-4*x)*dyckAreaGeomSeries=1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul,one_mul,map_sub,mul_assoc,←map_ofNat (PowerSeries.C : ℚ→+*PS) 4,PowerSeries.coeff_C_mul]
  cases n with
  | zero=>simp [dyckAreaGeomSeries]
  | succ n=>
    rw [PowerSeries.coeff_succ_X_mul,dyckAreaGeomSeries,PowerSeries.coeff_mk,PowerSeries.coeff_mk,pow_succ,PowerSeries.coeff_one,if_neg (by omega)]
    ring

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaCentralSquared : dyckAreaCentralSeries^2=dyckAreaGeomSeries := by
  have hg : dyckAreaS^2*dyckAreaGeomSeries=1:=by rw [dyckAreaS_squared,dyckAreaGeomSeries_eq]
  calc
    _ = dyckAreaCentralSeries^2*(dyckAreaS^2*dyckAreaGeomSeries):=by rw [hg,mul_one]
    _ = (dyckAreaS*dyckAreaCentralSeries)^2*dyckAreaGeomSeries:=by ring
    _ = _:=by rw [dyckAreaS_mul_central,one_pow,one_mul]

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaS_mul_geom : dyckAreaS*dyckAreaGeomSeries=dyckAreaCentralSeries := by
  rw [←dyckAreaCentralSquared,pow_two,←mul_assoc,dyckAreaS_mul_central,one_mul]

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaS_mul_catalan : dyckAreaS*C₀=2-C₀ := by
  unfold dyckAreaS
  linear_combination 2*binaryTreeOGF_equation

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaS_mul_moment : dyckAreaS*dyckAreaMomentSeries=x^2*C₀*dX C₀ := by
  unfold dyckAreaS
  linear_combination dyckAreaMomentSeries_equation

/-- Exact finite coefficient-generating identity equivalent to the partial
fraction form (28.5), with its square-root branch s=1−2zC and true invertibility. Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaMomentSeries_closed : 2*dyckAreaMomentSeries=
    dyckAreaGeomSeries-3*dyckAreaCentralSeries+2*C₀ := by
  have hL : dyckAreaS*(2*dyckAreaMomentSeries)=dyckAreaCentralSeries+1-2*C₀:=by
    calc
      _ = 2*(dyckAreaS*dyckAreaMomentSeries):=by ring
      _ = 2*(x^2*C₀*dX C₀):=by rw [dyckAreaS_mul_moment]
      _ = (dyckAreaCentralSeries-C₀)*(1-dyckAreaS):=by unfold dyckAreaCentralSeries dyckAreaS; ring
      _ = dyckAreaCentralSeries-C₀-(dyckAreaS*dyckAreaCentralSeries-dyckAreaS*C₀):=by ring
      _ = _:=by rw [dyckAreaS_mul_central,dyckAreaS_mul_catalan]; ring
  have hR : dyckAreaS*(dyckAreaGeomSeries-3*dyckAreaCentralSeries+2*C₀)=
      dyckAreaCentralSeries+1-2*C₀:=by
    calc
      _ = dyckAreaS*dyckAreaGeomSeries-3*(dyckAreaS*dyckAreaCentralSeries)+2*(dyckAreaS*C₀):=by ring
      _ = _:=by rw [dyckAreaS_mul_geom,dyckAreaS_mul_central,dyckAreaS_mul_catalan]; ring
  have hDS : dyckAreaCentralSeries*dyckAreaS=1:=by rw [mul_comm,dyckAreaS_mul_central]
  calc
    _ = (dyckAreaCentralSeries*dyckAreaS)*(2*dyckAreaMomentSeries):=by rw [hDS,one_mul]
    _ = dyckAreaCentralSeries*(dyckAreaS*(2*dyckAreaMomentSeries)):=by ring
    _ = dyckAreaCentralSeries*(dyckAreaS*(dyckAreaGeomSeries-3*dyckAreaCentralSeries+2*C₀)):=
      congrArg (fun z:PS=>dyckAreaCentralSeries*z) (hL.trans hR.symm)
    _ = (dyckAreaCentralSeries*dyckAreaS)*(dyckAreaGeomSeries-3*dyckAreaCentralSeries+2*C₀):=by ring
    _ = _:=by rw [hDS,one_mul]

/-- First exact formula in (28.6), all natural semilengths including zero. Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaReducedTotal_exact (n:ℕ) :
    (dyckAreaReducedTotal n:ℚ)=(1/2:ℚ)*4^n-(3/2:ℚ)*((2*n).choose n:ℚ)+(catalan n:ℚ) := by
  have h:=congrArg (PowerSeries.coeff n) dyckAreaMomentSeries_closed
  rw [←map_ofNat (PowerSeries.C : ℚ→+*PS) 2,←map_ofNat (PowerSeries.C : ℚ→+*PS) 3] at h
  simp only [map_add,map_sub,PowerSeries.coeff_C_mul,dyckAreaCatalanCoeff,dyckAreaCentralSeries_coeff,
    dyckAreaMomentSeries,dyckAreaGeomSeries,PowerSeries.coeff_mk] at h
  linarith

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaCatalan_pos (n:ℕ) : 0<catalan n := by
  rw [←DyckWord.card_dyckWord_semilength_eq_catalan n]
  exact Fintype.card_pos_iff.mpr ⟨⟨capOneDyckWord n,capOneDyckWord_length n⟩⟩

/-- Second exact formula in (28.6) for the actual uniform finite mean. Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaMean_exact (n:ℕ) : dyckAreaMean n=(4^n:ℚ)/(catalan n:ℚ)-2*n-1 := by
  have hc : (catalan n:ℚ)≠0 := by exact_mod_cast (dyckAreaCatalan_pos n).ne'
  have hB:=dyckAreaReducedTotal_exact n
  have hbin:=congrArg (fun t:ℕ=>(t:ℚ)) (succ_mul_catalan_eq_centralBinom n)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.centralBinom] at hbin
  unfold dyckAreaMean
  rw [dyckAreaTotal_normalization,DyckWord.card_dyckWord_semilength_eq_catalan n]
  push_cast
  field_simp [hc]
  linarith

/-- Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaMean_exact_real (n:ℕ) : (dyckAreaMean n:ℝ)=
    (4^n:ℝ)/(catalan n:ℝ)-2*(n:ℝ)-1 := by
  have h:=congrArg (fun t:ℚ=>(t:ℝ)) (dyckAreaMean_exact n)
  push_cast at h
  exact h

/-- The original actual mean asymptotic, in normalized limit form.
The normalization n√n equals n^(3/2) for n≥0. Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaMean_scaled_tendsto :
    Tendsto (fun n:ℕ=>(dyckAreaMean n:ℝ)/((n:ℝ)*Real.sqrt (n:ℝ))) atTop (𝓝 (Real.sqrt Real.pi)) := by
  have hmain := dyckCatalanNorm_tendsto.inv₀ (by positivity : (1/Real.sqrt Real.pi)≠0)
  have hN : Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hS : Tendsto (fun n:ℕ=>(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hlim := hmain.sub ((hS.const_mul (2:ℝ)).add (hN.mul hS))
  have hlim' : Tendsto (fun n:ℕ=>(dyckCatalanNorm n)⁻¹-
      (2*(Real.sqrt (n:ℝ))⁻¹+(n:ℝ)⁻¹*(Real.sqrt (n:ℝ))⁻¹)) atTop (𝓝 (Real.sqrt Real.pi)):=by
    simpa using hlim
  refine hlim'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hc:(0:ℝ)<catalan n:=by exact_mod_cast dyckAreaCatalan_pos n
  have hs:=Real.sqrt_pos.2 hnR
  rw [dyckAreaMean_exact_real]
  unfold dyckCatalanNorm
  field_simp [hnR.ne',hc.ne',hs.ne']
  ring

/-- Ratio formulation of the stated equivalent EA ~ √π n^(3/2). Math Workspace anchor: h-62a10bc5582ddb2a -/
theorem dyckAreaMean_asymptotic :
    Tendsto (fun n:ℕ=>(dyckAreaMean n:ℝ)/(Real.sqrt Real.pi*(n:ℝ)^(3/2:ℝ))) atTop (𝓝 1) := by
  have hs : Real.sqrt Real.pi≠0:=by positivity
  have h := dyckAreaMean_scaled_tendsto.div_const (Real.sqrt Real.pi)
  rw [div_self hs] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0:ℝ)<n:=by exact_mod_cast hn
  have hp : (n:ℝ)^(3/2:ℝ)=(n:ℝ)*Real.sqrt (n:ℝ):=by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hnR,Real.rpow_one,←Real.sqrt_eq_rpow]
  rw [hp,div_div,mul_comm ((n:ℝ)*Real.sqrt (n:ℝ)) (Real.sqrt Real.pi)]

end
end MathLibrary.AnalyticCombinatorics
