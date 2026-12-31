import MathLibrary.AnalyticCombinatorics.MotzkinOrdinaryNumbersExercise
import MathLibrary.AnalyticCombinatorics.ThreeHalvesModel
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

namespace MathLibrary.AnalyticCombinatorics
open Filter Finset PowerSeries Set
open scoped Topology BigOperators Asymptotics
noncomputable section
local notation "PS" => PowerSeries ℝ
local notation "X₀" => (PowerSeries.X : PS)

/-- Actual OGF of the finite ordinary Motzkin counts. Math Workspace anchor: h-50280d06b6010d7c -/
def motzkinOrdinarySeries : PS :=
  motzkinSeries (fun _=>(1:ℝ)) (fun _=>1) 0

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinOrdinarySeries_coeff (n:ℕ) :
    coeff n motzkinOrdinarySeries=(motzkinNumber n:ℝ) := by
  rw [motzkinOrdinarySeries,motzkinSeries_coeff,motzkinUniformMoment_formula,motzkinNumber_formula]
  simp [Nat.cast_sum,Nat.cast_mul]

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinOrdinarySeries_quadratic :
    motzkinOrdinarySeries=1+X₀*motzkinOrdinarySeries+X₀^2*motzkinOrdinarySeries^2 := by
  have h:=motzkinUniformSeries_quadratic (1:ℝ) 1
  simpa [motzkinOrdinarySeries] using h

/-- True half-binomial coefficients for (1-z)^(1/2) and (1+z)^(1/2). Math Workspace anchor: h-50280d06b6010d7c -/
def motzkinHalfMinus (n:ℕ) : ℝ := realPowerCoeff (1/2) n
/-- Math Workspace anchor: h-50280d06b6010d7c -/
def motzkinHalfPlus (n:ℕ) : ℝ := Ring.choose (1/2:ℝ) n

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinHalfMinus_zero : motzkinHalfMinus 0=1 := by
  simp [motzkinHalfMinus,realPowerCoeff]

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinHalfPlus_sign (n:ℕ) :
    motzkinHalfPlus n=(-1:ℝ)^n*motzkinHalfMinus n := by
  unfold motzkinHalfPlus motzkinHalfMinus
  rw [realPowerCoeff_signed_choose,←mul_assoc,←mul_pow]
  norm_num

/-- Formal expansion at the branch with constant term one of sqrt(1-sX). Math Workspace anchor: h-50280d06b6010d7c -/
def motzkinHalfSeries (s:ℝ) : PS :=
  PowerSeries.mk (fun n=>(-s)^n*Ring.choose (1/2:ℝ) n)

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinHalfSeries_coeff (s:ℝ) (n:ℕ) :
    coeff n (motzkinHalfSeries s)=s^n*motzkinHalfMinus n := by
  rw [motzkinHalfSeries,PowerSeries.coeff_mk,motzkinHalfMinus,realPowerCoeff_signed_choose,
    ←mul_assoc,←mul_pow]
  ring

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinHalfSeries_constant (s:ℝ) :
    constantCoeff (motzkinHalfSeries s)=1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,motzkinHalfSeries_coeff,motzkinHalfMinus_zero]
  simp

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinHalfSeries_sq (s:ℝ) : motzkinHalfSeries s^2=1-C s*X₀ := by
  apply PowerSeries.ext
  intro n
  rw [pow_two,PowerSeries.coeff_mul]
  have hsum : (∑ ij∈antidiagonal n,coeff ij.1 (motzkinHalfSeries s)*
      coeff ij.2 (motzkinHalfSeries s))=(-s)^n*Ring.choose (1:ℝ) n := by
    rw [show (1:ℝ)=1/2+1/2 by norm_num,
      Ring.add_choose_eq n (Commute.all _ _),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    have h:=Finset.mem_antidiagonal.mp hij
    simp only [motzkinHalfSeries,PowerSeries.coeff_mk]
    rw [←h,pow_add]
    ring
  have hchoose:Ring.choose (1:ℝ) n=((1:ℕ).choose n:ℝ):=by simpa using Ring.choose_natCast (R:=ℝ) 1 n
  rw [hsum,hchoose]
  simp only [map_sub,PowerSeries.coeff_one,PowerSeries.coeff_C_mul,PowerSeries.coeff_X]
  rcases n with _ | n
  · norm_num
  rcases n with _ | n
  · norm_num
  · have h:(1:ℕ).choose (n+1+1)=0:=Nat.choose_eq_zero_of_lt (by omega)
    simp [h]

/-- These same formal coefficients genuinely sum to the analytic square root
near zero. This identifies the branch in the original generating function. Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinHalfSeries_hasSum (s t:ℝ) (ht:|s*t|<1) :
    HasSum (fun n:ℕ=>coeff n (motzkinHalfSeries s)*t^n) (Real.sqrt (1-s*t)) := by
  have hz:(-s*t)∈Metric.eball (0:ℝ) 1:=by
    rw [←ENNReal.ofReal_one,Metric.eball_ofReal,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,
      neg_mul,abs_neg]
    exact ht
  have h:HasFPowerSeriesOnBall (fun x:ℝ=>(1+x)^(1/2:ℝ))
      (binomialSeries ℝ (1/2:ℝ)) 0 1:=Real.one_add_rpow_hasFPowerSeriesOnBall_zero
  have hs:HasSum (fun n:ℕ=>Ring.choose (1/2:ℝ) n*(-s*t)^n)
      (Real.sqrt (1-s*t)):=by
    simpa only [binomialSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add,
      neg_mul,zero_sub,←sub_eq_add_neg,←Real.sqrt_eq_rpow] using h.hasSum hz
  apply hs.congr_fun
  intro n
  simp only [motzkinHalfSeries,PowerSeries.coeff_mk,mul_pow]
  ring

/-- Actual product of the two analytic/formal square-root factors. Math Workspace anchor: h-50280d06b6010d7c -/
def motzkinRadical : PS := motzkinHalfSeries 3*motzkinHalfSeries (-1)

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinRadical_constant : constantCoeff motzkinRadical=1 := by
  simp [motzkinRadical,motzkinHalfSeries_constant]

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinRadical_sq :
    motzkinRadical^2=(1-C (3:ℝ)*X₀)*(1+X₀) := by
  rw [motzkinRadical,mul_pow,motzkinHalfSeries_sq,motzkinHalfSeries_sq]
  simp

/-- Exact (30.4) formal quotient, expressed after multiplication by 2X²
to avoid division by a nonunit at the origin. The radical has constant one. Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinOrdinarySeries_radical :
    C (2:ℝ)*(X₀^2*motzkinOrdinarySeries)=1-X₀-motzkinRadical := by
  let D:PS:=1-X₀-C (2:ℝ)*(X₀^2*motzkinOrdinarySeries)
  have hD0:constantCoeff D=1:=by simp [D]
  have hD:D^2=(1-C (3:ℝ)*X₀)*(1+X₀):=by
    unfold D
    have h:=motzkinOrdinarySeries_quadratic
    simp only [map_ofNat] at *
    linear_combination -(4*X₀^2)*h
  have hprod:(D-motzkinRadical)*(D+motzkinRadical)=0:=by
    calc
      _ = D^2-motzkinRadical^2:=by ring
      _ = _:=by rw [hD,motzkinRadical_sq,sub_self]
  have hEq:D=motzkinRadical:=by
    rcases mul_eq_zero.mp hprod with h|h
    · exact sub_eq_zero.mp h
    · have h0:=congrArg constantCoeff h
      simp [hD0,motzkinRadical_constant] at h0
  change 1-X₀-C (2:ℝ)*(X₀^2*motzkinOrdinarySeries)=motzkinRadical at hEq
  linear_combination -hEq

/-- Exact unscaled convolution using the second, analytic factor. Math Workspace anchor: h-50280d06b6010d7c -/
def motzkinRadicalConv (L:ℕ) : ℝ :=
  ∑ j∈range (L+1),motzkinHalfPlus j/(3:ℝ)^j*motzkinHalfMinus (L-j)

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinRadical_coeff (L:ℕ) :
    coeff L motzkinRadical=(3:ℝ)^L*motzkinRadicalConv L := by
  rw [motzkinRadical,mul_comm,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold motzkinRadicalConv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj':j≤L:=by have h:=Finset.mem_range.mp hj; omega
  rw [motzkinHalfSeries_coeff,motzkinHalfSeries_coeff,motzkinHalfPlus_sign]
  have hp:(3:ℝ)^L=(3:ℝ)^j*(3:ℝ)^(L-j):=by rw [←pow_add,Nat.add_sub_of_le hj']
  rw [hp]
  field_simp

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinOrdinaryNumber_coeff_exact (n:ℕ) :
    (motzkinNumber n:ℝ)=-(1/2:ℝ)*(3:ℝ)^(n+2)*motzkinRadicalConv (n+2) := by
  have h:=congrArg (coeff (n+2)) motzkinOrdinarySeries_radical
  simp only [map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul,
    motzkinOrdinarySeries_coeff,PowerSeries.coeff_one,PowerSeries.coeff_X] at h
  rw [if_neg (by omega : n+2≠0),if_neg (by omega : n+2≠1),zero_sub,neg_zero,
    motzkinRadical_coeff] at h
  linarith

/-- Evaluation of the analytic second factor at the actual point 1/3. Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinHalfPlus_at_third :
    HasSum (fun j:ℕ=>motzkinHalfPlus j/(3:ℝ)^j) (2/Real.sqrt 3) := by
  have hz:(1/3:ℝ)∈Metric.eball 0 1:=by
    rw [←ENNReal.ofReal_one,Metric.eball_ofReal,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    norm_num
  have hs:HasSum (fun j:ℕ=>motzkinHalfPlus j*(1/3:ℝ)^j) ((1+(1/3:ℝ))^(1/2:ℝ)):=by
    have h:HasFPowerSeriesOnBall (fun x:ℝ=>(1+x)^(1/2:ℝ))
      (binomialSeries ℝ (1/2:ℝ)) 0 1:=Real.one_add_rpow_hasFPowerSeriesOnBall_zero
    simpa only [binomialSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add,
      motzkinHalfPlus] using h.hasSum hz
  have he:((1+(1/3:ℝ))^(1/2:ℝ))=2/Real.sqrt 3:=by
    rw [←Real.sqrt_eq_rpow,show (1:ℝ)+1/3=4/3 by ring,Real.sqrt_div (by norm_num)]
    norm_num
  simpa only [div_pow,one_pow,mul_one_div,he] using hs

/-- Equivalent half-coefficient normalization n*sqrt(n). Math Workspace anchor: h-50280d06b6010d7c -/
def motzkinNScale (n:ℕ) : ℝ := (n:ℝ)*Real.sqrt (n:ℝ)

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinNScale_pos (n:ℕ) (hn:0<n) : 0<motzkinNScale n:=by
  unfold motzkinNScale
  positivity

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinNScale_eq (n:ℕ) (hn:0<n) :
    motzkinNScale n=(n:ℝ)^(3/2:ℝ) := by
  have hp:(0:ℝ)<n:=by exact_mod_cast hn
  rw [motzkinNScale,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hp,
    Real.rpow_one,←Real.sqrt_eq_rpow]

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinHalfMinus_scaled :
    Tendsto (fun n:ℕ=>motzkinNScale n*motzkinHalfMinus n) atTop
      (𝓝 (-1/(2*Real.sqrt Real.pi))) := by
  have h:=realPowerCoeff_scaled_limit (1/2) half_noninteger
  rw [gamma_negative_half,show (1/2:ℝ)+1=3/2 by norm_num] at h
  rw [show 1/(-2*Real.sqrt Real.pi)=(-1)/(2*Real.sqrt Real.pi) by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [motzkinNScale_eq n hn,motzkinHalfMinus]

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinHalf_coeff_bound :
    ∃ B:ℝ,1≤B ∧ (∀ n:ℕ,|motzkinNScale n*motzkinHalfMinus n|≤B) ∧
      (∀ n:ℕ,|motzkinHalfMinus n|≤B) ∧ (∀ n:ℕ,|motzkinHalfPlus n|≤B) := by
  obtain ⟨C,hC⟩:=(Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp
    (Metric.isBounded_range_of_tendsto _ motzkinHalfMinus_scaled)
  let B:=max 1 C
  have hB:1≤B:=le_max_left _ _
  have hscaled (n:ℕ):|motzkinNScale n*motzkinHalfMinus n|≤B:=by
    have hh:=hC (mem_range_self n)
    have hu:|motzkinNScale n*motzkinHalfMinus n|≤C:=by
      simpa [Metric.mem_closedBall,Real.dist_eq] using hh
    exact hu.trans (le_max_right _ _)
  have hplain (n:ℕ):|motzkinHalfMinus n|≤B:=by
    cases n with
    | zero=>simp [motzkinHalfMinus_zero,hB]
    | succ n=>
      have hn:(1:ℝ)≤(n+1:ℕ):=by exact_mod_cast (show 1≤n+1 by omega)
      have hs:1≤Real.sqrt ((n+1:ℕ):ℝ):=by
        have hh:=Real.sqrt_le_sqrt hn
        rw [Real.sqrt_one] at hh
        exact hh
      have hscale:1≤motzkinNScale (n+1):=by unfold motzkinNScale; nlinarith
      have hb:=hscaled (n+1)
      rw [abs_mul,abs_of_nonneg (by linarith : 0≤motzkinNScale (n+1))] at hb
      exact (show |motzkinHalfMinus (n+1)|≤motzkinNScale (n+1)*|motzkinHalfMinus (n+1)| by
        simpa using mul_le_mul_of_nonneg_right hscale (abs_nonneg _)).trans hb
  refine ⟨B,hB,hscaled,hplain,?_⟩
  intro n
  rw [motzkinHalfPlus_sign,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact hplain n

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinNScale_ratio_back (j:ℕ) :
    Tendsto (fun n:ℕ=>motzkinNScale n/motzkinNScale (n-j)) atTop (𝓝 1) := by
  have hc:=(tendsto_natCast_div_add_atTop (j:ℝ)).comp (tendsto_sub_atTop_nat j)
  have hbase:Tendsto (fun n:ℕ=>((n-j:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1):=by
    refine hc.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    have he:((n-j:ℕ):ℝ)+(j:ℝ)=(n:ℝ):=by exact_mod_cast Nat.sub_add_cancel hn
    change ((n-j:ℕ):ℝ)/(((n-j:ℕ):ℝ)+(j:ℝ))=((n-j:ℕ):ℝ)/(n:ℝ)
    rw [he]
  have hr:Tendsto (fun n:ℕ=>(n:ℝ)/((n-j:ℕ):ℝ)) atTop (𝓝 1):=by
    simpa [inv_div] using hbase.inv₀ (one_ne_zero : (1:ℝ)≠0)
  have hs:=(Real.continuous_sqrt.continuousAt.tendsto).comp hr
  refine (show Tendsto (fun n:ℕ=>((n:ℝ)/((n-j:ℕ):ℝ))*
      Real.sqrt ((n:ℝ)/((n-j:ℕ):ℝ))) atTop (𝓝 1) by simpa using hr.mul hs).congr' ?_
  filter_upwards [eventually_gt_atTop j] with n hn
  unfold motzkinNScale
  rw [Real.sqrt_div (by positivity),div_mul_div_comm]

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinHalfMinus_shift_scaled (j:ℕ) :
    Tendsto (fun n:ℕ=>motzkinNScale n*motzkinHalfMinus (n-j)) atTop
      (𝓝 (-1/(2*Real.sqrt Real.pi))) := by
  have h1:=motzkinNScale_ratio_back j
  have h2:=motzkinHalfMinus_scaled.comp (tendsto_sub_atTop_nat j)
  refine (show Tendsto (fun n:ℕ=>motzkinNScale n/motzkinNScale (n-j)*
      (motzkinNScale (n-j)*motzkinHalfMinus (n-j))) atTop _ by simpa using h1.mul h2).congr' ?_
  filter_upwards [eventually_gt_atTop j] with n hn
  have hn':motzkinNScale (n-j)≠0:=(motzkinNScale_pos _ (by omega)).ne'
  field_simp

/-- Uniform domination of the entire convolution: since n=k+j, k≥1
implies n≤(j+1)k, all shifted factors are bounded by C(1+j)^2. Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinHalfShift_bound {B:ℝ} (hB:1≤B)
    (hscaled:∀ n:ℕ,|motzkinNScale n*motzkinHalfMinus n|≤B)
    (n j:ℕ) (hj:j≤n) :
    |motzkinNScale n*motzkinHalfMinus (n-j)|≤B*((j:ℝ)+1)^2 := by
  let k:=n-j
  have he:n=k+j:=by dsimp [k]; omega
  have hjR:(0:ℝ)≤j:=by positivity
  have hsJ:Real.sqrt ((j:ℝ)+1)≤(j:ℝ)+1:=by
    apply (Real.sqrt_le_iff).2
    constructor <;> nlinarith
  by_cases hk:k=0
  · have hn:n=j:=by omega
    change |motzkinNScale n*motzkinHalfMinus k|≤_
    rw [hk,hn,motzkinHalfMinus_zero,mul_one,abs_of_nonneg (by
      unfold motzkinNScale; positivity)]
    have hs:Real.sqrt (j:ℝ)≤(j:ℝ)+1:=(Real.sqrt_le_sqrt (by linarith : (j:ℝ)≤(j:ℝ)+1)).trans hsJ
    unfold motzkinNScale
    have hle:((j:ℝ)*Real.sqrt (j:ℝ))≤((j:ℝ)+1)^2:=by
      exact (mul_le_mul (by linarith : (j:ℝ)≤j+1) hs (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
    exact hle.trans (by nlinarith)
  · have hkR:(1:ℝ)≤k:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have hnk:(n:ℝ)=(k:ℝ)+(j:ℝ):=by exact_mod_cast he
    have hmul:(n:ℝ)≤((j:ℝ)+1)*(k:ℝ):=by
      nlinarith [mul_nonneg hjR (sub_nonneg.mpr hkR)]
    have hsq:Real.sqrt (n:ℝ)≤((j:ℝ)+1)*Real.sqrt (k:ℝ):=by
      have h:=Real.sqrt_le_sqrt hmul
      rw [Real.sqrt_mul (by positivity : (0:ℝ)≤(j:ℝ)+1)] at h
      exact h.trans (mul_le_mul_of_nonneg_right hsJ (Real.sqrt_nonneg _))
    have hs:motzkinNScale n≤((j:ℝ)+1)^2*motzkinNScale k:=by
      unfold motzkinNScale
      exact (mul_le_mul hmul hsq (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
    change |motzkinNScale n*motzkinHalfMinus k|≤_
    rw [abs_mul,abs_of_nonneg (by unfold motzkinNScale; positivity)]
    calc
      _ ≤ ((j:ℝ)+1)^2*motzkinNScale k*|motzkinHalfMinus k|:=
        mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ = ((j:ℝ)+1)^2*|motzkinNScale k*motzkinHalfMinus k|:=by
        have hs0:0≤motzkinNScale k:=by unfold motzkinNScale; positivity
        rw [abs_mul,abs_of_nonneg hs0]
        ring
      _ ≤ _:=by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hscaled k) (by positivity)

/-- Math Workspace anchor: h-50280d06b6010d7c -/
def motzkinScaledConvTerm (n j:ℕ) : ℝ :=
  if j≤n then motzkinHalfPlus j/(3:ℝ)^j*
    (motzkinNScale n*motzkinHalfMinus (n-j)) else 0

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinScaledConvTerm_limit (j:ℕ) :
    Tendsto (fun n:ℕ=>motzkinScaledConvTerm n j) atTop
      (𝓝 ((motzkinHalfPlus j/(3:ℝ)^j)*(-1/(2*Real.sqrt Real.pi)))) := by
  refine ((motzkinHalfMinus_shift_scaled j).const_mul (motzkinHalfPlus j/(3:ℝ)^j)).congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  simp [motzkinScaledConvTerm,hn]

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinPolyGeom_summable :
    Summable (fun j:ℕ=>((j:ℝ)+1)^2*(1/3:ℝ)^j) := by
  have hr:‖(1/3:ℝ)‖<1:=by norm_num
  have h2:=summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h1:=summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0:=summable_pow_mul_geometric_of_norm_lt_one 0 hr
  refine ((h2.add (h1.mul_left (2:ℝ))).add h0).congr ?_
  intro j
  ring

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinScaledConv_limit :
    Tendsto (fun n:ℕ=>motzkinNScale n*motzkinRadicalConv n) atTop
      (𝓝 ((2/Real.sqrt 3)*(-1/(2*Real.sqrt Real.pi)))) := by
  obtain ⟨B,hB,hscaled,_,hplus⟩:=motzkinHalf_coeff_bound
  have hd:Summable (fun j:ℕ=>B^2*(((j:ℝ)+1)^2*(1/3:ℝ)^j)):=
    motzkinPolyGeom_summable.mul_left _
  have hbound:∀ᶠ n:ℕ in atTop,∀ j:ℕ,‖motzkinScaledConvTerm n j‖≤
      B^2*(((j:ℝ)+1)^2*(1/3:ℝ)^j):=by
    filter_upwards [] with n
    intro j
    by_cases hn:j≤n
    · rw [motzkinScaledConvTerm,if_pos hn,Real.norm_eq_abs,abs_mul,abs_div,
        abs_pow,show |(3:ℝ)|=3 by norm_num]
      have h1:=mul_le_mul_of_nonneg_right (hplus j) (by positivity : 0≤(1/(3:ℝ)^j))
      have h2:=motzkinHalfShift_bound hB hscaled n j hn
      calc
        _ = (|motzkinHalfPlus j| * (1/(3:ℝ)^j)) * |motzkinNScale n*motzkinHalfMinus (n-j)|:=by ring
        _ ≤ (B*(1/(3:ℝ)^j))*(B*((j:ℝ)+1)^2):=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = _:=by rw [div_pow,one_pow]; ring
    · simp [motzkinScaledConvTerm,hn]
      positivity
  have h:=tendsto_tsum_of_dominated_convergence hd motzkinScaledConvTerm_limit hbound
  rw [tsum_mul_right,motzkinHalfPlus_at_third.tsum_eq] at h
  refine h.congr' ?_
  filter_upwards [] with n
  rw [tsum_eq_sum (s:=range (n+1)) (by
    intro j hj
    have hne:¬j≤n:=by simpa [Finset.mem_range,Nat.lt_succ_iff] using hj
    simp [motzkinScaledConvTerm,hne])]
  unfold motzkinRadicalConv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hn:j≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [motzkinScaledConvTerm,if_pos hn]
  ring

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinNScale_ratio_forward :
    Tendsto (fun n:ℕ=>motzkinNScale n/motzkinNScale (n+2)) atTop (𝓝 1) := by
  have hr:=tendsto_natCast_div_add_atTop (2:ℝ)
  have hs:=(Real.continuous_sqrt.continuousAt.tendsto).comp hr
  refine (show Tendsto (fun n:ℕ=>(n:ℝ)/((n:ℝ)+2)*
      Real.sqrt ((n:ℝ)/((n:ℝ)+2))) atTop (𝓝 1) by simpa using hr.mul hs).congr' ?_
  filter_upwards [] with n
  unfold motzkinNScale
  push_cast
  rw [Real.sqrt_div (by positivity),div_mul_div_comm]

/-- Full constant in (30.4) for the actual finite ordinary Motzkin count. Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinNumber_scaled_limit :
    Tendsto (fun n:ℕ=>motzkinNScale n*((motzkinNumber n:ℝ)/(3:ℝ)^n)) atTop
      (𝓝 (3*Real.sqrt 3/(2*Real.sqrt Real.pi))) := by
  have hc:=motzkinScaledConv_limit.comp (tendsto_add_atTop_nat 2)
  have hr:=motzkinNScale_ratio_forward
  have h: Tendsto (fun n:ℕ=>-(9/2:ℝ)*(motzkinNScale n/motzkinNScale (n+2))*
      (motzkinNScale (n+2)*motzkinRadicalConv (n+2))) atTop
      (𝓝 (-(9/2:ℝ)*1*((2/Real.sqrt 3)*(-1/(2*Real.sqrt Real.pi))))) :=
    (hr.const_mul _).mul hc
  have he:-(9/2:ℝ)*1*((2/Real.sqrt 3)*(-1/(2*Real.sqrt Real.pi)))=
      3*Real.sqrt 3/(2*Real.sqrt Real.pi):=by
    have hs:Real.sqrt 3≠0:=(Real.sqrt_pos.2 (by norm_num)).ne'
    have hp:Real.sqrt Real.pi≠0:=(Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp [hs,hp]
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [] with n
  have hne:motzkinNScale (n+2)≠0:=(motzkinNScale_pos _ (by omega)).ne'
  rw [motzkinOrdinaryNumber_coeff_exact,pow_add]
  field_simp [hne]
  ring

/-- Math Workspace anchor: h-50280d06b6010d7c -/
theorem motzkinNumber_asymptotic :
    (fun n:ℕ=>(motzkinNumber n:ℝ)) ~[atTop]
      (fun n:ℕ=>(3*Real.sqrt 3/(2*Real.sqrt Real.pi))*(3:ℝ)^n*(n:ℝ)^(-3/2:ℝ)) := by
  let K:ℝ:=3*Real.sqrt 3/(2*Real.sqrt Real.pi)
  have hK:0<K:=by dsimp [K]; positivity
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · refine (show Tendsto (fun n:ℕ=>(motzkinNScale n*((motzkinNumber n:ℝ)/(3:ℝ)^n))/K)
      atTop (𝓝 1) by simpa [K,hK.ne'] using motzkinNumber_scaled_limit.div_const K).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR:(0:ℝ)<n:=by exact_mod_cast hn
    change _=(motzkinNumber n:ℝ)/(K*(3:ℝ)^n*(n:ℝ)^(-3/2:ℝ))
    rw [motzkinNScale_eq n hn,show (-3/2:ℝ)=-(3/2:ℝ) by ring,Real.rpow_neg hnR.le]
    field_simp [hK.ne',Real.rpow_ne_zero _ hnR.ne']
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR:(0:ℝ)<n:=by exact_mod_cast hn
    positivity

end
end MathLibrary.AnalyticCombinatorics
