import MathLibrary.AnalyticCombinatorics.DyckAreaExactMean
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.RingTheory.PowerSeries.Inverse

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter PowerSeries Asymptotics
open scoped BigOperators Topology
noncomputable section
local notation "PS" => PowerSeries ℚ
local notation "x" => (PowerSeries.X : PS)
local notation "S" => dyckAreaS
local notation "C₀" => binaryTreeOGF

/-- The actual square-root branch has unit constant coefficient. Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaS_constant : constantCoeff S=1 := by
  unfold dyckAreaS
  simp

/-- Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaS_inverse : S⁻¹=dyckAreaCentralSeries := by
  symm
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by rw [dyckAreaS_constant]; norm_num)).2
  rw [mul_comm,dyckAreaS_mul_central]

/-- Exact formal coefficient of s⁻⁴, via the actual geometric-series square. Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaS_inv_four_coeff (n:ℕ) :
    coeff n ((S⁻¹)^4)=((n:ℚ)+1)*4^n := by
  rw [dyckAreaS_inverse,show (4:ℕ)=2*2 by decide,pow_mul,dyckAreaCentralSquared,pow_two,
    PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold dyckAreaGeomSeries
  simp only [PowerSeries.coeff_mk]
  calc
    _ = ∑ _k∈range (n+1),(4:ℚ)^n:=by
      apply Finset.sum_congr rfl
      intro k hk
      rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
    _ = _:=by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

/-- Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaOnePlusS_inverse : (1+S)⁻¹=PowerSeries.C (1/2:ℚ)*C₀ := by
  have hc : constantCoeff (1+S)≠0:=by rw [map_add,map_one,dyckAreaS_constant]; norm_num
  have hs : (1+S)*C₀=2:=by rw [add_mul,one_mul,dyckAreaS_mul_catalan]; ring
  symm
  apply (PowerSeries.eq_inv_iff_mul_eq_one hc).2
  calc
    _ = PowerSeries.C (1/2:ℚ)*((1+S)*C₀):=by ring
    _ = _:=by rw [hs,←map_ofNat (PowerSeries.C : ℚ →+* PS) 2,←map_mul,
      show (1/2:ℚ)*2=1 by norm_num,map_one]

/-- Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaCatalanSquare_coeff (n:ℕ) : coeff n (C₀^2)=(catalan (n+1):ℚ) := by
  have h:=congrArg (coeff (n+1)) binaryTreeOGF_equation
  rw [map_add,PowerSeries.coeff_one,if_neg (by omega),zero_add,PowerSeries.coeff_succ_X_mul,dyckAreaCatalanCoeff] at h
  exact h.symm

/-- Exact formal coefficient of (1+s)⁻². Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaOnePlusS_inv_two_coeff (n:ℕ) :
    coeff n (((1+S)⁻¹)^2)=(catalan (n+1):ℚ)/4 := by
  rw [dyckAreaOnePlusS_inverse,mul_pow,←map_pow,PowerSeries.coeff_C_mul,dyckAreaCatalanSquare_coeff]
  ring

/-- Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaS_coeff_succ (n:ℕ) : coeff (n+1) S= -2*(catalan n:ℚ) := by
  unfold dyckAreaS
  rw [map_sub,PowerSeries.coeff_one,if_neg (by omega),zero_sub,mul_assoc,
    ←map_ofNat (PowerSeries.C : ℚ→+*PS) 2,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,dyckAreaCatalanCoeff]
  ring

/-- Exact coefficient of s³ after the first two terms, from s³=(1−4z)s. Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaS_cube_coeff (n:ℕ) : coeff (n+2) (S^3)= -2*(catalan (n+1):ℚ)+8*(catalan n:ℚ) := by
  rw [show S^3=(1-4*x)*S by rw [←dyckAreaS_squared]; ring]
  rw [sub_mul,one_mul,map_sub,mul_assoc,←map_ofNat (PowerSeries.C : ℚ→+*PS) 4,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
    show n+2=(n+1)+1 by omega,dyckAreaS_coeff_succ,dyckAreaS_coeff_succ]
  ring

/-- The actual remainder and leading coefficient scales, expressed without nonintegral powers. Math Workspace anchor: h-c6535a7658b9d59a -/
def dyckAreaCoeffRemainderScale (n:ℕ) : ℝ := (4:ℝ)^n/((n:ℝ)*Real.sqrt (n:ℝ))

/-- Math Workspace anchor: h-c6535a7658b9d59a -/
def dyckAreaCoeffLeadingScale (n:ℕ) : ℝ := (4:ℝ)^n*((n:ℝ)*Real.sqrt (n:ℝ))

/-- Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaCoeffRemainderScale_eq (n:ℕ) (hn:0<n) :
    dyckAreaCoeffRemainderScale n=(4:ℝ)^n*(n:ℝ)^(-3/2:ℝ) := by
  have h:(0:ℝ)<n:=by exact_mod_cast hn
  have hp:(n:ℝ)^(3/2:ℝ)=(n:ℝ)*Real.sqrt (n:ℝ):=by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add h,Real.rpow_one,←Real.sqrt_eq_rpow]
  unfold dyckAreaCoeffRemainderScale
  rw [show (-3/2:ℝ)=-(3/2:ℝ) by ring,Real.rpow_neg h.le,hp,div_eq_mul_inv]

/-- Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaCoeffLeadingScale_eq (n:ℕ) (hn:0<n) :
    dyckAreaCoeffLeadingScale n=(4:ℝ)^n*(n:ℝ)^(3/2:ℝ) := by
  have h:(0:ℝ)<n:=by exact_mod_cast hn
  unfold dyckAreaCoeffLeadingScale
  rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add h,Real.rpow_one,←Real.sqrt_eq_rpow]

/-- Fixed backward Catalan shifts preserve the actual remainder order.
The limit is proved using Stirling normalization, including its scale shift. Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaCatalan_shift_ratio (j:ℕ) :
    Tendsto (fun n:ℕ=>(catalan (n-j):ℝ)/dyckAreaCoeffRemainderScale n) atTop (𝓝 ((1/Real.sqrt Real.pi)/(4:ℝ)^j)) := by
  have hshift:=tendsto_sub_atTop_nat j
  have hc:=dyckCatalanNorm_tendsto.comp hshift
  have hbase := (tendsto_natCast_div_add_atTop (j:ℝ)).comp hshift
  have hi : Tendsto (fun n:ℕ=>((n-j:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    have he:((n-j:ℕ):ℝ)+(j:ℝ)=(n:ℝ):=by exact_mod_cast Nat.sub_add_cancel hn
    change ((n-j:ℕ):ℝ)/(((n-j:ℕ):ℝ)+(j:ℝ))=((n-j:ℕ):ℝ)/(n:ℝ)
    rw [he]
  have hr : Tendsto (fun n:ℕ=>(n:ℝ)/((n-j:ℕ):ℝ)) atTop (𝓝 1) := by
    simpa [inv_div] using hi.inv₀ (one_ne_zero : (1:ℝ)≠0)
  have hs := (Real.continuous_sqrt.continuousAt.tendsto).comp hr
  have hl := ((hc.mul hr).mul hs).div_const ((4:ℝ)^j)
  have hlim : Tendsto (fun n:ℕ=>dyckCatalanNorm (n-j)*((n:ℝ)/((n-j:ℕ):ℝ))*
      Real.sqrt ((n:ℝ)/((n-j:ℕ):ℝ))/(4:ℝ)^j) atTop (𝓝 ((1/Real.sqrt Real.pi)/(4:ℝ)^j)):=by
    simpa using hl
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop j] with n hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hmR:(0:ℝ)<(n-j:ℕ):=by exact_mod_cast Nat.sub_pos_of_lt hn
  have hp:(4:ℝ)^(n-j)*(4:ℝ)^j=(4:ℝ)^n:=by rw [←pow_add,Nat.sub_add_cancel hn.le]
  rw [Real.sqrt_div hnR.le]
  unfold dyckCatalanNorm dyckAreaCoeffRemainderScale
  rw [←hp]
  field_simp [hnR.ne',hmR.ne',(Real.sqrt_pos.2 hnR).ne',(Real.sqrt_pos.2 hmR).ne']

/-- Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaS_cube_coeff_real (n:ℕ) (hn:2≤n) :
    ((coeff n (S^3):ℚ):ℝ)= -2*(catalan (n-1):ℝ)+8*(catalan (n-2):ℝ) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
  have h:=congrArg (fun q:ℚ=>(q:ℝ)) (dyckAreaS_cube_coeff k)
  push_cast at h
  simpa [Nat.add_comm 2 k,show 2+k-1=k+1 by omega,show 2+k-2=k by omega] using h

/-- Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaS_cube_ratio :
    Tendsto (fun n:ℕ=>((coeff n (S^3):ℚ):ℝ)/dyckAreaCoeffRemainderScale n) atTop (𝓝 0) := by
  have h:=((dyckAreaCatalan_shift_ratio 1).const_mul (-2:ℝ)).add ((dyckAreaCatalan_shift_ratio 2).const_mul (8:ℝ))
  have he : (-2:ℝ)*((1/Real.sqrt Real.pi)/(4:ℝ)^1)+8*((1/Real.sqrt Real.pi)/(4:ℝ)^2)=0:=by ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [dyckAreaS_cube_coeff_real n hn,add_div,mul_div_assoc,mul_div_assoc]

/-- Required s³ coefficient Big-O with exactly the source exponent −3/2. Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaS_cube_bigO :
    (fun n:ℕ=>((coeff n (S^3):ℚ):ℝ)) =O[atTop] (fun n:ℕ=>(4:ℝ)^n*(n:ℝ)^(-3/2:ℝ)) := by
  apply isBigO_of_div_tendsto_nhds (c:=0)
  · refine dyckAreaS_cube_ratio.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change ((coeff n (S^3):ℚ):ℝ)/dyckAreaCoeffRemainderScale n=
      ((coeff n (S^3):ℚ):ℝ)/((4:ℝ)^n*(n:ℝ)^(-3/2:ℝ))
    rw [dyckAreaCoeffRemainderScale_eq n hn]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnR:(0:ℝ)<n:=by exact_mod_cast hn
    have hne : (4:ℝ)^n*(n:ℝ)^(-3/2:ℝ)≠0:=by positivity
    exact fun h=>False.elim (hne h)

/-- Forward Catalan shift from the second exact coefficient and actual Stirling limit. Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaOnePlusS_inv_two_ratio :
    Tendsto (fun n:ℕ=>((coeff n (((1+S)⁻¹)^2):ℚ):ℝ)/dyckAreaCoeffRemainderScale n) atTop (𝓝 (1/Real.sqrt Real.pi)) := by
  have hc := dyckCatalanNorm_tendsto.comp (tendsto_add_atTop_nat 1)
  have hr := tendsto_natCast_div_add_atTop (1:ℝ)
  have hs := (Real.continuous_sqrt.continuousAt.tendsto).comp hr
  have hl := (hc.mul hr).mul hs
  have hlim : Tendsto (fun n:ℕ=>dyckCatalanNorm (n+1)*((n:ℝ)/((n:ℝ)+1))*
      Real.sqrt ((n:ℝ)/((n:ℝ)+1))) atTop (𝓝 (1/Real.sqrt Real.pi)):=by simpa using hl
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hnS:(0:ℝ)<(n:ℝ)+1:=by positivity
  have hcoeff:=congrArg (fun q:ℚ=>(q:ℝ)) (dyckAreaOnePlusS_inv_two_coeff n)
  push_cast at hcoeff
  rw [hcoeff,Real.sqrt_div hnR.le]
  unfold dyckCatalanNorm dyckAreaCoeffRemainderScale
  rw [Nat.cast_succ,pow_succ]
  field_simp [hnR.ne',hnS.ne',(Real.sqrt_pos.2 hnR).ne',(Real.sqrt_pos.2 hnS).ne']

/-- Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaRemainder_vs_leading : Tendsto (fun n:ℕ=>dyckAreaCoeffRemainderScale n/
    dyckAreaCoeffLeadingScale n) atTop (𝓝 0) := by
  have hN : Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hS : Tendsto (fun n:ℕ=>(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hl := (hN.mul hS).pow 2
  have hlim : Tendsto (fun n:ℕ=>((n:ℝ)⁻¹*(Real.sqrt (n:ℝ))⁻¹)^2) atTop (𝓝 0):=by simpa using hl
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h:(0:ℝ)<n:=by exact_mod_cast hn
  unfold dyckAreaCoeffRemainderScale dyckAreaCoeffLeadingScale
  field_simp [h.ne',(Real.sqrt_pos.2 h).ne']

/-- All three actual remainders are negligible on the leading s⁻⁵ coefficient scale. Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaS_inv_four_negligible :
    Tendsto (fun n:ℕ=>((coeff n ((S⁻¹)^4):ℚ):ℝ)/dyckAreaCoeffLeadingScale n) atTop (𝓝 0) := by
  have hN : Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hS : Tendsto (fun n:ℕ=>(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hl: Tendsto (fun n:ℕ=>(1+(n:ℝ)⁻¹)*(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds.add hN).mul hS
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h:(0:ℝ)<n:=by exact_mod_cast hn
  have he:=congrArg (fun q:ℚ=>(q:ℝ)) (dyckAreaS_inv_four_coeff n)
  push_cast at he
  rw [he]
  unfold dyckAreaCoeffLeadingScale
  field_simp [h.ne',(Real.sqrt_pos.2 h).ne']

/-- Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaOnePlusS_inv_two_negligible :
    Tendsto (fun n:ℕ=>((coeff n (((1+S)⁻¹)^2):ℚ):ℝ)/dyckAreaCoeffLeadingScale n) atTop (𝓝 0) := by
  have h := dyckAreaOnePlusS_inv_two_ratio.mul dyckAreaRemainder_vs_leading
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hR:dyckAreaCoeffRemainderScale n≠0:=by unfold dyckAreaCoeffRemainderScale; positivity
  field_simp [hR]

/-- Math Workspace anchor: h-c6535a7658b9d59a -/
theorem dyckAreaS_cube_negligible :
    Tendsto (fun n:ℕ=>((coeff n (S^3):ℚ):ℝ)/dyckAreaCoeffLeadingScale n) atTop (𝓝 0) := by
  have h:=dyckAreaS_cube_ratio.mul dyckAreaRemainder_vs_leading
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hR:dyckAreaCoeffRemainderScale n≠0:=by unfold dyckAreaCoeffRemainderScale; positivity
  field_simp [hR]

end
end MathLibrary.AnalyticCombinatorics
