import MathLibrary.AnalyticCombinatorics.UnicyclicTreeRatio
import Mathlib.MeasureTheory.Integral.Gamma

namespace MathLibrary.AnalyticCombinatorics
open Filter MeasureTheory Set
open scoped Classical Topology
noncomputable section

/-- The exact change-of-variable integral in the worked solution:
t=x²/2 carries x^s dx to 2^((s−1)/2)t^((s−1)/2)dt.
Mathlib's integral theorem performs this substitution on the real half-line. Math Workspace anchor: h-d26760c95436a340 -/
theorem halfNormalPowerIntegral_gamma (s : ℝ) (hs : 0<s) :
    (∫ x in Ioi (0:ℝ),x^s*Real.exp (-x^2/2))=
      (2:ℝ)^((s-1)/2)*Real.Gamma ((s+1)/2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=s) (b:=1/2)
    (by norm_num) (by linarith : -1<s) (by norm_num)
  have he : (fun x:ℝ => x^s*Real.exp (-(1/2)*x^(2:ℝ)))=
      (fun x:ℝ => x^s*Real.exp (-x^2/2)) := by
    funext x
    rw [Real.rpow_two]
    congr 2
    ring
  rw [he] at h
  rw [h]
  have h2 : (1/2:ℝ)^(-(s+1)/2)=(2:ℝ)^((s+1)/2) := by
    rw [show (1/2:ℝ)=2⁻¹ by norm_num,Real.inv_rpow (by norm_num : 0≤(2:ℝ)),
      show -(s+1)/2= -((s+1)/2) by ring,Real.rpow_neg (by norm_num : 0≤(2:ℝ)),inv_inv]
  rw [h2,show (1/2:ℝ)=(2:ℝ)^(-1:ℝ) by rw [Real.rpow_neg_one]; norm_num,
    ←Real.rpow_add (by norm_num : 0<(2:ℝ)),
    show (s+1)/2+(-1)=(s-1)/2 by ring]

/-- Integral of the real half-normal density, not just a formal moment. Math Workspace anchor: h-d26760c95436a340 -/
theorem halfNormalDensity_realMoment_gamma (s : ℝ) (hs : 0<s) :
    (∫ x in Ioi (0:ℝ),x^s*halfNormalDensity x)=
      (2:ℝ)^(s/2)*Real.Gamma ((s+1)/2)/Real.sqrt Real.pi := by
  have he : (∫ x in Ioi (0:ℝ),x^s*halfNormalDensity x)=
      Real.sqrt (2/Real.pi)*(∫ x in Ioi (0:ℝ),x^s*Real.exp (-x^2/2)) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [halfNormalDensity,if_pos (show 0≤x from (show 0<x from hx).le)]
    ring
  rw [he,halfNormalPowerIntegral_gamma s hs,Real.sqrt_div (by norm_num : 0≤(2:ℝ))]
  have hmul : Real.sqrt (2:ℝ)*(2:ℝ)^((s-1)/2)=(2:ℝ)^(s/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add (by norm_num : 0<(2:ℝ)),
      show 1/2+(s-1)/2=s/2 by ring]
  rw [←hmul]
  ring

/-- The genuine finite uniform graph expectation tends to the exact
Gamma expression for every fixed real s>0. Math Workspace anchor: h-d26760c95436a340 -/
theorem unicyclicRealMoment_gamma_limit (s : ℝ) (hs : 0<s) :
    Tendsto (unicyclicScaledExpectation (fun x => x^s)) atTop
      (𝓝 ((2:ℝ)^(s/2)*Real.Gamma ((s+1)/2)/Real.sqrt Real.pi)) := by
  have h := unicyclicHalfNormal_realMoment s hs
  rwa [halfNormalDensity_realMoment_gamma s hs] at h

/-- The exact cube moment asked for in the exercise; Gamma(2)=1. Math Workspace anchor: h-d26760c95436a340 -/
theorem unicyclicThirdMoment_limit :
    Tendsto (unicyclicScaledExpectation (fun x => x^3)) atTop
      (𝓝 (2*Real.sqrt (2/Real.pi))) := by
  have h := unicyclicRealMoment_gamma_limit 3 (by norm_num)
  have hG : Real.Gamma 2=1 := by
    simp
  have he : (2:ℝ)^((3:ℝ)/2)*Real.Gamma ((3+1)/2)/Real.sqrt Real.pi=
      2*Real.sqrt (2/Real.pi) := by
    rw [show ((3:ℝ)+1)/2=2 by norm_num,hG,mul_one,
      show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add (by norm_num : 0<(2:ℝ)),
      Real.rpow_one,←Real.sqrt_eq_rpow,Real.sqrt_div (by norm_num : 0≤(2:ℝ))]
    ring
  rw [he] at h
  simpa only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using h

end
end MathLibrary.AnalyticCombinatorics
