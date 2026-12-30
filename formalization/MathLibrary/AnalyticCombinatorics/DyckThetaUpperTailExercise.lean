import MathLibrary.AnalyticCombinatorics.DyckThetaTransform
import Mathlib.Analysis.SpecificLimits.Normed

namespace MathLibrary.AnalyticCombinatorics
noncomputable section

/-- The actual terms of 1-F(2) obtained from (27.2), not the small-x
series for F itself. Index n corresponds to k=n+1. Math Workspace anchor: h-edb733daa1ac0126 -/
def dyckThetaTailTermTwo (n : ℕ) : ℝ :=
  2*(8*((n:ℝ)+1)^2-1)*Real.exp (-4*((n:ℝ)+1)^2)

/-- Math Workspace anchor: h-edb733daa1ac0126 -/
def dyckThetaTailLeadTwo : ℝ := 14*Real.exp (-4)
/-- Math Workspace anchor: h-edb733daa1ac0126 -/
def dyckThetaTailRatioTwo : ℝ := (32/7)*Real.exp (-12)

/-- Math Workspace anchor: h-edb733daa1ac0126 -/
theorem dyckThetaTailTermTwo_pos (n : ℕ) : 0<dyckThetaTailTermTwo n := by
  unfold dyckThetaTailTermTwo
  have hn : 0≤(n:ℝ):=by positivity
  have h : 0<8*((n:ℝ)+1)^2-1:=by nlinarith
  positivity

/-- Math Workspace anchor: h-edb733daa1ac0126 -/
theorem dyckThetaTailTermTwo_eq (n : ℕ) :
    dyckThetaTailTermTwo n = -2*dyckThetaAlternateTerm 2 n := by
  unfold dyckThetaTailTermTwo dyckThetaAlternateTerm
  rw [show -((n:ℝ)+1)^2*(2:ℝ)^2= -4*((n:ℝ)+1)^2 by ring]
  ring

/-- Math Workspace anchor: h-edb733daa1ac0126 -/
theorem dyckThetaTailTermTwo_summable : Summable dyckThetaTailTermTwo := by
  change Summable (fun n=>dyckThetaTailTermTwo n)
  simp_rw [dyckThetaTailTermTwo_eq]
  exact (dyckThetaAlternateTerm_summable 2 (by norm_num)).mul_left (-2)

/-- Math Workspace anchor: h-edb733daa1ac0126 -/
theorem dyckThetaTailTwo_eq_tsum :
    1-dyckThetaHeightSeries 2 = ∑' n,dyckThetaTailTermTwo n := by
  rw [dyckThetaHeightSeries_eq_alternate 2 (by norm_num)]
  simp_rw [dyckThetaTailTermTwo_eq]
  rw [tsum_mul_left]
  ring

/-- Math Workspace anchor: h-edb733daa1ac0126 -/
theorem dyckThetaTailTermTwo_zero :
    dyckThetaTailTermTwo 0=dyckThetaTailLeadTwo := by
  norm_num [dyckThetaTailTermTwo,dyckThetaTailLeadTwo]

/-- Math Workspace anchor: h-edb733daa1ac0126 -/
theorem dyckThetaTailRatioTwo_bounds :
    0<dyckThetaTailRatioTwo ∧ dyckThetaTailRatioTwo<1 := by
  unfold dyckThetaTailRatioTwo
  refine ⟨by positivity,?_⟩
  rw [Real.exp_neg,←div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
  have h:=Real.add_one_le_exp 12
  linarith

/-- Uniform adjacent ratio on all actual terms, matching the exact
constant 32/7 exp(-12) from the paired answer. Math Workspace anchor: h-edb733daa1ac0126 -/
theorem dyckThetaTailTermTwo_succ_bound (n : ℕ) :
    dyckThetaTailTermTwo (n+1)≤dyckThetaTailRatioTwo*dyckThetaTailTermTwo n := by
  have hn : 0≤(n:ℝ):=by positivity
  have hsq : ((n:ℝ)+2)^2≤4*((n:ℝ)+1)^2:=by nlinarith
  have hpoly : 2*(8*((n:ℝ)+2)^2-1)≤(32/7:ℝ)*(2*(8*((n:ℝ)+1)^2-1)):=by
    nlinarith
  have hpos : 0≤(32/7:ℝ)*(2*(8*((n:ℝ)+1)^2-1)):=by
    have h : 0<8*((n:ℝ)+1)^2-1:=by nlinarith
    positivity
  have hexp : Real.exp (-4*((n:ℝ)+2)^2)=
      Real.exp (-4*(2*(n:ℝ)+3))*Real.exp (-4*((n:ℝ)+1)^2):=by
    rw [←Real.exp_add]
    congr 1
    ring
  have hsmall : Real.exp (-4*(2*(n:ℝ)+3))≤Real.exp (-12):=
    Real.exp_le_exp.mpr (by linarith)
  unfold dyckThetaTailTermTwo dyckThetaTailRatioTwo
  push_cast
  rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring,hexp]
  calc
    _ ≤ ((32/7:ℝ)*(2*(8*((n:ℝ)+1)^2-1)))*
        (Real.exp (-4*(2*(n:ℝ)+3))*Real.exp (-4*((n:ℝ)+1)^2)) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ ≤ ((32/7:ℝ)*(2*(8*((n:ℝ)+1)^2-1)))*
        (Real.exp (-12)*Real.exp (-4*((n:ℝ)+1)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall (by positivity)) hpos
    _ = _ := by ring

/-- Math Workspace anchor: h-edb733daa1ac0126 -/
theorem dyckThetaTailTermTwo_geom (n : ℕ) :
    dyckThetaTailTermTwo n≤dyckThetaTailLeadTwo*dyckThetaTailRatioTwo^n := by
  induction n with
  | zero => simp [dyckThetaTailTermTwo_zero]
  | succ n ih =>
    calc
      _ ≤ dyckThetaTailRatioTwo*dyckThetaTailTermTwo n :=
        dyckThetaTailTermTwo_succ_bound n
      _ ≤ dyckThetaTailRatioTwo*(dyckThetaTailLeadTwo*dyckThetaTailRatioTwo^n) :=
        mul_le_mul_of_nonneg_left ih dyckThetaTailRatioTwo_bounds.1.le
      _ = _ := by rw [pow_succ]; ring

/-- The original exercise's relative error, with its precise explicit
L and r and the actual F from (27.1) transformed via (27.2). Math Workspace anchor: h-edb733daa1ac0126 -/
theorem dyckThetaTailTwo_relative_error :
    0≤(1-dyckThetaHeightSeries 2)/dyckThetaTailLeadTwo-1 ∧
    (1-dyckThetaHeightSeries 2)/dyckThetaTailLeadTwo-1≤
      dyckThetaTailRatioTwo/(1-dyckThetaTailRatioTwo) := by
  let L:=dyckThetaTailLeadTwo
  let r:=dyckThetaTailRatioTwo
  have hL : 0<L:=by unfold L dyckThetaTailLeadTwo; positivity
  have hr : 0<r ∧ r<1:=dyckThetaTailRatioTwo_bounds
  have hg : Summable (fun n:ℕ=>L*r^n):=
    (summable_geometric_of_lt_one hr.1.le hr.2).mul_left _
  have hl : L≤∑' n,dyckThetaTailTermTwo n:=by
    change dyckThetaTailLeadTwo≤∑' n,dyckThetaTailTermTwo n
    rw [←dyckThetaTailTermTwo_zero]
    exact dyckThetaTailTermTwo_summable.le_tsum 0 (fun n _=>(dyckThetaTailTermTwo_pos n).le)
  have hu : (∑' n,dyckThetaTailTermTwo n)≤∑' n,L*r^n:=
    Summable.tsum_le_tsum dyckThetaTailTermTwo_geom dyckThetaTailTermTwo_summable hg
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr.1.le hr.2] at hu
  rw [dyckThetaTailTwo_eq_tsum]
  change 0≤(∑' n,dyckThetaTailTermTwo n)/L-1 ∧
    (∑' n,dyckThetaTailTermTwo n)/L-1≤r/(1-r)
  constructor
  · have h : 1≤(∑' n,dyckThetaTailTermTwo n)/L := by
      rw [le_div_iff₀ hL,one_mul]
      exact hl
    linarith
  · have hu' : (∑' n,dyckThetaTailTermTwo n)/L≤1/(1-r):=by
      apply (div_le_iff₀ hL).2
      rw [one_div,mul_comm]
      exact hu
    have hr' : 1-r≠0:=ne_of_gt (sub_pos.mpr hr.2)
    have h : 1/(1-r)-1=r/(1-r):=by field_simp; ring
    linarith

end
end MathLibrary.AnalyticCombinatorics
