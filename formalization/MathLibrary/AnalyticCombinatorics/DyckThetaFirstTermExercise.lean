import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.AnalyticCombinatorics
open Filter
open scoped Topology
noncomputable section

/-- The actual Gaussian series terms indexed from j=1 by n=j-1. Math Workspace anchor: h-39affcde8e83b17e -/
def dyckThetaGaussianTerm (a : ℝ) (n : ℕ) : ℝ :=
    ((n:ℝ)+1)^2*Real.exp (-a*((n:ℝ)+1)^2)

/-- Math Workspace anchor: h-39affcde8e83b17e -/
theorem dyckThetaGaussianTerm_pos (a : ℝ) (n : ℕ) :
    0<dyckThetaGaussianTerm a n := by
  unfold dyckThetaGaussianTerm
  positivity

/-- Exact adjacent-term comparison with the actual increasing
integer exponents. Math Workspace anchor: h-39affcde8e83b17e -/
theorem dyckThetaGaussianTerm_succ_bound (a : ℝ) (n : ℕ) :
    dyckThetaGaussianTerm a (n+1)≤
      (4*Real.exp (-a*(2*(n:ℝ)+3)))*dyckThetaGaussianTerm a n := by
  have hN : 0≤(n:ℝ):=by positivity
  have hsq : ((n:ℝ)+2)^2≤4*((n:ℝ)+1)^2:=by nlinarith
  have hexp : Real.exp (-a*((n:ℝ)+2)^2)=
      Real.exp (-a*(2*(n:ℝ)+3))*Real.exp (-a*((n:ℝ)+1)^2):=by
    rw [←Real.exp_add]
    congr 1
    ring
  unfold dyckThetaGaussianTerm
  push_cast
  rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
  calc
    _ ≤ (4*((n:ℝ)+1)^2)*Real.exp (-a*((n:ℝ)+2)^2):=
      mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = _ := by rw [hexp]; ring

/-- All actual theta Gaussian series with positive Gaussian decay
are summable, not just the single x=1 case. Math Workspace anchor: h-39affcde8e83b17e -/
theorem dyckThetaGaussianTerm_summable (a : ℝ) (ha : 0<a) :
    Summable (dyckThetaGaussianTerm a) := by
  have hr : 4*Real.exp (-8)<1:=by
    rw [Real.exp_neg]
    have hp:0<Real.exp (8:ℝ):=Real.exp_pos _
    have he:=Real.add_one_le_exp (8:ℝ)
    rw [←div_eq_mul_inv,div_lt_one hp]
    linarith
  apply summable_of_ratio_norm_eventually_le (r:=4*Real.exp (-8)) hr
  obtain ⟨N,hN⟩:=exists_nat_gt (4/a)
  rw [eventually_atTop]
  refine ⟨N,?_⟩
  intro n hn
  have hna : (N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  have hna' : 4/a<(n:ℝ):=lt_of_lt_of_le hN hna
  have hmul : 4<(n:ℝ)*a:=(div_lt_iff₀ ha).1 hna'
  have hbig : 8≤a*(2*(n:ℝ)+3):=by nlinarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (dyckThetaGaussianTerm_pos a (n+1)),
    abs_of_pos (dyckThetaGaussianTerm_pos a n)]
  refine (dyckThetaGaussianTerm_succ_bound a n).trans ?_
  apply mul_le_mul_of_nonneg_right _ (dyckThetaGaussianTerm_pos a n).le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

/-- Precisely the positive-height series appearing as F(x) in
(27.1), without claiming the still separate finite-path limit. Math Workspace anchor: h-39affcde8e83b17e -/
def dyckThetaHeightSeries (x : ℝ) : ℝ :=
    if 0<x then (4*Real.pi^(5/2:ℝ)/x^3)*
      ∑' n : ℕ,dyckThetaGaussianTerm (Real.pi^2/x^2) n
    else 0

/-- Math Workspace anchor: h-39affcde8e83b17e -/
theorem dyckThetaHeightSeries_summable (x : ℝ) (hx : 0<x) :
    Summable (dyckThetaGaussianTerm (Real.pi^2/x^2)) :=
  dyckThetaGaussianTerm_summable _ (by positivity)

/-- Math Workspace anchor: h-39affcde8e83b17e -/
def dyckThetaFirstTermOne : ℝ := 4*Real.pi^(5/2:ℝ)*Real.exp (-Real.pi^2)
/-- Math Workspace anchor: h-39affcde8e83b17e -/
def dyckThetaFirstRatioOne : ℝ := 4*Real.exp (-3*Real.pi^2)

/-- Math Workspace anchor: h-39affcde8e83b17e -/
theorem dyckThetaFirstRatioOne_bounds : 0<dyckThetaFirstRatioOne ∧ dyckThetaFirstRatioOne<1 := by
  unfold dyckThetaFirstRatioOne
  refine ⟨by positivity,?_⟩
  have hp : 0<Real.exp (3*Real.pi^2):=Real.exp_pos _
  have hπ:=Real.pi_gt_three
  have he:=Real.add_one_le_exp (3*Real.pi^2)
  rw [show -3*Real.pi^2= -(3*Real.pi^2) by ring,Real.exp_neg,←div_eq_mul_inv,div_lt_one hp]
  nlinarith

/-- The ratio from the original paired solution is valid for all
j≥1, since the true Gaussian exponent changes by 2j+1. Math Workspace anchor: h-39affcde8e83b17e -/
theorem dyckThetaGaussian_ratio_one (n : ℕ) :
    dyckThetaGaussianTerm (Real.pi^2) (n+1)≤
      dyckThetaFirstRatioOne*dyckThetaGaussianTerm (Real.pi^2) n := by
  refine (dyckThetaGaussianTerm_succ_bound _ n).trans ?_
  apply mul_le_mul_of_nonneg_right _ (dyckThetaGaussianTerm_pos _ _).le
  unfold dyckThetaFirstRatioOne
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hn : 0≤(n:ℝ):=by positivity
  have hm:=mul_nonneg (sq_nonneg Real.pi) hn
  nlinarith

/-- Math Workspace anchor: h-39affcde8e83b17e -/
theorem dyckThetaGaussian_geom_one (n : ℕ) :
    dyckThetaGaussianTerm (Real.pi^2) n≤
      dyckThetaGaussianTerm (Real.pi^2) 0*dyckThetaFirstRatioOne^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ dyckThetaFirstRatioOne*dyckThetaGaussianTerm (Real.pi^2) n :=
        dyckThetaGaussian_ratio_one n
      _ ≤ dyckThetaFirstRatioOne*(dyckThetaGaussianTerm (Real.pi^2) 0*
          dyckThetaFirstRatioOne^n) :=
        mul_le_mul_of_nonneg_left ih dyckThetaFirstRatioOne_bounds.1.le
      _ = _ := by rw [pow_succ]; ring

/-- Actual first term and convergent series lower bound, and the
source's explicit upper bound by the geometric majorant. Math Workspace anchor: h-39affcde8e83b17e -/
theorem dyckThetaHeightSeries_one_bounds :
    dyckThetaFirstTermOne≤dyckThetaHeightSeries 1 ∧
      dyckThetaHeightSeries 1≤dyckThetaFirstTermOne/(1-dyckThetaFirstRatioOne) := by
  let a:=dyckThetaGaussianTerm (Real.pi^2)
  let r:=dyckThetaFirstRatioOne
  let c:ℝ:=4*Real.pi^(5/2:ℝ)
  have hc : 0<c:=by unfold c; positivity
  have ha : Summable a:=dyckThetaGaussianTerm_summable _ (by positivity)
  have hg : Summable (fun n:ℕ=>a 0*r^n):=
    (summable_geometric_of_lt_one dyckThetaFirstRatioOne_bounds.1.le
      dyckThetaFirstRatioOne_bounds.2).mul_left _
  have hl : a 0≤∑' n,a n:=ha.le_tsum 0 (fun n _=>(dyckThetaGaussianTerm_pos _ _).le)
  have hu : (∑' n,a n)≤∑' n,a 0*r^n:=
    Summable.tsum_le_tsum (fun n=>dyckThetaGaussian_geom_one n) ha hg
  rw [tsum_mul_left,tsum_geometric_of_lt_one dyckThetaFirstRatioOne_bounds.1.le
    dyckThetaFirstRatioOne_bounds.2] at hu
  have hF : dyckThetaHeightSeries 1=c*∑' n,a n:=by
    unfold dyckThetaHeightSeries c a
    simp
  have hL : dyckThetaFirstTermOne=c*a 0:=by
    unfold c a dyckThetaFirstTermOne dyckThetaGaussianTerm
    norm_num
  rw [hF,hL]
  constructor
  · exact mul_le_mul_of_nonneg_left hl hc.le
  · calc
      _ ≤ c*(a 0*(1-r)⁻¹) := mul_le_mul_of_nonneg_left hu hc.le
      _ = _ := by change c*(a 0*(1-r)⁻¹)=c*a 0/(1-r); ring

end
end MathLibrary.AnalyticCombinatorics
