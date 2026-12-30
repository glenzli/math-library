import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace MathLibrary.ClassicalNumberTheory

open Filter Set
open scoped Topology

/-- Reciprocal threshold h in the two displayed branches of (16.2). -/
noncomputable def fareyCDFThreshold (t : ℝ) : ℝ := 1/t

/-- The two intersection abscissas in (16.2). -/
noncomputable def fareyCDFAlpha (t : ℝ) : ℝ :=
  (1-Real.sqrt (1-4*fareyCDFThreshold t))/2

noncomputable def fareyCDFBeta (t : ℝ) : ℝ := 1-fareyCDFAlpha t

/-- First displayed branch, for 1 ≤ t ≤ 4. -/
noncomputable def fareyCDFLeftFormula (t : ℝ) : ℝ :=
  2*(1-fareyCDFThreshold t+fareyCDFThreshold t*Real.log (fareyCDFThreshold t))

/-- Second displayed branch, for t > 4 (extended to the join point). -/
noncomputable def fareyCDFRightFormula (t : ℝ) : ℝ :=
  fareyCDFLeftFormula t-(fareyCDFBeta t-fareyCDFAlpha t)+
    2*fareyCDFThreshold t*Real.log (fareyCDFBeta t/fareyCDFAlpha t)

/-- The explicit piecewise expression in (16.2), without asserting the
general distribution theorem here. -/
noncomputable def fareyCDFFormula (t : ℝ) : ℝ :=
  if t<1 then 0 else if t≤4 then fareyCDFLeftFormula t else fareyCDFRightFormula t

/-- The requested exact values at 2 and 4 for the expression (16.2).
Math Workspace anchor: h-50ad93dc71fe6b80 -/
theorem farey_CDF_formula_values :
    fareyCDFFormula 2=1-Real.log 2 ∧
    fareyCDFFormula 4=3/2-Real.log 2 := by
  have hlog2 : Real.log (1/2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub]
  have hlog4 : Real.log (1/4 : ℝ) = -2*Real.log 2 := by
    have he : Real.log (4 : ℝ) = 2*Real.log 2 := by
      rw [show (4 : ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      ring
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,he]
    ring
  constructor
  · norm_num [fareyCDFFormula,fareyCDFLeftFormula,fareyCDFThreshold,hlog2]
    ring
  · norm_num [fareyCDFFormula,fareyCDFLeftFormula,fareyCDFThreshold,hlog4]
    ring

private theorem threshold_cont : ContinuousAt fareyCDFThreshold 4 := by
  exact continuousAt_const.div continuousAt_id (by norm_num)

private theorem alpha_at_four : fareyCDFAlpha 4 = 1/2 := by
  norm_num [fareyCDFAlpha,fareyCDFThreshold]

private theorem beta_at_four : fareyCDFBeta 4 = 1/2 := by
  rw [fareyCDFBeta,alpha_at_four]; norm_num

private theorem alpha_cont : ContinuousAt fareyCDFAlpha 4 := by
  have h : ContinuousAt (fun t : ℝ => 1-4*fareyCDFThreshold t) 4 :=
    continuousAt_const.sub (continuousAt_const.mul threshold_cont)
  have hs := Real.continuous_sqrt.continuousAt.comp h
  exact (continuousAt_const.sub hs).div_const 2

private theorem beta_cont : ContinuousAt fareyCDFBeta 4 :=
  continuousAt_const.sub alpha_cont

private theorem ratio_cont : ContinuousAt (fun t : ℝ => fareyCDFBeta t/fareyCDFAlpha t) 4 :=
  beta_cont.div alpha_cont (by rw [alpha_at_four]; norm_num)

private theorem ratio_at_four : fareyCDFBeta 4/fareyCDFAlpha 4 = 1 := by
  rw [alpha_at_four,beta_at_four]; norm_num

private theorem left_cont : ContinuousAt fareyCDFLeftFormula 4 := by
  have hlog : ContinuousAt (fun t : ℝ => Real.log (fareyCDFThreshold t)) 4 :=
    (Real.continuousAt_log (by norm_num [fareyCDFThreshold])).comp threshold_cont
  exact continuousAt_const.mul ((continuousAt_const.sub threshold_cont).add (threshold_cont.mul hlog))

private theorem right_cont : ContinuousAt fareyCDFRightFormula 4 := by
  have hrlog : ContinuousAt (fun t : ℝ => Real.log (fareyCDFBeta t/fareyCDFAlpha t)) 4 :=
    (Real.continuousAt_log (by rw [ratio_at_four]; norm_num)).comp ratio_cont
  exact (left_cont.sub (beta_cont.sub alpha_cont)).add
    ((continuousAt_const.mul threshold_cont).mul hrlog)

/-- The root difference and quotient have the correct right-sided limits,
and each correction term tends to zero.
Math Workspace anchor: h-50ad93dc71fe6b80 -/
theorem farey_CDF_join_correction :
    Tendsto (fun t : ℝ => fareyCDFBeta t-fareyCDFAlpha t) (𝓝[>] (4 : ℝ)) (𝓝 0) ∧
    Tendsto (fun t : ℝ => fareyCDFBeta t/fareyCDFAlpha t) (𝓝[>] (4 : ℝ)) (𝓝 1) ∧
    Tendsto (fun t : ℝ => 2*fareyCDFThreshold t*Real.log (fareyCDFBeta t/fareyCDFAlpha t))
      (𝓝[>] (4 : ℝ)) (𝓝 0) := by
  have hdiff := (beta_cont.sub alpha_cont).continuousWithinAt (s:=Ioi (4:ℝ))
  have hr := ratio_cont.continuousWithinAt (s:=Ioi (4:ℝ))
  have hlog : ContinuousAt (fun t : ℝ => Real.log (fareyCDFBeta t/fareyCDFAlpha t)) 4 :=
    (Real.continuousAt_log (by rw [ratio_at_four]; norm_num)).comp ratio_cont
  have hcor : ContinuousAt (fun t : ℝ =>
      2*fareyCDFThreshold t*Real.log (fareyCDFBeta t/fareyCDFAlpha t)) 4 :=
    (continuousAt_const.mul threshold_cont).mul hlog
  have hcor' := hcor.continuousWithinAt (s:=Ioi (4:ℝ))
  refine ⟨?_,?_,?_⟩
  · simpa only [ContinuousWithinAt,alpha_at_four,beta_at_four,sub_self] using hdiff
  · simpa only [ContinuousWithinAt,ratio_at_four] using hr
  · simpa only [ContinuousWithinAt,ratio_at_four,Real.log_one,mul_zero] using hcor'

/-- The two expressions agree at the join, and their one-sided limits
at four are exactly the same value.
Math Workspace anchor: h-50ad93dc71fe6b80 -/
theorem farey_CDF_branches_join :
    fareyCDFLeftFormula 4=3/2-Real.log 2 ∧
    fareyCDFRightFormula 4=fareyCDFLeftFormula 4 ∧
    Tendsto fareyCDFLeftFormula (𝓝[<] (4:ℝ)) (𝓝 (3/2-Real.log 2)) ∧
    Tendsto fareyCDFRightFormula (𝓝[>] (4:ℝ)) (𝓝 (3/2-Real.log 2)) := by
  have hl : fareyCDFLeftFormula 4=3/2-Real.log 2 := by
    have h := farey_CDF_formula_values.2
    norm_num [fareyCDFFormula] at h
    exact h
  have hr : fareyCDFRightFormula 4=fareyCDFLeftFormula 4 := by
    unfold fareyCDFRightFormula
    rw [ratio_at_four,Real.log_one,alpha_at_four,beta_at_four]
    ring
  refine ⟨hl,hr,?_,?_⟩
  · simpa only [ContinuousWithinAt,hl] using left_cont.continuousWithinAt (s:=Iio (4:ℝ))
  · simpa only [ContinuousWithinAt,hr,hl] using right_cont.continuousWithinAt (s:=Ioi (4:ℝ))

end MathLibrary.ClassicalNumberTheory
