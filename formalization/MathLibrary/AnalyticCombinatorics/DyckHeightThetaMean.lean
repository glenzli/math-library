import MathLibrary.AnalyticCombinatorics.DyckHeightThetaLaw
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace MathLibrary.AnalyticCombinatorics
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

/-- The unweighted positive Gaussian half-series is bounded by a true
summable reciprocal-square series, uniformly in its positive parameter. Math Workspace anchor: h-a92de420e76dee09 -/
theorem dyckThetaPlainSum_bound (a : ℝ) (ha:0<a) :
    0≤(∑' n,dyckThetaPlainTerm a n) ∧
    (∑' n,dyckThetaPlainTerm a n)≤(1/a)*dyckInverseSquareSum := by
  have hterm (n:ℕ) : dyckThetaPlainTerm a n≤(1/a)*(1/((n:ℝ)+1)^2):=by
    let t:=a*((n:ℝ)+1)^2
    have ht : 0<t:=by unfold t; positivity
    have h : t≤Real.exp t:=by linarith [Real.add_one_le_exp t]
    have he : Real.exp (-t)≤1/t:=by
      rw [Real.exp_neg,←one_div]
      exact one_div_le_one_div_of_le ht h
    unfold dyckThetaPlainTerm
    rw [show -a*((n:ℝ)+1)^2= -t by unfold t; ring]
    calc
      _ ≤ 1/t:=he
      _ = _:=by unfold t; simp only [one_div,mul_inv]
  have hs := Summable.tsum_le_tsum hterm (dyckThetaPlainTerm_summable a ha)
    (dyckInverseSquare_summable.mul_left (1/a))
  rw [tsum_mul_left] at hs
  exact ⟨tsum_nonneg (fun _=>(Real.exp_pos _).le),hs⟩

/-- The actual truncated-tail primitive B(x)=x Σ exp(-k²x²)
on positive x, with its continuous endpoint value at 0. Math Workspace anchor: h-a92de420e76dee09 -/
def dyckThetaTailPrimitive (x : ℝ) : ℝ :=
  if 0<x then x*(∑' n,dyckThetaPlainTerm (x^2) n) else Real.sqrt Real.pi/2

/-- Math Workspace anchor: h-a92de420e76dee09 -/
theorem dyckThetaTailPrimitive_zero : dyckThetaTailPrimitive 0=Real.sqrt Real.pi/2 := by
  simp [dyckThetaTailPrimitive]

/-- Math Workspace anchor: h-a92de420e76dee09 -/
theorem dyckThetaTailPrimitive_tendsto_atTop :
    Tendsto dyckThetaTailPrimitive atTop (𝓝 0) := by
  have h : Tendsto (fun x:ℝ=>dyckInverseSquareSum/x) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul dyckInverseSquareSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [dyckThetaTailPrimitive,if_pos hx]
    exact mul_nonneg hx.le (dyckThetaPlainSum_bound _ (by positivity)).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [dyckThetaTailPrimitive,if_pos hx]
    calc
      _ ≤ x*((1/x^2)*dyckInverseSquareSum):=
        mul_le_mul_of_nonneg_left (dyckThetaPlainSum_bound _ (by positivity)).2 hx.le
      _ = _:=by field_simp

/-- The exact modular identity determines B's value at the positive
endpoint without an illegal swap of the sum and integral at x=0. Math Workspace anchor: h-a92de420e76dee09 -/
theorem dyckThetaTailPrimitive_transform (x : ℝ) (hx:0<x) :
    2*dyckThetaTailPrimitive x=Real.sqrt Real.pi*dyckThetaReal (Real.pi^2/x^2)-x := by
  have hπ : Real.sqrt Real.pi≠0:=by positivity
  rw [dyckThetaTailPrimitive,if_pos hx,dyckThetaReal_transform x hx]
  unfold dyckThetaReal
  field_simp
  ring

/-- Math Workspace anchor: h-a92de420e76dee09 -/
theorem dyckThetaTailPrimitive_continuousWithinAt_zero :
    ContinuousWithinAt dyckThetaTailPrimitive (Ici 0) 0 := by
  have hp : Real.pi≠0:=Real.pi_ne_zero
  have hbound (x:ℝ) (hx:0≤x) : |dyckThetaTailPrimitive x-Real.sqrt Real.pi/2|≤
      Real.sqrt Real.pi*(x^2/Real.pi^2*dyckInverseSquareSum)+x/2:=by
    rcases hx.eq_or_lt with rfl|hx
    · simp [dyckThetaTailPrimitive]
    have ht := dyckThetaTailPrimitive_transform x hx
    unfold dyckThetaReal at ht
    have he : dyckThetaTailPrimitive x-Real.sqrt Real.pi/2=
        Real.sqrt Real.pi*(∑' n,dyckThetaPlainTerm (Real.pi^2/x^2) n)-x/2:=by
      linarith
    rw [he]
    have hb := dyckThetaPlainSum_bound (Real.pi^2/x^2) (by positivity)
    have hn : 0≤Real.sqrt Real.pi*(∑' n,dyckThetaPlainTerm (Real.pi^2/x^2) n):=
      mul_nonneg (Real.sqrt_nonneg _) hb.1
    have hu : Real.sqrt Real.pi*(∑' n,dyckThetaPlainTerm (Real.pi^2/x^2) n)≤
        Real.sqrt Real.pi*(x^2/Real.pi^2*dyckInverseSquareSum):=by
      have hb' := hb.2
      rw [one_div_div] at hb'
      exact mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg _)
    exact abs_le.2 ⟨by linarith,by linarith⟩
  have hcont : Continuous (fun x:ℝ=>Real.sqrt Real.pi*(x^2/Real.pi^2*dyckInverseSquareSum)+x/2):=by fun_prop
  have hlim := (hcont.continuousWithinAt (s:=Ici 0) (x:=0)).tendsto
  have hlim' : Tendsto (fun x:ℝ=>Real.sqrt Real.pi*(x^2/Real.pi^2*dyckInverseSquareSum)+x/2)
      (𝓝[Ici 0] 0) (𝓝 0):=by simpa using hlim
  change Tendsto dyckThetaTailPrimitive (𝓝[Ici 0] 0) (𝓝 (dyckThetaTailPrimitive 0))
  rw [dyckThetaTailPrimitive_zero,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simpa [Real.norm_eq_abs] using hbound x hx

/-- Genuine differentiation of the convergent series on x>0,
reusing the local uniform derivative proof of Proposition 27.2. Math Workspace anchor: h-a92de420e76dee09 -/
theorem dyckThetaTailPrimitive_hasDerivAt (x : ℝ) (hx:0<x) :
    HasDerivAt dyckThetaTailPrimitive (∑' n,dyckThetaAlternateTerm x n) x := by
  have hd := (dyckThetaPlainSum_hasDerivAt (x^2) (by positivity)).comp x (hasDerivAt_pow 2 x)
  have h := (hasDerivAt_id x).mul hd
  have hsum : (∑' n,dyckThetaAlternateTerm x n)=
      (∑' n,dyckThetaPlainTerm (x^2) n)-(2*x^2)*(∑' n,dyckThetaGaussianTerm (x^2) n):=by
    simp_rw [dyckThetaAlternateTerm_eq]
    rw [Summable.tsum_sub (dyckThetaPlainTerm_summable _ (by positivity))
      ((dyckThetaGaussianTerm_summable _ (by positivity)).mul_left _),tsum_mul_left]
  have h' : HasDerivAt (fun y:ℝ=>y*(∑' n,dyckThetaPlainTerm (y^2) n))
      (∑' n,dyckThetaAlternateTerm x n) x:=by
    convert h using 1
    rw [hsum]
    dsimp only [Function.comp_apply,id_eq]
    norm_num
    ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact if_pos hy

/-- Math Workspace anchor: h-a92de420e76dee09 -/
theorem dyckThetaTail_antiderivative (x : ℝ) (hx:0<x) :
    HasDerivAt (fun y:ℝ=>(-2)*dyckThetaTailPrimitive y) (1-dyckThetaHeightSeries x) x := by
  have h := (dyckThetaTailPrimitive_hasDerivAt x hx).const_mul (-2)
  convert h using 1
  rw [dyckThetaHeightSeries_eq_alternate x hx]
  ring

/-- The book's exactly truncated tail integral on [a,∞), a>0:
2a Σ exp(-(ka)^2). Math Workspace anchor: h-a92de420e76dee09 -/
theorem dyckThetaTail_integral_truncated (a : ℝ) (ha:0<a) :
    (∫ x in Ioi a,1-dyckThetaHeightSeries x)=
      2*a*(∑' n,dyckThetaPlainTerm (a^2) n) := by
  have hder : ∀ x∈Ici a, HasDerivAt (fun y:ℝ=>(-2)*dyckThetaTailPrimitive y)
      (1-dyckThetaHeightSeries x) x:=fun x hx=>dyckThetaTail_antiderivative x (lt_of_lt_of_le ha hx)
  have ht : Tendsto (fun y:ℝ=>(-2)*dyckThetaTailPrimitive y) atTop (𝓝 0):=by
    simpa only [mul_zero] using dyckThetaTailPrimitive_tendsto_atTop.const_mul (-2)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hder
    (dyckHeightTail_integrable.mono_set (Ioi_subset_Ioi ha.le)) ht,
    dyckThetaTailPrimitive,if_pos ha]
  ring

/-- Genuine improper-integral evaluation at the continuous right
endpoint. Termwise integration from zero is not used. Math Workspace anchor: h-a92de420e76dee09 -/
theorem dyckThetaTail_integral :
    (∫ x in Ioi (0:ℝ),1-dyckThetaHeightSeries x)=Real.sqrt Real.pi := by
  have hc := dyckThetaTailPrimitive_continuousWithinAt_zero.const_mul (-2:ℝ)
  have hder : ∀ x∈Ioi 0,HasDerivAt (fun y:ℝ=>(-2)*dyckThetaTailPrimitive y)
      (1-dyckThetaHeightSeries x) x:=fun x hx=>dyckThetaTail_antiderivative x hx
  have ht : Tendsto (fun y:ℝ=>(-2)*dyckThetaTailPrimitive y) atTop (𝓝 0):=by
    simpa only [mul_zero] using dyckThetaTailPrimitive_tendsto_atTop.const_mul (-2)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hder dyckHeightTail_integrable ht,
    dyckThetaTailPrimitive_zero]
  ring

/-- Complete Ex27.4: the actual expectation of the nonnegative
random variable distributed by the proved theta law equals √π. Math Workspace anchor: h-a92de420e76dee09 -/
theorem dyckHeightLimitMeasure_mean :
    (∫ x:ℝ,x ∂dyckHeightLimitMeasure)=Real.sqrt Real.pi := by
  rw [dyckHeightLimitMeasure_mean_eq_tail,dyckThetaTail_integral]

end
end MathLibrary.AnalyticCombinatorics
