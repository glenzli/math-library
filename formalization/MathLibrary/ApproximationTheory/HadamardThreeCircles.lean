import MathLibrary.ApproximationTheory.LejaAnalytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.HadamardThreeCircles
open Set Filter Polynomial Complex Metric
open MathLibrary.ApproximationTheory.LejaAnalytic
open scoped BigOperators Topology
noncomputable section

def cTheta (r s R:ℝ):ℝ:=Real.log (R/s)/Real.log (R/r)
def cLambda (r R A B:ℝ):ℝ:=(Real.log B-Real.log A)/Real.log (R/r)
def cAnn (r R:ℝ):Set ℂ:=closedBall 0 R ∩ (ball 0 r)ᶜ

theorem c_theta {r s R:ℝ}(hr:0<r)(hrs:r<s)(hsR:s<R):
    0<cTheta r s R ∧ cTheta r s R<1:=by
  have hs:0<s:=hr.trans hrs
  have hR:0<R:=hs.trans hsR
  unfold cTheta
  rw [Real.log_div hR.ne' hs.ne',Real.log_div hR.ne' hr.ne']
  have h1:=Real.log_lt_log hr hrs
  have h2:=Real.log_lt_log hs hsR
  constructor
  · exact div_pos (by linarith) (by linarith)
  · exact (div_lt_one (by linarith)).mpr (by linarith)

theorem c_ann_closed (r R:ℝ):IsClosed (cAnn r R):=
  isClosed_closedBall.inter isOpen_ball.isClosed_compl

theorem c_ann_frontier (r R:ℝ):frontier (cAnn r R)⊆sphere (0:ℂ) r∪sphere 0 R:=by
  intro z hz
  have h:=frontier_inter_subset (closedBall (0:ℂ) R) ((ball 0 r)ᶜ) hz
  rcases h with h | h
  · exact Or.inr (frontier_closedBall_subset_sphere h.1)
  · have he:=h.2
    rw [frontier_compl] at he
    exact Or.inl (frontier_ball_subset_sphere he)

theorem c_ann_ne_zero {r R:ℝ}(hr:0<r)(z:ℂ)(hz:z∈cAnn r R):z≠0:=by
  intro h
  exact hz.2 (by simp [h,hr])

theorem c_circle_max {s R:ℝ}(hs:0≤s)(hsR:s≤R)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)):
    0≤aM f s ∧ ∃ ζ∈sphere (0:ℂ) s,‖f ζ‖=aM f s ∧ ∀ w∈sphere (0:ℂ) s,‖f w‖≤aM f s:=by
  have hne:(sphere (0:ℂ) s).Nonempty:=⟨(s:ℂ),by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]⟩
  have hsubset:sphere (0:ℂ) s⊆closedBall 0 R:=fun w hw=>
    closedBall_subset_closedBall hsR (sphere_subset_closedBall hw)
  obtain ⟨ζ,hζ,hmax⟩:=(isCompact_sphere (0:ℂ) s).exists_isMaxOn hne (hf.continuousOn.mono hsubset).norm
  have hB:BddAbove {v:ℝ | ∃ z∈sphere (0:ℂ) s,‖f z‖=v}:=⟨_,by rintro v ⟨w,hw,rfl⟩;exact hmax hw⟩
  have hS:({v:ℝ | ∃ z∈sphere (0:ℂ) s,‖f z‖=v}:Set ℝ).Nonempty:=⟨_,ζ,hζ,rfl⟩
  have hZ:‖f ζ‖=aM f s:=le_antisymm (le_csSup hB ⟨_,hζ,rfl⟩)
    (csSup_le hS (by rintro v ⟨w,hw,rfl⟩;exact hmax hw))
  exact ⟨hZ ▸ norm_nonneg (f ζ),ζ,hζ,hZ,fun w hw=>hZ ▸ hmax hw⟩

theorem c_disk_bound {r R:ℝ}(hr:0≤r)(hrR:r≤R)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall 0 R))(z:ℂ)(hz:z∈closedBall (0:ℂ) r):
    ‖f z‖≤aM f r:=by
  have hd:DifferentiableOn ℂ f (closedBall (0:ℂ) r):=hf.mono (closedBall_subset_closedBall hrR)
  have hd':DifferentiableOn ℂ f (closure (closedBall (0:ℂ) r)):=by rwa [isClosed_closedBall.closure_eq]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hd'.diffContOnCl
  · intro w hw
    exact (c_circle_max hr hrR f hf).2.choose_spec.2.2 w (frontier_closedBall_subset_sphere hw)
  · exact subset_closure hz

theorem c_integer_norm {r s R:ℝ}(hr:0<r)(hrs:r<s)(hsR:s<R)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)){A B:ℝ}(_hA:0≤A)(_hB:0≤B)
    (ha:∀ z∈sphere (0:ℂ) r,‖f z‖≤A)(hb:∀ z∈sphere (0:ℂ) R,‖f z‖≤B)
    (a:ℤ)(b:ℕ)(z:ℂ)(hz:z∈sphere (0:ℂ) s):
    ‖f z‖^b*s^(-a)≤max (A^b*r^(-a)) (B^b*R^(-a)):=by
  let F:ℂ→ℂ:=fun w=>f w^b*w^(-a)
  have hd:DifferentiableOn ℂ F (cAnn r R):=
    ((hf.mono inter_subset_left).pow b).mul (differentiable_id.differentiableOn.zpow
      (Or.inl fun w hw=>c_ann_ne_zero hr w hw))
  have hbnd:Bornology.IsBounded (cAnn r R):=isBounded_closedBall.subset inter_subset_left
  have hbound:∀ w∈frontier (cAnn r R),‖F w‖≤max (A^b*r^(-a)) (B^b*R^(-a)):=by
    intro w hw
    rcases c_ann_frontier r R hw with hw | hw
    · have hwr:‖w‖=r:=by simpa [Metric.mem_sphere,dist_zero_right] using hw
      change ‖f w^b*w^(-a)‖≤_
      rw [norm_mul,norm_pow,norm_zpow,hwr]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha w hw) _) (zpow_nonneg hr.le _)).trans
        (le_max_left _ _)
    · have hwR:‖w‖=R:=by simpa [Metric.mem_sphere,dist_zero_right] using hw
      have hR:0<R:=hr.trans (hrs.trans hsR)
      change ‖f w^b*w^(-a)‖≤_
      rw [norm_mul,norm_pow,norm_zpow,hwR]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb w hw) _) (zpow_nonneg hR.le _)).trans
        (le_max_right _ _)
  have hzN:‖z‖=s:=by simpa [Metric.mem_sphere,dist_zero_right] using hz
  have hzA:z∈cAnn r R:=by
    refine ⟨closedBall_subset_closedBall hsR.le (sphere_subset_closedBall hz),?_⟩
    simp [Metric.mem_ball,dist_zero_right,hzN,not_lt.mpr hrs.le]
  have hd':DifferentiableOn ℂ F (closure (cAnn r R)):=by rwa [(c_ann_closed r R).closure_eq]
  have H:=Complex.norm_le_of_forall_mem_frontier_norm_le hbnd hd'.diffContOnCl hbound (subset_closure hzA)
  simpa [F,norm_pow,norm_zpow,hzN] using H

theorem c_log_power {x t:ℝ}(hx:0<x)(ht:0<t)(a:ℤ){b:ℕ}(hb:0<b):
    Real.log (x^b*t^(-a))=(b:ℝ)*(Real.log x-((a:ℝ)/(b:ℝ))*Real.log t):=by
  have hbR:(b:ℝ)≠0:=Nat.cast_ne_zero.mpr hb.ne'
  rw [Real.log_mul (pow_ne_zero _ hx.ne') (zpow_ne_zero _ ht.ne'),Real.log_pow,Real.log_zpow,Int.cast_neg]
  field_simp [hbR]
  ring

theorem c_rational_log {r s R:ℝ}(hr:0<r)(hrs:r<s)(hsR:s<R)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)){A B:ℝ}(hA:0<A)(hB:0<B)
    (ha:∀ z∈sphere (0:ℂ) r,‖f z‖≤A)(hb:∀ z∈sphere (0:ℂ) R,‖f z‖≤B)
    (a:ℤ){b:ℕ}(hb0:0<b)(z:ℂ)(hz:z∈sphere (0:ℂ) s)(hz0:0<‖f z‖):
    Real.log ‖f z‖-((a:ℝ)/(b:ℝ))*Real.log s≤
      max (Real.log A-((a:ℝ)/(b:ℝ))*Real.log r) (Real.log B-((a:ℝ)/(b:ℝ))*Real.log R):=by
  have hs:0<s:=hr.trans hrs
  have hR:0<R:=hs.trans hsR
  have hbr:0<(b:ℝ):=by exact_mod_cast hb0
  have H:=c_integer_norm hr hrs hsR f hf hA.le hB.le ha hb a b z hz
  have hP:0<‖f z‖^b*s^(-a):=mul_pos (pow_pos hz0 _) (zpow_pos hs _)
  rcases le_total (A^b*r^(-a)) (B^b*R^(-a)) with hAB | hBA
  · rw [max_eq_right hAB] at H
    have Hlog:=Real.log_le_log hP H
    rw [c_log_power hz0 hs a hb0,c_log_power hB hR a hb0] at Hlog
    exact (le_of_mul_le_mul_left Hlog hbr).trans (le_max_right _ _)
  · rw [max_eq_left hBA] at H
    have Hlog:=Real.log_le_log hP H
    rw [c_log_power hz0 hs a hb0,c_log_power hA hr a hb0] at Hlog
    exact (le_of_mul_le_mul_left Hlog hbr).trans (le_max_left _ _)

theorem c_real_log {r s R:ℝ}(hr:0<r)(hrs:r<s)(hsR:s<R)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)){A B:ℝ}(hA:0<A)(hB:0<B)
    (ha:∀ z∈sphere (0:ℂ) r,‖f z‖≤A)(hb:∀ z∈sphere (0:ℂ) R,‖f z‖≤B)
    (z:ℂ)(hz:z∈sphere (0:ℂ) s)(hz0:0<‖f z‖)(l:ℝ):
    Real.log ‖f z‖-l*Real.log s≤max (Real.log A-l*Real.log r) (Real.log B-l*Real.log R):=by
  refine (Rat.denseRange_cast (𝕜:=ℝ)).induction_on l ?_ ?_
  · apply isClosed_le
    · fun_prop
    · fun_prop
  · intro q
    rw [Rat.cast_def]
    exact c_rational_log hr hrs hsR f hf hA hB ha hb q.num (Rat.den_pos q) z hz hz0

theorem c_log_equalized {r s R A B:ℝ}(hr:0<r)(hrs:r<s)(hsR:s<R)(_hA:0<A)(_hB:0<B):
    Real.log A-cLambda r R A B*Real.log r=Real.log B-cLambda r R A B*Real.log R ∧
    Real.log A+cLambda r R A B*(Real.log s-Real.log r)=
       cTheta r s R*Real.log A+(1-cTheta r s R)*Real.log B:=by
  have hs:0<s:=hr.trans hrs
  have hR:0<R:=hs.trans hsR
  have hd:Real.log R-Real.log r≠0:=ne_of_gt (sub_pos.mpr (Real.log_lt_log hr (hrs.trans hsR)))
  unfold cLambda cTheta
  rw [Real.log_div hR.ne' hr.ne',Real.log_div hR.ne' hs.ne']
  constructor
  · field_simp [hd]
    ring
  · field_simp [hd]
    ring

/-- Math Workspace anchor: h-ccf00351660bed16
真实环域上的全纯 F(z)=f(z)^b z^(−a)（a∈ℤ,b>0），实际最大模乘权不等式；有理 a/b 的对数权重不等式经 Rat.denseRange_cast 的闭性极限扩展全部实指数；等化两端得严格三圆不等式。 -/
theorem c_positive_bound {r s R:ℝ}(hr:0<r)(hrs:r<s)(hsR:s<R)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)){A B:ℝ}(hA:0<A)(hB:0<B)
    (ha:∀ z∈sphere (0:ℂ) r,‖f z‖≤A)(hb:∀ z∈sphere (0:ℂ) R,‖f z‖≤B)
    (z:ℂ)(hz:z∈sphere (0:ℂ) s):
    ‖f z‖≤A^(cTheta r s R)*B^(1-cTheta r s R):=by
  by_cases hz0:0<‖f z‖
  · have H:=c_real_log hr hrs hsR f hf hA hB ha hb z hz hz0 (cLambda r R A B)
    obtain ⟨h1,h2⟩:=c_log_equalized hr hrs hsR hA hB
    rw [←h1,max_self] at H
    have hbnd:Real.log ‖f z‖≤cTheta r s R*Real.log A+(1-cTheta r s R)*Real.log B:=by
      linarith
    rw [Real.rpow_def_of_pos hA,Real.rpow_def_of_pos hB,←Real.exp_add,←Real.exp_log hz0,Real.exp_le_exp]
    linarith
  · have he:‖f z‖=0:=le_antisymm (le_of_not_gt hz0) (norm_nonneg _)
    rw [he]
    exact mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB.le _)

theorem c_nonnegative_bound {r s R:ℝ}(hr:0<r)(hrs:r<s)(hsR:s<R)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)){A B:ℝ}(hA:0≤A)(hB:0≤B)
    (ha:∀ z∈sphere (0:ℂ) r,‖f z‖≤A)(hb:∀ z∈sphere (0:ℂ) R,‖f z‖≤B)
    (z:ℂ)(hz:z∈sphere (0:ℂ) s):
    ‖f z‖≤A^(cTheta r s R)*B^(1-cTheta r s R):=by
  obtain ⟨ht,ht'⟩:=c_theta hr hrs hsR
  have hc:Continuous (fun δ:ℝ=>(A+δ)^(cTheta r s R)*(B+δ)^(1-cTheta r s R)):=
    ((continuous_const.add continuous_id).rpow_const (fun _=>Or.inr ht.le)).mul
      ((continuous_const.add continuous_id).rpow_const (fun _=>Or.inr (sub_nonneg.mpr ht'.le)))
  have hT:Tendsto (fun δ:ℝ=>(A+δ)^(cTheta r s R)*(B+δ)^(1-cTheta r s R))
    (𝓝[>] (0:ℝ)) (𝓝 (A^(cTheta r s R)*B^(1-cTheta r s R))):=by
    simpa only [add_zero] using (hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply ge_of_tendsto hT
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi (0:ℝ))] with δ hδ
  have hδ':0<δ:=hδ
  exact c_positive_bound hr hrs hsR f hf (by linarith) (by linarith)
    (fun w hw=>(ha w hw).trans (by linarith)) (fun w hw=>(hb w hw).trans (by linarith)) z hz

/-- Math Workspace anchor: h-a80384eefd93b94c
真实球面最大模 aM 对所有 0<r<s<R 满足 M(s)≤M(r)^θ M(R)^{1−θ}，θ=log(R/s)/log(R/r)∈(0,1)；若闭外盘有非零值，则每个正半径 t≤R 最大模严格为正。 -/
theorem c_three_circle {r s R:ℝ}(hr:0<r)(hrs:r<s)(hsR:s<R)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)):
    aM f s≤(aM f r)^(cTheta r s R)*(aM f R)^(1-cTheta r s R):=by
  obtain ⟨hA,_,_,_,hAup⟩:=c_circle_max hr.le (hrs.trans hsR).le f hf
  obtain ⟨hB,_,_,_,hBup⟩:=c_circle_max (hr.trans (hrs.trans hsR)).le le_rfl f hf
  obtain ⟨_,z,hz,he,_⟩:=c_circle_max (hr.trans hrs).le hsR.le f hf
  rw [←he]
  exact c_nonnegative_bound hr hrs hsR f hf hA hB hAup hBup z hz

theorem c_zero_small {r R:ℝ}(hr:0<r)(hrR:r≤R)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall 0 R))(hM:aM f r=0):
    EqOn f (fun _=>0) (closedBall (0:ℂ) R):=by
  have hR:0<R:=hr.trans_le hrR
  have he:EqOn f (fun _=>0) (ball (0:ℂ) R):=by
    intro z hz
    have hzR:‖z‖<R:=by simpa [Metric.mem_ball,dist_zero_right] using hz
    by_cases hz':‖z‖≤r
    · have h:=c_disk_bound hr.le hrR f hf z (by simpa [Metric.mem_closedBall,dist_zero_right] using hz')
      rw [hM] at h
      exact norm_le_zero_iff.mp h
    · have hs:r<‖z‖:=lt_of_not_ge hz'
      obtain ⟨hA,_,_,_,hAup⟩:=c_circle_max hr.le hrR f hf
      obtain ⟨hB,_,_,_,hBup⟩:=c_circle_max hR.le le_rfl f hf
      have H:=c_nonnegative_bound hr hs hzR f hf hA hB hAup hBup z (by simp)
      rw [hM,Real.zero_rpow (c_theta hr hs hzR).1.ne',zero_mul] at H
      exact norm_le_zero_iff.mp H
  apply he.of_subset_closure hf.continuousOn continuousOn_const ball_subset_closedBall
  rw [closure_ball _ hR.ne']

theorem c_circle_positive {r R:ℝ}(hr:0<r)(hrR:r≤R)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall 0 R))(hn:∃ z∈closedBall (0:ℂ) R,f z≠0):
    0<aM f r:=by
  have h0:0≤aM f r:=(c_circle_max hr.le hrR f hf).1
  by_contra! h
  obtain ⟨z,hz,hz0⟩:=hn
  exact hz0 (c_zero_small hr hrR f hf (le_antisymm h h0) hz)

end
end MathLibrary.ApproximationTheory.HadamardThreeCircles
