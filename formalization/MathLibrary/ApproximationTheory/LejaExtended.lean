import MathLibrary.ApproximationTheory.LejaAnalytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.LejaExtended
open Set Filter Polynomial Complex Metric
open MathLibrary.ApproximationTheory.DyadicLeja MathLibrary.ApproximationTheory.LejaAnalytic
open scoped BigOperators Topology
noncomputable section

def dPlus (u:ℝ):ℝ:=∏' k:ℕ,(1+u^(2^k))
def dDisk (r:ℝ):Set ℂ:=closedBall 0 r
def dWMax (n:ℕ)(r:ℝ):ℝ:=sSup {t | ∃ z∈dDisk r,‖lVal lSeq n z‖=t}

theorem d_disk_mem (r:ℝ)(z:ℂ):z∈dDisk r↔‖z‖≤r:=by simp [dDisk,Metric.mem_closedBall,dist_zero_right]

theorem d_telescoping (u:ℝ)(m:ℕ):
    (1-u)*∏ k∈Finset.range m,(1+u^(2^k))=1-u^(2^m):=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [Finset.prod_range_succ,←mul_assoc,ih,pow_succ,pow_mul]
    ring
theorem d_telescoping_inclusive (u:ℝ)(m:ℕ):
    (1-u)*∏ k∈Finset.range (m+1),(1+u^(2^k))=1-u^(2^(m+1)):=d_telescoping u (m+1)

theorem d_power_summable {u:ℝ}(hu:0<u)(hu':u<1):Summable (fun k:ℕ=>u^(2^k)):=by
  have h:1<u⁻¹:=(one_lt_inv₀ hu).mpr hu'
  have hs:=l_u_summable h
  change Summable (fun k:ℕ=>(u⁻¹)⁻¹^(2^k)) at hs
  simpa only [inv_inv] using hs
theorem d_plus_hasProd {u:ℝ}(hu:0<u)(hu':u<1):HasProd (fun k:ℕ=>1+u^(2^k)) (dPlus u):=by
  have h:=Real.summable_log_one_add_of_summable (d_power_summable hu hu')
  exact (Real.multipliable_of_summable_log (fun k=>by positivity) h).hasProd
theorem d_power_tendsto {u:ℝ}(hu:0<u)(hu':u<1):
    Tendsto (fun m:ℕ=>u^(2^m)) atTop (𝓝 0):=by
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hu.le hu').comp (tendsto_pow_atTop_atTop_of_one_lt (by decide:1<(2:ℕ)))
/-- Math Workspace anchor: h-d92c5cc5a7ba7473
真实有限乘积望远镜恒等式和实际无穷乘积精确值 (1−u)⁻¹；对任意 r>1 的 Leja 前缀最大模上界。 -/
theorem d_plus_identity {u:ℝ}(hu:0<u)(hu':u<1):dPlus u=(1-u)⁻¹:=by
  have hP: Tendsto (fun m:ℕ=>(1-u)*∏ k∈Finset.range m,(1+u^(2^k))) atTop (𝓝 ((1-u)*dPlus u)):=
    (d_plus_hasProd hu hu').tendsto_prod_nat.const_mul (1-u)
  have hQ:Tendsto (fun m:ℕ=>(1-u)*∏ k∈Finset.range m,(1+u^(2^k))) atTop (𝓝 1):=by
    simp_rw [d_telescoping]
    simpa using tendsto_const_nhds.sub (d_power_tendsto hu hu')
  have he:=tendsto_nhds_unique hP hQ
  have hne:1-u≠0:=by linarith
  apply (mul_left_cancel₀ hne)
  rw [he,mul_inv_cancel₀ hne]

theorem d_plus_finite_le {u:ℝ}(hu:0<u)(hu':u<1)(S:Finset ℕ):
    ∏ k∈S,(1+u^(2^k))≤dPlus u:=by
  apply ge_of_tendsto (d_plus_hasProd hu hu').tendsto_prod_nat
  obtain ⟨m,hm⟩:=Finset.exists_nat_subset_range S
  filter_upwards [eventually_ge_atTop m] with n hn
  exact Finset.prod_le_prod_of_subset_of_one_le (hm.trans (Finset.range_mono hn))
    (fun k _=>by positivity) (fun k _ _=>le_add_of_nonneg_right (pow_nonneg hu.le _))

theorem d_factor_upper {r:ℝ}(hr:1<r)(n:ℕ)(z:ℂ)(hz:z∈dDisk r):
    ‖lVal lSeq n z‖≤r^n*dPlus (r⁻¹):=by
  have hpos:0<r:=by linarith
  obtain ⟨η,hη,hfac⟩:=l_eval_factorization n
  rw [hfac,norm_prod]
  calc _≤∏ k∈lBits n,(r^(2^k)+1):=by
          apply Finset.prod_le_prod
          · intro k _
            exact norm_nonneg _
          · intro k hk
            refine (norm_sub_le _ _).trans ?_
            rw [norm_pow,hη k hk]
            exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) ((d_disk_mem r z).mp hz) _) 1
       _=r^n*(∏ k∈lBits n,(1+(r⁻¹)^(2^k))):=by
          have hp:r^n=∏ k∈lBits n,r^(2^k):=by rw [Finset.prod_pow_eq_pow_sum,l_bits_sum]
          rw [hp,←Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro k _
          rw [inv_pow]
          field_simp [pow_ne_zero _ hpos.ne']
       _≤_:=mul_le_mul_of_nonneg_left (d_plus_finite_le (inv_pos.mpr hpos) (inv_lt_one_of_one_lt₀ hr) _) (by positivity)

theorem d_w_upper {r:ℝ}(hr:1<r)(n:ℕ)(z:ℂ)(hz:z∈dDisk r):
    ‖lVal lSeq n z‖≤r^(n+1)/(r-1):=by
  have hpos:0<r:=by linarith
  refine (d_factor_upper hr n z hz).trans_eq ?_
  rw [d_plus_identity (inv_pos.mpr hpos) (inv_lt_one_of_one_lt₀ hr),pow_succ]
  field_simp [hpos.ne',show r-1≠0 by linarith]

theorem d_w_sup {r:ℝ}(hr:1<r)(n:ℕ):dWMax n r≤r^(n+1)/(r-1):=by
  apply csSup_le
  · exact ⟨_,0,(d_disk_mem _ _).mpr (by simp;linarith),rfl⟩
  · rintro t ⟨z,hz,rfl⟩
    exact d_w_upper hr n z hz
/-- Math Workspace anchor: h-6b21550dd46bc00a
真实任意 Leja 前缀在半径 r>1 闭圆盘上的 supremum 上界 r^{n+1}/(r−1)，外圆 R>r 的下界 C_R Rⁿ 同时成立。 -/
theorem d_two_sided {r R:ℝ}(hr:1<r)(hR:r<R)(n:ℕ):
    dWMax n r≤r^(n+1)/(r-1) ∧ ∀ ζ:ℂ,‖ζ‖=R→R^n*lC R≤‖lVal lSeq n ζ‖:=
  ⟨d_w_sup hr n,fun ζ hζ=>l_external (hr.trans hR) n ζ hζ⟩

-- The actual extended-disk remainder retains the original Lagrange interpolation.
def dErr (f:ℂ→ℂ)(n:ℕ)(r:ℝ):ℝ:=sSup {t | ∃ z∈dDisk r,‖f z-aEval f n z‖=t}
def dConst (f:ℂ→ℂ)(r R:ℝ):ℝ:=R*aM f R*r/((R-r)*(r-1)*lC R)
def dDerivErr (f:ℂ→ℂ)(n j:ℕ):ℝ:=
  sSup {t | ∃ z∈lDisk,‖iteratedDeriv j f z-iteratedDeriv j (aEval f n) z‖=t}

theorem d_outside_ne {r R:ℝ}(hR:r<R)(ζ z:ℂ)(hζ:ζ∈sphere (0:ℂ) R)(hz:z∈dDisk r):ζ≠z:=by
  have h:‖ζ‖=R:=by simpa [Metric.mem_sphere,dist_zero_right] using hζ
  have hz':‖z‖≤r:=(d_disk_mem r z).mp hz
  intro he;rw [he] at h;linarith
theorem d_inside {r R:ℝ}(hR:r<R)(z:ℂ)(hz:z∈dDisk r):z∈ball (0:ℂ) R:=by
  rw [Metric.mem_ball,dist_zero_right]
  exact ((d_disk_mem _ _).mp hz).trans_lt hR

theorem d_partial_fraction {r R:ℝ}{n:ℕ}(hr:1<r)(hR:r<R)(hn:0<n)(ζ z:ℂ)
    (hζ:ζ∈sphere (0:ℂ) R)(hz:z∈dDisk r):
    lVal lSeq n z/(lVal lSeq n ζ*(ζ-z))=
      (ζ-z)⁻¹-∑ j∈Finset.range n,(ζ-lSeq j)⁻¹*(aBasis n j).eval z:=by
  have hv:=a_outside_nonzero (hr.trans hR) n ζ hζ
  have hne:=sub_ne_zero.mpr (d_outside_ne hR ζ z hζ hz)
  have H:=a_div_eval n ζ z
  have hq:(aDiv n ζ).eval z=(lVal lSeq n ζ-lVal lSeq n z)/(ζ-z):=by
    apply (eq_div_iff hne).mpr
    linear_combination -H
  have he:=congrArg (Polynomial.eval z) (a_resolvent_interp (hr.trans hR) hn ζ hζ)
  change (aResolvent n ζ).eval z=aEval (fun w=>(ζ-w)⁻¹) n z at he
  rw [a_eval_sum] at he
  simp only [aResolvent,eval_mul,eval_C,hq] at he
  rw [←he]
  field_simp [hv,hne]
  ring
theorem d_kernel_partial_fraction {r R:ℝ}{n:ℕ}(hr:1<r)(hR:r<R)(hn:0<n)
    (f:ℂ→ℂ)(ζ z:ℂ)(hζ:ζ∈sphere (0:ℂ) R)(hz:z∈dDisk r):
    aKernel f n z ζ=f ζ/(ζ-z)-∑ j∈Finset.range n,(aBasis n j).eval z*(f ζ/(ζ-lSeq j)):=by
  unfold aKernel
  rw [mul_div_assoc,d_partial_fraction hr hR hn ζ z hζ hz,mul_sub,Finset.mul_sum]
  simp only [div_eq_mul_inv]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem d_cauchy {r R:ℝ}(hR:r<R)(f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))
    (z:ℂ)(hz:z∈dDisk r):
    (∮ ζ in C((0:ℂ),R), f ζ/(ζ-z))=2*(Real.pi:ℂ)*I*f z:=by
  simpa only [div_eq_inv_mul,smul_eq_mul] using hf.circleIntegral_sub_inv_smul (d_inside hR z hz)
theorem d_cauchy_integrable {r R:ℝ}(hr:1<r)(hR:r<R)(f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))
    (z:ℂ)(hz:z∈dDisk r):CircleIntegrable (fun ζ=>f ζ/(ζ-z)) 0 R:=by
  apply ContinuousOn.circleIntegrable (by linarith:0≤R)
  exact (hf.continuousOn.mono a_sphere_subset).div (continuousOn_id.sub continuousOn_const)
    (fun ζ hζ=>sub_ne_zero.mpr (d_outside_ne hR ζ z hζ hz))

theorem d_contour {r R:ℝ}{n:ℕ}(hr:1<r)(hR:r<R)(hn:0<n)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))(z:ℂ)(hz:z∈dDisk r):
    f z-aEval f n z=(2*(Real.pi:ℂ)*I)⁻¹*(∮ ζ in C((0:ℂ),R),aKernel f n z ζ):=by
  have hconst:(2*(Real.pi:ℂ)*I:ℂ)≠0:=by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hInt:∀ j∈Finset.range n,CircleIntegrable
      (fun ζ=>(aBasis n j).eval z*(f ζ/(ζ-lSeq j))) 0 R:=by
    intro j _
    exact (a_cauchy_integrable (hr.trans hR) f hf (lSeq j) (a_node_mem j)).const_fun_smul
      (a:=(aBasis n j).eval z)
  have he:(∮ ζ in C((0:ℂ),R),aKernel f n z ζ)=
      ∮ ζ in C((0:ℂ),R),f ζ/(ζ-z)-∑ j∈Finset.range n,(aBasis n j).eval z*(f ζ/(ζ-lSeq j)):=by
    apply circleIntegral.integral_congr (by linarith)
    intro ζ hζ;exact d_kernel_partial_fraction hr hR hn f ζ z hζ hz
  rw [he,circleIntegral.integral_sub (d_cauchy_integrable hr hR f hf z hz) (CircleIntegrable.fun_sum _ hInt),
    circleIntegral.integral_fun_sum hInt,d_cauchy hR f hf z hz]
  have hsum:(∑ j∈Finset.range n,∮ ζ in C((0:ℂ),R),(aBasis n j).eval z*(f ζ/(ζ-lSeq j)))=
      (2*(Real.pi:ℂ)*I)*aEval f n z:=by
    rw [a_eval_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [circleIntegral.integral_const_mul,a_cauchy (hr.trans hR) f hf (lSeq j) (a_node_mem j)]
    ring
  rw [hsum]
  field_simp [hconst]

theorem d_const_nonneg {r R:ℝ}(hr:1<r)(hR:r<R)(f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    0≤dConst f r R:=by
  have hM:0≤aM f R:=(a_circle_M (hr.trans hR) f hf).1
  have hC:0<lC R:=l_C_pos (hr.trans hR)
  unfold dConst
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hM) (by linarith))
    (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hC.le)

theorem d_kernel_bound {r R:ℝ}{n:ℕ}(hr:1<r)(hR:r<R)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))(z ζ:ℂ)
    (hz:z∈dDisk r)(hζ:ζ∈sphere (0:ℂ) R):
    ‖aKernel f n z ζ‖≤aM f R*(r^(n+1)/(r-1))/(R^n*lC R*(R-r)):=by
  have hR0:0<R:=by linarith
  have hC:=l_C_pos (hr.trans hR)
  have hζR:‖ζ‖=R:=by simpa [Metric.mem_sphere,dist_zero_right] using hζ
  have hnear:R-r≤‖ζ-z‖:=by
    have h:=norm_sub_norm_le ζ z
    rw [hζR] at h
    linarith [(d_disk_mem _ _).mp hz]
  have hm:‖f ζ‖≤aM f R:=(a_circle_M (hr.trans hR) f hf).2.choose_spec.2.2 ζ hζ
  have hM:0≤aM f R:=(a_circle_M (hr.trans hR) f hf).1
  have hp:=d_w_upper hr n z hz
  have hw:=l_external (hr.trans hR) n ζ hζR
  have hden:0<R^n*lC R*(R-r):=mul_pos (mul_pos (pow_pos hR0 _) hC) (by linarith)
  unfold aKernel
  rw [norm_div,norm_mul,norm_mul]
  have h1:=div_le_div_of_nonneg_right (mul_le_mul hm hp (norm_nonneg _) hM) hden.le
  have hd:R^n*lC R*(R-r)≤‖lVal lSeq n ζ‖*‖ζ-z‖:=
    mul_le_mul hw hnear (by linarith) (norm_nonneg _)
  exact (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg (f ζ)) (norm_nonneg _)) hden hd).trans h1

theorem d_point_error {r R:ℝ}{n:ℕ}(hr:1<r)(hR:r<R)(hn:0<n)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))(z:ℂ)(hz:z∈dDisk r):
    ‖f z-aEval f n z‖≤dConst f r R*(r/R)^n:=by
  have h:=circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (c:=(0:ℂ)) (R:=R) (C:=aM f R*(r^(n+1)/(r-1))/(R^n*lC R*(R-r)))
    (by linarith) (fun ζ hζ=>d_kernel_bound hr hR f hf z ζ hz hζ)
  rw [d_contour hr hR hn f hf z hz]
  rw [smul_eq_mul] at h
  refine h.trans_eq ?_
  unfold dConst
  rw [div_pow,pow_succ]
  field_simp [show R≠0 by linarith,ne_of_gt (l_C_pos (hr.trans hR)),show r-1≠0 by linarith,show R-r≠0 by linarith]

theorem d_error_sup {r R:ℝ}{n:ℕ}(hr:1<r)(hR:r<R)(hn:0<n)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    dErr f n r≤dConst f r R*(r/R)^n:=by
  apply csSup_le
  · exact ⟨_,0,(d_disk_mem _ _).mpr (by simp;linarith),rfl⟩
  · rintro t ⟨z,hz,rfl⟩
    exact d_point_error hr hR hn f hf z hz

theorem d_small_disk {r:ℝ}(z:ℂ)(hz:z∈lDisk):closedBall z (r-1)⊆dDisk r:=by
  intro w hw
  have hdist:‖w-z‖≤r-1:=by simpa [Metric.mem_closedBall,dist_eq_norm] using hw
  have h:=norm_add_le (w-z) z
  rw [sub_add_cancel] at h
  apply (d_disk_mem _ _).mpr
  linarith [(l_disk_mem _).mp hz]

theorem d_deriv_point {r R:ℝ}{n:ℕ}(hr:1<r)(hR:r<R)(hn:0<n)(j:ℕ)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))(z:ℂ)(hz:z∈lDisk):
    ‖iteratedDeriv j f z-iteratedDeriv j (aEval f n) z‖≤
      (j.factorial:ℝ)/(r-1)^j*dConst f r R*(r/R)^n:=by
  let g:ℂ→ℂ:=fun w=>f w-aEval f n w
  have hfB:DifferentiableOn ℂ f (ball (0:ℂ) R):=hf.mono ball_subset_closedBall
  have hzB:=a_inside (hr.trans hR) z hz
  have hfC:ContDiffAt ℂ j f z:=(hfB.analyticOnNhd isOpen_ball z hzB).contDiffAt
  have hpC:ContDiffAt ℂ j (aEval f n) z:=by
    change ContDiffAt ℂ j (fun w=>(aInterp f n).eval w) z
    have hP:DifferentiableOn ℂ (fun w=>(aInterp f n).eval w) Set.univ:=(aInterp f n).differentiable.differentiableOn
    exact (hP.analyticOnNhd isOpen_univ z (Set.mem_univ _)).contDiffAt
  have hSub:iteratedDeriv j g z=iteratedDeriv j f z-iteratedDeriv j (aEval f n) z:=iteratedDeriv_fun_sub hfC hpC
  have hset:closedBall z (r-1)⊆closedBall (0:ℂ) R:=by
    intro w hw
    exact ball_subset_closedBall (d_inside hR w (d_small_disk z hz hw))
  have hg:DifferentiableOn ℂ g (closedBall z (r-1)):=
    (hf.mono hset).sub (aInterp f n).differentiable.differentiableOn
  have hB:∀ w∈sphere z (r-1),‖g w‖≤dConst f r R*(r/R)^n:=by
    intro w hw
    exact d_point_error hr hR hn f hf w (d_small_disk z hz (sphere_subset_closedBall hw))
  have hc:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (show 0<r-1 by linarith)
    (hg.mono closure_ball_subset_closedBall).diffContOnCl hB
  rw [hSub] at hc
  refine hc.trans_eq ?_
  ring

/-- Math Workspace anchor: h-7d95931df0ade1fd
实际扩展圆盘余项统一上界 A(r,R)(r/R)^n，以及单位圆盘任意固定 j 阶实际导数误差 j!/(r−1)^j 乘此前界。 -/
theorem d_deriv_sup {r R:ℝ}{n:ℕ}(hr:1<r)(hR:r<R)(hn:0<n)(j:ℕ)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    dDerivErr f n j≤(j.factorial:ℝ)/(r-1)^j*dConst f r R*(r/R)^n:=by
  apply csSup_le
  · exact ⟨_,0,(l_disk_mem _).mpr (by simp),rfl⟩
  · rintro t ⟨z,hz,rfl⟩
    exact d_deriv_point hr hR hn j f hf z hz

theorem d_deriv_nonneg {r R:ℝ}{n:ℕ}(hr:1<r)(hR:r<R)(hn:0<n)(j:ℕ)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    0≤dDerivErr f n j:=by
  have hB:BddAbove {t:ℝ | ∃ z∈lDisk,‖iteratedDeriv j f z-iteratedDeriv j (aEval f n) z‖=t}:=
    ⟨_,by rintro t ⟨z,hz,rfl⟩;exact d_deriv_point hr hR hn j f hf z hz⟩
  exact (norm_nonneg _).trans (le_csSup hB ⟨0,(l_disk_mem _).mpr (by simp),rfl⟩)

theorem d_deriv_converges {r R:ℝ}(hr:1<r)(hR:r<R)(j:ℕ)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    Tendsto (fun n=>dDerivErr f n j) atTop (𝓝 0):=by
  have hq:0≤r/R:=div_nonneg (by linarith) (by linarith)
  have hq':r/R<1:=(div_lt_one (by linarith)).mpr hR
  have hT:Tendsto (fun n:ℕ=>(j.factorial:ℝ)/(r-1)^j*dConst f r R*(r/R)^n) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul ((j.factorial:ℝ)/(r-1)^j*dConst f r R)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact d_deriv_nonneg hr hR (by omega) j f hf
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact d_deriv_sup hr hR (by omega) j f hf

/-- Math Workspace anchor: h-47c210a303b88989
实际 Lagrange 解析插值余项围道公式扩展到1<r<R的闭圆盘；真实任意固定阶导数差的单位圆盘 supremum 按几何率趋零，任意1<S<R 可取 S^{-n}。 -/
theorem d_pure_rate {R S:ℝ}(hS:1<S)(hR:S<R)(j:ℕ)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    ∃ A:ℝ,0≤A ∧ ∀ n:ℕ,0<n→dDerivErr f n j≤A*(S⁻¹)^n:=by
  let r:=R/S
  have hS0:0<S:=by linarith
  have hR0:0<R:=by linarith
  have hr:1<r:=(one_lt_div hS0).mpr hR
  have hrR:r<R:=(div_lt_iff₀ hS0).mpr (by nlinarith)
  have hr0:0<r-1:=by linarith
  refine ⟨(j.factorial:ℝ)/(r-1)^j*dConst f r R, mul_nonneg (div_nonneg (by positivity) (pow_nonneg hr0.le _)) (d_const_nonneg hr hrR f hf),?_⟩
  intro n hn
  have h:=d_deriv_sup hr hrR hn j f hf
  have he:r/R=S⁻¹:=by dsimp [r];field_simp [hR0.ne',hS0.ne']
  rwa [he] at h

end
end MathLibrary.ApproximationTheory.LejaExtended
