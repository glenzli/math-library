import MathLibrary.ApproximationTheory.DyadicLeja
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.LejaAnalytic
open Set Filter Polynomial Complex Metric
open MathLibrary.ApproximationTheory.DyadicLeja
open scoped BigOperators Topology
noncomputable section

def aBasis (n j:ℕ):ℂ[X]:=Lagrange.basis (Finset.range n) lSeq j
def aInterp (f:ℂ→ℂ)(n:ℕ):ℂ[X]:=Lagrange.interpolate (Finset.range n) lSeq (fun j=>f (lSeq j))
def aEval (f:ℂ→ℂ)(n:ℕ)(z:ℂ):ℂ:=(aInterp f n).eval z
def aKernel (f:ℂ→ℂ)(n:ℕ)(z ζ:ℂ):ℂ:=f ζ*lVal lSeq n z/(lVal lSeq n ζ*(ζ-z))
def aM (f:ℂ→ℂ)(R:ℝ):ℝ:=sSup {r | ∃ ζ∈sphere (0:ℂ) R,‖f ζ‖=r}
def aErr (f:ℂ→ℂ)(n:ℕ):ℝ:=sSup {r | ∃ z∈lDisk,‖f z-aEval f n z‖=r}
def aConst (f:ℂ→ℂ)(R:ℝ):ℝ:=R*aM f R/((R-1)*lC R)

theorem a_seq_injOn (n:ℕ):Set.InjOn lSeq (↑(Finset.range n):Set ℕ):=l_seq_inj.injOn

theorem a_eval_sum (f:ℂ→ℂ)(n:ℕ)(z:ℂ):
    aEval f n z=∑ j∈Finset.range n,f (lSeq j)*(aBasis n j).eval z:=by
  simp [aEval,aInterp,aBasis,Lagrange.interpolate_apply,Polynomial.eval_finset_sum]
theorem a_eval_node (f:ℂ→ℂ){n j:ℕ}(hj:j<n):aEval f n (lSeq j)=f (lSeq j):=
  Lagrange.eval_interpolate_at_node _ (a_seq_injOn n) (Finset.mem_range.mpr hj)
theorem a_degree (f:ℂ→ℂ)(n:ℕ):(aInterp f n).degree<n:=by
  simpa [aInterp] using Lagrange.degree_interpolate_lt (fun j=>f (lSeq j)) (a_seq_injOn n)
theorem a_unique (f:ℂ→ℂ)(n:ℕ)(p:ℂ[X])(hp:p.degree<n)
    (he:∀ j<n,p.eval (lSeq j)=f (lSeq j)):p=aInterp f n:=by
  unfold aInterp
  apply Lagrange.eq_interpolate_of_eval_eq (fun j=>f (lSeq j)) (a_seq_injOn n) (by simpa using hp)
  intro j hj;exact he j (Finset.mem_range.mp hj)

theorem a_nodal (n:ℕ):Lagrange.nodal (Finset.range n) lSeq=lPoly lSeq n:=rfl
theorem a_deriv_nonzero {n j:ℕ}(hj:j<n):
    (lPoly lSeq n).derivative.eval (lSeq j)≠0:=by
  have h:=Lagrange.nodalWeight_ne_zero (a_seq_injOn n) (Finset.mem_range.mpr hj)
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_range.mpr hj),a_nodal] at h
  intro h0
  apply h
  simp [h0]
theorem a_basis_formula {n j:ℕ}(hj:j<n)(z:ℂ)(hz:z≠lSeq j):
    (aBasis n j).eval z=lVal lSeq n z/((lPoly lSeq n).derivative.eval (lSeq j)*(z-lSeq j)):=by
  unfold aBasis
  rw [Lagrange.eval_basis_not_at_node (Finset.mem_range.mpr hj) hz,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_range.mpr hj),a_nodal]
  rw [div_eq_mul_inv,mul_inv_rev]
  simp only [lVal]
  ring
theorem a_residue_coeff {n j:ℕ}(hj:j<n)(f:ℂ→ℂ)(z:ℂ)(hz:z≠lSeq j):
    f (lSeq j)*lVal lSeq n z/((lPoly lSeq n).derivative.eval (lSeq j)*(lSeq j-z))
      =-f (lSeq j)*(aBasis n j).eval z:=by
  rw [a_basis_formula hj z hz]
  rw [show lSeq j-z=-(z-lSeq j) by ring,mul_neg,div_neg]
  ring

-- A polynomial divided difference proves the partial-fraction identity exactly.
def aDiv (n:ℕ)(ζ:ℂ):ℂ[X]:=(lPoly lSeq n-C (lVal lSeq n ζ))/ₘ (X-C ζ)
theorem a_div_identity (n:ℕ)(ζ:ℂ):(X-C ζ)*aDiv n ζ=lPoly lSeq n-C (lVal lSeq n ζ):=by
  unfold aDiv
  apply Polynomial.mul_divByMonic_eq_iff_isRoot.mpr
  simp [Polynomial.IsRoot,lVal]
theorem a_div_eval (n:ℕ)(ζ z:ℂ):(z-ζ)*(aDiv n ζ).eval z=lVal lSeq n z-lVal lSeq n ζ:=by
  have h:=congrArg (Polynomial.eval z) (a_div_identity n ζ)
  simpa [lVal] using h
theorem a_div_degree {n:ℕ}(hn:0<n)(ζ:ℂ):(aDiv n ζ).natDegree=n-1:=by
  unfold aDiv
  rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C _),Polynomial.natDegree_X_sub_C]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C,l_poly_degree];exact hn),l_poly_degree]

def aResolvent (n:ℕ)(ζ:ℂ):ℂ[X]:=C ((lVal lSeq n ζ)⁻¹)*aDiv n ζ

theorem a_resolvent_degree {n:ℕ}(hn:0<n)(ζ:ℂ):(aResolvent n ζ).degree<n:=by
  by_cases h0:aResolvent n ζ=0
  · rw [h0,Polynomial.degree_zero];exact WithBot.bot_lt_coe _
  apply (Polynomial.natDegree_lt_iff_degree_lt h0).mp
  have h:=Polynomial.natDegree_C_mul_le ((lVal lSeq n ζ)⁻¹) (aDiv n ζ)
  change (aResolvent n ζ).natDegree≤(aDiv n ζ).natDegree at h
  rw [a_div_degree hn] at h
  omega

theorem a_outside_ne {R:ℝ}(hR:1<R)(ζ w:ℂ)(hζ:ζ∈sphere (0:ℂ) R)(hw:w∈lDisk):ζ≠w:=by
  have hz:‖ζ‖=R:=by simpa [Metric.mem_sphere,dist_zero_right] using hζ
  have hwl:‖w‖≤1:=(l_disk_mem w).mp hw
  intro h;rw [h] at hz;linarith

theorem a_node_mem (j:ℕ):lSeq j∈lDisk:=(l_disk_mem _).mpr (l_seq_norm j).le

theorem a_outside_nonzero {R:ℝ}(hR:1<R)(n:ℕ)(ζ:ℂ)(hζ:ζ∈sphere (0:ℂ) R):
    lVal lSeq n ζ≠0:=by
  have hz:‖ζ‖=R:=by simpa [Metric.mem_sphere,dist_zero_right] using hζ
  have h:=l_external hR n ζ hz
  have hp:0<R^n*lC R:=mul_pos (pow_pos (by linarith) _) (l_C_pos hR)
  exact norm_pos_iff.mp (hp.trans_le h)

theorem a_resolvent_interp {R:ℝ}{n:ℕ}(hR:1<R)(hn:0<n)(ζ:ℂ)(hζ:ζ∈sphere (0:ℂ) R):
    aResolvent n ζ=aInterp (fun w=>(ζ-w)⁻¹) n:=by
  apply a_unique _ n _ (a_resolvent_degree hn ζ)
  intro j hj
  have h:=a_div_eval n ζ (lSeq j)
  rw [l_val_root lSeq n j hj,zero_sub] at h
  have hz:=a_outside_ne hR ζ (lSeq j) hζ (a_node_mem j)
  have hv:=a_outside_nonzero hR n ζ hζ
  have hq:(aDiv n ζ).eval (lSeq j)=lVal lSeq n ζ/(ζ-lSeq j):=by
    apply (eq_div_iff (sub_ne_zero.mpr hz)).mpr
    linear_combination -h
  simp only [aResolvent,eval_mul,eval_C,hq]
  field_simp [hv,sub_ne_zero.mpr hz]

theorem a_partial_fraction {R:ℝ}{n:ℕ}(hR:1<R)(hn:0<n)(ζ z:ℂ)
    (hζ:ζ∈sphere (0:ℂ) R)(hz:z∈lDisk):
    lVal lSeq n z/(lVal lSeq n ζ*(ζ-z))=
      (ζ-z)⁻¹-∑ j∈Finset.range n,(ζ-lSeq j)⁻¹*(aBasis n j).eval z:=by
  have hv:=a_outside_nonzero hR n ζ hζ
  have hne:=sub_ne_zero.mpr (a_outside_ne hR ζ z hζ hz)
  have H:=a_div_eval n ζ z
  have hq:(aDiv n ζ).eval z=(lVal lSeq n ζ-lVal lSeq n z)/(ζ-z):=by
    apply (eq_div_iff hne).mpr
    linear_combination -H
  have he:=congrArg (Polynomial.eval z) (a_resolvent_interp hR hn ζ hζ)
  change (aResolvent n ζ).eval z=aEval (fun w=>(ζ-w)⁻¹) n z at he
  rw [a_eval_sum] at he
  simp only [aResolvent,eval_mul,eval_C,hq] at he
  rw [←he]
  field_simp [hv,hne]
  ring

theorem a_kernel_partial_fraction {R:ℝ}{n:ℕ}(hR:1<R)(hn:0<n)
    (f:ℂ→ℂ)(ζ z:ℂ)(hζ:ζ∈sphere (0:ℂ) R)(hz:z∈lDisk):
    aKernel f n z ζ=f ζ/(ζ-z)-∑ j∈Finset.range n,(aBasis n j).eval z*(f ζ/(ζ-lSeq j)):=by
  unfold aKernel
  rw [mul_div_assoc,a_partial_fraction hR hn ζ z hζ hz,mul_sub,Finset.mul_sum]
  simp only [div_eq_mul_inv]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem a_sphere_subset {R:ℝ}:sphere (0:ℂ) R⊆closedBall (0:ℂ) R:=sphere_subset_closedBall
theorem a_inside {R:ℝ}(hR:1<R)(z:ℂ)(hz:z∈lDisk):z∈ball (0:ℂ) R:=by
  have h:‖z‖≤1:=(l_disk_mem z).mp hz
  rw [Metric.mem_ball,dist_zero_right];exact h.trans_lt hR

theorem a_cauchy {R:ℝ}(hR:1<R)(f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))
    (z:ℂ)(hz:z∈lDisk):
    (∮ ζ in C((0:ℂ),R), f ζ/(ζ-z))=2*(Real.pi:ℂ)*I*f z:=by
  simpa only [div_eq_inv_mul,smul_eq_mul] using
    hf.circleIntegral_sub_inv_smul (a_inside hR z hz)
theorem a_cauchy_integrable {R:ℝ}(hR:1<R)(f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))
    (z:ℂ)(hz:z∈lDisk):CircleIntegrable (fun ζ=>f ζ/(ζ-z)) 0 R:=by
  apply ContinuousOn.circleIntegrable (by linarith : 0≤R)
  exact (hf.continuousOn.mono a_sphere_subset).div (continuousOn_id.sub continuousOn_const)
    (fun ζ hζ=>sub_ne_zero.mpr (a_outside_ne hR ζ z hζ hz))

/-- Math Workspace anchor: h-55161f32c1c888dd
真实 Lagrange 插值及圆周积分余项，任意 n≥1，所有单位圆盘点，闭半径 R>1 圆盘上的复可微函数。 -/
theorem a_contour_remainder {R:ℝ}{n:ℕ}(hR:1<R)(hn:0<n)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))(z:ℂ)(hz:z∈lDisk):
    f z-aEval f n z=(2*(Real.pi:ℂ)*I)⁻¹*(∮ ζ in C((0:ℂ),R),aKernel f n z ζ):=by
  have hconst:(2*(Real.pi:ℂ)*I:ℂ)≠0:=by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hInt:∀ j∈Finset.range n,CircleIntegrable
      (fun ζ=>(aBasis n j).eval z*(f ζ/(ζ-lSeq j))) 0 R:=by
    intro j _
    exact (a_cauchy_integrable hR f hf (lSeq j) (a_node_mem j)).const_fun_smul
      (a:=(aBasis n j).eval z)
  have he:(∮ ζ in C((0:ℂ),R),aKernel f n z ζ)=
      ∮ ζ in C((0:ℂ),R),f ζ/(ζ-z)-∑ j∈Finset.range n,(aBasis n j).eval z*(f ζ/(ζ-lSeq j)):=by
    apply circleIntegral.integral_congr (by linarith)
    intro ζ hζ;exact a_kernel_partial_fraction hR hn f ζ z hζ hz
  rw [he,circleIntegral.integral_sub (a_cauchy_integrable hR f hf z hz) (CircleIntegrable.fun_sum _ hInt),
    circleIntegral.integral_fun_sum hInt,a_cauchy hR f hf z hz]
  have hsum:(∑ j∈Finset.range n,∮ ζ in C((0:ℂ),R),(aBasis n j).eval z*(f ζ/(ζ-lSeq j)))=
      (2*(Real.pi:ℂ)*I)*aEval f n z:=by
    rw [a_eval_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [circleIntegral.integral_const_mul,a_cauchy hR f hf (lSeq j) (a_node_mem j)]
    ring
  rw [hsum]
  field_simp [hconst]

/-- Math Workspace anchor: h-d156f1bc6817e505
实际余项被积函数精确分解为 z 处和各节点的简单极点项；原节点处的留数系数与 −f(e_j)ℓ_j(z) 一致，插值节点处左右两边都为零。 -/
theorem a_contour_node {R:ℝ}{n j:ℕ}(hj:j<n)
    (f:ℂ→ℂ):
    f (lSeq j)-aEval f n (lSeq j)=0 ∧
    ((2*(Real.pi:ℂ)*I)⁻¹*(∮ ζ in C((0:ℂ),R),aKernel f n (lSeq j) ζ))=0:=by
  constructor
  · rw [a_eval_node f hj,sub_self]
  · have he:(fun ζ=>aKernel f n (lSeq j) ζ)=fun _=>0:=by
      funext ζ
      simp [aKernel,l_val_root lSeq n j hj]
    simp [he,circleIntegral]

theorem a_circle_M {R:ℝ}(hR:1<R)(f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    0≤aM f R ∧ ∃ ζ∈sphere (0:ℂ) R,‖f ζ‖=aM f R ∧ ∀ w∈sphere (0:ℂ) R,‖f w‖≤aM f R:=by
  have hR0:0≤R:=by linarith
  have hne:(sphere (0:ℂ) R).Nonempty:=⟨(R:ℂ),by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR0]⟩
  obtain ⟨ζ,hζ,hmax⟩:=(isCompact_sphere (0:ℂ) R).exists_isMaxOn hne (hf.continuousOn.mono a_sphere_subset).norm
  have hB:BddAbove {r:ℝ | ∃ ζ∈sphere (0:ℂ) R,‖f ζ‖=r}:=⟨_,by rintro r ⟨w,hw,rfl⟩;exact hmax hw⟩
  have hS:({r:ℝ | ∃ ζ∈sphere (0:ℂ) R,‖f ζ‖=r}:Set ℝ).Nonempty:=⟨_,ζ,hζ,rfl⟩
  have hZ:‖f ζ‖=aM f R:=le_antisymm (le_csSup hB ⟨_,hζ,rfl⟩)
    (csSup_le hS (by rintro r ⟨w,hw,rfl⟩;exact hmax hw))
  exact ⟨hZ ▸ norm_nonneg (f ζ),ζ,hζ,hZ,fun w hw=>hZ ▸ hmax hw⟩

theorem a_error_max {R:ℝ}(hR:1<R)(f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))(n:ℕ):
    0≤aErr f n ∧ ∃ z∈lDisk,‖f z-aEval f n z‖=aErr f n ∧ ∀ w∈lDisk,‖f w-aEval f n w‖≤aErr f n:=by
  have hd:lDisk⊆closedBall (0:ℂ) R:=by
    intro z hz
    exact ball_subset_closedBall (a_inside hR z hz)
  have hc:ContinuousOn (fun z=>‖f z-aEval f n z‖) lDisk:=
    ((hf.continuousOn.mono hd).sub (aInterp f n).continuous.continuousOn).norm
  obtain ⟨z,hz,hmax⟩:=(isCompact_closedBall (0:ℂ) 1).exists_isMaxOn (⟨0,(l_disk_mem 0).mpr (by simp)⟩:lDisk.Nonempty) hc
  have hB:BddAbove {r:ℝ | ∃ z∈lDisk,‖f z-aEval f n z‖=r}:=⟨_,by rintro r ⟨w,hw,rfl⟩;exact hmax hw⟩
  have hS:({r:ℝ | ∃ z∈lDisk,‖f z-aEval f n z‖=r}:Set ℝ).Nonempty:=⟨_,z,hz,rfl⟩
  have hZ:‖f z-aEval f n z‖=aErr f n:=le_antisymm (le_csSup hB ⟨_,hz,rfl⟩)
    (csSup_le hS (by rintro r ⟨w,hw,rfl⟩;exact hmax hw))
  exact ⟨hZ ▸ norm_nonneg _,z,hz,hZ,fun w hw=>hZ ▸ hmax hw⟩

theorem a_const_nonneg {R:ℝ}(hR:1<R)(f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    0≤aConst f R:=div_nonneg (mul_nonneg (by linarith) (a_circle_M hR f hf).1)
    (mul_nonneg (by linarith) (l_C_pos hR).le)

theorem a_kernel_bound {R:ℝ}{n:ℕ}(hR:1<R)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))(z ζ:ℂ)
    (hz:z∈lDisk)(hζ:ζ∈sphere (0:ℂ) R):
    ‖aKernel f n z ζ‖≤aM f R*2^(lPop n)/(R^n*lC R*(R-1)):=by
  have hr:0<R:=by linarith
  have hC:=l_C_pos hR
  have hζR:‖ζ‖=R:=by simpa [Metric.mem_sphere,dist_zero_right] using hζ
  have hnear:R-1≤‖ζ-z‖:=by
    have h:=norm_sub_norm_le ζ z
    rw [hζR] at h
    linarith [(l_disk_mem z).mp hz]
  have hm:‖f ζ‖≤aM f R:=(a_circle_M hR f hf).2.choose_spec.2.2 ζ hζ
  have hM:0≤aM f R:=(a_circle_M hR f hf).1
  have hp:‖lVal lSeq n z‖≤2^(lPop n):=by
    rw [←l_peak_pop n];exact (l_leja.2.2 n).2 z hz
  have hw:=l_external hR n ζ hζR
  have hden:0<R^n*lC R*(R-1):=mul_pos (mul_pos (pow_pos hr _) hC) (by linarith)
  unfold aKernel
  rw [norm_div,norm_mul,norm_mul]
  have h1:=div_le_div_of_nonneg_right (mul_le_mul hm hp (norm_nonneg _) hM) hden.le
  have hd:R^n*lC R*(R-1)≤‖lVal lSeq n ζ‖*‖ζ-z‖:=
    mul_le_mul hw hnear (by linarith) (norm_nonneg _)
  exact (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg (f ζ)) (norm_nonneg _)) hden hd).trans h1

theorem a_point_error {R:ℝ}{n:ℕ}(hR:1<R)(hn:0<n)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))(z:ℂ)(hz:z∈lDisk):
    ‖f z-aEval f n z‖≤aConst f R*2^(lPop n)*(R⁻¹)^n:=by
  have h:=circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (c:=(0:ℂ)) (R:=R) (C:=aM f R*2^(lPop n)/(R^n*lC R*(R-1)))
    (by linarith) (fun ζ hζ=>a_kernel_bound hR f hf z ζ hz hζ)
  rw [a_contour_remainder hR hn f hf z hz]
  rw [smul_eq_mul] at h
  refine h.trans_eq ?_
  unfold aConst
  rw [inv_pow]
  field_simp [show R≠0 by linarith,ne_of_gt (l_C_pos hR),show R-1≠0 by linarith]

/-- Math Workspace anchor: h-f255f4f61737108a
真实紧圆盘误差最大值、精确前缀 2^{popcount} R^{-n} 界、线性放大因子界、完整二进块因子2以及任意更小 R′ 的纯几何率和一致收敛。 -/
theorem a_geometric_exact {R:ℝ}{n:ℕ}(hR:1<R)(hn:0<n)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    aErr f n≤aConst f R*2^(lPop n)*(R⁻¹)^n:=by
  obtain ⟨_,z,hz,he,_⟩:=a_error_max hR f hf n
  rw [←he]
  exact a_point_error hR hn f hf z hz

theorem a_geometric_linear {R:ℝ}{n:ℕ}(hR:1<R)(hn:0<n)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    aErr f n≤aConst f R*((n:ℝ)+1)*(R⁻¹)^n:=by
  refine (a_geometric_exact hR hn f hf).trans ?_
  have hh:(2:ℝ)^lPop n≤(n:ℝ)+1:=by exact_mod_cast l_pop_linear n
  have hA:=a_const_nonneg hR f hf
  gcongr

theorem a_geometric_complete {R:ℝ}(hR:1<R)(m:ℕ)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    aErr f (2^m)≤aConst f R*2*(R⁻¹)^(2^m):=by
  have h:=a_geometric_exact hR (show 0<2^m by positivity) f hf
  rw [←l_max_formula,l_peak_power_two] at h
  exact h

theorem a_pure_rate {R R':ℝ}(hR:1<R)(hR':1<R')(hRR:R'<R)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    ∃ K:ℝ,0≤K ∧ ∀ n:ℕ,0<n→aErr f n≤K*(R'⁻¹)^n:=by
  let ρ:=R'/R
  have hr:0<R:=by linarith
  have hr':0<R':=by linarith
  have hρ:0≤ρ:=div_nonneg hr'.le hr.le
  have hρ':ρ<1:=(div_lt_one hr).mpr hRR
  have hT:Tendsto (fun n:ℕ=>((n:ℝ)+1)*ρ^n) atTop (𝓝 0):=by
    have h:= (tendsto_self_mul_const_pow_of_lt_one hρ hρ').add (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ')
    convert h using 1
    · ext n;ring
    · simp
  obtain ⟨B,hB⟩:=hT.bddAbove_range
  have hb1:1≤B:=by simpa using hB (Set.mem_range_self (0:ℕ))
  have hB0:0≤B:=by linarith
  have hA:=a_const_nonneg hR f hf
  refine ⟨aConst f R*B,mul_nonneg hA hB0,fun n hn=>?_⟩
  refine (a_geometric_linear hR hn f hf).trans ?_
  have hb:((n:ℝ)+1)*ρ^n≤B:=hB (Set.mem_range_self n)
  have hp:((n:ℝ)+1)*(R⁻¹)^n=(((n:ℝ)+1)*ρ^n)*(R'⁻¹)^n:=by
    dsimp [ρ]
    rw [div_pow,inv_pow,inv_pow]
    field_simp [hr.ne',hr'.ne']
  rw [mul_assoc,hp,←mul_assoc (aConst f R) (((n:ℝ)+1)*ρ^n)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hA) (pow_nonneg (inv_nonneg.mpr hr'.le) _)

theorem a_uniform_convergence {R:ℝ}(hR:1<R)
    (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    Tendsto (aErr f) atTop (𝓝 0):=by
  obtain ⟨K,_,hK⟩:=a_pure_rate hR (show 1<(1+R)/2 by linarith) (show (1+R)/2<R by linarith) f hf
  have hr:0<(1+R)/2:=by linarith
  have hq:((1+R)/2:ℝ)⁻¹<1:=inv_lt_one_of_one_lt₀ (by linarith)
  have hT:Tendsto (fun n:ℕ=>K*(((1+R)/2:ℝ)⁻¹)^n) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hr.le) hq).const_mul K
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
  · exact Filter.Eventually.of_forall fun n=>(a_error_max hR f hf n).1
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact hK n (by omega)

theorem a_radius_two_const (f:ℂ→ℂ)
    (hm:aM f 2≤1):aConst f 2≤16:=by
  unfold aConst
  have hc:=l_C_two_lower
  have hCp:0<lC 2:=l_C_pos (by norm_num)
  apply (div_le_iff₀ (show 0<((2:ℝ)-1)*lC 2 by positivity)).mpr
  linarith [hc,hm]

theorem a_radius_two {n:ℕ}(hn:0<n)(f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) 2))
    (hm:aM f 2≤1):
    aErr f n≤16*2^(lPop n)*(2:ℝ)⁻¹^n ∧
    aErr f n≤16*((n:ℝ)+1)*(2:ℝ)⁻¹^n:=by
  have hA:=a_radius_two_const f hm
  constructor
  · refine (a_geometric_exact (by norm_num) hn f hf).trans ?_
    gcongr
  · refine (a_geometric_linear (by norm_num) hn f hf).trans ?_
    gcongr

/-- Math Workspace anchor: h-cdcd3845b8d68582
R=2,M₂≤1 推出任意前缀误差≤16·2^{popcount}·2^{-n}≤16(n+1)·2^{-n}，完整 n=16 精确上界1/2048。 -/
theorem a_sixteen (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) 2))(hm:aM f 2≤1):
    aErr f 16≤1/2048:=by
  have h:=a_geometric_complete (by norm_num:1<(2:ℝ)) 4 f hf
  have hA:=a_radius_two_const f hm
  refine h.trans ?_
  calc aConst f 2*2*(2:ℝ)⁻¹^(2^4)≤16*2*(2:ℝ)⁻¹^(2^4):=by gcongr
       _=1/2048:=by norm_num

end
end MathLibrary.ApproximationTheory.LejaAnalytic
