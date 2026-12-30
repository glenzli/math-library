import MathLibrary.ApproximationTheory.LejaPrefix
import MathLibrary.ApproximationTheory.LejaExtended
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.LejaDerivativeNoise
open Set Filter Polynomial Complex Metric
open MathLibrary.ApproximationTheory.DyadicLeja MathLibrary.ApproximationTheory.LejaAnalytic
open MathLibrary.ApproximationTheory.LejaStability MathLibrary.ApproximationTheory.LejaPrefix
open MathLibrary.ApproximationTheory.LejaExtended
open scoped BigOperators Topology
noncomputable section

def vDerivNorm (P:ℂ[X])(j:ℕ):ℝ:=sSup {t | ∃ z∈lDisk,‖iteratedDeriv j (fun w=>P.eval w) z‖=t}
def vNoisy (f:ℂ→ℂ)(n:ℕ)(η:ℕ→ℂ):ℂ[X]:=pNoise n ((fun k=>f (lSeq k))+η)
def vNoisyErr (f:ℂ→ℂ)(n j:ℕ)(η:ℕ→ℂ):ℝ:=
  sSup {t | ∃ z∈lDisk,‖iteratedDeriv j f z-iteratedDeriv j (fun w=>(vNoisy f n η).eval w) z‖=t}

theorem v_poly_growth {n:ℕ}(P:ℂ[X])(hn:0<n)(hd:P.natDegree≤n-1)(z:ℂ)
    (hz:‖z‖≤1+(n:ℝ)⁻¹):
    ‖P.eval z‖≤(1+(n:ℝ)⁻¹)^(n-1)*pNorm P ∧ ‖P.eval z‖≤Real.exp 1*pNorm P:=by
  have h1:1≤1+(n:ℝ)⁻¹:=le_add_of_nonneg_right (by positivity)
  have h:=p_growth_radius P hd h1 z hz
  have hp:(1+(n:ℝ)⁻¹)^(n-1)≤(1+(n:ℝ)⁻¹)^n:=pow_le_pow_right₀ h1 (Nat.sub_le _ _)
  exact ⟨h,h.trans (mul_le_mul_of_nonneg_right (hp.trans (p_euler_bound hn)) (p_norm_nonneg P))⟩

theorem v_poly_iterate (P:ℂ[X])(j:ℕ):
    iteratedDeriv j (fun z=>P.eval z)=fun z=>(Polynomial.derivative^[j] P).eval z:=by
  induction j generalizing P with
  | zero=>rfl
  | succ j ih=>
    rw [iteratedDeriv_succ',Function.iterate_succ_apply]
    have he:deriv (fun z=>P.eval z)=fun z=>P.derivative.eval z:=funext (fun z=>P.deriv (x:=z))
    rw [he]
    exact ih P.derivative

/-- Math Workspace anchor: h-a519b0311e6266fc
真实带噪 Lagrange 插值差的次数、全盘 supremum、实际任意阶导数误差及精确几何项加噪声项；完整块与任意前缀稳定性界。 -/
theorem v_poly_vanish {n j:ℕ}(P:ℂ[X])(hn:0<n)(hd:P.natDegree≤n-1)(hj:n≤j):
    iteratedDeriv j (fun z=>P.eval z)=0:=by
  rw [v_poly_iterate,Polynomial.iterate_derivative_eq_zero (show P.natDegree<j by omega)]
  funext z
  simp

theorem v_poly_deriv_point {n:ℕ}(P:ℂ[X])(hn:0<n)(hd:P.natDegree≤n-1)(j:ℕ)
    (z:ℂ)(hz:z∈lDisk):
    ‖iteratedDeriv j (fun w=>P.eval w) z‖≤Real.exp 1*(j.factorial:ℝ)*(n:ℝ)^j*pNorm P:=by
  have hN:(0:ℝ)<n:=by exact_mod_cast hn
  have hrad:0<(n:ℝ)⁻¹:=inv_pos.mpr hN
  have hb:∀ w∈sphere z ((n:ℝ)⁻¹),‖P.eval w‖≤Real.exp 1*pNorm P:=by
    intro w hw
    have hdist:‖w-z‖=(n:ℝ)⁻¹:=by simpa [Metric.mem_sphere,dist_eq_norm] using hw
    have hwn:‖w‖≤1+(n:ℝ)⁻¹:=by
      have H:=norm_add_le (w-z) z
      rw [sub_add_cancel,hdist] at H
      linarith [(l_disk_mem _).mp hz]
    exact (v_poly_growth P hn hd w hwn).2
  have hc:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hrad
    P.differentiable.diffContOnCl hb
  refine hc.trans_eq ?_
  rw [inv_pow,div_inv_eq_mul]
  ring

theorem v_poly_deriv_sup {n:ℕ}(P:ℂ[X])(hn:0<n)(hd:P.natDegree≤n-1)(j:ℕ):
    vDerivNorm P j≤Real.exp 1*(j.factorial:ℝ)*(n:ℝ)^j*pNorm P:=by
  apply csSup_le
  · exact ⟨_,0,(l_disk_mem _).mpr (by simp),rfl⟩
  · rintro t ⟨z,hz,rfl⟩
    exact v_poly_deriv_point P hn hd j z hz

theorem v_noise_degree {n:ℕ}(hn:0<n)(η:ℕ→ℂ):(pNoise n η).natDegree≤n-1:=by
  have h:(pNoise n η).degree<n:=by
    simpa [pNoise] using Lagrange.degree_interpolate_lt η (a_seq_injOn n)
  by_cases hz:pNoise n η=0
  · simp [hz]
  have hh:(pNoise n η).natDegree<n:=(Polynomial.natDegree_lt_iff_degree_lt hz).mpr h
  omega

theorem v_noise_difference (f:ℂ→ℂ)(n:ℕ)(η:ℕ→ℂ):
    vNoisy f n η-aInterp f n=pNoise n η:=p_noise_difference n (fun k=>f (lSeq k)) η

theorem v_contDiff_poly (P:ℂ[X])(j:ℕ)(z:ℂ):ContDiffAt ℂ j (fun w=>P.eval w) z:=by
  have hP:DifferentiableOn ℂ (fun w=>P.eval w) Set.univ:=P.differentiable.differentiableOn
  exact (hP.analyticOnNhd isOpen_univ z (Set.mem_univ _)).contDiffAt

theorem v_noise_deriv_difference (f:ℂ→ℂ)(n j:ℕ)(η:ℕ→ℂ)(z:ℂ):
    iteratedDeriv j (fun w=>(vNoisy f n η).eval w) z-iteratedDeriv j (aEval f n) z=
    iteratedDeriv j (fun w=>(pNoise n η).eval w) z:=by
  unfold aEval
  rw [←iteratedDeriv_fun_sub (v_contDiff_poly (vNoisy f n η) j z) (v_contDiff_poly (aInterp f n) j z)]
  congr 1
  funext w
  change (vNoisy f n η).eval w-(aInterp f n).eval w=(pNoise n η).eval w
  rw [←Polynomial.eval_sub,v_noise_difference]

theorem v_noise_deriv_sup {n:ℕ}(hn:0<n)(j:ℕ)(η:ℕ→ℂ)(ε:ℝ)(he:0≤ε)
    (hη:∀ k<n,‖η k‖≤ε):
    vDerivNorm (pNoise n η) j≤Real.exp 1*(j.factorial:ℝ)*(n:ℝ)^j*ε*pLambda n:=by
  refine (v_poly_deriv_sup (pNoise n η) hn (v_noise_degree hn η) j).trans ?_
  have h:=mul_le_mul_of_nonneg_left (p_noise_norm n η ε he hη)
    (show 0≤Real.exp 1*(j.factorial:ℝ)*(n:ℝ)^j by positivity)
  simpa [mul_assoc] using h

theorem v_total_point {r R:ℝ}{n:ℕ}(hr:1<r)(hR:r<R)(hn:0<n)(j:ℕ)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))(η:ℕ→ℂ)(ε:ℝ)(he:0≤ε)
    (hη:∀ k<n,‖η k‖≤ε)(z:ℂ)(hz:z∈lDisk):
    ‖iteratedDeriv j f z-iteratedDeriv j (fun w=>(vNoisy f n η).eval w) z‖≤
      (j.factorial:ℝ)/(r-1)^j*dConst f r R*(r/R)^n+
        Real.exp 1*(j.factorial:ℝ)*(n:ℝ)^j*ε*pLambda n:=by
  have h:=d_deriv_point hr hR hn j f hf z hz
  have H:=v_poly_deriv_point (pNoise n η) hn (v_noise_degree hn η) j z hz
  rw [←v_noise_deriv_difference f n j η z] at H
  have H':‖iteratedDeriv j (fun w=>(vNoisy f n η).eval w) z-iteratedDeriv j (aEval f n) z‖≤
      Real.exp 1*(j.factorial:ℝ)*(n:ℝ)^j*ε*pLambda n:=H.trans (by
    have hh:=mul_le_mul_of_nonneg_left (p_noise_norm n η ε he hη)
      (show 0≤Real.exp 1*(j.factorial:ℝ)*(n:ℝ)^j by positivity)
    simpa [mul_assoc] using hh)
  calc
    _ = ‖(iteratedDeriv j f z-iteratedDeriv j (aEval f n) z)-
      (iteratedDeriv j (fun w=>(vNoisy f n η).eval w) z-iteratedDeriv j (aEval f n) z)‖:=by congr 1;ring
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h H')

/-- Math Workspace anchor: h-0ed4e3603bca9512
实际任意次数≤n−1 多项式在单位盘上 j 阶导数 supremum ≤ e j! n^j||P||，并严格控制真实节点噪声扰动和总导数误差。 -/
theorem v_total_sup {r R:ℝ}{n:ℕ}(hr:1<r)(hR:r<R)(hn:0<n)(j:ℕ)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))(η:ℕ→ℂ)(ε:ℝ)(he:0≤ε)
    (hη:∀ k<n,‖η k‖≤ε):
    vNoisyErr f n j η≤(j.factorial:ℝ)/(r-1)^j*dConst f r R*(r/R)^n+
        Real.exp 1*(j.factorial:ℝ)*(n:ℝ)^j*ε*pLambda n:=by
  apply csSup_le
  · exact ⟨_,0,(l_disk_mem _).mpr (by simp),rfl⟩
  · rintro t ⟨z,hz,rfl⟩
    exact v_total_point hr hR hn j f hf η ε he hη z hz

theorem v_block_lambda (m:ℕ):pLambda (bM m)=bLambda m:=rfl
theorem v_block_bound {m:ℕ}(hm:0<m):pLambda (bM m)≤3+Real.log (bM m):=by
  rw [v_block_lambda]
  exact b_log_upper hm

theorem v_C_two_sum: (∑' k,lU 2 k)≤5/6:=by
  have hS:=l_u_summable (by norm_num:1<(2:ℝ))
  have htail:Summable (fun k:ℕ=>lU 2 (k+2)):=(summable_nat_add_iff 2).mpr hS
  have hbound:∀ k:ℕ,lU 2 (k+2)≤((1:ℝ)/4)^k*(1/16):=by
    intro k
    have H:2*(k+2)≤2^(k+2):=by
      induction k with
      | zero=>norm_num
      | succ k ih=>rw [show k+1+2=k+2+1 by omega,pow_succ];omega
    unfold lU
    rw [show (2:ℝ)⁻¹=1/2 by norm_num]
    calc
      _≤((1:ℝ)/2)^(2*(k+2)):=pow_le_pow_of_le_one (by norm_num) (by norm_num) H
      _=((1:ℝ)/4)^k*(1/16):=by rw [pow_mul,pow_add];norm_num
  have hG:Summable (fun k:ℕ=>((1:ℝ)/4)^k*(1/16)):=
    (summable_geometric_of_norm_lt_one (by norm_num:‖(1:ℝ)/4‖<1)).mul_right _
  have hGsum:(∑' k:ℕ,((1:ℝ)/4)^k*(1/16))=1/12:=by
    rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have H:=htail.tsum_le_tsum hbound hG
  rw [hGsum] at H
  have hsplit:=hS.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ,Finset.sum_range_one] at hsplit
  have h0:lU 2 0=1/2:=by norm_num [lU]
  have h1:lU 2 1=1/4:=by norm_num [lU]
  rw [h0,h1] at hsplit
  linarith

theorem v_C_two_lower:(1/6:ℝ)≤lC 2:=by
  have hR:1<(2:ℝ):=by norm_num
  apply ge_of_tendsto' (l_product_hasProd hR).tendsto_prod_nat
  intro n
  have h:=l_prod_one_sub (Finset.range n) (lU 2) (fun i=>⟨(l_u_bounds hR i).1,(l_u_bounds hR i).2.le⟩)
  have H:∑ k∈Finset.range n,lU 2 k≤∑' k,lU 2 k:=(l_u_summable hR).sum_le_tsum _ (fun k _=>(l_u_bounds hR k).1)
  linarith [h,v_C_two_sum]

theorem v_const_two (f:ℂ→ℂ)(h:aM f 2≤1):dConst f (3/2) 2≤72:=by
  have hpos:0<lC 2:=by linarith [v_C_two_lower]
  unfold dConst
  apply (div_le_iff₀ (show 0<((2:ℝ)-3/2)*(3/2-1)*lC 2 by positivity)).mpr
  nlinarith [v_C_two_lower]

theorem v_exact_two {n:ℕ}(hn:0<n)(f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) 2))
    (h:aM f 2≤1):dDerivErr f n 2≤576*((3:ℝ)/4)^n:=by
  have H:=d_deriv_sup (by norm_num:1<(3:ℝ)/2) (by norm_num:(3:ℝ)/2<2) hn 2 f hf
  norm_num at H
  refine H.trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [v_const_two f h]) (by positivity)

/-- Math Workspace anchor: h-aff5c6f299c263c4
实际 C₂≥1/6，A(3/2,2)≤72，单位圆盘二阶导数精确误差界576(3/4)^n；n=8 时总噪声误差≤576(3/4)^8+128e ε(3+log8)。 -/
theorem v_noisy_eight (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall (0:ℂ) 2))
    (h:aM f 2≤1)(η:ℕ→ℂ)(ε:ℝ)(he:0≤ε)(hη:∀ k<8,‖η k‖≤ε):
    vNoisyErr f 8 2 η≤576*((3:ℝ)/4)^8+128*Real.exp 1*ε*(3+Real.log 8):=by
  have H:=v_total_sup (by norm_num:1<(3:ℝ)/2) (by norm_num:(3:ℝ)/2<2)
    (by norm_num:0<(8:ℕ)) 2 f hf η ε he hη
  have hb:=v_block_bound (show 0<(3:ℕ) by decide)
  change pLambda 8≤3+Real.log 8 at hb
  have H1: (2:ℝ)/(3/2-1)^2*dConst f (3/2) 2*((3/2)/2)^8≤576*((3:ℝ)/4)^8:=by
    have hh:8*dConst f (3/2) 2≤576:=by linarith [v_const_two f h]
    have hmul:=mul_le_mul_of_nonneg_right hh (show 0≤((3:ℝ)/4)^8 by positivity)
    norm_num at hmul ⊢
    exact hmul
  have H2:Real.exp 1*2*(8:ℝ)^2*ε*pLambda 8≤128*Real.exp 1*ε*(3+Real.log 8):=by
    convert mul_le_mul_of_nonneg_left hb (show 0≤128*Real.exp 1*ε by positivity) using 1; ring
  refine H.trans ?_
  convert add_le_add H1 H2 using 1

end
end MathLibrary.ApproximationTheory.LejaDerivativeNoise
