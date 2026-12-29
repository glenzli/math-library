import MathLibrary.ApproximationTheory.LejaComplement
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.LejaPrefix
open Set Filter Polynomial Complex Metric
open MathLibrary.ApproximationTheory.DyadicLeja MathLibrary.ApproximationTheory.LejaAnalytic MathLibrary.ApproximationTheory.LejaStability MathLibrary.ApproximationTheory.LejaComplement
open scoped BigOperators Topology
noncomputable section

def pNorm (P:ℂ[X]):ℝ:=sSup {r | ∃ z∈lDisk,‖P.eval z‖=r}
def pReverse (P:ℂ[X])(n:ℕ):ℂ[X]:=∑ k∈Finset.range (n+1),C (P.coeff k)*X^(n-k)

theorem p_norm_attained (P:ℂ[X]):
    ∃ z∈lDisk,‖P.eval z‖=pNorm P ∧ ∀ w∈lDisk,‖P.eval w‖≤pNorm P:=by
  obtain ⟨z,hz,hmax⟩:=(isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    (⟨0,(l_disk_mem 0).mpr (by simp)⟩:lDisk.Nonempty) P.continuous.norm.continuousOn
  have hB:BddAbove {r:ℝ | ∃ z∈lDisk,‖P.eval z‖=r}:=⟨_,by rintro r ⟨w,hw,rfl⟩;exact hmax hw⟩
  have hS:({r:ℝ | ∃ z∈lDisk,‖P.eval z‖=r}:Set ℝ).Nonempty:=⟨_,z,hz,rfl⟩
  have he:‖P.eval z‖=pNorm P:=le_antisymm (le_csSup hB ⟨_,hz,rfl⟩) (csSup_le hS (by rintro r ⟨w,hw,rfl⟩;exact hmax hw))
  exact ⟨z,hz,he,fun w hw=>he ▸ hmax hw⟩
theorem p_norm_nonneg (P:ℂ[X]):0≤pNorm P:=by
  obtain ⟨z,_,he,_⟩:=p_norm_attained P;rw [←he];exact norm_nonneg _
theorem p_point_norm (P:ℂ[X])(z:ℂ)(hz:z∈lDisk):‖P.eval z‖≤pNorm P:=(p_norm_attained P).choose_spec.2.2 z hz
theorem p_norm_of_uniform (P:ℂ[X])(C:ℝ)(h:∀ z∈lDisk,‖P.eval z‖≤C):pNorm P≤C:=by
  obtain ⟨z,hz,he,_⟩:=p_norm_attained P
  rw [←he];exact h z hz

theorem p_reverse_eval (P:ℂ[X]){n:ℕ}(hd:P.natDegree≤n)(z:ℂ)(hz:z≠0):
    (pReverse P n).eval z=z^n*P.eval z⁻¹:=by
  have h:=P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)
  unfold pReverse
  nth_rw 2 [h]
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn:k≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hp:z^(n-k)=z^n*(z⁻¹)^k:=by
    rw [inv_pow]
    symm
    rw [←show z^(n-k)*z^k=z^n by rw [←pow_add,Nat.sub_add_cancel hkn],mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hz),mul_one]
  rw [hp]
  ring

theorem p_boundary_max (P:ℂ[X])(C:ℝ)(h:∀ z:ℂ,‖z‖=1→‖P.eval z‖≤C)(z:ℂ)(hz:z∈lDisk):
    ‖P.eval z‖≤C:=by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U:=ball (0:ℂ) 1) isBounded_ball P.differentiable.diffContOnCl
  · intro w hw
    apply h
    simpa [Metric.mem_sphere,dist_zero_right] using frontier_ball_subset_sphere hw
  · rwa [closure_ball (0:ℂ) (by norm_num: (1:ℝ)≠0)]

theorem p_reverse_unit_bound (P:ℂ[X]){n:ℕ}(hd:P.natDegree≤n)(z:ℂ)(hz:z∈lDisk):
    ‖(pReverse P n).eval z‖≤pNorm P:=by
  apply p_boundary_max _ _ _ z hz
  intro w hw
  have hw0:w≠0:=norm_ne_zero_iff.mp (by rw [hw];norm_num)
  rw [p_reverse_eval P hd w hw0,norm_mul,norm_pow,hw,one_pow,one_mul]
  apply p_point_norm
  apply (l_disk_mem _).mpr
  rw [norm_inv,hw,inv_one]

theorem p_exterior_growth (P:ℂ[X]){n:ℕ}(hd:P.natDegree≤n)(z:ℂ)(hz:1≤‖z‖):
    ‖P.eval z‖≤‖z‖^n*pNorm P:=by
  have hpos:0<‖z‖:=zero_lt_one.trans_le hz
  have hz0:z≠0:=norm_pos_iff.mp hpos
  have hmem:z⁻¹∈lDisk:=(l_disk_mem _).mpr (by rw [norm_inv];exact inv_le_one_of_one_le₀ hz)
  have h:=p_reverse_unit_bound P hd z⁻¹ hmem
  rw [p_reverse_eval P hd z⁻¹ (inv_ne_zero hz0),inv_inv,norm_mul,norm_pow,norm_inv,inv_pow,←div_eq_inv_mul] at h
  rw [div_le_iff₀ (pow_pos hpos _)] at h
  simpa [mul_comm] using h

theorem p_growth_radius (P:ℂ[X]){n:ℕ}(hd:P.natDegree≤n){R:ℝ}(hR:1≤R)(z:ℂ)(hz:‖z‖≤R):
    ‖P.eval z‖≤R^n*pNorm P:=by
  by_cases h:‖z‖≤1
  · refine (p_point_norm P z ((l_disk_mem _).mpr h)).trans ?_
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hR : (1:ℝ)≤R^n) (p_norm_nonneg P)
  · refine (p_exterior_growth P hd z (le_of_not_ge h)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _) (p_norm_nonneg P)

theorem p_euler_bound {n:ℕ}(hn:0<n):(1+(n:ℝ)⁻¹)^n≤Real.exp 1:=by
  have hp:(0:ℝ)<n:=by exact_mod_cast hn
  have h:=pow_le_pow_left₀ (show 0≤1+(n:ℝ)⁻¹ by positivity)
    (show 1+(n:ℝ)⁻¹≤Real.exp ((n:ℝ)⁻¹) by simpa [add_comm] using Real.add_one_le_exp ((n:ℝ)⁻¹)) n
  rw [←Real.exp_nat_mul,mul_inv_cancel₀ hp.ne'] at h
  exact h

theorem p_derivative_point (P:ℂ[X]){n:ℕ}(hn:0<n)(hd:P.natDegree≤n)(z:ℂ)(hz:z∈lDisk):
    ‖P.derivative.eval z‖≤Real.exp 1*(n:ℝ)*pNorm P:=by
  have hpos:(0:ℝ)<n:=by exact_mod_cast hn
  have hl:(0:ℝ)<(n:ℝ)⁻¹:=inv_pos.mpr hpos
  have hb:∀ w∈sphere z ((n:ℝ)⁻¹),‖P.eval w‖≤(1+(n:ℝ)⁻¹)^n*pNorm P:=by
    intro w hw
    have hdist:‖w-z‖=(n:ℝ)⁻¹:=by simpa [Metric.mem_sphere,dist_eq_norm] using hw
    have hwn:‖w‖≤1+(n:ℝ)⁻¹:=by
      have H:=norm_add_le (w-z) z
      rw [sub_add_cancel,hdist] at H
      linarith [(l_disk_mem _).mp hz]
    exact p_growth_radius P hd (by linarith) w hwn
  have hc:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hl P.differentiable.diffContOnCl hb
  rw [P.deriv,div_inv_eq_mul] at hc
  refine hc.trans ?_
  have H:=mul_le_mul_of_nonneg_right (p_euler_bound hn) (p_norm_nonneg P)
  have H':((1+(n:ℝ)⁻¹)^n*pNorm P)*(n:ℝ)≤Real.exp 1*pNorm P*(n:ℝ):=mul_le_mul_of_nonneg_right H hpos.le
  simpa [mul_comm,mul_left_comm,mul_assoc] using H'

theorem p_derivative_norm (P:ℂ[X]){n:ℕ}(hn:0<n)(hd:P.natDegree≤n):
    pNorm P.derivative≤Real.exp 1*(n:ℝ)*pNorm P:=
  p_norm_of_uniform _ _ (fun z hz=>p_derivative_point P hn hd z hz)

theorem p_diffquot (P:ℂ[X]){n:ℕ}(hn:0<n)(hd:P.natDegree≤n)(z w:ℂ)(hz:z∈lDisk)(hw:w∈lDisk)(hne:z≠w):
    ‖(P.eval z-P.eval w)/(z-w)‖≤Real.exp 1*(n:ℝ)*pNorm P:=by
  have hconv:Convex ℝ lDisk:=convex_closedBall _ _
  have h:=Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℂ)
    (f:=fun z=>P.eval z) (s:=lDisk)
    (fun z _=>P.differentiable.differentiableAt)
    (fun z hz=>by rw [P.deriv];exact p_derivative_point P hn hd z hz) hconv hw hz
  rw [norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr
  exact h

theorem p_node_quot {n j:ℕ}(hj:j<n)(z:ℂ)(hz:z∈lDisk)(hne:z≠lSeq j):
    ‖lVal lSeq n z/(z-lSeq j)‖≤Real.exp 1*(n:ℝ)*lMax lSeq n:=by
  have h:=p_diffquot (lPoly lSeq n) (show 0<n by omega) (by rw [l_poly_degree]) z (lSeq j) hz (a_node_mem j) hne
  have hzero:lVal lSeq n (lSeq j)=0:=l_val_root _ _ _ hj
  change (lPoly lSeq n).eval (lSeq j)=0 at hzero
  rw [hzero,sub_zero] at h
  exact h

/-- Math Workspace anchor: h-ff3389b551c1b3f1
真实 ||P′||_D≤en||P||_D，实际单位圆盘内前缀节点差商及 Lagrange 近点上界2en。 -/
theorem p_basis_near {m n j:ℕ}(hN:n≤2^m)(hj:j<n)(z:ℂ)(hz:z∈lDisk):
    ‖(aBasis n j).eval z‖≤2*Real.exp 1*(n:ℝ):=by
  have hn:0<n:=by omega
  have hnR:(1:ℝ)≤n:=by exact_mod_cast hn
  have he:0≤Real.exp 1*(n:ℝ):=by positivity
  by_cases h:z=lSeq j
  · subst z
    rw [aBasis,Lagrange.eval_basis_self (a_seq_injOn _) (Finset.mem_range.mpr hj),norm_one]
    nlinarith [Real.one_le_exp (show (0:ℝ)≤1 by norm_num)]
  have hq:=p_node_quot hj z hz h
  have hd:=c_derivative_inverse hN hj
  have hv:=c_comp_point_bound hN (lSeq j) (a_node_mem j)
  have hjoint:=c_joint_bound hn hN
  rw [a_basis_formula hj z h,norm_div,norm_mul,div_eq_mul_inv,mul_inv_rev,hd]
  have Hq:‖lVal lSeq n z‖*‖z-lSeq j‖⁻¹≤Real.exp 1*(n:ℝ)*lMax lSeq n:=by simpa [norm_div,div_eq_mul_inv] using hq
  calc _=(‖lVal lSeq n z‖*‖z-lSeq j‖⁻¹)*(‖cVal m n (lSeq j)‖/(2^m:ℕ)):=by ring
       _≤(Real.exp 1*(n:ℝ)*lMax lSeq n)*(cMax m n/(2^m:ℕ)):=by
         apply mul_le_mul Hq (div_le_div_of_nonneg_right hv (by positivity)) (by positivity)
         exact mul_nonneg he (by rw [l_max_formula];positivity)
       _=(Real.exp 1*(n:ℝ))*(lMax lSeq n*cMax m n/(2^m:ℝ)):=by push_cast;ring
       _≤_:=by nlinarith [mul_le_mul_of_nonneg_left hjoint he]

/-- Math Workspace anchor: h-3ca66e6317a50f2f
真实任意多项式的倒置多项式及外部圆幂界；圆盘内一阶导数 en·||P||_D；实际前缀 Lagrange 近点与远点组合上界。 -/
theorem p_basis_combined {m n j:ℕ}(hN:n≤2^m)(hj:j<n)(z:ℂ)(hz:z∈lDisk)(hne:z≠lSeq j):
    ‖(aBasis n j).eval z‖≤min (2*Real.exp 1*(n:ℝ)) (2/‖z-lSeq j‖):=
  le_min (p_basis_near hN hj z hz) (c_prefix_basis_bound hN hj z hz hne)

-- Actual arbitrary-prefix Lebesgue function and noise interpolation.
def pLeb (n:ℕ)(z:ℂ):ℝ:=∑ j∈Finset.range n,‖(aBasis n j).eval z‖
def pLambda (n:ℕ):ℝ:=sSup {r | ∃ z∈lDisk,pLeb n z=r}
def pBoundaryLambda (n:ℕ):ℝ:=sSup {r | ∃ z:ℂ,‖z‖=1 ∧ pLeb n z=r}
def pNoise (n:ℕ)(η:ℕ→ℂ):ℂ[X]:=Lagrange.interpolate (Finset.range n) lSeq η

theorem p_leb_cont (n:ℕ):Continuous (pLeb n):=continuous_finset_sum _ fun j _=>(aBasis n j).continuous.norm
theorem p_lambda_max (n:ℕ):∃ z∈lDisk,pLeb n z=pLambda n ∧ ∀ w∈lDisk,pLeb n w≤pLambda n:=by
  obtain ⟨z,hz,hmax⟩:=(isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    (⟨0,(l_disk_mem 0).mpr (by simp)⟩:lDisk.Nonempty) (p_leb_cont n).continuousOn
  have hB:BddAbove {r:ℝ | ∃ z∈lDisk,pLeb n z=r}:=⟨_,by rintro r ⟨w,hw,rfl⟩;exact hmax hw⟩
  have hS:({r:ℝ | ∃ z∈lDisk,pLeb n z=r}:Set ℝ).Nonempty:=⟨_,z,hz,rfl⟩
  have he:pLeb n z=pLambda n:=le_antisymm (le_csSup hB ⟨_,hz,rfl⟩) (csSup_le hS (by rintro r ⟨w,hw,rfl⟩;exact hmax hw))
  exact ⟨z,hz,he,fun w hw=>he ▸ hmax hw⟩
theorem p_boundary_attained (n:ℕ):
    ∃ z:ℂ,‖z‖=1 ∧ pLeb n z=pBoundaryLambda n ∧ ∀ w:ℂ,‖w‖=1→pLeb n w≤pBoundaryLambda n:=by
  have hs:(sphere (0:ℂ) 1).Nonempty:=⟨1,by simp⟩
  obtain ⟨z,hz,hmax⟩:=(isCompact_sphere (0:ℂ) 1).exists_isMaxOn hs (p_leb_cont n).continuousOn
  have hzn:‖z‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hz
  have hB:BddAbove {r:ℝ | ∃ z:ℂ,‖z‖=1 ∧ pLeb n z=r}:=⟨_,by rintro r ⟨w,hw,rfl⟩;exact hmax (by simpa [Metric.mem_sphere,dist_zero_right] using hw)⟩
  have hS:({r:ℝ | ∃ z:ℂ,‖z‖=1 ∧ pLeb n z=r}:Set ℝ).Nonempty:=⟨_,z,hzn,rfl⟩
  have he:pLeb n z=pBoundaryLambda n:=le_antisymm (le_csSup hB ⟨_,hzn,rfl⟩) (csSup_le hS (by rintro r ⟨w,hw,rfl⟩;exact hmax (by simpa [Metric.mem_sphere,dist_zero_right] using hw)))
  exact ⟨z,hzn,he,fun w hw=>he ▸ hmax (by simpa [Metric.mem_sphere,dist_zero_right] using hw)⟩

theorem p_noise_eval (n:ℕ)(η:ℕ→ℂ)(z:ℂ):(pNoise n η).eval z=∑ j∈Finset.range n,η j*(aBasis n j).eval z:=by
  simp [pNoise,aBasis,Lagrange.interpolate_apply,Polynomial.eval_finset_sum]
theorem p_noise_difference (n:ℕ)(r η:ℕ→ℂ):pNoise n (r+η)-pNoise n r=pNoise n η:=by simp [pNoise,map_add]
theorem p_noise_point (n:ℕ)(η:ℕ→ℂ)(ε:ℝ)(hη:∀ j<n,‖η j‖≤ε)(z:ℂ):
    ‖(pNoise n η).eval z‖≤ε*pLeb n z:=by
  rw [p_noise_eval,pLeb,Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hη j (Finset.mem_range.mp hj)) (norm_nonneg _)
theorem p_leb_phase (n:ℕ)(z:ℂ):
    ∃ η:ℕ→ℂ,(∀ j,‖η j‖=1) ∧ ‖(pNoise n η).eval z‖=pLeb n z:=by
  let η:=fun j=>bPhase ((aBasis n j).eval z)
  refine ⟨η,fun _=>b_phase_norm _,?_⟩
  rw [p_noise_eval]
  have h:(∑ j∈Finset.range n,η j*(aBasis n j).eval z)=(pLeb n z:ℂ):=by
    rw [pLeb,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact b_phase_mul _
  have hn:0≤pLeb n z:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
theorem p_leb_boundary (n:ℕ)(z:ℂ)(hz:z∈lDisk):pLeb n z≤pBoundaryLambda n:=by
  obtain ⟨η,hη,hzη⟩:=p_leb_phase n z
  rw [←hzη]
  apply p_boundary_max _ _
  · intro w hw
    have H:=p_noise_point n η 1 (fun j _=>(hη j).le) w
    rw [one_mul] at H
    exact H.trans ((p_boundary_attained n).choose_spec.2.2 w hw)
  · exact hz
theorem p_lambda_boundary (n:ℕ):pLambda n=pBoundaryLambda n:=by
  obtain ⟨z,hz,he,hm⟩:=p_lambda_max n
  obtain ⟨w,hw,he',_⟩:=p_boundary_attained n
  exact le_antisymm (he ▸ p_leb_boundary n z hz) (he' ▸ hm w ((l_disk_mem w).mpr hw.le))
theorem p_noise_norm (n:ℕ)(η:ℕ→ℂ)(ε:ℝ)(he:0≤ε)(hη:∀ j<n,‖η j‖≤ε):
    pNorm (pNoise n η)≤ε*pLambda n:=by
  apply p_norm_of_uniform
  intro z hz
  exact (p_noise_point n η ε hη z).trans (mul_le_mul_of_nonneg_left ((p_lambda_max n).choose_spec.2.2 z hz) he)

def pBucket (m n:ℕ)(z:ℂ)(k:ℕ):Finset ℕ:=(Finset.range n).filter (fun j=>bBucketId m z j=k)
theorem p_bucket_subset {m n k:ℕ}(hN:n≤bM m)(z:ℂ):pBucket m n z k⊆bBucket m z k:=by
  intro j hj
  obtain ⟨h1,h2⟩:=Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp h1).trans_le hN),h2⟩
theorem p_bucket_card {m n k:ℕ}(hN:n≤bM m)(z:ℂ)(hz:‖z‖=1):(pBucket m n z k).card≤2:=
  (Finset.card_le_card (p_bucket_subset hN z)).trans (b_bucket_card z hz)

theorem p_basis_arc {m n j:ℕ}(hN:n≤bM m)(hj:j<n)(z:ℂ)(hz:‖z‖=1)(hd:0<bDist z (lSeq j)):
    ‖(aBasis n j).eval z‖≤Real.pi/bDist z (lSeq j):=by
  have hn:z≠lSeq j:=by
    intro h;subst z
    simp [bDist,bSigned,div_self (b_root_ne j)] at hd
  refine (c_prefix_basis_bound hN hj z ((l_disk_mem _).mpr hz.le) hn).trans ?_
  have hD:0<‖z-lSeq j‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hs:=Real.mul_le_sin (x:=bDist z (lSeq j)/2) (by linarith) (by linarith [(b_distance_bounds z (lSeq j)).2])
  rw [b_chord_exact z (lSeq j) hz (l_seq_norm j)] at hD ⊢
  apply (div_le_div_iff₀ hD hd).mpr
  have hs':bDist z (lSeq j)/Real.pi≤Real.sin (bDist z (lSeq j)/2):=by
    convert hs using 1;ring
  have hP:0<Real.pi:=Real.pi_pos
  have H: bDist z (lSeq j)≤Real.sin (bDist z (lSeq j)/2)*Real.pi:=(div_le_iff₀ hP).mp hs'
  nlinarith

theorem p_bucket_zero {m n:ℕ}(hN:n≤bM m)(z:ℂ)(hz:‖z‖=1):
    ∑ j∈pBucket m n z 0,‖(aBasis n j).eval z‖≤4*Real.exp 1*(n:ℝ):=by
  have hC:0≤2*Real.exp 1*(n:ℝ):=by positivity
  calc _≤∑ _∈pBucket m n z 0,2*Real.exp 1*(n:ℝ):=by
          apply Finset.sum_le_sum
          intro j hj
          exact p_basis_near hN (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) z ((l_disk_mem _).mpr hz.le)
       _=((pBucket m n z 0).card:ℝ)*(2*Real.exp 1*(n:ℝ)):=by simp
       _≤2*(2*Real.exp 1*(n:ℝ)):=mul_le_mul_of_nonneg_right (by exact_mod_cast p_bucket_card (k:=0) hN z hz) hC
       _=_:=by ring
theorem p_bucket_nonzero {m n k:ℕ}(hN:n≤bM m)(hk:0<k)(z:ℂ)(hz:‖z‖=1):
    ∑ j∈pBucket m n z k,‖(aBasis n j).eval z‖≤(bM m:ℝ)*(k:ℝ)⁻¹:=by
  have hM:(0:ℝ)<bM m:=by exact_mod_cast bM_pos m
  have hkR:(0:ℝ)<k:=by exact_mod_cast hk
  have hpos:0<(2*(k:ℝ)):=by positivity
  calc _≤∑ _∈pBucket m n z k,(bM m:ℝ)/(2*(k:ℝ)):=by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hjr,hjid⟩:=Finset.mem_filter.mp hj
          have hh:=(b_bucket_dist hjid).1
          have hd:0<bDist z (lSeq j):=(mul_pos hkR (b_delta_pos m)).trans_le hh
          refine (p_basis_arc hN (Finset.mem_range.mp hjr) z hz hd).trans ?_
          apply (div_le_div_iff₀ hd hpos).mpr
          have he:(bM m:ℝ)*bDelta m=2*Real.pi:=by unfold bDelta;field_simp [hM.ne']
          nlinarith [mul_le_mul_of_nonneg_left hh hM.le]
       _=((pBucket m n z k).card:ℝ)*((bM m:ℝ)/(2*(k:ℝ))):=by simp
       _≤2*((bM m:ℝ)/(2*(k:ℝ))):=mul_le_mul_of_nonneg_right (by exact_mod_cast p_bucket_card (k:=k) hN z hz) (by positivity)
       _=_:=by field_simp [hkR.ne']

theorem p_upper_boundary {m n:ℕ}(hm:0<m)(hN:n≤bM m)(z:ℂ)(hz:‖z‖=1):
    pLeb n z≤4*Real.exp 1*(n:ℝ)+(bM m:ℝ)*(harmonic (bM m/2):ℝ):=by
  have hmaps:∀ j∈Finset.range n,bBucketId m z j∈Finset.range (bM m/2+1):=
    fun j _=>Finset.mem_range.mpr (b_bucket_range hm z j)
  have he:(∑ k∈Finset.range (bM m/2+1),∑ j∈pBucket m n z k,‖(aBasis n j).eval z‖)=pLeb n z:=
    Finset.sum_fiberwise_of_maps_to hmaps _
  rw [←he,Finset.sum_range_succ']
  have hsum:(∑ k∈Finset.range (bM m/2),∑ j∈pBucket m n z (k+1),‖(aBasis n j).eval z‖)≤(bM m:ℝ)*(harmonic (bM m/2):ℝ):=by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Finset.mul_sum]
    exact Finset.sum_le_sum fun k _=>p_bucket_nonzero hN (Nat.succ_pos k) z hz
  linarith [p_bucket_zero hN z hz]
theorem p_upper_harmonic {m n:ℕ}(hm:0<m)(hN:n≤bM m):
    pLambda n≤4*Real.exp 1*(n:ℝ)+(bM m:ℝ)*(harmonic (bM m/2):ℝ):=by
  rw [p_lambda_boundary]
  obtain ⟨z,hz,he,_⟩:=p_boundary_attained n
  rw [←he];exact p_upper_boundary hm hN z hz
theorem p_upper_log {m n:ℕ}(hm:0<m)(hN:n≤bM m):
    pLambda n≤4*Real.exp 1*(n:ℝ)+(bM m:ℝ)*(1+Real.log (bM m)):=by
  have hh:=harmonic_le_one_add_log (bM m/2)
  have hhalf:(0:ℝ)<(↑(bM m/2):ℝ):=by
    have ha:=bM_even hm
    have hp:=bM_pos m
    exact_mod_cast (show 0<bM m/2 by omega)
  have hlog:=Real.log_le_log hhalf (show (↑(bM m/2):ℝ)≤bM m by exact_mod_cast Nat.div_le_self (bM m) 2)
  have hH:(harmonic (bM m/2):ℝ)≤1+Real.log (bM m):=by linarith
  exact (p_upper_harmonic hm hN).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hH (show 0≤(bM m:ℝ) by exact_mod_cast Nat.zero_le (bM m))))

def pLevel (n:ℕ):ℕ:=Nat.clog 2 n
theorem p_minimal_block (n:ℕ):n≤bM (pLevel n) ∧ ∀ k:ℕ,n≤bM k→pLevel n≤k:=by
  exact ⟨Nat.le_pow_clog (by decide) n,fun k hk=>(Nat.clog_le_iff_le_pow (by decide)).mpr hk⟩
theorem p_level_pos {n:ℕ}(hn:2≤n):0<pLevel n:=by
  apply (Nat.lt_clog_iff_pow_lt (by decide)).mpr
  simpa [pLevel] using (show 1<n by omega)
theorem p_block_lt_twice {n:ℕ}(hn:2≤n):bM (pLevel n)<2*n:=by
  have hm:=p_level_pos hn
  have hh:pLevel n-1<pLevel n:=by omega
  have hpow:(2:ℕ)^(pLevel n-1)<n:=(Nat.lt_clog_iff_pow_lt (by decide)).mp hh
  unfold bM
  rw [show pLevel n=pLevel n-1+1 by omega,pow_succ]
  omega
/-- Math Workspace anchor: h-6ad2137c6b8a9e5f
真实任意前缀 Lebesgue 极值，Λ_n≤4en+N(1+log N)≤n(4e+2+2log(2n))，n=1值1，以及真实 O(n log n) 和扰动 supremum 界。 -/
theorem p_prefix_bound {n:ℕ}(hn:2≤n):
    pLambda n≤(n:ℝ)*(4*Real.exp 1+2+2*Real.log (2*(n:ℝ))):=by
  let m:=pLevel n
  have hm:0<m:=p_level_pos hn
  have hN:n≤bM m:=(p_minimal_block n).1
  have hsmall:(bM m:ℝ)<2*(n:ℝ):=by exact_mod_cast p_block_lt_twice hn
  have hMp:(0:ℝ)<bM m:=by exact_mod_cast bM_pos m
  have hlog:=Real.log_le_log hMp hsmall.le
  have hlog0:0≤Real.log (2*(n:ℝ)):=Real.log_nonneg (by exact_mod_cast (show 1≤2*n by omega))
  have h1:=p_upper_log hm hN
  have h2:(bM m:ℝ)*(1+Real.log (bM m))≤2*(n:ℝ)*(1+Real.log (2*(n:ℝ))):=
    mul_le_mul hsmall.le (by linarith) (by have :=Real.log_nonneg (show (1:ℝ)≤bM m by exact_mod_cast bM_pos m);linarith) (by positivity)
  nlinarith

theorem p_prefix_bigO : Asymptotics.IsBigO atTop pLambda (fun n:ℕ=>(n:ℝ)*Real.log (n:ℝ)):=by
  rw [Asymptotics.isBigO_iff]
  let A:ℝ:=4*Real.exp 1+2+2*Real.log 2
  have hlog:0<Real.log (2:ℝ):=Real.log_pos (by norm_num)
  have hA:0≤A:=by dsimp [A];positivity
  refine ⟨2+A/Real.log 2,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hnR:(2:ℝ)≤n:=by exact_mod_cast hn
  have hn0:(0:ℝ)≤n:=by positivity
  have hl:Real.log 2≤Real.log (n:ℝ):=Real.log_le_log (by norm_num) hnR
  have hL:0≤pLambda n:=by
    obtain ⟨z,_,he,_⟩:=p_lambda_max n
    rw [←he]
    exact Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg hL,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn0 (hlog.le.trans hl))]
  have h:=p_prefix_bound hn
  rw [Real.log_mul (by norm_num: (2:ℝ)≠0) (by linarith : (n:ℝ)≠0)] at h
  have hstep:A≤(A/Real.log 2)*Real.log (n:ℝ):=by
    have hh:=mul_le_mul_of_nonneg_left hl (div_nonneg hA hlog.le)
    rwa [div_mul_cancel₀ _ hlog.ne'] at hh
  have he:4*Real.exp 1+2+2*(Real.log 2+Real.log (n:ℝ))≤(2+A/Real.log 2)*Real.log (n:ℝ):=by
    dsimp [A] at hstep ⊢
    nlinarith
  calc _≤(n:ℝ)*(4*Real.exp 1+2+2*(Real.log 2+Real.log (n:ℝ))):=h
       _≤(n:ℝ)*((2+A/Real.log 2)*Real.log (n:ℝ)):=mul_le_mul_of_nonneg_left he hn0
       _=_:=by ring

theorem p_lambda_one:pLambda 1=1:=by
  obtain ⟨z,hz,he,_⟩:=p_lambda_max 1
  rw [←he,pLeb]
  simp [aBasis,Lagrange.basis_singleton]
/-- Math Workspace anchor: h-d1449938cb27924e
真实圆周/圆盘 Lebesgue 极值、任意前缀角距桶≤2、每桶贡献及调和和上界，n=13 任意数据扰动实际最大模≤ε(52e+16(1+log16))。 -/
theorem p_noise_thirteen (η:ℕ→ℂ)(ε:ℝ)(he:0≤ε)(hη:∀ j<13,‖η j‖≤ε):
    pNorm (pNoise 13 η)≤ε*(52*Real.exp 1+16*(1+Real.log 16)):=by
  have h:=p_upper_log (m:=4) (n:=13) (by decide) (by decide)
  norm_num [bM] at h
  have H:=p_noise_norm 13 η ε he hη
  refine H.trans (mul_le_mul_of_nonneg_left ?_ he)
  nlinarith

end
end MathLibrary.ApproximationTheory.LejaPrefix
