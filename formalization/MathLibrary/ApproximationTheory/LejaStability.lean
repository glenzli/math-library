import MathLibrary.ApproximationTheory.LejaAnalytic
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.LejaStability
open Set Filter Polynomial Complex Metric
open MathLibrary.ApproximationTheory.DyadicLeja MathLibrary.ApproximationTheory.LejaAnalytic
open scoped BigOperators Topology ComplexConjugate
noncomputable section

def bM (m:ℕ):ℕ:=2^m
def bBasis (m j:ℕ)(z:ℂ):ℂ:=(aBasis (bM m) j).eval z
def bLeb (m:ℕ)(z:ℂ):ℝ:=∑ j∈Finset.range (bM m),‖bBasis m j z‖
def bLambda (m:ℕ):ℝ:=sSup {r | ∃ z∈lDisk,bLeb m z=r}
def bBoundaryLambda (m:ℕ):ℝ:=sSup {r | ∃ z:ℂ,‖z‖=1 ∧ bLeb m z=r}
def bSigned (z q:ℂ):ℝ:=(q/z).arg
def bDist (z q:ℂ):ℝ:=|bSigned z q|
def bPhase (v:ℂ):ℂ:=if v=0 then 1 else conj v/(‖v‖:ℂ)

theorem bM_pos (m:ℕ):0<bM m:=by unfold bM;positivity
theorem bM_cast_ne (m:ℕ):(bM m:ℂ)≠0:=Nat.cast_ne_zero.mpr (bM_pos m).ne'
theorem bM_even {m:ℕ}(hm:0<m):bM m=2*(bM m/2):=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
  unfold bM
  rw [pow_succ]
  omega
theorem b_root {m j:ℕ}(hj:j<bM m):(lSeq j)^(bM m)=1:=l_seq_root hj
theorem b_root_ne (j:ℕ):lSeq j≠0:=norm_ne_zero_iff.mp (by rw [l_seq_norm];norm_num)
theorem b_angular_form (z:ℂ)(hz:‖z‖=1):Complex.exp ((z.arg:ℂ)*I)=z:=by
  simpa only [hz,ofReal_one,one_mul] using norm_mul_exp_arg_mul_I z
theorem b_signed_form (z q:ℂ)(hz:‖z‖=1)(hq:‖q‖=1):
    Complex.exp ((bSigned z q:ℂ)*I)=q/z:=b_angular_form _ (by simp [hz,hq])
theorem b_distance_bounds (z q:ℂ):0≤bDist z q ∧ bDist z q≤Real.pi:=
  ⟨abs_nonneg _,Complex.abs_arg_le_pi _⟩

theorem b_basis_rational {m j:ℕ}(hj:j<bM m)(z:ℂ)(hz:z≠lSeq j):
    bBasis m j z=(z^(bM m)-1)/((bM m:ℂ)*(lSeq j)^(bM m-1)*(z-lSeq j)):=by
  rw [bBasis,a_basis_formula hj z hz]
  unfold lVal
  rw [show (lPoly lSeq (bM m))=X^(bM m)-1 from l_complete_poly m]
  simp [Polynomial.derivative_X_pow,mul_assoc]

theorem b_basis_geometric {m j:ℕ}(hj:j<bM m)(z:ℂ):
    bBasis m j z=(bM m:ℂ)⁻¹*(∑ k∈Finset.range (bM m),(z/lSeq j)^k):=by
  by_cases hz:z=lSeq j
  · subst z
    unfold bBasis aBasis
    rw [Lagrange.eval_basis_self (a_seq_injOn _) (Finset.mem_range.mpr hj)]
    simp [div_self (b_root_ne j)]
    exact (inv_mul_cancel₀ (bM_cast_ne m)).symm
  have hq:=b_root hj
  have hpos:=bM_pos m
  have hqn:(lSeq j)^(bM m-1)*lSeq j=1:=by
    rw [←pow_succ,show bM m-1+1=bM m by omega,hq]
  have hs:=geom_sum_mul (z/lSeq j) (bM m)
  have ht:(z/lSeq j)^(bM m)=z^(bM m):=by rw [div_pow,hq,div_one]
  rw [ht] at hs
  have hm:(lSeq j)^(bM m-1)*(z-lSeq j)=z/lSeq j-1:=by
    have he:(lSeq j)^(bM m-1)=(lSeq j)⁻¹:=by
      calc _= (lSeq j)^(bM m-1)*lSeq j*(lSeq j)⁻¹:=by rw [mul_assoc,mul_inv_cancel₀ (b_root_ne j),mul_one]
           _=_:=by rw [hqn,one_mul]
    rw [he];field_simp [b_root_ne j]
  rw [b_basis_rational hj z hz,mul_assoc,hm]
  have hn:z/lSeq j-1≠0:=by
    intro he
    have h:=sub_eq_zero.mp he
    exact hz (by simpa using (div_eq_iff (b_root_ne j)).mp h)
  rw [←hs]
  field_simp [bM_cast_ne m,hn]

theorem b_basis_norm_one {m j:ℕ}(hj:j<bM m)(z:ℂ)(hz:z∈lDisk):‖bBasis m j z‖≤1:=by
  rw [b_basis_geometric hj z,norm_mul,norm_inv,Complex.norm_natCast]
  have hpos:(0:ℝ)<bM m:=by exact_mod_cast bM_pos m
  have hs:‖∑ k∈Finset.range (bM m),(z/lSeq j)^k‖≤bM m:=by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k∈Finset.range (bM m),‖(z/lSeq j)^k‖≤∑ _∈Finset.range (bM m),(1:ℝ):=by
           apply Finset.sum_le_sum
           intro k _
           rw [norm_pow,norm_div,l_seq_norm,div_one]
           exact pow_le_one₀ (norm_nonneg _) ((l_disk_mem z).mp hz)
         _=_:=by simp
  calc (bM m:ℝ)⁻¹*‖∑ k∈Finset.range (bM m),(z/lSeq j)^k‖≤(bM m:ℝ)⁻¹*(bM m:ℝ):=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hpos.le)
       _=1:=inv_mul_cancel₀ hpos.ne'

theorem b_chord_exact (z q:ℂ)(hz:‖z‖=1)(hq:‖q‖=1):
    ‖z-q‖=2*Real.sin (bDist z q/2):=by
  have hz0:z≠0:=norm_ne_zero_iff.mp (by rw [hz];norm_num)
  have hqz:‖q/z‖=1:=by simp [hq,hz]
  have hs:‖z-q‖=‖q/z-1‖:=by
    rw [div_sub_one hz0,norm_div,hz,div_one,norm_sub_rev]
  have hcos:(q/z).re=Real.cos (bDist z q):=by
    have H:=Complex.norm_mul_cos_arg (q/z)
    rw [hqz,one_mul] at H
    simpa [bDist,bSigned,Real.cos_abs] using H.symm
  have he:=Complex.norm_sub_one_sq_eq_of_norm_eq_one hqz
  rw [hcos] at he
  have hi:=Real.cos_two_mul (bDist z q/2)
  rw [show 2*(bDist z q/2)=bDist z q by ring] at hi
  have hsin:=Real.sin_sq_add_cos_sq (bDist z q/2)
  have hnon:0≤Real.sin (bDist z q/2):=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(b_distance_bounds z q).1]) (by linarith [(b_distance_bounds z q).2,Real.pi_pos])
  rw [hs]
  nlinarith [norm_nonneg (q/z-1)]

theorem b_distance_positive (z q:ℂ)(hz:‖z‖=1)(hq:‖q‖=1)(hne:z≠q):0<bDist z q:=by
  by_contra h
  have he:bDist z q=0:=le_antisymm (le_of_not_gt h) (b_distance_bounds z q).1
  have H:=b_chord_exact z q hz hq
  rw [he,zero_div,Real.sin_zero,mul_zero,norm_eq_zero,sub_eq_zero] at H
  exact hne H
theorem b_basis_arc {m j:ℕ}(hj:j<bM m)(z:ℂ)(hz:‖z‖=1)(hd:0<bDist z (lSeq j)):
    ‖bBasis m j z‖≤min 1 (Real.pi/((bM m:ℝ)*bDist z (lSeq j))):=by
  have hk:z≠lSeq j:=by
    intro h;subst z
    have h0:=b_root_ne j
    simp [bDist,bSigned,div_self h0] at hd
  have hm:(0:ℝ)<bM m:=by exact_mod_cast bM_pos m
  have hs:0<Real.sin (bDist z (lSeq j)/2):=Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(b_distance_bounds z (lSeq j)).2,Real.pi_pos])
  refine le_min (b_basis_norm_one hj _ ((l_disk_mem _).mpr hz.le)) ?_
  rw [b_basis_rational hj z hk,norm_div,norm_mul,norm_mul,Complex.norm_natCast,norm_pow,l_seq_norm,one_pow,mul_one,b_chord_exact z (lSeq j) hz (l_seq_norm j)]
  have hnum:‖z^bM m-1‖≤2:=by
    refine (norm_sub_le _ _).trans ?_;simp [norm_pow,hz];norm_num
  have hbound:‖z^bM m-1‖/(↑(bM m)*(2*Real.sin (bDist z (lSeq j)/2)))≤
      1/(↑(bM m)*Real.sin (bDist z (lSeq j)/2)):=by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hnum) (mul_nonneg hm.le hs.le)]
  refine hbound.trans ?_
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hsin:=Real.mul_le_sin (x:=bDist z (lSeq j)/2) (by linarith) (by linarith [(b_distance_bounds z (lSeq j)).2])
  have hsin':bDist z (lSeq j)≤Real.pi*Real.sin (bDist z (lSeq j)/2):=by
    rw [mul_comm Real.pi]
    apply (div_le_iff₀ Real.pi_pos).mp
    convert hsin using 1;ring
  nlinarith [mul_le_mul_of_nonneg_left hsin' hm.le]

theorem b_phase_norm (v:ℂ):‖bPhase v‖=1:=by
  by_cases h:v=0
  · simp [bPhase,h]
  rw [bPhase,if_neg h,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]
theorem b_phase_mul (v:ℂ):bPhase v*v=(‖v‖:ℂ):=by
  by_cases h:v=0
  · simp [bPhase,h]
  rw [bPhase,if_neg h,div_mul_eq_mul_div,Complex.conj_mul']
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)]

theorem b_leb_nonneg (m:ℕ)(z:ℂ):0≤bLeb m z:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
theorem b_leb_cont (m:ℕ):Continuous (bLeb m):=continuous_finset_sum _ fun j _=>(aBasis (bM m) j).continuous.norm
theorem b_lambda_max (m:ℕ):
    ∃ z∈lDisk,bLeb m z=bLambda m ∧ ∀ w∈lDisk,bLeb m w≤bLambda m:=by
  obtain ⟨z,hz,hmax⟩:=(isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    (⟨0,(l_disk_mem 0).mpr (by simp)⟩:lDisk.Nonempty) (b_leb_cont m).continuousOn
  have hB:BddAbove {r:ℝ | ∃ z∈lDisk,bLeb m z=r}:=⟨_,by rintro r ⟨w,hw,rfl⟩;exact hmax hw⟩
  have hS:({r:ℝ | ∃ z∈lDisk,bLeb m z=r}:Set ℝ).Nonempty:=⟨_,z,hz,rfl⟩
  have he:bLeb m z=bLambda m:=le_antisymm (le_csSup hB ⟨_,hz,rfl⟩) (csSup_le hS (by rintro r ⟨w,hw,rfl⟩;exact hmax hw))
  exact ⟨z,hz,he,fun w hw=>he ▸ hmax hw⟩
theorem b_boundary_max (m:ℕ):
    ∃ z:ℂ,‖z‖=1 ∧ bLeb m z=bBoundaryLambda m ∧ ∀ w:ℂ,‖w‖=1→bLeb m w≤bBoundaryLambda m:=by
  have hs:(sphere (0:ℂ) 1).Nonempty:=⟨1,by simp⟩
  obtain ⟨z,hz,hmax⟩:=(isCompact_sphere (0:ℂ) 1).exists_isMaxOn hs (b_leb_cont m).continuousOn
  have hzn:‖z‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hz
  have hB:BddAbove {r:ℝ | ∃ z:ℂ,‖z‖=1 ∧ bLeb m z=r}:=⟨_,by rintro r ⟨w,hw,rfl⟩;exact hmax (by simpa [Metric.mem_sphere,dist_zero_right] using hw)⟩
  have hS:({r:ℝ | ∃ z:ℂ,‖z‖=1 ∧ bLeb m z=r}:Set ℝ).Nonempty:=⟨_,z,hzn,rfl⟩
  have he:bLeb m z=bBoundaryLambda m:=le_antisymm (le_csSup hB ⟨_,hzn,rfl⟩) (csSup_le hS (by rintro r ⟨w,hw,rfl⟩;exact hmax (by simpa [Metric.mem_sphere,dist_zero_right] using hw)))
  exact ⟨z,hzn,he,fun w hw=>he ▸ hmax (by simpa [Metric.mem_sphere,dist_zero_right] using hw)⟩

def bNoise (m:ℕ)(η:ℕ→ℂ):ℂ[X]:=Lagrange.interpolate (Finset.range (bM m)) lSeq η
theorem b_noise_eval (m:ℕ)(η:ℕ→ℂ)(z:ℂ):(bNoise m η).eval z=∑ j∈Finset.range (bM m),η j*bBasis m j z:=by
  simp [bNoise,bBasis,aBasis,Lagrange.interpolate_apply,Polynomial.eval_finset_sum]
theorem b_noise_difference (m:ℕ)(r η:ℕ→ℂ):bNoise m (r+η)-bNoise m r=bNoise m η:=by
  simp [bNoise,map_add]
theorem b_noise_point (m:ℕ)(η:ℕ→ℂ)(ε:ℝ)(hη:∀ j<bM m,‖η j‖≤ε)(z:ℂ):
    ‖(bNoise m η).eval z‖≤ε*bLeb m z:=by
  rw [b_noise_eval,bLeb,Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hη j (Finset.mem_range.mp hj)) (norm_nonneg _)
theorem b_noise_phase (m:ℕ)(ε:ℝ)(he:0≤ε)(z:ℂ):
    ∃ η:ℕ→ℂ,(∀ j,‖η j‖=ε) ∧ ‖(bNoise m η).eval z‖=ε*bLeb m z:=by
  let η:=fun j=>(ε:ℂ)*bPhase (bBasis m j z)
  refine ⟨η,fun j=>by simp [η,b_phase_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he],?_⟩
  rw [b_noise_eval]
  have h: (∑ j∈Finset.range (bM m),η j*bBasis m j z)=((ε*bLeb m z:ℝ):ℂ):=by
    push_cast
    rw [bLeb,Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [η]
    rw [mul_assoc,b_phase_mul]
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg he (b_leb_nonneg _ _))]
theorem b_leb_boundary (m:ℕ)(z:ℂ)(hz:z∈lDisk):bLeb m z≤bBoundaryLambda m:=by
  obtain ⟨η,hη,hzη⟩:=b_noise_phase m 1 zero_le_one z
  rw [one_mul] at hzη
  rw [←hzη]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U:=ball (0:ℂ) 1) (isBounded_ball)
    (bNoise m η).differentiable.diffContOnCl
  · intro w hw
    have hwn:‖w‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using (frontier_ball_subset_sphere hw)
    have H:=b_noise_point m η 1 (fun j _=>(hη j).le) w
    rw [one_mul] at H
    exact H.trans ((b_boundary_max m).choose_spec.2.2 w hwn)
  · rwa [closure_ball (0:ℂ) (by norm_num : (1:ℝ)≠0)]
/-- Math Workspace anchor: h-464654e6e886d81f
真实单位根插值基函数的有理公式和有限几何和，实际最短角距 d，圆周上模长≤min(1,π/(Md))，圆盘和圆周 Lebesgue 极值相等。 -/
theorem b_lambda_boundary (m:ℕ):bLambda m=bBoundaryLambda m:=by
  obtain ⟨z,hz,he,hm⟩:=b_lambda_max m
  obtain ⟨w,hw,he',_⟩:=b_boundary_max m
  exact le_antisymm (he ▸ b_leb_boundary m z hz) (he' ▸ hm w ((l_disk_mem w).mpr hw.le))

theorem b_noise_bound (m:ℕ)(η:ℕ→ℂ)(ε:ℝ)(he:0≤ε)(hη:∀ j<bM m,‖η j‖≤ε)(z:ℂ)(hz:z∈lDisk):
    ‖(bNoise m η).eval z‖≤ε*bLambda m:=
  (b_noise_point m η ε hη z).trans (mul_le_mul_of_nonneg_left ((b_lambda_max m).choose_spec.2.2 z hz) he)
theorem b_noise_sharp (m:ℕ)(ε:ℝ)(he:0≤ε):
    ∃ η:ℕ→ℂ,(∀ j,‖η j‖=ε) ∧ ∃ z∈lDisk,‖(bNoise m η).eval z‖=ε*bLambda m:=by
  obtain ⟨z,hz,hz',_⟩:=b_lambda_max m
  obtain ⟨η,hη,heq⟩:=b_noise_phase m ε he z
  exact ⟨η,hη,z,hz,hz' ▸ heq⟩

-- Exact angular spacing: equal-size signed angular bins contain at most one root.
def bDelta (m:ℕ):ℝ:=2*Real.pi/(bM m)
def bBucketId (m:ℕ)(z:ℂ)(j:ℕ):ℕ:=⌊bDist z (lSeq j)/bDelta m⌋₊
def bBucket (m:ℕ)(z:ℂ)(k:ℕ):Finset ℕ:=
  (Finset.range (bM m)).filter (fun j=>bBucketId m z j=k)
theorem b_delta_pos (m:ℕ):0<bDelta m:=div_pos Real.two_pi_pos (by exact_mod_cast bM_pos m)
theorem b_bucket_dist {m j k:ℕ}{z:ℂ}(h:bBucketId m z j=k):
    (k:ℝ)*bDelta m≤bDist z (lSeq j) ∧ bDist z (lSeq j)<((k:ℝ)+1)*bDelta m:=by
  have hh:=Nat.floor_le (div_nonneg (b_distance_bounds z (lSeq j)).1 (b_delta_pos m).le)
  have ht:=Nat.lt_floor_add_one (bDist z (lSeq j)/bDelta m)
  change (bBucketId m z j:ℝ)≤bDist z (lSeq j)/bDelta m at hh
  change bDist z (lSeq j)/bDelta m<(bBucketId m z j:ℝ)+1 at ht
  rw [h] at hh ht
  exact ⟨(le_div_iff₀ (b_delta_pos m)).mp hh,(div_lt_iff₀ (b_delta_pos m)).mp ht⟩
theorem b_bucket_range {m:ℕ}(hm:0<m)(z:ℂ)(j:ℕ):bBucketId m z j<bM m/2+1:=by
  have hh:=b_bucket_dist (m:=m) (z:=z) (j:=j) rfl
  have hM:(0:ℝ)<bM m:=by exact_mod_cast bM_pos m
  have hcast:(bM m:ℝ)=2*(↑(bM m/2):ℝ):=by exact_mod_cast bM_even hm
  have hEq:(↑(bM m/2):ℝ)*bDelta m=Real.pi:=by
    unfold bDelta
    field_simp [hM.ne']
    linarith
  have h: (bBucketId m z j:ℝ)*bDelta m≤(↑(bM m/2):ℝ)*bDelta m:=hh.1.trans ((b_distance_bounds z (lSeq j)).2.trans_eq hEq.symm)
  have hk: (bBucketId m z j:ℝ)≤(↑(bM m/2):ℝ):=le_of_mul_le_mul_right h (b_delta_pos m)
  exact Nat.lt_succ_of_le (by exact_mod_cast hk)

theorem b_signed_separation {m i j:ℕ}(hi:i<bM m)(hj:j<bM m)(z:ℂ)(hz:‖z‖=1)
    (h:|bSigned z (lSeq i)-bSigned z (lSeq j)|<bDelta m):i=j:=by
  have hz0:z≠0:=norm_ne_zero_iff.mp (by rw [hz];norm_num)
  have hM:(0:ℝ)<bM m:=by exact_mod_cast bM_pos m
  have he:(Complex.exp (((bSigned z (lSeq i)-bSigned z (lSeq j):ℝ):ℂ)*I))^(bM m)=1:=by
    rw [ofReal_sub,sub_mul,Complex.exp_sub,b_signed_form z _ hz (l_seq_norm i),b_signed_form z _ hz (l_seq_norm j)]
    rw [div_pow,div_pow,div_pow,b_root hi,b_root hj]
    field_simp [pow_ne_zero _ hz0]
  rw [←Complex.exp_nat_mul] at he
  obtain ⟨k,hk⟩:=Complex.exp_eq_one_iff.mp he
  have hki:=congrArg Complex.im hk
  simp [Complex.mul_im] at hki
  have hi':(bM m:ℝ)*(bSigned z (lSeq i)-bSigned z (lSeq j))=(k:ℝ)*(2*Real.pi):=by
    simpa [mul_assoc,mul_comm,mul_left_comm] using hki
  have hp:= (abs_lt.mp h).2
  have hn:= (abs_lt.mp h).1
  have hpos: (bM m:ℝ)*bDelta m=2*Real.pi:=by unfold bDelta;field_simp [hM.ne']
  have hklo:(-1:ℝ)<(k:ℝ):=by
    have H:=mul_lt_mul_of_pos_left hn hM
    rw [mul_neg,hpos,hi'] at H
    nlinarith [Real.pi_pos]
  have hkhi:(k:ℝ)<1:=by
    have H:=mul_lt_mul_of_pos_left hp hM
    rw [hi',hpos] at H
    nlinarith [Real.pi_pos]
  have hk0:k=0:=by
    have h1:(-1:ℤ)<k:=by exact_mod_cast hklo
    have h2:k<1:=by exact_mod_cast hkhi
    omega
  rw [hk0,Int.cast_zero,zero_mul,mul_eq_zero] at hi'
  have harg:=sub_eq_zero.mp (hi'.resolve_left hM.ne')
  have ha:=b_signed_form z (lSeq i) hz (l_seq_norm i)
  rw [harg,b_signed_form z _ hz (l_seq_norm j)] at ha
  exact l_seq_inj (div_left_inj' hz0 |>.mp ha.symm)

theorem b_bucket_card {m k:ℕ}(z:ℂ)(hz:‖z‖=1):(bBucket m z k).card≤2:=by
  let S:=bBucket m z k
  let p:=fun j:ℕ=>0≤bSigned z (lSeq j)
  have hplus:(S.filter p).card≤1:=by
    rw [Finset.card_le_one]
    intro i hi j hj
    obtain ⟨hi',hpi⟩:=Finset.mem_filter.mp hi
    obtain ⟨hj',hpj⟩:=Finset.mem_filter.mp hj
    obtain ⟨hri,hki⟩:=Finset.mem_filter.mp hi'
    obtain ⟨hrj,hkj⟩:=Finset.mem_filter.mp hj'
    have hdi:=b_bucket_dist hki
    have hdj:=b_bucket_dist hkj
    unfold bDist at hdi hdj
    rw [abs_of_nonneg hpi] at hdi
    rw [abs_of_nonneg hpj] at hdj
    apply b_signed_separation (Finset.mem_range.mp hri) (Finset.mem_range.mp hrj) z hz
    rw [abs_lt]
    constructor <;> nlinarith [hdi.1,hdi.2,hdj.1,hdj.2]
  have hminus:(S.filter (fun j=>¬p j)).card≤1:=by
    rw [Finset.card_le_one]
    intro i hi j hj
    obtain ⟨hi',hpi⟩:=Finset.mem_filter.mp hi
    obtain ⟨hj',hpj⟩:=Finset.mem_filter.mp hj
    obtain ⟨hri,hki⟩:=Finset.mem_filter.mp hi'
    obtain ⟨hrj,hkj⟩:=Finset.mem_filter.mp hj'
    have hdi:=b_bucket_dist hki
    have hdj:=b_bucket_dist hkj
    unfold bDist at hdi hdj
    rw [abs_of_neg (lt_of_not_ge hpi)] at hdi
    rw [abs_of_neg (lt_of_not_ge hpj)] at hdj
    apply b_signed_separation (Finset.mem_range.mp hri) (Finset.mem_range.mp hrj) z hz
    rw [abs_lt]
    constructor <;> nlinarith [hdi.1,hdi.2,hdj.1,hdj.2]
  change S.card≤2
  rw [←Finset.card_filter_add_card_filter_not p]
  omega

theorem b_bucket_zero (m:ℕ)(z:ℂ)(hz:‖z‖=1):
    ∑ j∈bBucket m z 0,‖bBasis m j z‖≤2:=by
  calc _≤∑ _∈bBucket m z 0,(1:ℝ):=by
          apply Finset.sum_le_sum
          intro j hj
          exact b_basis_norm_one (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) z ((l_disk_mem z).mpr hz.le)
       _≤2:=by simpa using (show ((bBucket m z 0).card:ℝ)≤2 by exact_mod_cast b_bucket_card (m:=m) (k:=0) z hz)
theorem b_bucket_nonzero {m k:ℕ}(hk:0<k)(z:ℂ)(hz:‖z‖=1):
    ∑ j∈bBucket m z k,‖bBasis m j z‖≤(k:ℝ)⁻¹:=by
  have hM:(0:ℝ)<bM m:=by exact_mod_cast bM_pos m
  have hkR:(0:ℝ)<k:=by exact_mod_cast hk
  have hpos:0<(2*(k:ℝ)):=by positivity
  calc _≤∑ j∈bBucket m z k,(2*(k:ℝ))⁻¹:=by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hjr,hjid⟩:=Finset.mem_filter.mp hj
          have hd:= (b_bucket_dist hjid).1
          have hdpos:= (mul_pos hkR (b_delta_pos m)).trans_le hd
          refine ((b_basis_arc (Finset.mem_range.mp hjr) z hz hdpos).trans (min_le_right _ _)).trans ?_
          rw [inv_eq_one_div]
          apply (div_le_div_iff₀ (mul_pos hM hdpos) hpos).mpr
          have he: (bM m:ℝ)*bDelta m=2*Real.pi:=by unfold bDelta;field_simp [hM.ne']
          nlinarith [mul_le_mul_of_nonneg_left hd hM.le]
       _=((bBucket m z k).card:ℝ)*(2*(k:ℝ))⁻¹:=by simp
       _≤2*(2*(k:ℝ))⁻¹:=mul_le_mul_of_nonneg_right (by exact_mod_cast b_bucket_card (m:=m) (k:=k) z hz) (inv_nonneg.mpr hpos.le)
       _=(k:ℝ)⁻¹:=by field_simp [hkR.ne']

theorem b_upper_boundary {m:ℕ}(hm:0<m)(z:ℂ)(hz:‖z‖=1):
    bLeb m z≤2+(harmonic (bM m/2):ℝ):=by
  have hmaps:∀ j∈Finset.range (bM m),bBucketId m z j∈Finset.range (bM m/2+1):=
    fun j _=>Finset.mem_range.mpr (b_bucket_range hm z j)
  have he:(∑ k∈Finset.range (bM m/2+1),∑ j∈bBucket m z k,‖bBasis m j z‖)=bLeb m z:=
    Finset.sum_fiberwise_of_maps_to hmaps _
  rw [←he,Finset.sum_range_succ']
  have hsum:(∑ k∈Finset.range (bM m/2),∑ j∈bBucket m z (k+1),‖bBasis m j z‖)≤(harmonic (bM m/2):ℝ):=by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    exact Finset.sum_le_sum fun k _=>b_bucket_nonzero (Nat.succ_pos k) z hz
  linarith [b_bucket_zero m z hz]
theorem b_lambda_upper {m:ℕ}(hm:0<m):bLambda m≤2+(harmonic (bM m/2):ℝ):=by
  rw [b_lambda_boundary]
  obtain ⟨z,hz,he,_⟩:=b_boundary_max m
  rw [←he];exact b_upper_boundary hm z hz
/-- Math Workspace anchor: h-0743706ddb58bd0f
真实完整二进块 M≥2 与实际 Lagrange 基函数，真实紧圆盘 Lebesgue 极值不超过2+H_{M/2}≤3+log M。 -/
theorem b_log_upper {m:ℕ}(hm:0<m):bLambda m≤3+Real.log (bM m):=by
  have hh:=harmonic_le_one_add_log (bM m/2)
  have hhalf:(0:ℝ)<(↑(bM m/2):ℝ):=by
    have ha:=bM_even hm
    have hp:=bM_pos m
    exact_mod_cast (show 0<bM m/2 by omega)
  have hlog:=Real.log_le_log hhalf (show (↑(bM m/2):ℝ)≤bM m by exact_mod_cast Nat.div_le_self (bM m) 2)
  linarith [b_lambda_upper hm]

-- The signed odd half-step angles give exactly all roots around the midpoint.
def bTheta (m:ℕ)(k:Fin (bM m/2)):ℝ:=(2*(k.val:ℝ)+1)*Real.pi/(bM m)
def bAngle (m:ℕ)(t:Fin (bM m/2)×Bool):ℝ:=if t.2 then bTheta m t.1 else -bTheta m t.1
def bMidRoot (m:ℕ)(t:Fin (bM m/2)×Bool):ℂ:=lRot m*Complex.exp ((bAngle m t:ℂ)*I)
theorem b_theta_bounds {m:ℕ}(hm:0<m)(k:Fin (bM m/2)):0<bTheta m k ∧ bTheta m k<Real.pi:=by
  have hM:(0:ℝ)<bM m:=by exact_mod_cast bM_pos m
  have hcast:(bM m:ℝ)=2*(↑(bM m/2):ℝ):=by exact_mod_cast bM_even hm
  have hk:(k.val:ℝ)+1≤(↑(bM m/2):ℝ):=by exact_mod_cast k.isLt
  unfold bTheta
  refine ⟨by positivity,(div_lt_iff₀ hM).mpr ?_⟩
  nlinarith [mul_pos Real.pi_pos zero_lt_one]
theorem b_angle_bounds {m:ℕ}(hm:0<m)(t:Fin (bM m/2)×Bool):
    bAngle m t∈Ioc (-Real.pi) Real.pi:=by
  have h:=b_theta_bounds hm t.1
  unfold bAngle
  split_ifs <;> exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
theorem b_angle_abs (m:ℕ)(hm:0<m)(t:Fin (bM m/2)×Bool):|bAngle m t|=bTheta m t.1:=by
  have h:0≤bTheta m t.1:=(b_theta_bounds hm t.1).1.le
  unfold bAngle
  split_ifs <;> simp [abs_of_nonneg h]
theorem b_theta_power (m:ℕ)(k:Fin (bM m/2)):
    (Complex.exp ((bTheta m k:ℂ)*I))^(bM m)=-1:=by
  have hM:=bM_cast_ne m
  rw [←Complex.exp_nat_mul]
  have h:(bM m:ℂ)*((bTheta m k:ℂ)*I)=((2*k.val+1:ℕ):ℂ)*((Real.pi:ℂ)*I):=by
    unfold bTheta
    push_cast
    field_simp [hM]
  rw [h,Complex.exp_nat_mul,Complex.exp_pi_mul_I,pow_add,pow_mul]
  norm_num
theorem b_mid_root_power (m:ℕ)(t:Fin (bM m/2)×Bool):(bMidRoot m t)^(bM m)=1:=by
  unfold bMidRoot
  rw [mul_pow,show (lRot m)^(bM m)=-1 from l_rot_power m]
  unfold bAngle
  split_ifs with h
  · rw [b_theta_power];norm_num
  · rw [ofReal_neg,show (-↑(bTheta m t.1):ℂ)*I=-(↑(bTheta m t.1)*I) by ring,Complex.exp_neg,inv_pow,b_theta_power]
    norm_num
theorem b_mid_signed {m:ℕ}(hm:0<m)(t:Fin (bM m/2)×Bool):
    bSigned (lRot m) (bMidRoot m t)=bAngle m t:=by
  unfold bSigned bMidRoot
  rw [mul_div_cancel_left₀ _ (l_rot_ne m),Complex.arg_exp_mul_I]
  apply (toIocMod_eq_self _).mpr
  simpa [show -Real.pi+2*Real.pi=Real.pi by ring] using b_angle_bounds hm t

theorem b_angle_inj {m:ℕ}(hm:0<m):Function.Injective (bAngle m):=by
  intro x y he
  have hx:=b_theta_bounds hm x.1
  have hy:=b_theta_bounds hm y.1
  obtain ⟨⟨i,hi⟩,s⟩:=x
  obtain ⟨⟨j,hj⟩,t⟩:=y
  have hθ:Function.Injective (bTheta m):=by
    intro u v h
    unfold bTheta at h
    have hM:(0:ℝ)<bM m:=by exact_mod_cast bM_pos m
    apply Fin.ext
    have h1:= (div_left_inj' hM.ne').mp h
    have heq:(u.val:ℝ)=v.val:=by nlinarith [Real.pi_pos]
    exact_mod_cast heq
  cases s <;> cases t <;> simp [bAngle] at he ⊢
  · exact congrArg Fin.val (hθ he)
  · exact False.elim (by linarith)
  · exact False.elim (by linarith)
  · exact congrArg Fin.val (hθ he)

theorem b_mid_root_inj {m:ℕ}(hm:0<m):Function.Injective (bMidRoot m):=by
  intro x y h
  apply b_angle_inj hm
  rw [←b_mid_signed hm x,←b_mid_signed hm y,h]
theorem b_find_index {m:ℕ}(q:ℂ)(hq:q^(bM m)=1):∃ j:Fin (bM m),lSeq j.val=q:=by
  have hh:q∈lBlock m:=(l_complete_roots m q).mpr hq
  obtain ⟨j,hj,he⟩:=List.mem_iff_getElem.mp hh
  have hj':j<bM m:=by simpa [bM,l_block_length] using hj
  refine ⟨⟨j,hj'⟩,?_⟩
  exact (l_seq_block hj').trans he
def bMidIndex (m:ℕ)(t:Fin (bM m/2)×Bool):Fin (bM m):=
  Classical.choose (b_find_index (bMidRoot m t) (b_mid_root_power m t))
theorem b_mid_index_eq (m:ℕ)(t:Fin (bM m/2)×Bool):
    lSeq (bMidIndex m t).val=bMidRoot m t:=Classical.choose_spec (b_find_index _ (b_mid_root_power m t))
theorem b_mid_bijective {m:ℕ}(hm:0<m):Function.Bijective (bMidIndex m):=by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    apply b_mid_root_inj hm
    rw [←b_mid_index_eq,←b_mid_index_eq,h]
  · simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    rw [mul_comm,←bM_even hm]
theorem b_mid_distance {m:ℕ}(hm:0<m)(t:Fin (bM m/2)×Bool):
    bDist (lRot m) (lSeq (bMidIndex m t).val)=bTheta m t.1:=by
  rw [b_mid_index_eq,bDist,b_mid_signed hm,b_angle_abs m hm]
theorem b_mid_term {m:ℕ}(hm:0<m)(t:Fin (bM m/2)×Bool):
    ‖bBasis m (bMidIndex m t).val (lRot m)‖=
       1/((bM m:ℝ)*Real.sin (bTheta m t.1/2)):=by
  have hθ:=b_theta_bounds hm t.1
  have hn:lRot m≠lSeq (bMidIndex m t).val:=by
    intro he
    have h:=b_mid_distance hm t
    rw [he] at h
    simp [bDist,bSigned,div_self (b_root_ne _)] at h
    linarith
  rw [b_basis_rational (bMidIndex m t).isLt _ hn,norm_div,norm_mul,norm_mul,Complex.norm_natCast,norm_pow,l_seq_norm,one_pow,mul_one,
    show (lRot m)^(bM m)=-1 from l_rot_power m,b_chord_exact _ _ (l_rot_norm m) (l_seq_norm _),b_mid_distance hm t]
  norm_num
  ring
theorem b_mid_term_lower {m:ℕ}(hm:0<m)(t:Fin (bM m/2)×Bool):
    2/(Real.pi*(2*(t.1.val:ℝ)+1))≤‖bBasis m (bMidIndex m t).val (lRot m)‖:=by
  have hθ:=b_theta_bounds hm t.1
  have hM:(0:ℝ)<bM m:=by exact_mod_cast bM_pos m
  have hp:0<Real.pi*(2*(t.1.val:ℝ)+1):=by positivity
  have hs:0<Real.sin (bTheta m t.1/2):=Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  rw [b_mid_term hm]
  apply (div_le_div_iff₀ hp (mul_pos hM hs)).mpr
  have h:=Real.sin_le (x:=bTheta m t.1/2) (by linarith) 
  have he:(bM m:ℝ)*bTheta m t.1=Real.pi*(2*(t.1.val:ℝ)+1):=by
    unfold bTheta
    field_simp [hM.ne']
  nlinarith [mul_le_mul_of_nonneg_left h hM.le]

theorem b_mid_lower {m:ℕ}(hm:0<m):
    (4/Real.pi)*(∑ k∈Finset.range (bM m/2),(2*(k:ℝ)+1)⁻¹)≤bLeb m (lRot m):=by
  unfold bLeb
  rw [←Fin.sum_univ_eq_sum_range (fun j:ℕ=>‖bBasis m j (lRot m)‖)]
  rw [←(b_mid_bijective hm).sum_comp (fun j:Fin (bM m)=>‖bBasis m j.val (lRot m)‖)]
  have hh:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>b_mid_term_lower hm t)
  refine le_trans ?_ hh
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [←Fin.sum_univ_eq_sum_range (fun k:ℕ=>(2*(k:ℝ)+1)⁻¹)]
  rw [Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k _
  field_simp [Real.pi_ne_zero,show 2*(k.val:ℝ)+1≠0 by positivity]
  ring

theorem b_harmonic_odd (N:ℕ):
    (harmonic N:ℝ)≤2*(∑ k∈Finset.range N,(2*(k:ℝ)+1)⁻¹):=by
  rw [Finset.mul_sum]
  simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  apply Finset.sum_le_sum
  intro k _
  rw [Nat.cast_add,Nat.cast_one,inv_eq_one_div,inv_eq_one_div]
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

/-- Math Workspace anchor: h-f8dc9f9a4660a98e
真实完整块 Lambda≥(4/π)奇数倒数和≥(2/π)H_{M/2}≥(2/π)log(M/2+1)；实际插值扰动范数≤εΛ≤ε(3+log M)，并可达。 -/
theorem b_log_lower {m:ℕ}(hm:0<m):2/Real.pi*Real.log ((bM m/2:ℕ)+1)≤bLambda m:=by
  have hpos:0≤2/Real.pi:=by positivity
  have h:=mul_le_mul_of_nonneg_left (log_add_one_le_harmonic (bM m/2)) hpos
  have h2:=mul_le_mul_of_nonneg_left (b_harmonic_odd (bM m/2)) hpos
  have h3:=b_mid_lower hm
  have h4: bLeb m (lRot m)≤bLambda m:=(b_lambda_max m).choose_spec.2.2 _ ((l_disk_mem _).mpr (l_rot_norm m).le)
  push_cast at h ⊢
  refine h.trans (h2.trans ?_)
  convert h3.trans h4 using 1
  ring

theorem b_noise_log {m:ℕ}(hm:0<m)(η:ℕ→ℂ)(ε:ℝ)(he:0≤ε)
    (hη:∀ j<bM m,‖η j‖≤ε)(z:ℂ)(hz:z∈lDisk):
    ‖(bNoise m η).eval z‖≤ε*(3+Real.log (bM m)):=
  (b_noise_bound m η ε he hη z hz).trans (mul_le_mul_of_nonneg_left (b_log_upper hm) he)

theorem b_noise_32 (η:ℕ→ℂ)(hη:∀ j<32,‖η j‖≤(10:ℝ)⁻¹^6)(z:ℂ)(hz:z∈lDisk):
    ‖(bNoise 5 η).eval z‖<6.5*(10:ℝ)⁻¹^6:=by
  have H:=b_noise_log (m:=5) (by decide) η ((10:ℝ)⁻¹^6) (by positivity) (by simpa [bM] using hη) z hz
  have hlog:Real.log (32:ℝ)=5*Real.log 2:=by
    rw [show (32:ℝ)=2^5 by norm_num,Real.log_pow];norm_num
  have hM:(bM 5:ℝ)=32:=by norm_num [bM]
  rw [hM,hlog] at H
  nlinarith [Real.log_two_lt_d9]

/-- Math Workspace anchor: h-47fb2405e02cd0e6
真实角距分桶宽2π/M，同侧节点至多一项，完整块对数上界；中点奇数角距离每个恰两次，真实对数下界。 -/
theorem b_lower_chain {m:ℕ}(hm:0<m):
    2/Real.pi*(harmonic (bM m/2):ℝ)≤(4/Real.pi)*(∑ k∈Finset.range (bM m/2),(2*(k:ℝ)+1)⁻¹) ∧
    (4/Real.pi)*(∑ k∈Finset.range (bM m/2),(2*(k:ℝ)+1)⁻¹)≤bLambda m:=by
  constructor
  · have h:=mul_le_mul_of_nonneg_left (b_harmonic_odd (bM m/2)) (show 0≤2/Real.pi by positivity)
    convert h using 1
    ring
  · exact (b_mid_lower hm).trans ((b_lambda_max m).choose_spec.2.2 _ ((l_disk_mem _).mpr (l_rot_norm m).le))

def bNoiseMax (m:ℕ)(η:ℕ→ℂ):ℝ:=sSup {r | ∃ z∈lDisk,‖(bNoise m η).eval z‖=r}
theorem b_noise_max (m:ℕ)(η:ℕ→ℂ):
    ∃ z∈lDisk,‖(bNoise m η).eval z‖=bNoiseMax m η ∧ ∀ w∈lDisk,‖(bNoise m η).eval w‖≤bNoiseMax m η:=by
  obtain ⟨z,hz,hmax⟩:=(isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    (⟨0,(l_disk_mem 0).mpr (by simp)⟩:lDisk.Nonempty) (bNoise m η).continuous.norm.continuousOn
  have hB:BddAbove {r:ℝ | ∃ z∈lDisk,‖(bNoise m η).eval z‖=r}:=⟨_,by rintro r ⟨w,hw,rfl⟩;exact hmax hw⟩
  have hS:({r:ℝ | ∃ z∈lDisk,‖(bNoise m η).eval z‖=r}:Set ℝ).Nonempty:=⟨_,z,hz,rfl⟩
  have he:‖(bNoise m η).eval z‖=bNoiseMax m η:=le_antisymm (le_csSup hB ⟨_,hz,rfl⟩) (csSup_le hS (by rintro r ⟨w,hw,rfl⟩;exact hmax hw))
  exact ⟨z,hz,he,fun w hw=>he ▸ hmax hw⟩

theorem b_noise_norm_bound (m:ℕ)(η:ℕ→ℂ)(ε:ℝ)(he:0≤ε)(hη:∀ j<bM m,‖η j‖≤ε):
    bNoiseMax m η≤ε*bLambda m:=by
  obtain ⟨z,hz,heq,_⟩:=b_noise_max m η
  rw [←heq];exact b_noise_bound m η ε he hη z hz

theorem b_noise_norm_sharp (m:ℕ)(ε:ℝ)(he:0≤ε):
    ∃ η:ℕ→ℂ,(∀ j,‖η j‖=ε) ∧ bNoiseMax m η=ε*bLambda m:=by
  obtain ⟨η,hη,z,hz,heq⟩:=b_noise_sharp m ε he
  exact ⟨η,hη,le_antisymm (b_noise_norm_bound m η ε he (fun j _=>(hη j).le))
    (heq ▸ (b_noise_max m η).choose_spec.2.2 z hz)⟩

/-- Math Workspace anchor: h-fbff148a4469bd8a
M=32，独立复扰动幅度≤10⁻⁶，真实最大扰动模严格小于6.5·10⁻⁶，任意预算ε下可达到εΛ。 -/
theorem b_noise_32_norm (η:ℕ→ℂ)(hη:∀ j<32,‖η j‖≤(10:ℝ)⁻¹^6):
    bNoiseMax 5 η<6.5*(10:ℝ)⁻¹^6:=by
  obtain ⟨z,hz,heq,_⟩:=b_noise_max 5 η
  rw [←heq];exact b_noise_32 η hη z hz

theorem b_noise_norm_log {m:ℕ}(hm:0<m)(η:ℕ→ℂ)(ε:ℝ)(he:0≤ε)(hη:∀ j<bM m,‖η j‖≤ε):
    bNoiseMax m η≤ε*(3+Real.log (bM m)):=
  (b_noise_norm_bound m η ε he hη).trans (mul_le_mul_of_nonneg_left (b_log_upper hm) he)

end
end MathLibrary.ApproximationTheory.LejaStability
