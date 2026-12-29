import MathLibrary.ApproximationTheory.LejaStability
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.LejaComplement
open Set Filter Polynomial Complex Metric
open MathLibrary.ApproximationTheory.DyadicLeja MathLibrary.ApproximationTheory.LejaAnalytic MathLibrary.ApproximationTheory.LejaStability
open scoped BigOperators Topology ComplexConjugate
noncomputable section

-- Reversal of exactly m binary digits, recursively dividing at the highest bit.
def cRev : ℕ→ℕ→ℕ
  | 0,_=>0
  | m+1,j=>if j<2^m then 2*cRev m j else 2*cRev m (j-2^m)+1
def cOmega (m:ℕ):ℂ:=Complex.exp (((2*Real.pi/(2^m:ℕ):ℝ):ℂ)*I)
def cFlip (m:ℕ)(z:ℂ):ℂ:=(cOmega m)⁻¹*conj z
def cComp (m n:ℕ):ℂ[X]:=∏ j∈Finset.range (2^m-n),(X-C (lSeq (n+j)))
def cVal (m n:ℕ)(z:ℂ):ℂ:=(cComp m n).eval z
def cMax (m n:ℕ):ℝ:=sSup {r | ∃ z∈lDisk,‖cVal m n z‖=r}

theorem c_rev_bound {m j:ℕ}(hj:j<2^m):cRev m j<2^m:=by
  induction m generalizing j with
  | zero=>simp [cRev]
  | succ m ih=>
    rw [pow_succ] at hj ⊢
    unfold cRev
    split_ifs with h
    · have hh:=ih h;omega
    · have hh:=ih (show j-2^m<2^m by omega);omega

theorem c_rev_reflect {m j:ℕ}(hj:j<2^m):cRev m (2^m-1-j)=2^m-1-cRev m j:=by
  induction m generalizing j with
  | zero=>simp [cRev]
  | succ m ih=>
    have hN:0<2^m:=by positivity
    rw [pow_succ] at hj
    have he:(2^ (m+1):ℕ)=2^m*2:=pow_succ _ _
    by_cases h:j<2^m
    · have hc:¬2^ (m+1)-1-j<2^m:=by omega
      have hx:(2^(m+1)-1-j)-2^m=2^m-1-j:=by omega
      rw [cRev,if_neg hc,hx,ih h,cRev,if_pos h]
      have hb:=c_rev_bound h
      omega
    · let r:=j-2^m
      have hr:r<2^m:=by dsimp [r];omega
      have he':j=2^m+r:=by dsimp [r];omega
      have hc:2^(m+1)-1-j<2^m:=by omega
      have hx:2^(m+1)-1-j=2^m-1-r:=by omega
      rw [cRev,if_pos hc,hx,ih hr,cRev,if_neg h]
      change 2*(2^m-1-cRev m r)=2^(m+1)-1-(2*cRev m r+1)
      have hb:=c_rev_bound hr
      omega

theorem c_omega_norm (m:ℕ):‖cOmega m‖=1:=Complex.norm_exp_ofReal_mul_I _
theorem c_omega_ne (m:ℕ):cOmega m≠0:=Complex.exp_ne_zero _
theorem c_omega_zero:cOmega 0=1:=by
  unfold cOmega
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨1,?_⟩
  norm_num
theorem c_omega_pow (m:ℕ):(cOmega m)^(2^m)=1:=by
  unfold cOmega
  rw [←Complex.exp_nat_mul]
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨1,?_⟩
  have h:(2^m:ℕ)≠0:=by positivity
  push_cast
  field_simp [Nat.cast_ne_zero.mpr h]
theorem c_omega_succ (m:ℕ):cOmega (m+1)=lRot m:=by
  unfold cOmega lRot
  congr 1
  push_cast
  rw [pow_succ]
  field_simp
theorem c_omega_square (m:ℕ):(cOmega (m+1))^2=cOmega m:=by
  unfold cOmega
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

theorem c_bit_reversal {m j:ℕ}(hj:j<2^m):lSeq j=(cOmega m)^(cRev m j):=by
  induction m generalizing j with
  | zero=>
    have he:j=0:=by simpa using hj
    subst j;simp [cRev,l_seq_zero]
  | succ m ih=>
    by_cases h:j<2^m
    · rw [cRev,if_pos h,ih h,pow_mul]
      rw [c_omega_square]
    · let r:=j-2^m
      have hr:r<2^m:=by rw [pow_succ] at hj;dsimp [r];omega
      have he:j=2^m+r:=by dsimp [r];omega
      rw [cRev,if_neg h,pow_succ,pow_mul,c_omega_square,←ih hr]
      change lSeq j=lSeq r*cOmega (m+1)
      rw [he,l_seq_rotate hr,c_omega_succ]
      ring

theorem c_flip_norm (m:ℕ)(z:ℂ):‖cFlip m z‖=‖z‖:=by
  simp [cFlip,c_omega_norm]
theorem c_flip_isometry (m:ℕ)(z w:ℂ):‖cFlip m z-cFlip m w‖=‖z-w‖:=by
  rw [cFlip,cFlip,←mul_sub,←map_sub,norm_mul,norm_inv,c_omega_norm,inv_one,one_mul,Complex.norm_conj]
theorem c_flip_twice (m:ℕ)(z:ℂ):cFlip m (cFlip m z)=z:=by
  unfold cFlip
  rw [map_mul,map_inv₀,Complex.conj_conj,←Complex.inv_eq_conj (c_omega_norm m),inv_inv,←mul_assoc]
  rw [inv_mul_cancel₀ (c_omega_ne m),one_mul]
theorem c_reflect_node {m j:ℕ}(hj:j<2^m):lSeq (2^m-1-j)=cFlip m (lSeq j):=by
  have hN:0<2^m:=by positivity
  have hi:2^m-1-j<2^m:=by omega
  have hrev:=c_rev_bound hj
  rw [c_bit_reversal hi,c_rev_reflect hj,cFlip,c_bit_reversal hj,map_pow,←Complex.inv_eq_conj (c_omega_norm m),inv_pow]
  have hpow:(cOmega m)^(2^m-1-cRev m j)*(cOmega m)^(cRev m j+1)=1:=by
    rw [←pow_add,show 2^m-1-cRev m j+(cRev m j+1)=2^m by omega,c_omega_pow]
  have hp:(cOmega m)^(cRev m j+1)≠0:=pow_ne_zero _ (c_omega_ne m)
  apply (mul_right_cancel₀ hp)
  rw [hpow,pow_succ]
  field_simp [c_omega_ne m,pow_ne_zero _ (c_omega_ne m)]

theorem c_comp_eval (m n:ℕ)(z:ℂ):cVal m n z=∏ j∈Finset.range (2^m-n),(z-lSeq (n+j)):=by simp [cVal,cComp,Polynomial.eval_prod]
theorem c_product_poly {m n:ℕ}(hn:n≤2^m):lPoly lSeq n*cComp m n=X^(2^m)-1:=by
  rw [←l_complete_poly]
  unfold lPoly cComp
  rw [←Finset.prod_range_add]
  have he:n+(2^m-n)=2^m:=by omega
  rw [he]
theorem c_product_eval {m n:ℕ}(hn:n≤2^m)(z:ℂ):lVal lSeq n z*cVal m n z=z^(2^m)-1:=by
  simpa [lVal,cVal] using congrArg (Polynomial.eval z) (c_product_poly hn)
theorem c_comp_flip_eval {m n:ℕ}(hn:n≤2^m)(z:ℂ):
    ‖cVal m n (cFlip m z)‖=‖lVal lSeq (2^m-n) z‖:=by
  rw [c_comp_eval,l_val_prod,norm_prod,norm_prod]
  rw [←Finset.prod_range_reflect (fun j=>‖cFlip m z-lSeq (n+j)‖) (2^m-n)]
  apply Finset.prod_congr rfl
  intro j hj
  have hj':j<2^m-n:=Finset.mem_range.mp hj
  have he:n+(2^m-n-1-j)=2^m-1-j:=by omega
  rw [he,c_reflect_node (by omega:j<2^m),c_flip_isometry]

/-- Math Workspace anchor: h-e24637d6233ca21f
真实 m 位二进反转及已冻结无限 Leja 序列的精确 ω 指数，反向排列严格对应旋转共轭等距变换；实际补多项式乘积和最大模。 -/
theorem c_comp_max {m n:ℕ}(hn:n≤2^m):cMax m n=lMax lSeq (2^m-n):=by
  unfold cMax lMax
  congr 1
  ext r
  constructor
  · rintro ⟨z,hz,rfl⟩
    have he:=c_comp_flip_eval hn (cFlip m z)
    rw [c_flip_twice] at he
    refine ⟨cFlip m z,(l_disk_mem _).mpr (by rw [c_flip_norm];exact (l_disk_mem _).mp hz),he.symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨cFlip m z,(l_disk_mem _).mpr (by rw [c_flip_norm];exact (l_disk_mem _).mp hz),c_comp_flip_eval hn z⟩
theorem c_comp_max_exact {m n:ℕ}(hn:n≤2^m):cMax m n=2^(lPop (2^m-n)):=by rw [c_comp_max hn,l_max_formula]
theorem c_comp_point_bound {m n:ℕ}(hn:n≤2^m)(z:ℂ)(hz:z∈lDisk):
    ‖cVal m n z‖≤cMax m n:=by
  rw [c_comp_max hn]
  have h:=c_comp_flip_eval hn (cFlip m z)
  rw [c_flip_twice] at h
  rw [h,←l_peak_eq_max]
  exact (l_leja.2.2 _).2 _ ((l_disk_mem _).mpr (by rw [c_flip_norm];exact (l_disk_mem _).mp hz))
theorem c_comp_empty (m:ℕ):cComp m (2^m)=1 ∧ cMax m (2^m)=1:=by
  constructor
  · simp [cComp]
  · rw [c_comp_max_exact le_rfl];simp [lPop]

-- Binary population count and true trailing-zero valuation.
def cV2 (n:ℕ):ℕ:=n.bitIndices.headD 0
theorem c_pop_even (q:ℕ):lPop (2*q)=lPop q:=by simp [lPop]
theorem c_pop_odd (q:ℕ):lPop (2*q+1)=lPop q+1:=by simp [lPop]
theorem c_pop_reflect {m j:ℕ}(hj:j<2^m):lPop (2^m-1-j)+lPop j=m:=by
  induction m generalizing j with
  | zero=>have h:j=0:=by simpa using hj
          subst j;simp [lPop]
  | succ m ih=>
    have hp:0<2^m:=by positivity
    have he:2^(m+1)=2^m*2:=pow_succ _ _
    rw [he] at hj
    by_cases h:j<2^m
    · have hr:2^m-1-j<2^m:=by omega
      rw [show 2^(m+1)-1-j=2^m+(2^m-1-j) by omega,l_pop_split hr]
      have hh:=ih h
      omega
    · let r:=j-2^m
      have hr:r<2^m:=by dsimp [r];omega
      have hj':j=2^m+r:=by dsimp [r];omega
      rw [show 2^(m+1)-1-j=2^m-1-r by omega,hj',l_pop_split hr]
      have hh:=ih hr
      omega

theorem c_v2_odd (q:ℕ):cV2 (2*q+1)=0:=by simp [cV2]
theorem c_bits_nonempty {q:ℕ}(hq:0<q):q.bitIndices≠[]:=by
  intro h
  have H:=Nat.twoPowSum_bitIndices q
  simp [h] at H
  omega
theorem c_v2_even {q:ℕ}(hq:0<q):cV2 (2*q)=cV2 q+1:=by
  unfold cV2
  rw [Nat.bitIndices_two_mul]
  cases h:q.bitIndices with
  | nil=>exact False.elim (c_bits_nonempty hq h)
  | cons a L=>simp

theorem c_v2_factor {n:ℕ}(hn:0<n):∃ q:ℕ,n=2^(cV2 n)*(2*q+1):=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    let q:=n/2
    by_cases he:n%2=0
    · have hq:0<q:=by dsimp [q];omega
      have hqn:q<n:=by dsimp [q];omega
      obtain ⟨k,hk⟩:=ih q hqn hq
      have hn':n=2*q:=by dsimp [q];omega
      refine ⟨k,?_⟩
      rw [hn',c_v2_even hq,pow_succ]
      calc 2*q=2*(2^(cV2 q)*(2*k+1)):=congrArg (2*·) hk
           _=_:=by ring
    · have hn':n=2*q+1:=by dsimp [q];omega
      exact ⟨q,by rw [hn',c_v2_odd,pow_zero,one_mul]⟩

theorem c_v2_exact {n:ℕ}(hn:0<n):2^(cV2 n)∣n ∧ ¬2^(cV2 n+1)∣n:=by
  obtain ⟨q,hq⟩:=c_v2_factor hn
  refine ⟨⟨2*q+1,hq⟩,?_⟩
  rintro ⟨k,hk⟩
  rw [pow_succ] at hk
  have hh:2^(cV2 n)*(2*q+1)=2^(cV2 n)*(2*k):=hq.symm.trans (hk.trans (by ring))
  have he:=mul_left_cancel₀ (show (2:ℕ)^(cV2 n)≠0 by positivity) hh
  omega

theorem c_pop_pred {n:ℕ}(hn:0<n):lPop (n-1)+1=lPop n+cV2 n:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    let q:=n/2
    by_cases he:n%2=0
    · have hq:0<q:=by dsimp [q];omega
      have hqn:q<n:=by dsimp [q];omega
      have hn':n=2*q:=by dsimp [q];omega
      have hh:=ih q hqn hq
      rw [hn',show 2*q-1=2*(q-1)+1 by omega,c_pop_odd,c_pop_even,c_v2_even hq]
      omega
    · have hn':n=2*q+1:=by dsimp [q];omega
      rw [hn',show 2*q+1-1=2*q by omega,c_pop_even,c_pop_odd,c_v2_odd]

theorem c_pop_complement {m n:ℕ}(hn:0<n)(hN:n≤2^m):
    lPop (2^m-n)+lPop (n-1)=m:=by
  have hr:n-1<2^m:=by omega
  have hh:=c_pop_reflect hr
  rwa [show 2^m-1-(n-1)=2^m-n by omega] at hh
theorem c_pop_joint {m n:ℕ}(hn:0<n)(hN:n≤2^m):
    lPop n+lPop (2^m-n)+cV2 n=m+1:=by
  have hh:=c_pop_complement hn hN
  have hp:=c_pop_pred hn
  omega

theorem c_joint_ratio {m n:ℕ}(hn:0<n)(hN:n≤2^m):
    lMax lSeq n*cMax m n/(2^m:ℝ)=2/((2:ℝ)^(cV2 n)):=by
  rw [l_max_formula,c_comp_max_exact hN,←pow_add]
  have he:=c_pop_joint hn hN
  have hp:((2:ℝ)^ (lPop n+lPop (2^m-n)))*2^(cV2 n)=2^m*2:=by
    rw [←pow_add,he,pow_succ]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  nlinarith
/-- Math Workspace anchor: h-b90df8c4f51cf98e
真实前缀与补节点最高模的联合比值精确为 2/2^{v₂(n)}≤2，含完整块 n=N；真实前缀根处导数乘积及 Lagrange 基界。 -/
theorem c_joint_bound {m n:ℕ}(hn:0<n)(hN:n≤2^m):
    lMax lSeq n*cMax m n/(2^m:ℝ)≤2:=by
  rw [c_joint_ratio hn hN]
  apply (div_le_iff₀ (by positivity)).mpr
  have h:(1:ℝ)≤2^(cV2 n):=one_le_pow₀ (by norm_num)
  linarith

theorem c_derivative_identity {m n j:ℕ}(hN:n≤2^m)(hj:j<n):
    (lPoly lSeq n).derivative.eval (lSeq j)*cVal m n (lSeq j)=(2^m:ℕ)*(lSeq j)^(2^m-1):=by
  have h:=congrArg (fun p:ℂ[X]=>p.derivative.eval (lSeq j)) (c_product_poly hN)
  have hz:lVal lSeq n (lSeq j)=0:=l_val_root _ _ _ hj
  change (lPoly lSeq n).eval (lSeq j)=0 at hz
  simpa [Polynomial.derivative_mul,Polynomial.derivative_X_pow,cVal,hz] using h
theorem c_derivative_norm {m n j:ℕ}(hN:n≤2^m)(hj:j<n):
    ‖(lPoly lSeq n).derivative.eval (lSeq j)‖*‖cVal m n (lSeq j)‖=(2^m:ℕ):=by
  have h:=congrArg norm (c_derivative_identity hN hj)
  simpa [norm_pow,l_seq_norm j] using h
theorem c_comp_node_nonzero {m n j:ℕ}(hN:n≤2^m)(hj:j<n):cVal m n (lSeq j)≠0:=by
  intro h
  have he:=c_derivative_norm hN hj
  rw [h,norm_zero,mul_zero] at he
  have hp:(0:ℝ)<(2^m:ℕ):=by exact_mod_cast (show (0:ℕ)<2^m by positivity)
  linarith
theorem c_derivative_inverse {m n j:ℕ}(hN:n≤2^m)(hj:j<n):
    ‖(lPoly lSeq n).derivative.eval (lSeq j)‖⁻¹=‖cVal m n (lSeq j)‖/(2^m:ℕ):=by
  have hd:‖(lPoly lSeq n).derivative.eval (lSeq j)‖≠0:=norm_ne_zero_iff.mpr (a_deriv_nonzero hj)
  have hp:((2^m:ℕ):ℝ)≠0:=by positivity
  have he:=c_derivative_norm hN hj
  apply (eq_div_iff hp).mpr
  rw [←he,←mul_assoc,inv_mul_cancel₀ hd,one_mul]
theorem c_derivative_lower {m n j:ℕ}(hN:n≤2^m)(hj:j<n):
    (2^m:ℕ)/cMax m n≤‖(lPoly lSeq n).derivative.eval (lSeq j)‖:=by
  have hc:0<cMax m n:=by rw [c_comp_max_exact hN];positivity
  have h:=c_comp_point_bound hN (lSeq j) (a_node_mem j)
  apply (div_le_iff₀ hc).mpr
  rw [←c_derivative_norm hN hj]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
/-- Math Workspace anchor: h-a0ff88bfdf10cd1f
真实前缀节点处 w_n′ 非零及 |w_n′(e_j)|≥N/||v||_D，圆盘内非节点真实 Lagrange 基模≤2/|z−e_j|。 -/
theorem c_prefix_basis_bound {m n j:ℕ}(hN:n≤2^m)(hj:j<n)(z:ℂ)(hz:z∈lDisk)(hne:z≠lSeq j):
    ‖(aBasis n j).eval z‖≤2/‖z-lSeq j‖:=by
  have hn:0<n:=by omega
  have hD:0<‖z-lSeq j‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hw:‖lVal lSeq n z‖≤lMax lSeq n:=by
    rw [←l_peak_eq_max];exact (l_leja.2.2 n).2 z hz
  have hv:=c_comp_point_bound hN (lSeq j) (a_node_mem j)
  have hM:0≤lMax lSeq n:=by rw [l_max_formula];positivity
  rw [a_basis_formula hj z hne,norm_div,norm_mul,div_eq_mul_inv,mul_inv_rev,c_derivative_inverse hN hj]
  calc _=‖lVal lSeq n z‖*(‖cVal m n (lSeq j)‖/(2^m:ℕ))/‖z-lSeq j‖:=by rw [div_eq_mul_inv];ring
       _≤(lMax lSeq n*cMax m n/(2^m:ℕ))/‖z-lSeq j‖:=by
          apply div_le_div_of_nonneg_right _ hD.le
          rw [←mul_div_assoc]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul hw hv (norm_nonneg _) hM
       _≤2/‖z-lSeq j‖:=by
          apply div_le_div_of_nonneg_right _ hD.le
          exact_mod_cast c_joint_bound hn hN

theorem c_rev_eight:
    List.ofFn (fun j:Fin 8=>cRev 3 j.val)=[0,4,2,6,1,5,3,7]:=by decide
/-- Math Workspace anchor: h-f646ba020cac0375
真实三位反转列表 [0,4,2,6,1,5,3,7]；所有八个索引的反向节点恒等成立。 -/
theorem c_reflect_eight (j:Fin 8):lSeq (7-j.val)=cFlip 3 (lSeq j.val):=c_reflect_node (m:=3) j.isLt
/-- Math Workspace anchor: h-357d23864650867c
真实补多项式最大模为2^{popcount(N−n)}；二进计数恒等式及 n=5,6,7,8 对 N=8 的精确联合比值2,1,2,1/4。 -/
theorem c_ratio_eight:
    lMax lSeq 5*cMax 3 5/8=2 ∧ lMax lSeq 6*cMax 3 6/8=1 ∧
    lMax lSeq 7*cMax 3 7/8=2 ∧ lMax lSeq 8*cMax 3 8/8=1/4:=by
  have h5:=c_joint_ratio (m:=3) (n:=5) (by decide) (by decide)
  have h6:=c_joint_ratio (m:=3) (n:=6) (by decide) (by decide)
  have h7:=c_joint_ratio (m:=3) (n:=7) (by decide) (by decide)
  have h8:=c_joint_ratio (m:=3) (n:=8) (by decide) (by decide)
  have hv5:cV2 5=0:=by decide
  have hv6:cV2 6=1:=by decide
  have hv7:cV2 7=0:=by decide
  have hv8:cV2 8=3:=by decide
  norm_num [hv5,hv6,hv7,hv8] at h5 h6 h7 h8
  exact ⟨h5,h6,h7,h8⟩

end
end MathLibrary.ApproximationTheory.LejaComplement
