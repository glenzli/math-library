import MathLibrary.ApproximationTheory.DyadicInverse
import MathLibrary.ApproximationTheory.ValleePoussin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.AddCircle

namespace MathLibrary.ApproximationTheory.NikolskiiTrig
open HigherJackson DyadicInverse MeasureTheory Set Filter Metric
open scoped BigOperators ENNReal Topology Interval ComplexConjugate
noncomputable section
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

def nMode (k:ℤ)(t:ℝ):ℂ:=Complex.exp (((k:ℝ)*t:ℝ)*Complex.I)
theorem n_mode_lift (k:ℤ)(t:ℝ):hFourier k (t:HCircle)=nMode k t:=by
  rw [h_fourier_lift]
  unfold nMode
  congr 1
  push_cast
  ring
theorem n_mode_norm (k:ℤ)(t:ℝ):‖nMode k t‖=1:=by unfold nMode;rw [Complex.norm_exp];simp
theorem n_mode_add (k l:ℤ)(t:ℝ):nMode (k+l) t=nMode k t*nMode l t:=by
  unfold nMode;rw [←Complex.exp_add];congr 1;push_cast;ring
theorem n_mode_neg (k:ℤ)(t:ℝ):nMode (-k) t=(nMode k t)⁻¹:=by
  unfold nMode;rw [←Complex.exp_neg];congr 1;push_cast;ring
theorem n_mode_tadd (k:ℤ)(s t:ℝ):nMode k (s+t)=nMode k s*nMode k t:=by
  unfold nMode;rw [←Complex.exp_add];congr 1;push_cast;ring
theorem n_mode_zero (t:ℝ):nMode 0 t=1:=by simp [nMode]
theorem n_mode_at_zero (k:ℤ):nMode k 0=1:=by simp [nMode]
theorem n_mode_nat_pow (k:ℤ)(t:ℝ)(j:ℕ):nMode ((j:ℤ)*k) t=(nMode k t)^j:=by
  unfold nMode;rw [←Complex.exp_nat_mul];congr 1;push_cast;ring
theorem n_mode_tmul (k:ℤ)(t:ℝ)(j:ℕ):nMode k ((j:ℝ)*t)=(nMode k t)^j:=by
  unfold nMode;rw [←Complex.exp_nat_mul];congr 1;push_cast;ring
theorem n_mode_deriv (k:ℤ)(t:ℝ):HasDerivAt (nMode k) (Complex.I*(k:ℂ)*nMode k t) t:=by
  have hd:HasDerivAt (fun z:ℂ=>Complex.exp (z*Complex.I*(k:ℂ)))
      (Complex.exp ((t:ℂ)*Complex.I*(k:ℂ))*(Complex.I*(k:ℂ))) (t:ℂ):=by
    have h:HasDerivAt (fun z:ℂ=>z*Complex.I*(k:ℂ)) (Complex.I*(k:ℂ)) (t:ℂ):=by
      simpa using ((hasDerivAt_id (t:ℂ)).mul_const Complex.I).mul_const (k:ℂ)
    exact h.cexp
  have he: (fun x:ℝ=>Complex.exp ((x:ℂ)*Complex.I*(k:ℂ)))=nMode k:=by
    funext x;unfold nMode;congr 1;push_cast;ring
  have hv:Complex.exp ((t:ℂ)*Complex.I*(k:ℂ))=nMode k t:=congrFun he t
  simpa only [he,hv,mul_comm _ (Complex.I*(k:ℂ))] using hd.comp_ofReal

def nPoly (n:ℕ)(c:ℤ→ℂ):HFun:=∑ k∈hFreqs n,c k • hFourier k
theorem n_poly_mem (n:ℕ)(c:ℤ→ℂ):nPoly n c∈hTrig n:=by
  unfold nPoly
  apply Submodule.sum_mem
  intro k hk
  exact (hTrig n).smul_mem _ (Submodule.subset_span ⟨k,hk,rfl⟩)
theorem n_poly_lift (n:ℕ)(c:ℤ→ℂ)(t:ℝ):
    nPoly n c (t:HCircle)=∑ k∈hFreqs n,c k*nMode k t:=by
  simp only [nPoly,ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,n_mode_lift]
theorem n_poly_deriv (n:ℕ)(c:ℤ→ℂ)(t:ℝ):
    HasDerivAt (fun s:ℝ=>nPoly n c (s:HCircle))
      (∑ k∈hFreqs n,c k*(Complex.I*(k:ℂ)*nMode k t)) t:=by
  simp_rw [n_poly_lift]
  apply HasDerivAt.fun_sum
  intro k _
  exact (n_mode_deriv k t).const_mul (c k)

-- Riesz's exact differentiation formula on the shifted 2n point grid.
def nTheta (n j:ℕ):ℝ:=(2*(j:ℝ)+1)*Real.pi/(2*(n:ℝ))
def nIndex (n l:ℕ):ℤ:=(l:ℤ)+1-n
def nRiesz (n j:ℕ):ℂ:=(1/(2*(n:ℂ)))*
  ∑ l∈Finset.range (2*n),Complex.I*(nIndex n l:ℂ)*nMode (-nIndex n l) (nTheta n j)

theorem n_theta_split (n j:ℕ)(hn:0<n):
    nTheta n j=Real.pi/(2*(n:ℝ))+(j:ℝ)*(2*Real.pi/(2*(n:ℝ))):=by
  unfold nTheta
  have hne:(n:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt hn
  field_simp [hne];ring

theorem n_grid_step_root (n:ℕ)(hn:0<n)(k:ℤ):
    (nMode k (2*Real.pi/(2*(n:ℝ))))^(2*n)=1:=by
  unfold nMode
  rw [←Complex.exp_nat_mul]
  have hnC:(n:ℂ)≠0:=by exact_mod_cast Nat.ne_of_gt hn
  have he:((2*n:ℕ):ℂ)*↑((k:ℝ)*(2*Real.pi/(2*(n:ℝ))))*Complex.I=
      (k:ℂ)*(2*Real.pi*Complex.I):=by push_cast;field_simp [hnC]
  rw [show ((2*n:ℕ):ℂ)*(↑((k:ℝ)*(2*Real.pi/(2*(n:ℝ))))*Complex.I)=(k:ℂ)*(2*Real.pi*Complex.I) by linear_combination he,
    Complex.exp_int_mul_two_pi_mul_I]

theorem n_grid_step_not_one (n:ℕ)(hn:0<n)(k:ℤ)(hk:k≠0)(ha:-(2*(n:ℤ))<k)(hb:k<2*(n:ℤ)):
    nMode k (2*Real.pi/(2*(n:ℝ)))≠1:=by
  intro he
  unfold nMode at he
  obtain ⟨r,hr⟩:=Complex.exp_eq_one_iff.mp he
  have hI:=congrArg Complex.im hr
  simp only [Complex.ofReal_re,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,
    Complex.intCast_re,Complex.intCast_im,zero_mul,mul_zero,zero_add,sub_zero,Complex.I_re,Complex.I_im,
    mul_one] at hI
  have hN:0<(n:ℝ):=by exact_mod_cast hn
  have hh:(k:ℝ)=((2*n:ℕ):ℝ)*(r:ℝ):=by
    have hne:(2*(n:ℝ))≠0:=by positivity
    norm_num at hI
    field_simp [hne] at hI
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hI
  have hi:k=(2*(n:ℤ))*r:=by exact_mod_cast hh
  have hnI:0<(n:ℤ):=by exact_mod_cast hn
  have hr0:r≠0:=by intro h;apply hk;rw [hi,h,mul_zero]
  rcases lt_or_gt_of_ne hr0 with hneg|hpos
  · have hle:r≤-1:=by omega
    have H:=mul_le_mul_of_nonneg_left hle (show 0≤2*(n:ℤ) by positivity)
    rw [hi] at ha
    linarith
  · have hge:1≤r:=by omega
    have H:=mul_le_mul_of_nonneg_left hge (show 0≤2*(n:ℤ) by positivity)
    rw [hi] at hb
    linarith

theorem n_grid_orthog_zero (n:ℕ)(hn:0<n)(k:ℤ)(hk:k≠0)(ha:-(2*(n:ℤ))<k)(hb:k<2*(n:ℤ)):
    ∑ j∈Finset.range (2*n),nMode k (nTheta n j)=0:=by
  simp_rw [n_theta_split n _ hn,n_mode_tadd,n_mode_tmul,←Finset.mul_sum]
  let z:=nMode k (2*Real.pi/(2*(n:ℝ)))
  have hroot:z^(2*n)=1:=n_grid_step_root n hn k
  have hnz:z≠1:=n_grid_step_not_one n hn k hk ha hb
  have hs:(∑ j∈Finset.range (2*n),z^j)=0:=by
    have he:=geom_sum_mul z (2*n)
    rw [hroot,sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hnz)
  rw [hs,mul_zero]

theorem n_grid_n_square (n j:ℕ)(hn:0<n):
    (nMode (n:ℤ) (nTheta n j))^2=-1:=by
  rw [pow_two,←n_mode_add]
  unfold nMode nTheta
  have hnR:(n:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt hn
  have he:((↑(((n:ℤ)+(n:ℤ):ℤ):ℝ)*( (2*(j:ℝ)+1)*Real.pi/(2*(n:ℝ)):ℝ):ℝ):ℂ)*Complex.I=
    (j:ℂ)*(2*Real.pi*Complex.I)+Real.pi*Complex.I:=by push_cast;field_simp [show (n:ℂ)≠0 by exact_mod_cast hnR];ring
  rw [he,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,Complex.exp_pi_mul_I,one_mul]

theorem n_grid_alias (n j:ℕ)(hn:0<n):nMode (-(n:ℤ)) (nTheta n j)= - nMode (n:ℤ) (nTheta n j):=by
  rw [n_mode_neg]
  have h:=n_grid_n_square n j hn
  have hne:nMode (n:ℤ) (nTheta n j)≠0:=by intro hz;rw [hz,zero_pow (by norm_num : (2:ℕ)≠0)] at h;norm_num at h
  field_simp [hne]
  linear_combination h

theorem n_grid_moment_interior (n:ℕ)(hn:0<n)(k:ℤ)(hk₁:-(n:ℤ)<k)(hk₂:k≤n):
    ∑ j∈Finset.range (2*n),nRiesz n j*nMode k (nTheta n j)=Complex.I*(k:ℂ):=by
  let N:=2*n
  have hNC:(N:ℂ)≠0:=by unfold N;exact_mod_cast (show 2*n≠0 by omega)
  unfold nRiesz
  have hswap:(∑ j∈Finset.range (2*n),(1/(2*(n:ℂ))*(∑ l∈Finset.range (2*n),Complex.I*(nIndex n l:ℂ)*nMode (-nIndex n l) (nTheta n j)))*nMode k (nTheta n j))=
      (1/(2*(n:ℂ)))*(∑ l∈Finset.range (2*n),Complex.I*(nIndex n l:ℂ)*(∑ j∈Finset.range (2*n),nMode (-nIndex n l+k) (nTheta n j))) :=by
    calc _=∑ j∈Finset.range (2*n),(1/(2*(n:ℂ)))*(∑ l∈Finset.range (2*n),Complex.I*(nIndex n l:ℂ)*nMode (-nIndex n l+k) (nTheta n j)):=by
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_assoc,Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro l _
          rw [mul_assoc,←n_mode_add]
         _=_:=by rw [←Finset.mul_sum,Finset.sum_comm];congr 1;apply Finset.sum_congr rfl;intro l _;rw [Finset.mul_sum]
  rw [hswap]
  let a:ℕ:=(k+(n:ℤ)-1).toNat
  have ha:nIndex n a=k:=by unfold nIndex a;rw [Int.toNat_of_nonneg (by omega)];omega
  have ham:a∈Finset.range (2*n):=by apply Finset.mem_range.mpr;unfold a;omega
  have hsum:(∑ l∈Finset.range (2*n),Complex.I*(nIndex n l:ℂ)*
      ∑ j∈Finset.range (2*n),nMode (-nIndex n l+k) (nTheta n j))=
        Complex.I*(k:ℂ)*(N:ℂ):=by
    rw [Finset.sum_eq_single a]
    · rw [ha,neg_add_cancel]
      simp only [n_mode_zero,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      rfl
    · intro l hl hlne
      have hlb:=Finset.mem_range.mp hl
      have hz:-nIndex n l+k≠0:=by unfold nIndex at *;omega
      rw [n_grid_orthog_zero n hn _ hz (by unfold nIndex;omega) (by unfold nIndex;omega),mul_zero]
    · exact fun h=>False.elim (h ham)
  rw [hsum]
  unfold N at hNC ⊢
  push_cast at hNC ⊢
  have hnC:(n:ℂ)≠0:=by exact_mod_cast Nat.ne_of_gt hn
  field_simp [hnC]

theorem n_grid_moment (n:ℕ)(hn:0<n)(k:ℤ)(hk:k∈hFreqs n):
    ∑ j∈Finset.range (2*n),nRiesz n j*nMode k (nTheta n j)=Complex.I*(k:ℂ):=by
  have heb:=Finset.mem_Icc.mp hk
  by_cases he:k=-(n:ℤ)
  · rw [he]
    simp_rw [n_grid_alias n _ hn,mul_neg,Finset.sum_neg_distrib,n_grid_moment_interior n hn (n:ℤ) (by omega) le_rfl]
    push_cast;ring
  · exact n_grid_moment_interior n hn k (by omega) heb.2

-- Geometric power moments with a sign-flipped terminal power.
theorem n_weighted_geom (z:ℂ)(N:ℕ):
    (∑ l∈Finset.range N,(l:ℂ)*z^l)*(1-z)=
      (∑ l∈Finset.range N,z^l)-1-((N:ℂ)-1)*z^N:=by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,pow_succ,Nat.cast_succ,add_mul,ih]
    ring

theorem n_riesz_formula (n j:ℕ)(hn:0<n):
    nRiesz n j=-(Complex.I*nMode (n:ℤ) (nTheta n j))/
      ((n:ℂ)*(Complex.normSq (1-nMode (-1) (nTheta n j)):ℂ)):=by
  let t:=nTheta n j
  let u:=nMode (n:ℤ) t
  let z:=nMode (-1) t
  have hU:u^2=-1:=n_grid_n_square n j hn
  have hzN:z^(2*n)=-1:=by
    rw [←n_mode_nat_pow,show ((2*n:ℕ):ℤ)*(-1)= -((n:ℤ)+(n:ℤ)) by omega,n_mode_neg,n_mode_add]
    change (u*u)⁻¹=_
    rw [←pow_two,hU,inv_neg,inv_one]
  have hz1:z≠1:=by intro h;rw [h,one_pow] at hzN;norm_num at hzN
  have hz0:z≠0:=by unfold z nMode;exact Complex.exp_ne_zero _
  have hnorm:‖z‖=1:=n_mode_norm _ _
  have hconj:star z=z⁻¹:=by
    rw [Complex.inv_def,Complex.normSq_eq_norm_sq,hnorm,one_pow]
    simp
  have hprod:(1-z)^2= -z*(Complex.normSq (1-z):ℂ):=by
    rw [Complex.normSq_eq_conj_mul_self]
    change (1-z)^2= -z*(star (1-z)*(1-z))
    rw [star_sub,star_one,hconj]
    field_simp [hz0]
    ring
  have hd:1-z≠0:=sub_ne_zero.mpr (Ne.symm hz1)
  have hnC:(n:ℂ)≠0:=by exact_mod_cast Nat.ne_of_gt hn
  have hg:(∑ l∈Finset.range (2*n),z^l)*(1-z)=2:=by
    have h:=geom_sum_mul z (2*n)
    rw [hzN] at h
    linear_combination -h
  have hw:(∑ l∈Finset.range (2*n),((l:ℂ)+1-(n:ℂ))*z^l)*(1-z)=∑ l∈Finset.range (2*n),z^l:=by
    simp_rw [show ∀ l:ℕ,((l:ℂ)+1-(n:ℂ))*z^l=(l:ℂ)*z^l+(1-(n:ℂ))*z^l from fun l=>by ring,
      Finset.sum_add_distrib,←Finset.mul_sum,add_mul,n_weighted_geom,hzN,Nat.cast_mul,Nat.cast_ofNat]
    linear_combination (1-(n:ℂ))*hg
  have hs:(∑ l∈Finset.range (2*n),((l:ℂ)+1-(n:ℂ))*z^l)=2/(1-z)^2:=by
    apply (eq_div_iff (pow_ne_zero _ hd)).mpr
    linear_combination (1-z)*hw+hg
  have hterm(l:ℕ):
      Complex.I*(nIndex n l:ℂ)*nMode (-nIndex n l) t=
        Complex.I*u*z*(((l:ℂ)+1-(n:ℂ))*z^l):=by
    have he:-nIndex n l=(n:ℤ)+(-1)+((l:ℤ)*(-1)):=by unfold nIndex;ring
    rw [he,n_mode_add,n_mode_add,n_mode_nat_pow]
    unfold nIndex
    push_cast
    change _=Complex.I*u*z*_
    unfold u z
    ring
  unfold nRiesz
  change _=-(Complex.I*u)/((n:ℂ)*(Complex.normSq (1-z):ℂ))
  change (1/(2*(n:ℂ))*(∑ l∈Finset.range (2*n),Complex.I*(nIndex n l:ℂ)*nMode (-nIndex n l) t))=_
  simp only [hterm]
  rw [←Finset.mul_sum,hs]
  have hden:((Complex.normSq (1-z):ℝ):ℂ)≠0:=by exact_mod_cast (Complex.normSq_pos.mpr hd).ne'
  rw [hprod]
  field_simp [hnC,hden,hz0]

theorem n_riesz_positive_moment (n j:ℕ)(hn:0<n):
    nRiesz n j*nMode (n:ℤ) (nTheta n j)=(‖nRiesz n j‖:ℂ)*Complex.I:=by
  let z:=nMode (-1) (nTheta n j)
  let u:=nMode (n:ℤ) (nTheta n j)
  have hz:z≠1:=by
    intro h
    have hv:z^(2*n)=-1:=by
      rw [←n_mode_nat_pow,show ((2*n:ℕ):ℤ)*(-1)= -((n:ℤ)+(n:ℤ)) by omega,n_mode_neg,n_mode_add]
      change (u*u)⁻¹=_
      rw [←pow_two,n_grid_n_square n j hn,inv_neg,inv_one]
    rw [h,one_pow] at hv
    norm_num at hv
  have hp:0<Complex.normSq (1-z):=Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm hz))
  have hN:0<(n:ℝ):=by exact_mod_cast hn
  have hu:u^2=-1:=n_grid_n_square n j hn
  have hnC:(n:ℂ)≠0:=by exact_mod_cast hN.ne'
  have hdC:(Complex.normSq (1-z):ℂ)≠0:=by exact_mod_cast hp.ne'
  rw [n_riesz_formula n j hn,norm_div,norm_neg,norm_mul,Complex.norm_I,n_mode_norm,one_mul,
    norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  change -(Complex.I*u)/((n:ℂ)*(Complex.normSq (1-z):ℂ))*u=(↑(1/((n:ℝ)*Complex.normSq (1-z))):ℂ)*Complex.I
  push_cast
  field_simp [hnC,hdC]
  ring_nf
  rw [hu]
  ring

theorem n_riesz_mass (n:ℕ)(hn:0<n):∑ j∈Finset.range (2*n),‖nRiesz n j‖=n:=by
  have h:=n_grid_moment n hn (n:ℤ) (by rw [h_freqs_mem];simp)
  simp_rw [n_riesz_positive_moment n _ hn,←Finset.sum_mul,←Complex.ofReal_sum] at h
  have hi:=congrArg Complex.im h
  simp [Complex.mul_im] at hi
  exact hi

theorem n_riesz_derivative (n:ℕ)(hn:0<n)(c:ℤ→ℂ)(t:ℝ):
    deriv (fun s:ℝ=>nPoly n c (s:HCircle)) t=
      ∑ j∈Finset.range (2*n),nRiesz n j*nPoly n c ((t+nTheta n j:ℝ):HCircle):=by
  rw [(n_poly_deriv n c t).deriv]
  simp only [n_poly_lift,n_mode_tadd,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have he(j:ℕ):nRiesz n j*(c k*(nMode k t*nMode k (nTheta n j)))=
      (c k*nMode k t)*(nRiesz n j*nMode k (nTheta n j)):=by ring
  simp_rw [he,←Finset.mul_sum,n_grid_moment n hn k hk]
  ring

/-- Math Workspace anchor: h-537dba58431acad8
真实圆周归一概率测度与任意有限复三角多项式的 Lp 范数，p≤q 的正向比较，精确 Bernstein 导数上界 n 及真实复系数。 -/
theorem n_bernstein (n:ℕ)(hn:0<n)(c:ℤ→ℂ)(t:ℝ):
    ‖deriv (fun s:ℝ=>nPoly n c (s:HCircle)) t‖≤(n:ℝ)*‖nPoly n c‖:=by
  rw [n_riesz_derivative n hn c t]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul]
  calc _≤∑ j∈Finset.range (2*n),‖nRiesz n j‖*‖nPoly n c‖:=Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left ((nPoly n c).norm_coe_le_norm _) (norm_nonneg _))
       _=_:=by rw [←Finset.sum_mul,n_riesz_mass n hn]


theorem n_freq_neg (n:ℕ)(k:ℤ):(-k)∈hFreqs n ↔ k∈hFreqs n:=by simp [h_freqs_mem]
def nRealCoeff (c:ℤ→ℂ)(lam:ℂ)(k:ℤ):ℂ:=(lam*c k+star (lam*c (-k)))/2

theorem n_mode_conj (k:ℤ)(t:ℝ):star (nMode k t)=nMode (-k) t:=by
  unfold nMode
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [←Complex.exp_conj]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem n_real_project (n:ℕ)(c:ℤ→ℂ)(lam:ℂ)(t:ℝ):
    nPoly n (nRealCoeff c lam) (t:HCircle)=((lam*nPoly n c (t:HCircle)).re:ℂ):=by
  rw [n_poly_lift,n_poly_lift]
  unfold nRealCoeff
  have hs:(∑ k∈hFreqs n,star (lam*c (-k))*nMode k t)=
      star (lam*∑ k∈hFreqs n,c k*nMode k t):=by
    change _=(starRingEnd ℂ) (lam*_)
    rw [Finset.mul_sum,map_sum]
    apply Finset.sum_bij (fun k _=>-k)
    · intro k hk;exact (n_freq_neg n k).mpr hk
    · intro k l hk hl he;omega
    · intro k hk;exact ⟨-k,(n_freq_neg n k).mpr hk,by simp⟩
    · intro k hk
      change _=star (lam*(c (-k)*nMode (-k) t))
      simp only [star_mul,n_mode_conj,neg_neg]
      ring
  calc _=∑ k∈hFreqs n,((lam*c k*nMode k t)/2+(star (lam*c (-k))*nMode k t)/2):=by
          apply Finset.sum_congr rfl
          intro k _
          ring
       _=(lam*(∑ k∈hFreqs n,c k*nMode k t))/2+star (lam*(∑ k∈hFreqs n,c k*nMode k t))/2:=by
          rw [Finset.sum_add_distrib,←Finset.sum_div,←Finset.sum_div,hs,Finset.mul_sum]
          congr 2
          apply Finset.sum_congr rfl
          intro k _
          ring
       _=_:=by
          let z:=lam*(∑ k∈hFreqs n,c k*nMode k t)
          change z/2+star z/2=(z.re:ℂ)
          apply Complex.ext <;> simp
          ring

theorem n_real_derivative (n:ℕ)(c:ℤ→ℂ)(lam:ℂ)(t:ℝ):
    deriv (fun s:ℝ=>nPoly n (nRealCoeff c lam) (s:HCircle)) t=
      ((lam*deriv (fun s:ℝ=>nPoly n c (s:HCircle)) t).re:ℂ):=by
  have hd:HasDerivAt (fun s:ℝ=>nPoly n c (s:HCircle))
      (deriv (fun s:ℝ=>nPoly n c (s:HCircle)) t) t:=by
    rw [(n_poly_deriv n c t).deriv]
    exact n_poly_deriv n c t
  have hR:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd.const_mul lam)
  have h:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hR
  have he:(fun s:ℝ=>((lam*nPoly n c (s:HCircle)).re:ℂ))=
      fun s:ℝ=>nPoly n (nRealCoeff c lam) (s:HCircle):=by
    funext s;exact (n_real_project n c lam s).symm
  have h' : HasDerivAt (fun s:ℝ=>((lam*nPoly n c (s:HCircle)).re:ℂ))
      ((lam*deriv (fun s:ℝ=>nPoly n c (s:HCircle)) t).re:ℂ) t:=h
  rw [he] at h'
  exact h'.deriv

theorem n_phase_rotation (z:ℂ)(hz:z≠0):
    ∃ lam:ℂ,‖lam‖=1∧lam*z=(‖z‖:ℂ):=by
  refine ⟨star z/(‖z‖:ℂ),?_ ,?_⟩
  · rw [norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]
  · have hn:(‖z‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr hz
    field_simp [hn]
    change (starRingEnd ℂ) z*z = _
    rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    push_cast
    rfl

theorem n_real_projection_bound (n:ℕ)(c:ℤ→ℂ)(lam:ℂ)(hlam:‖lam‖=1):
    ‖nPoly n (nRealCoeff c lam)‖≤‖nPoly n c‖:=by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro z
  obtain ⟨t⟩:=z
  change ‖nPoly n (nRealCoeff c lam) (t:HCircle)‖≤_
  rw [n_real_project,Complex.norm_real,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,hlam,one_mul];exact (nPoly n c).norm_coe_le_norm _)

/-- Math Workspace anchor: h-6da7c1b6d4426232
用实际相位旋转 λ=conj(z)/|z| 保持模长并将复导数变为正实数，实际实部仍是同阶三角多项式、精确 Bernstein 界。 -/
theorem n_phase_bernstein (n:ℕ)(hn:0<n)(c:ℤ→ℂ)(t:ℝ):
    ‖deriv (fun s:ℝ=>nPoly n c (s:HCircle)) t‖≤(n:ℝ)*‖nPoly n c‖:=by
  let z:=deriv (fun s:ℝ=>nPoly n c (s:HCircle)) t
  change ‖z‖≤_
  by_cases hz:z=0
  · rw [hz,norm_zero];positivity
  · obtain ⟨lam,hlam,he⟩:=n_phase_rotation z hz
    have hd:=n_bernstein n hn (nRealCoeff c lam) t
    rw [n_real_derivative] at hd
    change ‖((lam*z).re:ℂ)‖≤_ at hd
    rw [he,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (n_real_projection_bound n c lam hlam) (Nat.cast_nonneg _))

theorem n_poly_increment (n:ℕ)(hn:0<n)(c:ℤ→ℂ)(s t:ℝ):
    ‖nPoly n c (s:HCircle)-nPoly n c (t:HCircle)‖≤(n:ℝ)*‖nPoly n c‖*|s-t|:=by
  have hd : ∀ x:ℝ,DifferentiableAt ℝ (fun v:ℝ=>nPoly n c (v:HCircle)) x:=fun x=>(n_poly_deriv n c x).differentiableAt
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (s:=Set.univ) (fun x _=>hd x) (fun x _=>n_bernstein n hn c x) convex_univ (mem_univ t) (mem_univ s)

theorem n_peak_exists (f:HFun):∃ t:HCircle,‖f t‖=‖f‖:=by
  obtain ⟨x,hx,hmax⟩:=isCompact_univ.exists_isMaxOn (Set.univ_nonempty) f.continuous.norm.continuousOn
  exact ⟨x,le_antisymm (f.norm_coe_le_norm x) ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y=>hmax (mem_univ y))⟩

theorem n_peak_arc (n:ℕ)(hn:0<n)(c:ℤ→ℂ)(t₀ t:ℝ)
    (hM:‖nPoly n c (t₀:HCircle)‖=‖nPoly n c‖)(ht:|t-t₀|≤1/(2*(n:ℝ))):
    ‖nPoly n c‖/2≤‖nPoly n c (t:HCircle)‖:=by
  have hInc:=n_poly_increment n hn c t t₀
  have hInc':‖nPoly n c (t:HCircle)-nPoly n c (t₀:HCircle)‖≤‖nPoly n c‖/2:=by
    refine hInc.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_)
    have hN:(n:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt hn
    field_simp [hN]
  -- The usual triangle inequality applied to (f(t₀)-f(t))+f(t).
  have he:‖nPoly n c (t₀:HCircle)‖≤‖nPoly n c (t:HCircle)-nPoly n c (t₀:HCircle)‖+‖nPoly n c (t:HCircle)‖:=by
    rw [norm_sub_rev]
    simpa only [sub_add_cancel] using norm_add_le (nPoly n c (t₀:HCircle)-nPoly n c (t:HCircle)) (nPoly n c (t:HCircle))
  linarith only [hM,hInc',he]

def nMeasure:Measure HCircle:=AddCircle.haarAddCircle
instance : IsProbabilityMeasure nMeasure:=by unfold nMeasure;infer_instance

def nMass (p:ℝ)(f:HFun):ℝ:=∫ t,‖f t‖^p ∂nMeasure
def nNorm (p:ℝ)(f:HFun):ℝ:=(nMass p f)^(1/p)

theorem n_mass_integrable (p:ℝ)(hp:0≤p)(f:HFun):
    Integrable (fun t:HCircle=>‖f t‖^p) nMeasure:=
  ((Real.continuous_rpow_const hp).comp f.continuous.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem n_mass_nonneg (p:ℝ)(f:HFun):0≤nMass p f:=integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)
theorem n_norm_nonneg (p:ℝ)(f:HFun):0≤nNorm p f:=Real.rpow_nonneg (n_mass_nonneg p f) _
theorem n_norm_power (p:ℝ)(hp:0<p)(f:HFun):(nNorm p f)^p=nMass p f:=by
  unfold nNorm
  rw [←Real.rpow_mul (n_mass_nonneg p f),one_div,inv_mul_cancel₀ hp.ne',Real.rpow_one]

theorem n_norm_mono (p q:ℝ)(hp:0<p)(hpq:p≤q)(f:HFun):nNorm p f≤nNorm q f:=by
  have hq:0<q:=hp.trans_le hpq
  have hi:=n_mass_integrable q hq.le f
  have hj:=n_mass_integrable p hp.le f
  have hJ: (∫ t:HCircle,‖f t‖^p ∂nMeasure)≤(nMass q f)^(p/q):=by
    have he(t:HCircle): (‖f t‖^q)^(p/q)=‖f t‖^p:=by
      rw [←Real.rpow_mul (norm_nonneg _),show q*(p/q)=p by field_simp]
    have hh:Integrable (fun t:HCircle=>(‖f t‖^q)^(p/q)) nMeasure:=by simpa only [he] using hj
    have h:0≤p/q:=div_nonneg hp.le hq.le
    have h':p/q≤1:=(div_le_one hq).mpr hpq
    have hJ:=(Real.concaveOn_rpow h h').le_map_integral (μ:=nMeasure) (f:=fun t:HCircle=>‖f t‖^q)
      ((Real.continuous_rpow_const h).continuousOn) isClosed_Ici (ae_of_all _ (fun t=>Real.rpow_nonneg (norm_nonneg _) _)) hi hh
    simpa only [Function.comp_def,he,nMass] using hJ
  unfold nNorm nMass at ⊢
  have hh:=Real.rpow_le_rpow (n_mass_nonneg p f) hJ (by positivity:0≤1/p)
  rw [←Real.rpow_mul (n_mass_nonneg q f),show p/q*(1/p)=1/q by field_simp [hp.ne',hq.ne'] ] at hh
  exact hh

theorem n_mass_le_sup (p:ℝ)(hp:0<p)(f:HFun):nMass p f≤‖f‖^p:=by
  unfold nMass
  have h:=integral_mono (n_mass_integrable p hp.le f) (integrable_const (‖f‖^p))
    (fun t=>Real.rpow_le_rpow (norm_nonneg _) (f.norm_coe_le_norm t) hp.le)
  simpa using h

theorem n_norm_le_sup (p:ℝ)(hp:0<p)(f:HFun):nNorm p f≤‖f‖:=by
  unfold nNorm
  have h:=Real.rpow_le_rpow (n_mass_nonneg p f) (n_mass_le_sup p hp f) (by positivity:0≤1/p)
  rw [←Real.rpow_mul (norm_nonneg _),show p*(1/p)=1 by field_simp,Real.rpow_one] at h
  exact h

theorem n_circle_integral (p:ℝ)(f:HFun)(a:ℝ):
    nMass p f=(∫ t in a..a+2*Real.pi,‖f (t:HCircle)‖^p)/(2*Real.pi):=by
  unfold nMass nMeasure
  rw [AddCircle.integral_haarAddCircle,←AddCircle.intervalIntegral_preimage (2*Real.pi) a]
  simp only [smul_eq_mul]
  ring

theorem n_arc_mass_lower (n:ℕ)(hn:0<n)(c:ℤ→ℂ)(p:ℝ)(hp:0<p):
    (‖nPoly n c‖/2)^p/(2*Real.pi*(n:ℝ))≤nMass p (nPoly n c):=by
  obtain ⟨x,hx⟩:=n_peak_exists (nPoly n c)
  obtain ⟨t₀⟩:=x
  let d:ℝ:=1/(2*(n:ℝ))
  have hd:0<d:=by unfold d;positivity
  have hnR:1≤(n:ℝ):=by exact_mod_cast hn
  have hdpi:d≤Real.pi:=by
    unfold d
    have hh:1/(2*(n:ℝ))≤1/2:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith [Real.pi_gt_three]
  let g:=fun t:ℝ=>‖nPoly n c (t:HCircle)‖^p
  have hcont:Continuous g:=(Real.continuous_rpow_const hp.le).comp ((nPoly n c).continuous.comp continuous_quotient_mk').norm
  have hlow: (∫ t in t₀-d..t₀+d,(‖nPoly n c‖/2)^p)≤∫ t in t₀-d..t₀+d,g t:=by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hcont.intervalIntegrable _ _)
    intro t ht
    have ht':|t-t₀|≤d:=abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact Real.rpow_le_rpow (by positivity) (n_peak_arc n hn c t₀ t hx ht') hp.le
  have hsub:(∫ t in t₀-d..t₀+d,g t)≤∫ t in t₀-Real.pi..t₀-Real.pi+2*Real.pi,g t:=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_restrict_of_ae (ae_of_all _ (fun t=>Real.rpow_nonneg (norm_nonneg _) _))) (hcont.intervalIntegrable _ _)
  have he:=hlow.trans hsub
  rw [intervalIntegral.integral_const,smul_eq_mul,show t₀+d-(t₀-d)=2*d by ring] at he
  rw [n_circle_integral p (nPoly n c) (t₀-Real.pi)]
  apply (div_le_div_iff₀ (by positivity:0<2*Real.pi*(n:ℝ)) (by positivity:0<2*Real.pi)).mpr
  have hnpos:0<(n:ℝ):=by exact_mod_cast hn
  have hed:2*d*(n:ℝ)=1:=by unfold d;field_simp
  have hh:=mul_le_mul_of_nonneg_left he (show 0≤2*Real.pi*(n:ℝ) by positivity)
  change _≤(∫ t in t₀-Real.pi..t₀-Real.pi+2*Real.pi,g t)*_ 
  calc _= (2*Real.pi*(n:ℝ))*(2*d*(‖nPoly n c‖/2)^p):=by linear_combination -(2*Real.pi*(‖nPoly n c‖/2)^p)*hed
       _≤_:=hh.trans_eq (by ring)

theorem n_nikolskii_sup (n:ℕ)(hn:0<n)(c:ℤ→ℂ)(p:ℝ)(hp:0<p):
    ‖nPoly n c‖≤2*(2*Real.pi*(n:ℝ))^(1/p)*nNorm p (nPoly n c):=by
  let A:=2*Real.pi*(n:ℝ)
  have hA:0<A:=by unfold A;positivity
  have he: (‖nPoly n c‖/2)^p≤A*nMass p (nPoly n c):=by
    have h:=n_arc_mass_lower n hn c p hp
    exact (div_le_iff₀ hA).mp h |>.trans_eq (mul_comm _ _)
  have hh:=Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) he (by positivity:0≤1/p)
  rw [←Real.rpow_mul (by positivity:0≤‖nPoly n c‖/2),show p*(1/p)=1 by field_simp,Real.rpow_one,
    Real.mul_rpow hA.le (n_mass_nonneg _ _)] at hh
  change ‖nPoly n c‖/2≤A^(1/p)*nNorm p (nPoly n c) at hh
  linarith

/-- Math Workspace anchor: h-4f4b1993209df166
真实最大绝对值及半径 1/(2n) 的大值圆弧，积分质量下界、精确 Nikol’skii 常数和一般 p≤q 有限指数，零次与常函数边界。 -/
theorem n_nikolskii_between (n:ℕ)(hn:0<n)(c:ℤ→ℂ)(p q:ℝ)(hp:0<p)(hpq:p≤q):
    nNorm q (nPoly n c)≤(2*(2*Real.pi)^(1/p))^(1-p/q)*(n:ℝ)^(1/p-1/q)*nNorm p (nPoly n c):=by
  let f:=nPoly n c
  let A:=2*(2*Real.pi*(n:ℝ))^(1/p)
  have hq:0<q:=hp.trans_le hpq
  have hA:0<A:=by unfold A;positivity
  have hA':‖f‖≤A*nNorm p f:=n_nikolskii_sup n hn c p hp
  have hm: nMass q f≤‖f‖^(q-p)*nMass p f:=by
    unfold nMass
    have hh:=integral_mono (n_mass_integrable q hq.le f) ((n_mass_integrable p hp.le f).const_mul (‖f‖^(q-p))) (fun t=>by
      have he:‖f t‖^q=‖f t‖^(q-p)*‖f t‖^p:=by
        rw [←Real.rpow_add' (norm_nonneg _) (by linarith : q-p+p≠0),sub_add_cancel]
      rw [he]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (f.norm_coe_le_norm t) (sub_nonneg.mpr hpq)) (Real.rpow_nonneg (norm_nonneg _) _))
    rw [integral_const_mul] at hh
    exact hh
  have he:=Real.rpow_le_rpow (n_mass_nonneg q f) hm (by positivity:0≤1/q)
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (n_mass_nonneg p f),←Real.rpow_mul (norm_nonneg _)] at he
  have hα:0≤1-p/q:=by exact sub_nonneg.mpr ((div_le_one hq).mpr hpq)
  have hPow:(q-p)*(1/q)=1-p/q:=by field_simp [hq.ne']
  rw [hPow] at he
  have hnP: (nMass p f)^(1/q)=(nNorm p f)^(p/q):=by
    unfold nNorm
    rw [←Real.rpow_mul (n_mass_nonneg _ _),show (1/p)*(p/q)=1/q by field_simp [hp.ne',hq.ne'] ]
  rw [hnP] at he
  have hh:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hA' hα)
    (Real.rpow_nonneg (n_norm_nonneg p f) (p/q))
  rw [Real.mul_rpow hA.le (n_norm_nonneg p f),mul_assoc,
    ←Real.rpow_add' (n_norm_nonneg p f) (by rw [sub_add_cancel];norm_num : (1-p/q)+p/q≠0),sub_add_cancel,Real.rpow_one] at hh
  have hAc:A^(1-p/q)=(2*(2*Real.pi)^(1/p))^(1-p/q)*(n:ℝ)^(1/p-1/q):=by
    unfold A
    rw [Real.mul_rpow (by positivity:0≤2*Real.pi) (Nat.cast_nonneg _) ,←mul_assoc,
      Real.mul_rpow (by positivity:0≤2*(2*Real.pi)^(1/p)) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ←Real.rpow_mul (Nat.cast_nonneg _)]
    congr 2
    field_simp [hp.ne',hq.ne']
  change nNorm q f≤_ 
  exact (he.trans hh).trans_eq (by rw [hAc])

theorem n_p1q2 (n:ℕ)(hn:0<n)(c:ℤ→ℂ):
    nNorm 2 (nPoly n c)≤2*Real.sqrt (Real.pi*(n:ℝ))*nNorm 1 (nPoly n c):=by
  let f:=nPoly n c
  have h:=n_nikolskii_sup n hn c 1 (by norm_num)
  have h1: nMass 1 f=nNorm 1 f:=by simp [nNorm]
  have h2: nMass 2 f≤‖f‖*nMass 1 f:=by
    unfold nMass
    have h:=integral_mono (n_mass_integrable 2 (by norm_num) f) ((n_mass_integrable 1 (by norm_num) f).const_mul ‖f‖)
      (fun t=>by rw [Real.rpow_two,Real.rpow_one,pow_two];exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _))
    rw [integral_const_mul] at h
    exact h
  have h3:(nNorm 2 f)^2=nMass 2 f:=by rw [←Real.rpow_two,n_norm_power 2 (by norm_num)]
  rw [←h3,h1] at h2
  have h4:(nNorm 2 f)^2≤(2*Real.sqrt (Real.pi*(n:ℝ))*nNorm 1 f)^2:=by
    refine h2.trans ((mul_le_mul_of_nonneg_right h (n_norm_nonneg 1 f)).trans_eq ?_)
    rw [show (1:ℝ)/1=1 by norm_num,Real.rpow_one,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  exact le_of_sq_le_sq h4 (by have hp:=n_norm_nonneg 1 f;positivity)

def nUnnorm (p:ℝ)(f:HFun):ℝ:=(∫ t,‖f t‖^p ∂(volume:Measure HCircle))^(1/p)
theorem n_unnorm_relation (p:ℝ)(_hp:0<p)(f:HFun):nUnnorm p f=(2*Real.pi)^(1/p)*nNorm p f:=by
  unfold nUnnorm nNorm nMass nMeasure
  rw [AddCircle.volume_eq_smul_haarAddCircle,integral_smul_measure,ENNReal.toReal_ofReal (by positivity:0≤2*Real.pi),smul_eq_mul,
    Real.mul_rpow (by positivity) (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _))]

/-- Math Workspace anchor: h-cb989931aac312a4
归一化 L¹→L² 常数 2√(πn)，非归一化 dt 范数常数 √(2n)，精确次数指数。 -/
theorem n_p1q2_unnorm (n:ℕ)(hn:0<n)(c:ℤ→ℂ):
    nUnnorm 2 (nPoly n c)≤Real.sqrt (2*(n:ℝ))*nUnnorm 1 (nPoly n c):=by
  rw [n_unnorm_relation 2 (by norm_num),n_unnorm_relation 1 (by norm_num),←Real.sqrt_eq_rpow]
  simp only [one_div_one,Real.rpow_one]
  have h:=mul_le_mul_of_nonneg_left (n_p1q2 n hn c) (Real.sqrt_nonneg (2*Real.pi))
  refine h.trans_eq ?_
  have he:Real.sqrt (2*Real.pi)*2*Real.sqrt (Real.pi*(n:ℝ))=Real.sqrt (2*(n:ℝ))*(2*Real.pi):=by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  calc _=(Real.sqrt (2*Real.pi)*2*Real.sqrt (Real.pi*(n:ℝ)))*nNorm 1 (nPoly n c):=by ring
       _=_:=by rw [he,mul_assoc]


-- Finite Fourier expansion and exact coefficient pairing.
theorem n_poly_coeff (n:ℕ)(c:ℤ→ℂ)(k:ℤ):
    fourierCoeff (nPoly n c) k=if k∈hFreqs n then c k else 0:=by
  unfold nPoly
  rw [ContinuousMap.coe_sum]
  rw [fourierCoeff.sum _ _ (fun l _=>( (c l • hFourier l).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
  simp only [Finset.sum_apply]
  simp_rw [ContinuousMap.coe_smul,fourierCoeff.const_smul,fourierCoeff_fourier,Pi.single_apply,smul_eq_mul]
  simp

theorem n_symmetric_sum (n:ℕ)(a:ℕ→ℝ)(t:ℝ):
    (∑ k∈hFreqs n,(a k.natAbs:ℂ)*nMode k t)=
      ((a 0+2*∑ j∈Finset.range n,a (j+1)*Real.cos ((j+1:ℝ)*t)):ℝ):=by
  induction n with
  | zero => simp [hFreqs,nMode]
  | succ n ih =>
    have he:hFreqs (n+1)=insert (-((n+1:ℕ):ℤ)) (insert ((n+1:ℕ):ℤ) (hFreqs n)):=by
      ext k; simp only [hFreqs,Finset.mem_Icc,Finset.mem_insert,Nat.cast_succ];omega
    have h₁:(-((n+1:ℕ):ℤ))∉insert ((n+1:ℕ):ℤ) (hFreqs n):=by simp [h_freqs_mem];omega
    have h₂:((n+1:ℕ):ℤ)∉hFreqs n:=by rw [h_freqs_mem,Int.natAbs_natCast];omega
    rw [he,Finset.sum_insert h₁,Finset.sum_insert h₂,ih,Finset.sum_range_succ]
    simp only [Int.natAbs_neg,Int.natAbs_natCast]
    have hpair:nMode ((n+1:ℕ):ℤ) t+nMode (-((n+1:ℕ):ℤ)) t=((2*Real.cos ((n+1:ℝ)*t):ℝ):ℂ):=by
      unfold nMode
      rw [show (((((n+1:ℕ):ℤ):ℝ)*t:ℝ):ℂ)*Complex.I=((((n:ℝ)+1)*t:ℝ):ℂ)*Complex.I by push_cast;ring,
        show ((((-((n+1:ℕ):ℤ):ℤ):ℝ)*t:ℝ):ℂ)*Complex.I=(( -(((n:ℝ)+1)*t):ℝ):ℂ)*Complex.I by push_cast;ring]
      exact MathLibrary.ApproximationTheory.vp_exp_pair ((n+1:ℝ)*t)
    rw [show (a (n+1):ℂ)*nMode (-((n+1:ℕ):ℤ)) t+
        ((a (n+1):ℂ)*nMode ((n+1:ℕ):ℤ) t+((a 0+2*∑ j∈Finset.range n,a (j+1)*Real.cos ((j+1:ℝ)*t):ℝ):ℂ))=
        (a (n+1):ℂ)*(nMode ((n+1:ℕ):ℤ) t+nMode (-((n+1:ℕ):ℤ)) t)+
          ((a 0+2*∑ j∈Finset.range n,a (j+1)*Real.cos ((j+1:ℝ)*t):ℝ):ℂ) by ring,hpair]
    push_cast
    ring


def nFejerCoeff (m:ℕ)(k:ℤ):ℂ:=if k.natAbs<m then (((m:ℝ)-k.natAbs)/(m:ℝ)^2:ℝ) else 0
def nFejer (m:ℕ):HFun:=nPoly (m-1) (nFejerCoeff m)

/-- Math Workspace anchor: h-acf56ffd899e46db
真实 Fejér Fourier 三角系数：范围内 (m−|k|)/m²，外部零；L¹范数恰 1/m。 -/
theorem n_fejer_coeff (m:ℕ)(hm:0<m)(k:ℤ):
    fourierCoeff (nFejer m) k=nFejerCoeff m k:=by
  rw [nFejer,n_poly_coeff]
  by_cases h:k∈hFreqs (m-1)
  · rw [if_pos h]
  · rw [if_neg h,nFejerCoeff,if_neg (by intro hh;apply h;rw [h_freqs_mem];omega)]

theorem n_fejer_lift (m:ℕ)(hm:0<m)(t:ℝ):
    nFejer m (t:HCircle)=((‖MathLibrary.ApproximationTheory.jacksonS m t‖/(m:ℝ))^2:ℝ):=by
  have hmp:0<(m:ℝ):=by exact_mod_cast hm
  rw [nFejer,n_poly_lift]
  have hsum:(∑ k∈hFreqs (m-1),nFejerCoeff m k*nMode k t)=
    ∑ k∈hFreqs (m-1),(((m:ℝ)-k.natAbs)/(m:ℝ)^2:ℝ)*nMode k t:=by
      apply Finset.sum_congr rfl
      intro k hk
      rw [nFejerCoeff,if_pos (by have h:=(h_freqs_mem _ _).mp hk;omega)]
  rw [hsum,n_symmetric_sum (m-1) (fun j=>((m:ℝ)-j)/(m:ℝ)^2) t]
  have hcut:(∑ j∈Finset.range m,((m:ℝ)-(j+1))*Real.cos ((j+1:ℝ)*t))=
      ∑ j∈Finset.range (m-1),((m:ℝ)-(j+1))*Real.cos ((j+1:ℝ)*t):=by
    have he:m-1+1=m:=by omega
    conv_lhs=>rw [←he,Finset.sum_range_succ,he]
    rw [Nat.cast_sub (by omega:1≤m)]
    norm_num
  rw [div_pow,MathLibrary.ApproximationTheory.jacksonS_squared_cosine,hcut]
  -- real calculation of the normalized paired coefficients, including the zero mode.
  rw [Complex.ofReal_inj]
  simp only [Nat.cast_zero,sub_zero,Nat.cast_add,Nat.cast_one]
  simp_rw [div_mul_eq_mul_div]
  rw [←Finset.sum_div]
  field_simp [hmp.ne']
  ring_nf
  simp_rw [show ∀ x:ℕ, (x:ℝ)*t+t=t+t*(x:ℝ) from fun x=>by ring]

theorem n_fejer_mem (m:ℕ):nFejer m∈hTrig (m-1):=n_poly_mem _ _

theorem n_fejer_nonneg (m:ℕ)(hm:0<m)(t:HCircle):0≤(nFejer m t).re:=by
  obtain ⟨t⟩:=t
  change 0≤(nFejer m (t:HCircle)).re
  rw [n_fejer_lift m hm,Complex.ofReal_re]
  positivity

theorem n_fejer_real (m:ℕ)(hm:0<m)(t:HCircle):nFejer m t=((nFejer m t).re:ℂ):=by
  obtain ⟨t⟩:=t
  change nFejer m (t:HCircle)=((nFejer m (t:HCircle)).re:ℂ)
  rw [n_fejer_lift m hm,Complex.ofReal_re]

theorem n_fejer_zero (m:ℕ)(hm:0<m):nFejer m 0=1:=by
  have hmp:(m:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt hm
  change nFejer m ((0:ℝ):HCircle)=_
  rw [n_fejer_lift m hm]
  simp [MathLibrary.ApproximationTheory.jacksonS,hmp]

theorem n_fejer_upper_one (m:ℕ)(hm:0<m)(t:HCircle):‖nFejer m t‖≤1:=by
  obtain ⟨t⟩:=t
  change ‖nFejer m (t:HCircle)‖≤1
  have hmp:0<(m:ℝ):=by exact_mod_cast hm
  rw [n_fejer_lift m hm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_one₀ (div_nonneg (norm_nonneg _) hmp.le)
    ((div_le_one hmp).mpr (MathLibrary.ApproximationTheory.jacksonS_pointwise_bounds m t).1))

theorem n_fejer_sup (m:ℕ)(hm:0<m):‖nFejer m‖=1:=by
  apply le_antisymm ((ContinuousMap.norm_le _ (by norm_num)).mpr (n_fejer_upper_one m hm))
  simpa [n_fejer_zero m hm] using (nFejer m).norm_coe_le_norm (0:HCircle)

theorem n_fejer_upper_tail (m:ℕ)(hm:0<m)(t:ℝ)(ht:0< |t|)(hπ:|t|≤Real.pi):
    ‖nFejer m (t:HCircle)‖≤(Real.pi/((m:ℝ)*|t|))^2:=by
  have hmp:0<(m:ℝ):=by exact_mod_cast hm
  rw [n_fejer_lift m hm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hmp.le)
  calc _≤(Real.pi/|t|)/(m:ℝ):=div_le_div_of_nonneg_right ((MathLibrary.ApproximationTheory.jacksonS_pointwise_bounds m t).2 ht hπ) hmp.le
       _=_:=by ring

theorem n_jackson_sine_ratio (m:ℕ)(t:ℝ)(ht:0< |t|)(hπ:|t|≤Real.pi):
    ‖MathLibrary.ApproximationTheory.jacksonS m t‖=|Real.sin ((m:ℝ)*t/2)|/|Real.sin (t/2)|:=by
  let z:=Complex.exp (Complex.I*(t:ℂ))
  have geom:MathLibrary.ApproximationTheory.jacksonS m t*(z-1)=z^m-1:=geom_sum_mul z m
  have hz:‖z-1‖=2*|Real.sin (t/2)|:=by unfold z;rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
  have hnum:‖z^m-1‖=2*|Real.sin ((m:ℝ)*t/2)|:=by
    unfold z;rw [←Complex.exp_nat_mul,show (m:ℂ)*(Complex.I*(t:ℂ))=Complex.I*(((m:ℝ)*t:ℝ):ℂ) by push_cast;ring,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
  have ht2:0< |Real.sin (t/2)|:=by
    have hS:=Real.mul_abs_le_abs_sin (x:=t/2) (by rw [abs_div,abs_two];linarith)
    have hh:0<2/Real.pi*|t/2|:=mul_pos (by positivity) (by rw [abs_div,abs_two];positivity)
    exact hh.trans_le hS
  have h:=congrArg norm geom
  rw [norm_mul,hz,hnum] at h
  exact (eq_div_iff ht2.ne').mpr (by linarith only [h])

theorem n_fejer_sine (m:ℕ)(hm:0<m)(t:ℝ)(ht:0< |t|)(hπ:|t|≤Real.pi):
    nFejer m (t:HCircle)=((Real.sin ((m:ℝ)*t/2)/((m:ℝ)*Real.sin (t/2)))^2:ℝ):=by
  rw [n_fejer_lift m hm,n_jackson_sine_ratio m t ht hπ]
  congr 1
  rw [div_pow,div_pow,div_pow,sq_abs,sq_abs,mul_pow]
  ring

theorem n_fejer_lower (m:ℕ)(hm:0<m)(t:ℝ)(ht:|t|≤1/(m:ℝ)):
    (2/Real.pi)^2≤‖nFejer m (t:HCircle)‖:=by
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hm1:1≤(m:ℝ):=by exact_mod_cast hm
  by_cases hz:t=0
  · subst t
    change _≤‖nFejer m 0‖
    rw [n_fejer_zero m hm,norm_one]
    have hπ:2/Real.pi≤1:=(div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    exact pow_le_one₀ (by positivity) hπ
  · have hπ:|t|≤Real.pi:=ht.trans ((div_le_self (by norm_num) hm1).trans (by linarith [Real.pi_gt_three]))
    have ht0:0< |t|:=abs_pos.mpr hz
    have he:=Real.mul_abs_le_abs_sin (x:=(m:ℝ)*t/2) (by
      rw [abs_div,abs_mul,abs_of_pos hmR,abs_two]
      have hh:=mul_le_mul_of_nonneg_left ht hmR.le
      rw [mul_one_div,div_self hmR.ne'] at hh
      linarith [Real.pi_gt_three])
    rw [n_fejer_lift m hm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
      n_jackson_sine_ratio m t ht0 hπ]
    have hden:0< |Real.sin (t/2)|:=by
      have h:=Real.mul_abs_le_abs_sin (x:=t/2) (by rw [abs_div,abs_two];linarith)
      exact (mul_pos (by positivity) (by rw [abs_div,abs_two];positivity)).trans_le h
    apply pow_le_pow_left₀ (by positivity)
    rw [div_div]
    apply (le_div_iff₀ (mul_pos hden hmR)).mpr
    have hh: |Real.sin (t/2)|≤|t|/2:=by simpa only [abs_div,abs_two] using (Real.abs_sin_le_abs (x:=t/2))
    have hnum:(2/Real.pi)*((m:ℝ)*|t|/2)≤|Real.sin ((m:ℝ)*t/2)|:=by
      simpa only [abs_div,abs_mul,abs_of_pos hmR,abs_two] using he
    exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hmR.le) (by positivity:0≤2/Real.pi)).trans_eq (by ring)).trans hnum

theorem n_fejer_even (m:ℕ)(hm:0<m)(t:ℝ):
    ‖nFejer m ((-t:ℝ):HCircle)‖=‖nFejer m (t:HCircle)‖:=by
  rw [n_fejer_lift m hm,n_fejer_lift m hm]
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
  simp only [div_pow,MathLibrary.ApproximationTheory.jacksonS_squared_cosine,mul_neg,Real.cos_neg]

theorem n_fejer_mass_one (m:ℕ)(hm:0<m):nMass 1 (nFejer m)=(1/(m:ℝ)):=by
  rw [n_circle_integral 1 (nFejer m) (-Real.pi),show -Real.pi+2*Real.pi=Real.pi by ring]
  simp only [Real.rpow_one]
  have he:∀ t:ℝ,‖nFejer m (t:HCircle)‖=MathLibrary.ApproximationTheory.fejerKernel m t/(m:ℝ):=by
    intro t
    rw [n_fejer_lift m hm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold MathLibrary.ApproximationTheory.fejerKernel
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_div,div_right_comm _ (m:ℝ) (2*Real.pi),MathLibrary.ApproximationTheory.fejer_kernel_mass m hm]

theorem n_fejer_mass_lower (m:ℕ)(hm:0<m)(p:ℝ)(hp:0<p):
    (2/Real.pi)^(2*p)/(Real.pi*(m:ℝ))≤nMass p (nFejer m):=by
  let d:=1/(m:ℝ)
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hd:0<d:=by unfold d;positivity
  have hdpi:d≤Real.pi:=by unfold d;exact (div_le_self (by norm_num) (by exact_mod_cast hm)).trans (by linarith [Real.pi_gt_three])
  let F:=fun t:ℝ=>‖nFejer m (t:HCircle)‖^p
  have hc:Continuous F:=(Real.continuous_rpow_const hp.le).comp ((nFejer m).continuous.comp continuous_quotient_mk').norm
  have h₁:(∫ t in -d..d,(2/Real.pi)^(2*p))≤∫ t in -d..d,F t:=by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hc.intervalIntegrable _ _)
    intro t ht
    rw [Real.rpow_mul (by positivity),Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg _) (n_fejer_lower m hm t (abs_le.mpr ht)) hp.le
  have h₂:(∫ t in -d..d,F t)≤∫ t in -Real.pi..Real.pi,F t:=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) hdpi
      (ae_restrict_of_ae (ae_of_all _ (fun t=>Real.rpow_nonneg (norm_nonneg _) _))) (hc.intervalIntegrable _ _)
  have hh:=h₁.trans h₂
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add] at hh
  rw [n_circle_integral p (nFejer m) (-Real.pi),show -Real.pi+2*Real.pi=Real.pi by ring]
  have h: (2/Real.pi)^(2*p)/(Real.pi*(m:ℝ))=(d+d)*(2/Real.pi)^(2*p)/(2*Real.pi):=by
    unfold d
    field_simp [hmR.ne',Real.pi_ne_zero]
    ring
  rw [h]
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem n_fejer_mass_upper (m:ℕ)(hm:0<m)(p:ℝ)(hp:1≤p):
    nMass p (nFejer m)≤1/(m:ℝ)*(1+1/(2*p-1)):=by
  let τ:=Real.pi/(m:ℝ)
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hm1:1≤(m:ℝ):=by exact_mod_cast hm
  have hτ:0<τ:=div_pos Real.pi_pos hmR
  have hτπ:τ≤Real.pi:=div_le_self Real.pi_pos.le hm1
  have hden:0<2*p-1:=by linarith
  let F:=fun t:ℝ=>‖nFejer m (t:HCircle)‖^p
  have hc:Continuous F:=(Real.continuous_rpow_const (by linarith:0≤p)).comp ((nFejer m).continuous.comp continuous_quotient_mk').norm
  have hEven(t:ℝ):F (-t)=F t:=by unfold F;rw [n_fejer_even m hm]
  have hhalf:(∫ t in -Real.pi..Real.pi,F t)=2*(∫ t in 0..Real.pi,F t):=by
    have he:(∫ t in -Real.pi..0,F t)=∫ t in 0..Real.pi,F t:=by
      have h:=intervalIntegral.integral_comp_neg (a:=0) (b:=Real.pi) F
      simpa only [neg_zero,hEven] using h.symm
    rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _),he]
    ring
  have hsmall:(∫ t in 0..τ,F t)≤τ:=by
    have h:=intervalIntegral.integral_mono_on (μ:=volume) hτ.le (hc.intervalIntegrable _ _) (intervalIntegrable_const (c:=(1:ℝ))) (fun t _=>by
      unfold F
      exact Real.rpow_le_one (norm_nonneg _) (n_fejer_upper_one m hm _) (by linarith))
    simpa using h
  let G:=fun t:ℝ=>τ^(2*p)*t^(-2*p)
  have hcG:ContinuousOn G [[τ,Real.pi]]:=by
    apply continuousOn_const.mul
    apply continuousOn_id.rpow_const
    intro t ht
    rw [uIcc_of_le hτπ] at ht
    exact Or.inl (hτ.trans_le ht.1).ne'
  have hlarge:(∫ t in τ..Real.pi,F t)≤∫ t in τ..Real.pi,G t:=by
    apply intervalIntegral.integral_mono_on hτπ (hc.intervalIntegrable _ _) hcG.intervalIntegrable
    intro t ht
    have htp:0<t:=hτ.trans_le ht.1
    have h:=n_fejer_upper_tail m hm t (abs_pos.mpr htp.ne') (by rw [abs_of_pos htp];exact ht.2)
    rw [abs_of_pos htp,show Real.pi/((m:ℝ)*t)=τ/t by unfold τ;ring] at h
    have hp0:0≤p:=by linarith
    have hh:=Real.rpow_le_rpow (norm_nonneg _) h hp0
    rw [←Real.rpow_two,←Real.rpow_mul (div_nonneg hτ.le htp.le),Real.div_rpow hτ.le htp.le,div_eq_mul_inv,←Real.rpow_neg htp.le] at hh
    change _≤τ^(2*p)*t^(-2*p)
    rw [show -2*p= -(2*p) by ring]
    exact hh
  have hG:(∫ t in τ..Real.pi,G t)≤τ/(2*p-1):=by
    unfold G
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inr ⟨by linarith,by rw [uIcc_of_le hτπ];exact fun h=>not_le_of_gt hτ h.1⟩)]
    have he: -2*p+1= -(2*p-1):=by ring
    rw [he]
    have heq:(τ^(2*p))*((Real.pi^(-(2*p-1))-τ^(-(2*p-1)))/(-(2*p-1)))=
        τ^(2*p)*(τ^(-(2*p-1))-Real.pi^(-(2*p-1)))/(2*p-1):=by field_simp [hden.ne'];ring
    rw [heq]
    have hpow:τ^(2*p)*τ^(-(2*p-1))=τ:=by rw [←Real.rpow_add hτ,show 2*p+ -(2*p-1)=1 by ring,Real.rpow_one]
    apply div_le_div_of_nonneg_right _ hden.le
    rw [mul_sub,hpow]
    exact sub_le_self _ (mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.rpow_nonneg Real.pi_pos.le _))
  have hs:(∫ t in 0..Real.pi,F t)≤τ+τ/(2*p-1):=by
    rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 τ) (hc.intervalIntegrable τ Real.pi)]
    exact add_le_add hsmall (hlarge.trans hG)
  rw [n_circle_integral p (nFejer m) (-Real.pi),show -Real.pi+2*Real.pi=Real.pi by ring]
  change (∫ t in -Real.pi..Real.pi,F t)/(2*Real.pi)≤_
  rw [hhalf]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)).trans_eq ?_
  unfold τ
  field_simp [hmR.ne',Real.pi_ne_zero,hden.ne']


def nFejerLow (p:ℝ):ℝ:=(2/Real.pi)^2*(1/Real.pi)^(1/p)
def nFejerHigh (p:ℝ):ℝ:=(1+1/(2*p-1))^(1/p)
theorem n_fejer_low_pos (p:ℝ):0<nFejerLow p:=by unfold nFejerLow;positivity
theorem n_fejer_high_pos (p:ℝ)(hp:1≤p):0<nFejerHigh p:=by
  unfold nFejerHigh
  have h:0<2*p-1:=by linarith
  positivity

theorem n_fejer_norm_bounds (m:ℕ)(hm:0<m)(p:ℝ)(hp:1≤p):
    nFejerLow p*(m:ℝ)^(-(1/p))≤nNorm p (nFejer m) ∧
    nNorm p (nFejer m)≤nFejerHigh p*(m:ℝ)^(-(1/p)):=by
  have hp0:0<p:=by linarith
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hDen:0<2*p-1:=by linarith
  constructor
  · have hh:=Real.rpow_le_rpow (by positivity:0≤(2/Real.pi)^(2*p)/(Real.pi*(m:ℝ))) (n_fejer_mass_lower m hm p hp0) (by positivity:0≤1/p)
    change _≤nNorm p (nFejer m)
    refine le_trans (le_of_eq ?_) hh
    unfold nFejerLow
    rw [Real.div_rpow (by positivity:0≤(2/Real.pi)^(2*p)) (by positivity:0≤Real.pi*(m:ℝ))]
    rw [←Real.rpow_mul (by positivity:0≤2/Real.pi),
      show (2*p)*(1/p)=2 by field_simp,Real.rpow_two,Real.mul_rpow Real.pi_pos.le hmR.le,
      Real.div_rpow (by norm_num) Real.pi_pos.le,Real.one_rpow,Real.rpow_neg hmR.le]
    ring
  · have hh:=Real.rpow_le_rpow (n_mass_nonneg p _) (n_fejer_mass_upper m hm p hp) (by positivity:0≤1/p)
    change nNorm p (nFejer m)≤_
    refine hh.trans_eq ?_
    unfold nFejerHigh
    rw [Real.mul_rpow (by positivity) (by positivity),Real.div_rpow (by norm_num) hmR.le,Real.one_rpow,Real.rpow_neg hmR.le]
    ring

theorem n_fejer_norm_pos (m:ℕ)(hm:0<m)(p:ℝ)(hp:1≤p):0<nNorm p (nFejer m):=
  (mul_pos (n_fejer_low_pos _) (Real.rpow_pos_of_pos (by exact_mod_cast hm) _)).trans_le (n_fejer_norm_bounds m hm p hp).1

theorem n_fejer_ratio (m:ℕ)(hm:0<m)(p q:ℝ)(hp:1≤p)(hpq:p≤q):
    nFejerLow q/nFejerHigh p*(m:ℝ)^(1/p-1/q)≤nNorm q (nFejer m)/nNorm p (nFejer m):=by
  have hq:1≤q:=hp.trans hpq
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hL:=n_fejer_norm_bounds m hm q hq
  have hU:=n_fejer_norm_bounds m hm p hp
  have hden:0<nNorm p (nFejer m):=n_fejer_norm_pos m hm p hp
  have hH:=n_fejer_high_pos p hp
  have hMp:0<(m:ℝ)^(-(1/p)):=Real.rpow_pos_of_pos hmR _
  have hM:0<(m:ℝ)^(1/p-1/q):=Real.rpow_pos_of_pos hmR _
  have he:(nFejerLow q/nFejerHigh p*(m:ℝ)^(1/p-1/q))*(nFejerHigh p*(m:ℝ)^(-(1/p)))=
      nFejerLow q*(m:ℝ)^(-(1/q)):=by
    rw [show nFejerLow q/nFejerHigh p*(m:ℝ)^(1/p-1/q)*(nFejerHigh p*(m:ℝ)^(-(1/p)))=
         (nFejerLow q/nFejerHigh p*nFejerHigh p)*((m:ℝ)^(1/p-1/q)*(m:ℝ)^(-(1/p))) by ring,
      div_mul_cancel₀ _ hH.ne',←Real.rpow_add hmR,show 1/p-1/q+ -(1/p)= -(1/q) by ring]
  apply (le_div_iff₀ hden).mpr
  refine (mul_le_mul_of_nonneg_left hU.2 (by have h:=n_fejer_low_pos q;positivity)).trans ?_
  rw [he]
  exact hL.1

theorem n_fejer_ratio_sup (m:ℕ)(hm:0<m)(p:ℝ)(hp:1≤p):
    1/nFejerHigh p*(m:ℝ)^(1/p)≤‖nFejer m‖/nNorm p (nFejer m):=by
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hH:=n_fejer_high_pos p hp
  rw [n_fejer_sup m hm]
  apply (le_div_iff₀ (n_fejer_norm_pos m hm p hp)).mpr
  refine (mul_le_mul_of_nonneg_left (n_fejer_norm_bounds m hm p hp).2 (by positivity)).trans_eq ?_
  rw [show 1/nFejerHigh p*(m:ℝ)^(1/p)*(nFejerHigh p*(m:ℝ)^(-(1/p)))=
      (1/nFejerHigh p*nFejerHigh p)*((m:ℝ)^(1/p)*(m:ℝ)^(-(1/p))) by ring,
      div_mul_cancel₀ _ hH.ne',←Real.rpow_add hmR,add_neg_cancel,Real.rpow_zero,one_mul]

/-- Math Workspace anchor: h-7d398f3c220ceecb
真实归一化 Fejér 核（次数 m−1、正性、峰值、三角比式）与近峰及远端逐点界，真实积分上下界及任意固定 p 的范数量级，有限与无穷 q 的次数指数不可降低。 -/
theorem n_optimal_exponent (p q β:ℝ)(hp:1≤p)(hpq:p<q)(hβ:β<1/p-1/q):
    ¬∃ C:ℝ,∀ n:ℕ,0<n→
      nNorm q (nFejer (n+1))/nNorm p (nFejer (n+1))≤C*(n:ℝ)^β:=by
  rintro ⟨C,hC⟩
  let d:=1/p-1/q
  let A:=nFejerLow q/nFejerHigh p
  have hd:0<d:=by
    unfold d
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) hpq)
  have hA:0<A:=div_pos (n_fejer_low_pos _) (n_fejer_high_pos _ (by linarith))
  have hβd:0<d-β:=sub_pos.mpr hβ
  have hlim:Tendsto (fun n:ℕ=>(n:ℝ)^(d-β)) atTop atTop:=(tendsto_rpow_atTop hβd).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩:=tendsto_atTop_atTop.mp hlim (C/A+1)
  let n:=max N 1
  have hn:0<n:=by unfold n;omega
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hL:=n_fejer_ratio (n+1) (by omega) p q hp hpq.le
  change A*((n+1:ℕ):ℝ)^d≤_ at hL
  have hsmall:A*(n:ℝ)^d≤C*(n:ℝ)^β:=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnR.le (by exact_mod_cast Nat.le_succ n) hd.le) hA.le).trans
      (hL.trans (hC n hn))
  have he:A*(n:ℝ)^(d-β)≤C:=by
    rw [Real.rpow_sub hnR,←mul_div_assoc]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hnR _)).mpr
    simpa only [mul_div_assoc] using hsmall
  have hh:=hN n (le_max_left _ _)
  have hlarge:C<(A*(n:ℝ)^(d-β)):=by
    have h:C/A<(n:ℝ)^(d-β):=by linarith
    exact (div_lt_iff₀ hA).mp h |>.trans_eq (mul_comm _ _)
  exact (not_lt_of_ge he) hlarge

theorem n_optimal_sup_exponent (p β:ℝ)(hp:1≤p)(hβ:β<1/p):
    ¬∃ C:ℝ,∀ n:ℕ,0<n→‖nFejer (n+1)‖/nNorm p (nFejer (n+1))≤C*(n:ℝ)^β:=by
  rintro ⟨C,hC⟩
  let A:=1/nFejerHigh p
  let d:=1/p
  have hd:0<d:=by unfold d;positivity
  have hA:0<A:=div_pos (by norm_num) (n_fejer_high_pos _ hp)
  have hlim:Tendsto (fun n:ℕ=>(n:ℝ)^(d-β)) atTop atTop:=(tendsto_rpow_atTop (sub_pos.mpr hβ)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩:=tendsto_atTop_atTop.mp hlim (C/A+1)
  let n:=max N 1
  have hn:0<n:=by unfold n;omega
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hL:=n_fejer_ratio_sup (n+1) (by omega) p hp
  change A*((n+1:ℕ):ℝ)^d≤_ at hL
  have hsmall:A*(n:ℝ)^d≤C*(n:ℝ)^β:=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnR.le (by exact_mod_cast Nat.le_succ n) hd.le) hA.le).trans
      (hL.trans (hC n hn))
  have he:A*(n:ℝ)^(d-β)≤C:=by
    rw [Real.rpow_sub hnR,←mul_div_assoc]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hnR _)).mpr
    simpa only [mul_div_assoc] using hsmall
  have hh:=hN n (le_max_left _ _)
  have hlarge:C<(A*(n:ℝ)^(d-β)):=by
    have h:C/A<(n:ℝ)^(d-β):=by linarith
    exact (div_lt_iff₀ hA).mp h |>.trans_eq (mul_comm _ _)
  exact (not_lt_of_ge he) hlarge

/-- Math Workspace anchor: h-fce753a2638dbcd6
真实 Fejér L⁴/L² 范数比下界 √3(2/π)²/(2π^{1/4})·m^{1/4}，次数指数 1/4 不可降低。 -/
theorem n_fejer_ratio_four_two (m:ℕ)(hm:0<m):
    Real.sqrt 3*(2/Real.pi)^2/(2*Real.pi^(1/4:ℝ))*(m:ℝ)^(1/4:ℝ)≤
      nNorm 4 (nFejer m)/nNorm 2 (nFejer m):=by
  have h:=n_fejer_ratio m hm 2 4 (by norm_num) (by norm_num)
  have he:nFejerLow 4/nFejerHigh 2=Real.sqrt 3*(2/Real.pi)^2/(2*Real.pi^(1/4:ℝ)):=by
    unfold nFejerLow nFejerHigh
    rw [Real.div_rpow (by norm_num) Real.pi_pos.le,Real.one_rpow,
      show (1+1/(2*2-1):ℝ)=4/3 by norm_num,←Real.sqrt_eq_rpow,Real.sqrt_div (by norm_num),show Real.sqrt 4=2 by norm_num]
    have hs:Real.sqrt 3≠0:=ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hp:Real.pi^(1/4:ℝ)≠0:=(Real.rpow_pos_of_pos Real.pi_pos _).ne'
    field_simp [hs,hp]
  rw [he,show (1:ℝ)/2-1/4=1/4 by norm_num] at h
  exact h

-- Parseval and the exact Hilbert-to-maximum constant.
theorem n_parseval (n:ℕ)(c:ℤ→ℂ):
    nMass 2 (nPoly n c)=∑ k∈hFreqs n,‖c k‖^2:=by
  let f:=nPoly n c
  let g:=ContinuousMap.toLp (E:=ℂ) 2 (AddCircle.haarAddCircle) ℂ f
  have h:=tsum_sq_fourierCoeff g
  rw [show fourierCoeff g=fourierCoeff f from funext fun k=>fourierCoeff_toLp f k] at h
  unfold f at h
  simp_rw [n_poly_coeff] at h
  have he:∀ k∉hFreqs n,‖if k∈hFreqs n then c k else 0‖^2=0:=by intro k hk;simp [hk]
  rw [tsum_eq_sum he] at h
  have hs:(∑ k∈hFreqs n,‖if k∈hFreqs n then c k else 0‖^2)=∑ k∈hFreqs n,‖c k‖^2:=Finset.sum_congr rfl fun k hk=>by rw [if_pos hk]
  rw [hs] at h
  have he':(∫ t:HCircle,‖g t‖^2 ∂AddCircle.haarAddCircle)=nMass 2 f:=by
    unfold nMass nMeasure
    simp_rw [Real.rpow_two]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜:=ℂ) (p:=2) AddCircle.haarAddCircle f] with t ht
    rw [ht]
  rw [he'] at h
  exact h.symm

theorem n_band_card (n:ℕ):(hFreqs n).card=2*n+1:=by unfold hFreqs;rw [Int.card_Icc];omega

theorem n_poly_abs_le_sum (n:ℕ)(c:ℤ→ℂ)(t:HCircle):
    ‖nPoly n c t‖≤∑ k∈hFreqs n,‖c k‖:=by
  obtain ⟨t⟩:=t
  change ‖nPoly n c (t:HCircle)‖≤_
  rw [n_poly_lift]
  exact (norm_sum_le _ _).trans_eq (by simp [n_mode_norm])

theorem n_sum_bound (n:ℕ)(c:ℤ→ℂ):
    ∑ k∈hFreqs n,‖c k‖≤Real.sqrt (2*(n:ℝ)+1)*nNorm 2 (nPoly n c):=by
  have hs:=Finset.sum_mul_sq_le_sq_mul_sq (hFreqs n) (fun k:ℤ=>‖c k‖) (fun _=> (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,n_band_card,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hs
  have hN:(nNorm 2 (nPoly n c))^2=nMass 2 (nPoly n c):=by
    rw [←Real.rpow_two,n_norm_power 2 (by norm_num)]
  rw [←n_parseval,←hN] at hs
  have hS: (∑ k∈hFreqs n,‖c k‖)^2≤(Real.sqrt (2*(n:ℝ)+1)*nNorm 2 (nPoly n c))^2:=by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    simpa [mul_comm] using hs
  exact le_of_sq_le_sq hS (mul_nonneg (Real.sqrt_nonneg _) (n_norm_nonneg _ _))

theorem n_l2_sup (n:ℕ)(c:ℤ→ℂ):‖nPoly n c‖≤Real.sqrt (2*(n:ℝ)+1)*nNorm 2 (nPoly n c):=by
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (n_norm_nonneg _ _))).mpr
  intro t
  exact (n_poly_abs_le_sum n c t).trans (n_sum_bound n c)

def nDirichlet (n:ℕ):HFun:=nPoly n (fun _=>1)
theorem n_dirichlet_at_zero (n:ℕ):nDirichlet n 0=(2*(n:ℂ)+1):=by
  change nDirichlet n ((0:ℝ):HCircle)=_
  rw [nDirichlet,n_poly_lift]
  simp [n_mode_at_zero,n_band_card]

theorem n_dirichlet_l2 (n:ℕ):nNorm 2 (nDirichlet n)=Real.sqrt (2*(n:ℝ)+1):=by
  change (nMass 2 (nPoly n (fun _=>1)))^(1/2:ℝ)=_
  rw [n_parseval,←Real.sqrt_eq_rpow]
  simp [n_band_card]

theorem n_dirichlet_exact (n:ℕ):‖nDirichlet n‖=2*(n:ℝ)+1:=by
  apply le_antisymm
  · have h:=n_l2_sup n (fun _=>1)
    change ‖nDirichlet n‖≤Real.sqrt (2*(n:ℝ)+1)*nNorm 2 (nDirichlet n) at h
    rw [n_dirichlet_l2,←pow_two,Real.sq_sqrt (by positivity)] at h
    exact h
  · have h:‖nDirichlet n 0‖≤‖nDirichlet n‖:=(nDirichlet n).norm_coe_le_norm _
    rw [n_dirichlet_at_zero,show (2:ℂ)*(n:ℂ)+1=((2*(n:ℝ)+1:ℝ):ℂ) by push_cast;ring,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤2*(n:ℝ)+1 by positivity)] at h
    exact h

/-- Math Workspace anchor: h-73945ab517973197
真实归一化 Parseval 与有限 Cauchy–Schwarz，L²→L∞ 精确常数 √(2n+1)、完整 Dirichlet 核达到等号。 -/
theorem n_l2_sharp (n:ℕ):
    ∀ C:ℝ,(∀ c:ℤ→ℂ,‖nPoly n c‖≤C*nNorm 2 (nPoly n c))→Real.sqrt (2*(n:ℝ)+1)≤C:=by
  intro C hC
  have he:=hC (fun _=>1)
  change ‖nDirichlet n‖≤C*nNorm 2 (nDirichlet n) at he
  rw [n_dirichlet_exact,n_dirichlet_l2] at he
  have hpos:0<Real.sqrt (2*(n:ℝ)+1):=Real.sqrt_pos.mpr (by positivity)
  nlinarith [Real.sq_sqrt (by positivity:0≤2*(n:ℝ)+1)]

-- Equality proof via the actual finite coefficient variance, avoiding a tacit equality condition.
theorem n_coeff_variance (s:Finset ℤ)(d:ℤ→ℂ)(hs:0<s.card):
    ∑ k∈s,‖d k-(∑ j∈s,d j)/(s.card:ℂ)‖^2=
      (∑ k∈s,‖d k‖^2)-‖∑ k∈s,d k‖^2/(s.card:ℝ):=by
  let z:=∑ j∈s,d j
  let a:=z/(s.card:ℂ)
  have hN:(s.card:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt hs
  have hNC:(s.card:ℂ)≠0:=by exact_mod_cast Nat.ne_of_gt hs
  change (∑ k∈s,‖d k-a‖^2)=(∑ k∈s,‖d k‖^2)-‖z‖^2/(s.card:ℝ)
  simp_rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,←Complex.re_sum,←Finset.sum_mul]
  have ha:Complex.normSq a=Complex.normSq z/(s.card:ℝ)^2:=by
    unfold a;rw [map_div₀,Complex.normSq_eq_norm_sq (s.card:ℂ),Complex.norm_natCast]
  have hz:(z*star a).re=Complex.normSq z/(s.card:ℝ):=by
    unfold a
    change (z*(starRingEnd ℂ) (z/(s.card:ℂ))).re=_
    rw [map_div₀,map_natCast,←mul_div_assoc,Complex.mul_conj,←Complex.ofReal_natCast,←Complex.ofReal_div,Complex.ofReal_re]
  change _+((s.card:ℝ)*Complex.normSq a)-2*(z*star a).re=_
  rw [ha,hz]
  field_simp [hN]
  ring

theorem n_l2_equality_coeff (n:ℕ)(c:ℤ→ℂ)(t₀:ℝ)
    (he:‖nPoly n c (t₀:HCircle)‖=Real.sqrt (2*(n:ℝ)+1)*nNorm 2 (nPoly n c)):
    ∃ a:ℂ,∀ k∈hFreqs n,c k=a*nMode k (-t₀):=by
  let s:=hFreqs n
  let d:=fun k:ℤ=>c k*nMode k t₀
  let a:ℂ:=(∑ j∈s,d j)/(s.card:ℂ)
  have hs:0<s.card:=by unfold s;rw [n_band_card];omega
  have hsum:∑ k∈s,‖d k‖^2=nMass 2 (nPoly n c):=by
    unfold s d;rw [n_parseval];simp [n_mode_norm]
  have hnorm:(nNorm 2 (nPoly n c))^2=nMass 2 (nPoly n c):=by rw [←Real.rpow_two,n_norm_power 2 (by norm_num)]
  rw [n_poly_lift] at he
  change ‖∑ k∈s,d k‖=_ at he
  have hsq:‖∑ k∈s,d k‖^2=(s.card:ℝ)*nMass 2 (nPoly n c):=by
    rw [he,mul_pow,Real.sq_sqrt (by positivity),hnorm]
    unfold s;rw [n_band_card];push_cast;ring
  have hv:=n_coeff_variance s d hs
  have hsR:(s.card:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt hs
  rw [hsum,hsq,mul_div_cancel_left₀ _ hsR,sub_self] at hv
  have hzero:(∀ k∈s,‖d k-a‖^2=0):=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _=>sq_nonneg ‖d k-a‖)).mp hv
  refine ⟨a,fun k hk=>?_⟩
  have h:d k=a:=sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero (hzero k hk)))
  have ht:nMode k (-t₀)=(nMode k t₀)⁻¹:=by unfold nMode;rw [←Complex.exp_neg];congr 1;push_cast;ring
  rw [ht,←h]
  unfold d
  exact (mul_inv_cancel_right₀ (by rw [←norm_ne_zero_iff,n_mode_norm];norm_num) _).symm

/-- Math Workspace anchor: h-0644a2d6ea325a3c
非零三角多项式 L²→L∞ 精确等号判定：存在非零复 a 与平移 t₀，使 c_k=a e^{−ikt₀}。 -/
theorem n_l2_equality_iff (n:ℕ)(c:ℤ→ℂ)(hf:nPoly n c≠0):
    ‖nPoly n c‖=Real.sqrt (2*(n:ℝ)+1)*nNorm 2 (nPoly n c) ↔
      ∃ a:ℂ, a≠0∧∃ t₀:ℝ,∀ k∈hFreqs n,c k=a*nMode k (-t₀):=by
  constructor
  · intro he
    obtain ⟨x,hx⟩:=n_peak_exists (nPoly n c)
    obtain ⟨t₀⟩:=x
    obtain ⟨a,ha⟩:=n_l2_equality_coeff n c t₀ (hx.trans he)
    have hane:a≠0:=by
      intro hz
      apply hf
      unfold nPoly
      apply Finset.sum_eq_zero
      intro k hk
      rw [ha k hk,hz,zero_mul,zero_smul]
    exact ⟨a,hane,t₀,ha⟩
  · rintro ⟨a,hane,t₀,ha⟩
    have he:nNorm 2 (nPoly n c)=‖a‖*Real.sqrt (2*(n:ℝ)+1):=by
      unfold nNorm
      rw [n_parseval,←Real.sqrt_eq_rpow]
      have hsum: (∑ k∈hFreqs n,‖c k‖^2)=(2*(n:ℝ)+1)*‖a‖^2:=by
        calc _=∑ k∈hFreqs n,‖a‖^2:=Finset.sum_congr rfl fun k hk=>by rw [ha k hk,norm_mul,n_mode_norm,mul_one]
             _=_:=by rw [Finset.sum_const,nsmul_eq_mul,n_band_card];push_cast;ring
      rw [hsum,Real.sqrt_mul (by positivity),Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),mul_comm]
    have hval:nPoly n c (t₀:HCircle)=(2*(n:ℂ)+1)*a:=by
      rw [n_poly_lift]
      calc _=∑ k∈hFreqs n,a:=Finset.sum_congr rfl fun k hk=>by
            rw [ha k hk,mul_assoc,←n_mode_tadd,neg_add_cancel,n_mode_at_zero,mul_one]
           _=_:=by rw [Finset.sum_const,nsmul_eq_mul,n_band_card];push_cast;ring
    have hmax: (2*(n:ℝ)+1)*‖a‖≤‖nPoly n c‖:=by
      have hh:‖nPoly n c (t₀:HCircle)‖≤‖nPoly n c‖:=(nPoly n c).norm_coe_le_norm _
      rw [hval,norm_mul,show (2*(n:ℂ)+1)=((2*(n:ℝ)+1:ℝ):ℂ) by push_cast;ring,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤2*(n:ℝ)+1 by positivity)] at hh
      exact hh
    apply le_antisymm (n_l2_sup n c)
    rw [he,mul_left_comm,←pow_two,Real.sq_sqrt (by positivity),mul_comm]
    exact hmax

theorem n_deg_zero (c:ℤ→ℂ)(p:ℝ)(hp:0<p):nNorm p (nPoly 0 c)=‖nPoly 0 c‖:=by
  have he:nPoly 0 c=ContinuousMap.const HCircle (c 0):=by
    ext t;obtain ⟨x⟩:=t
    change nPoly 0 c (x:HCircle)=c 0
    simp [n_poly_lift,hFreqs,nMode]
  rw [he]
  have hn:‖ContinuousMap.const HCircle (c 0)‖=‖c 0‖:=le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _=>le_rfl) ((ContinuousMap.const HCircle (c 0)).norm_coe_le_norm 0)
  rw [hn]
  unfold nNorm nMass
  simp only [ContinuousMap.const_apply,integral_const,probReal_univ,one_smul,←Real.rpow_mul (norm_nonneg _),show p*(1/p)=1 by field_simp,Real.rpow_one]

end
end MathLibrary.ApproximationTheory.NikolskiiTrig
