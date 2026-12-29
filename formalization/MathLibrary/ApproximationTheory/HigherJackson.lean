import MathLibrary.ApproximationTheory.JacksonModulus
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.HigherJackson
open Set Filter MeasureTheory Topology
open scoped BigOperators ENNReal
noncomputable section

abbrev HCircle := AddCircle (2*Real.pi)
abbrev HFun := C(HCircle,ℂ)
local instance hPeriodPositive : Fact (0<2*Real.pi) := ⟨by positivity⟩
abbrev HEnd := Module.End ℂ HFun

def hShift (h : HCircle) : HEnd where
  toFun f := f.comp ⟨fun x=>x+h,by fun_prop⟩
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

theorem h_shift_eval (h : HCircle) (f : HFun) (x : HCircle) :
    hShift h f x=f (x+h) := rfl

theorem h_shift_zero : hShift (0:HCircle)=1 := by ext f x; simp [h_shift_eval]

theorem h_shift_mul (h k : HCircle) : hShift h*hShift k=hShift (h+k) := by
  ext f x
  simp [Module.End.mul_apply,h_shift_eval,add_assoc]

theorem h_shift_pow (h : HCircle) (n : ℕ) : hShift h^n=hShift (n • h) := by
  induction n with
  | zero => simp [h_shift_zero]
  | succ n ih => rw [pow_succ,ih,h_shift_mul,succ_nsmul]

theorem h_shift_norm (h : HCircle) (f : HFun) : ‖hShift h f‖=‖f‖ := by
  have hbd (k : HCircle) (g : HFun) : ‖hShift k g‖≤‖g‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x=>g.norm_coe_le_norm (x+k)
  apply le_antisymm (hbd h f)
  have hh := hbd (-h) (hShift h f)
  have he : hShift (-h) (hShift h f)=f := by
    rw [← Module.End.mul_apply,h_shift_mul,neg_add_cancel,h_shift_zero];rfl
  rwa [he] at hh

def hDelta (r : ℕ) (h : ℝ) (f : HFun) : HFun := ((hShift (h:HCircle)-1)^r) f

theorem h_delta_zero (r : ℕ) (hr : r≠0) (f : HFun) : hDelta r 0 f=0 := by
  unfold hDelta
  rw [show ((0:ℝ):HCircle)=0 by simp,h_shift_zero,sub_self,zero_pow hr]
  rfl

theorem h_delta_step (r : ℕ) (h : ℝ) (f : HFun) :
    hDelta (r+1) h f=hDelta r h (hShift (h:HCircle) f-f) := by
  unfold hDelta
  rw [pow_succ,Module.End.mul_apply]
  rfl

theorem h_delta_sum (r : ℕ) (h : ℝ) (f : HFun) :
    hDelta r h f = ∑ j ∈ Finset.range (r+1), ((-1:ℂ)^(r-j)*(r.choose j:ℂ)) • hShift (j • (h:HCircle)) f := by
  unfold hDelta
  let A := hShift (h:HCircle)
  let B : HEnd := algebraMap ℂ HEnd (-1)
  have he : A-1=A+B := by simp [B,Algebra.algebraMap_eq_smul_one,sub_eq_add_neg]
  have hc : Commute A B := Algebra.commute_algebraMap_right _ _
  change ((A-1)^r) f=_
  rw [he,hc.add_pow]
  simp only [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Module.End.mul_apply,Module.End.mul_apply]
  unfold B
  rw [← map_pow]
  simp only [Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,Module.End.one_apply,Module.End.natCast_apply,map_smul,map_nsmul]
  rw [show (A^j) f=hShift (j • (h:HCircle)) f by dsimp[A];rw [h_shift_pow]]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  exact congrArg (fun c:ℂ=>c • hShift (j • (h:HCircle)) f) (mul_comm _ _)

theorem h_delta_sum_eval (r : ℕ) (h : ℝ) (f : HFun) (x : HCircle) :
    hDelta r h f x=∑ j ∈ Finset.range (r+1),(-1:ℂ)^(r-j)*(r.choose j:ℂ)*f (x+j • (h:HCircle)) := by
  rw [h_delta_sum]
  simp [ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.coe_smul,Pi.smul_apply,smul_eq_mul,h_shift_eval]

theorem h_delta_norm_uniform (r : ℕ) (h : ℝ) (f : HFun) :
    ‖hDelta r h f‖≤(2:ℝ)^r*‖f‖ := by
  induction r generalizing f with
  | zero => simp [hDelta]
  | succ r ih =>
    rw [h_delta_step]
    have hh : ‖hShift (h:HCircle) f-f‖ ≤ 2*‖f‖ := by
      have h := norm_sub_le (hShift (h:HCircle) f) f
      rw [h_shift_norm] at h
      linarith
    calc
      _ ≤ 2^r*‖hShift (h:HCircle) f-f‖ := ih _
      _ ≤ 2^r*(2*‖f‖) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring

def hModValues (r : ℕ) (f : HFun) (t : ℝ) : Set ℝ :=
  (fun h:ℝ=>‖hDelta r h f‖) '' {h | |h|≤t}
def hModulus (r : ℕ) (f : HFun) (t : ℝ) : ℝ := sSup (hModValues r f t)

theorem h_mod_bdd (r : ℕ) (f : HFun) (t : ℝ) : BddAbove (hModValues r f t) :=
  ⟨2^r*‖f‖,by rintro _ ⟨h,_,rfl⟩; exact h_delta_norm_uniform r h f⟩

theorem h_mod_bound (r : ℕ) (f : HFun) {h t : ℝ} (hh : |h|≤t) :
    ‖hDelta r h f‖≤hModulus r f t := le_csSup (h_mod_bdd r f t) ⟨h,hh,rfl⟩

theorem h_mod_nonneg (r : ℕ) (f : HFun) {t : ℝ} (ht : 0≤t) : 0≤hModulus r f t :=
  (norm_nonneg _).trans (h_mod_bound r f (h:=0) (by simpa using ht))

theorem h_mod_mono (r : ℕ) (f : HFun) {t u : ℝ} (ht : 0≤t) (h : t≤u) :
    hModulus r f t≤hModulus r f u := by
  apply csSup_le
  · exact ⟨_,⟨0,by simpa using ht,rfl⟩⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact h_mod_bound r f (hv.trans h)

theorem h_shift_cont (f : HFun) : Continuous (fun h : ℝ => hShift (h:HCircle) f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ×HCircle=>f (p.2+(p.1:HCircle)))
  exact f.continuous.comp (continuous_snd.add (continuous_quotient_mk'.comp continuous_fst))

theorem h_delta_cont (r : ℕ) (f : HFun) : Continuous (fun h:ℝ=>hDelta r h f) := by
  rw [show (fun h:ℝ=>hDelta r h f) = fun h : ℝ => ∑ j ∈ Finset.range (r+1),
    ((-1:ℂ)^(r-j)*(r.choose j:ℂ)) • hShift (j • (h:HCircle)) f by funext h; exact h_delta_sum r h f]
  apply continuous_finset_sum _
  intro j _
  apply Continuous.const_smul
  have he : (fun h:ℝ=>hShift (j • (h:HCircle)) f) = fun h=>hShift (((j:ℝ)*h:ℝ):HCircle) f := by
    funext h
    rw [← QuotientAddGroup.mk_nsmul,nsmul_eq_mul]
  rw [he]
  exact (h_shift_cont f).comp (continuous_const.mul continuous_id)

theorem h_mod_tends_zero (r : ℕ) (hr : r≠0) (f : HFun) :
    Tendsto (hModulus r f) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h0 := ((h_delta_cont r f).continuousAt (x:=0)).norm
  rw [ContinuousAt,h_delta_zero r hr f,norm_zero] at h0
  rw [Metric.tendsto_nhdsWithin_nhds] 
  intro ε hε
  obtain ⟨d,hd,h⟩ := Metric.tendsto_nhds_nhds.mp h0 (ε/2) (by positivity)
  refine ⟨d,hd,fun t ht ht' => ?_⟩
  have htp : 0<t := ht
  have hh : hModulus r f t≤ε/2 := by
    apply csSup_le
    · exact ⟨_,⟨0,by simpa using htp.le,rfl⟩⟩
    · rintro _ ⟨u,hu,rfl⟩
      have hdist : dist u 0<d := by rw [Real.dist_eq,sub_zero]; exact hu.trans_lt (by simpa [Real.dist_eq,abs_of_pos htp] using ht')
      have hv := h hdist
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] at hv
      exact hv.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (h_mod_nonneg r f htp.le)]
  linarith


def hGeom (q : ℕ) (η : ℝ) : HEnd := ∑ i ∈ Finset.range q, hShift (η:HCircle)^i

theorem h_geom_norm (q : ℕ) (η : ℝ) (f : HFun) : ‖hGeom q η f‖≤(q:ℝ)*‖f‖ := by
  unfold hGeom
  rw [LinearMap.sum_apply]
  calc
    _ ≤ ∑ i ∈ Finset.range q, ‖((hShift (η:HCircle))^i) f‖ := norm_sum_le _ _
    _ = _ := by simp_rw [h_shift_pow,h_shift_norm];simp

theorem h_geom_pow_norm (q r : ℕ) (η : ℝ) (f : HFun) :
    ‖((hGeom q η)^r) f‖≤(q:ℝ)^r*‖f‖ := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,Module.End.mul_apply]
    exact (ih _).trans (by rw [pow_succ,mul_assoc]; exact mul_le_mul_of_nonneg_left (h_geom_norm q η f) (by positivity))

theorem h_geom_factor (q : ℕ) (η : ℝ) :
    hShift (((q:ℝ)*η:ℝ):HCircle)-1=hGeom q η*(hShift (η:HCircle)-1) := by
  rw [← nsmul_eq_mul,QuotientAddGroup.mk_nsmul,← h_shift_pow]
  exact (geom_sum_mul (hShift (η:HCircle)) q).symm

theorem h_geom_commute (q : ℕ) (η : ℝ) :
    Commute (hGeom q η) (hShift (η:HCircle)-1) := by
  apply Commute.symm
  unfold hGeom
  apply Commute.sum_right
  intro i _
  exact ((Commute.refl (hShift (η:HCircle))).sub_left (Commute.one_left _)).pow_right i

theorem h_delta_multiple (r q : ℕ) (η : ℝ) (f : HFun) :
    ‖hDelta r ((q:ℝ)*η) f‖≤(q:ℝ)^r*‖hDelta r η f‖ := by
  rw [hDelta,h_geom_factor,(h_geom_commute q η).mul_pow,Module.End.mul_apply]
  exact h_geom_pow_norm q r η _

/-- Math Workspace anchor: h-6f83ca85242edfdb
对所有实步长 h、正 t 和 r≥1，高阶差分范数至多 (1+|h|/t)^r ω_r(f,t)。 -/
theorem h_delta_scale (r : ℕ) (f : HFun) {t : ℝ} (ht : 0<t) (h : ℝ) :
    ‖hDelta r h f‖≤(1+|h|/t)^r*hModulus r f t := by
  let q := max 1 ⌈|h|/t⌉₊
  have hq : 0<q := by dsimp[q];omega
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hqlo : |h|/t≤q := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hqhi : (q:ℝ)≤1+|h|/t := by
    dsimp [q]
    rw [Nat.cast_max]
    apply max_le
    · linarith [div_nonneg (abs_nonneg h) ht.le]
    · linarith [Nat.ceil_lt_add_one (div_nonneg (abs_nonneg h) ht.le)]
  let η := h/q
  have hη : |η|≤t := by
    dsimp [η];rw [abs_div,abs_of_pos hqR]
    apply (div_le_iff₀ hqR).mpr
    have hh:=(div_le_iff₀ ht).mp hqlo
    linarith
  have he : (q:ℝ)*η=h := by dsimp[η];field_simp
  have hh:=h_delta_multiple r q η f
  rw [he] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (h_mod_bound r f hη) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hqR.le hqhi _) (h_mod_nonneg r f ht.le)))

/-- Math Workspace anchor: h-c08de8533b779fbf
正 c,t 时 ω_r(f,ct)≤max(1,ceil c)^r ω_r(f,t)。 -/
theorem h_mod_scale_ceil (r : ℕ) (f : HFun) {t c : ℝ} (ht : 0<t) (hc : 0<c) :
    hModulus r f (c*t)≤((max 1 ⌈c⌉₊:ℕ):ℝ)^r*hModulus r f t := by
  apply csSup_le
  · exact ⟨_,⟨0,by simpa using mul_nonneg hc.le ht.le,rfl⟩⟩
  · rintro _ ⟨h,hh,rfl⟩
    let q:=max 1 ⌈c⌉₊
    have hq : (0:ℝ)<q := by exact_mod_cast (show 0<q by dsimp[q];omega)
    have hcq : c≤q := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    let η:=h/q
    have hη : |η|≤t := by
      dsimp [η]; rw [abs_div,abs_of_pos hq]
      exact (div_le_iff₀ hq).mpr (hh.trans (by linarith [mul_le_mul_of_nonneg_right hcq ht.le]))
    have he : (q:ℝ)*η=h := by dsimp[η];field_simp
    have hm:=h_delta_multiple r q η f
    rw [he] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (h_mod_bound r f hη) (by positivity))


theorem h_S_cont (m : ℕ) : Continuous (jacksonS m) := by
  unfold jacksonS
  fun_prop

theorem h_S_sine_product (m : ℕ) (t : ℝ) :
    ‖jacksonS m t‖*|Real.sin (t/2)|=|Real.sin ((m:ℝ)*t/2)| := by
  let z:=Complex.exp (Complex.I*(t:ℂ))
  have h : jacksonS m t*(z-1)=z^m-1 := geom_sum_mul z m
  have hn := congrArg norm h
  rw [norm_mul] at hn
  have hz : z^m=Complex.exp (Complex.I*((m:ℝ)*t:ℝ)) := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [hz] at hn
  dsimp [z] at hn
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Complex.norm_exp_I_mul_ofReal_sub_one] at hn
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hn
  linarith

theorem h_S_small_lower (m : ℕ) (hm : 0<m) (t : ℝ) (ht : |t|≤1/(m:ℝ)) :
    2*(m:ℝ)/Real.pi≤‖jacksonS m t‖ := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hm1 : (1:ℝ)≤m := by exact_mod_cast hm
  by_cases h0:t=0
  · subst t
    simp [jacksonS]
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [Real.pi_gt_three]
  have htpos : 0 < |t| := abs_pos.mpr h0
  have hsmall : (m:ℝ)*|t|≤1 := by
    have hh := (le_div_iff₀ hmR).mp ht
    linarith
  have hπ : |t/2|≤Real.pi := by
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith [div_le_self (show 0≤(1:ℝ) by norm_num) hm1,Real.pi_gt_three]
  have hmπ : |(m:ℝ)*t/2|≤Real.pi := by
    rw [abs_div,abs_mul,abs_of_pos hmR,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith [Real.pi_gt_three]
  have hden : |Real.sin (t/2)| ≤ |t|/2 := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hπ,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact Real.sin_le (by positivity)
  have hnum : (m:ℝ)*|t|/Real.pi ≤ |Real.sin ((m:ℝ)*t/2)| := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hmπ,abs_div,abs_mul,abs_of_pos hmR,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have h := Real.mul_le_sin (show 0≤(m:ℝ)*|t|/2 by positivity) (show (m:ℝ)*|t|/2≤Real.pi/2 by linarith [Real.pi_gt_three])
    convert h using 1
    ring
  have he := h_S_sine_product m t
  have hmul := mul_le_mul_of_nonneg_left hden (norm_nonneg (jacksonS m t))
  have hh : (2*(m:ℝ)/Real.pi)*(|t|/2)≤‖jacksonS m t‖*(|t|/2) := by
    have hcalc : 2*(m:ℝ)/Real.pi*(|t|/2)=(m:ℝ)*|t|/Real.pi := by ring
    rw [← he] at hnum
    rw [hcalc]
    exact hnum.trans hmul
  exact le_of_mul_le_mul_right hh (by positivity)

def hKernelRaw (m s : ℕ) (t : ℝ) : ℝ := ‖jacksonS m t‖^(2*s)

def hZ (m s : ℕ) : ℝ := ∫ t in -Real.pi..Real.pi,hKernelRaw m s t

def hKernel (m s : ℕ) (t : ℝ) : ℝ := hKernelRaw m s t/hZ m s

theorem h_raw_cont (m s : ℕ) : Continuous (hKernelRaw m s) := by
  unfold hKernelRaw
  exact (h_S_cont m).norm.pow _
theorem h_kernel_cont (m s : ℕ) : Continuous (hKernel m s) := (h_raw_cont m s).div_const _

theorem h_Z_lower (m s : ℕ) (hm : 0<m) :
    (2/(m:ℝ))*(2*(m:ℝ)/Real.pi)^(2*s)≤hZ m s := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hm1 : (1:ℝ)≤m := by exact_mod_cast hm
  let d:=1/(m:ℝ)
  have hd : 0<d := by dsimp[d];positivity
  have hdπ : d≤Real.pi := by
    dsimp[d]
    exact (div_le_self (by norm_num : (0:ℝ)≤1) hm1).trans (by linarith [Real.pi_gt_three])
  have hi := intervalIntegral.integral_mono_on (μ:=volume) (show -d≤d by linarith) (continuous_const.intervalIntegrable _ _)
    ((h_raw_cont m s).intervalIntegrable _ _) (fun t ht => pow_le_pow_left₀ (by positivity : 0≤2*(m:ℝ)/Real.pi)
      (h_S_small_lower m hm t (abs_le.mpr ht)) (2*s))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  have hleft : 0≤∫ t in -Real.pi..-d,hKernelRaw m s t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _=>pow_nonneg (norm_nonneg _) _)
  have hright : 0≤∫ t in d..Real.pi,hKernelRaw m s t :=
    intervalIntegral.integral_nonneg hdπ (fun t _=>pow_nonneg (norm_nonneg _) _)
  unfold hZ
  rw [← intervalIntegral.integral_add_adjacent_intervals ((h_raw_cont m s).intervalIntegrable _ (-d))
    ((h_raw_cont m s).intervalIntegrable (-d) _),
    ← intervalIntegral.integral_add_adjacent_intervals ((h_raw_cont m s).intervalIntegrable (-d) d)
    ((h_raw_cont m s).intervalIntegrable d _)]
  have he : d-(-d)=2/(m:ℝ) := by dsimp[d];ring
  rw [he] at hi
  linarith

theorem h_Z_pos (m s : ℕ) (hm : 0<m) : 0<hZ m s := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  exact (show 0<(2/(m:ℝ))*(2*(m:ℝ)/Real.pi)^(2*s) by positivity).trans_le (h_Z_lower m s hm)

theorem h_kernel_nonneg (m s : ℕ) (hm : 0<m) (t : ℝ) : 0≤hKernel m s t :=
  div_nonneg (pow_nonneg (norm_nonneg _) _) (h_Z_pos m s hm).le

theorem h_kernel_mass (m s : ℕ) (hm : 0<m) : (∫ t in -Real.pi..Real.pi,hKernel m s t)=1 := by
  unfold hKernel
  rw [intervalIntegral.integral_div,← hZ,div_self (h_Z_pos m s hm).ne']

def hConst (s : ℕ) : ℝ := (Real.pi*(1+Real.pi)/2)^(2*s)/2

theorem h_kernel_pointwise (m s : ℕ) (hm : 0<m) (t : ℝ) (ht : |t|≤Real.pi) :
    hKernel m s t≤hConst s*(m:ℝ)/(1+(m:ℝ)*|t|)^(2*s) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  let W:=1+(m:ℝ)*|t|
  have hW : 0<W := by dsimp[W];positivity
  have h1 := (jacksonS_pointwise_bounds m t).1
  have h2 : ‖jacksonS m t‖*|t|≤Real.pi := by
    by_cases h0:t=0
    · subst t; simp [Real.pi_pos.le]
    · exact (le_div_iff₀ (abs_pos.mpr h0)).mp ((jacksonS_pointwise_bounds m t).2 (abs_pos.mpr h0) ht)
  have h3 : ‖jacksonS m t‖≤((1+Real.pi)*(m:ℝ))/W := by
    apply (le_div_iff₀ hW).mpr
    dsimp[W]
    nlinarith [mul_le_mul_of_nonneg_left h2 hmR.le]
  unfold hKernel hKernelRaw hConst
  change ‖jacksonS m t‖^(2*s)/hZ m s≤(Real.pi*(1+Real.pi)/2)^(2*s)/2*(m:ℝ)/W^(2*s)
  have hlow : 0<(2/(m:ℝ))*(2*(m:ℝ)/Real.pi)^(2*s) := by positivity
  calc
    _ ≤ (((1+Real.pi)*(m:ℝ))/W)^(2*s)/hZ m s :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h3 _) (h_Z_pos m s hm).le
    _ ≤ (((1+Real.pi)*(m:ℝ))/W)^(2*s)/((2/(m:ℝ))*(2*(m:ℝ)/Real.pi)^(2*s)) :=
      div_le_div_of_nonneg_left (by positivity) hlow (h_Z_lower m s hm)
    _ = _ := by
      simp only [div_pow,mul_pow]
      field_simp


theorem h_pow_ratio (m r s : ℕ) (hm : 0<m) (hrs : r+2≤2*s) (t : ℝ) (ht : |t|≤Real.pi) :
    hKernel m s t*(1+(m:ℝ)*|t|)^r≤hConst s*(m:ℝ)/(1+(m:ℝ)*|t|)^2 := by
  let W:=1+(m:ℝ)*|t|
  have hW : 0<W := by dsimp[W];positivity
  have hW1 : 1≤W := by dsimp[W];nlinarith [mul_nonneg (Nat.cast_nonneg m : 0≤(m:ℝ)) (abs_nonneg t)]
  change hKernel m s t*W^r≤hConst s*(m:ℝ)/W^2
  apply (mul_le_mul_of_nonneg_right (h_kernel_pointwise m s hm t ht) (pow_nonneg hW.le r)).trans
  change hConst s*(m:ℝ)/W^(2*s)*W^r≤_
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1 hrs) (by unfold hConst; positivity)

theorem h_inv_square_integral (m : ℕ) (hm : 0<m) :
    (∫ t in (0:ℝ)..Real.pi, (1+(m:ℝ)*t)⁻¹^2)≤1/(m:ℝ) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  let g:=fun t:ℝ=>t^(-2:ℤ)
  have he : (fun t:ℝ=>(1+(m:ℝ)*t)⁻¹^2)=fun t:ℝ=>g (1+(m:ℝ)*t) := by
    funext t; dsimp[g];simp [zpow_neg,inv_pow];rfl
  rw [he,intervalIntegral.integral_comp_add_mul g hmR.ne']
  simp only [mul_zero,add_zero,smul_eq_mul]
  have hπ : (1:ℝ)≤1+(m:ℝ)*Real.pi := le_add_of_nonneg_right (by positivity)
  have h := integral_zpow (a:=1) (b:=1+(m:ℝ)*Real.pi) (n:=(-2:ℤ)) (Or.inr ⟨by norm_num,by rw [Set.uIcc_of_le hπ];norm_num⟩)
  rw [h]
  norm_num [zpow_neg,zpow_natCast]
  have hn : 0≤(1+(m:ℝ)*Real.pi)⁻¹ := by positivity
  have hmul := mul_nonneg (inv_nonneg.mpr hmR.le) hn
  linarith

/-- Math Workspace anchor: h-45559923dcee986a
存在仅依赖 s 的显式正 C_s，点态核上界 C_s m/(1+m|t|)^{2s}；若 2s>r+1，积分矩有独立 m 的统一界。 -/
theorem h_kernel_moment (m r s : ℕ) (hm : 0<m) (hrs : r+2≤2*s) :
    (∫ t in -Real.pi..Real.pi,hKernel m s t*(1+(m:ℝ)*|t|)^r)≤2*hConst s := by
  let G := fun t:ℝ=>hKernel m s t*(1+(m:ℝ)*|t|)^r
  let B := fun t:ℝ=>hConst s*(m:ℝ)/(1+(m:ℝ)*|t|)^2
  have hcG : Continuous G := by dsimp[G]; exact (h_kernel_cont m s).mul (by fun_prop)
  have hcB : Continuous B := by dsimp[B];apply continuous_const.div (by fun_prop);intro t;positivity
  have hmono := intervalIntegral.integral_mono_on (μ:=volume) (show -Real.pi≤Real.pi by linarith [Real.pi_pos])
    (hcG.intervalIntegrable _ _) (hcB.intervalIntegrable _ _) (fun t ht=>h_pow_ratio m r s hm hrs t (abs_le.mpr ht))
  refine hmono.trans ?_
  change (∫ t in -Real.pi..Real.pi,B t)≤_
  have hneg : ∫ t in -Real.pi..0,B t = ∫ t in 0..Real.pi,B t := by
    have h := intervalIntegral.integral_comp_neg (a:=0) (b:=Real.pi) B
    simpa [B,abs_neg] using h.symm
  have hpos : (∫ t in 0..Real.pi,B t) = hConst s*(m:ℝ)*∫ t in 0..Real.pi,(1+(m:ℝ)*t)⁻¹^2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    dsimp[B]
    rw [abs_of_nonneg ht.1,div_eq_mul_inv,inv_pow]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcB.intervalIntegrable _ 0) (hcB.intervalIntegrable 0 _),
    hneg,hpos]
  have hb := mul_le_mul_of_nonneg_left (h_inv_square_integral m hm) (show 0≤hConst s*(m:ℝ) by unfold hConst;positivity)
  have hmR : (m:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hm
  have he : hConst s*(m:ℝ)*(1/(m:ℝ))=hConst s := by field_simp
  rw [he] at hb
  linarith


abbrev hFourier (k : ℤ) : HFun := @fourier (2*Real.pi) k

def hFreqs (n : ℕ) : Finset ℤ := Finset.Icc (-(n:ℤ)) (n:ℤ)

theorem h_freqs_mem (n : ℕ) (k : ℤ) : k∈hFreqs n ↔ k.natAbs≤n := by
  simp only [hFreqs,Finset.mem_Icc]
  omega

def hTrig (n : ℕ) : Submodule ℂ HFun :=
  Submodule.span ℂ (hFourier '' (hFreqs n : Set ℤ))

theorem h_fourier_mem (n : ℕ) (k : ℤ) (hk : k.natAbs≤n) : hFourier k∈hTrig n :=
  Submodule.subset_span ⟨k,(h_freqs_mem n k).mpr hk,rfl⟩

theorem h_trig_mono {n m : ℕ} (h : n≤m) : hTrig n≤hTrig m := by
  apply Submodule.span_mono
  rintro _ ⟨k,hk,rfl⟩
  exact ⟨k,(h_freqs_mem m k).mpr (((h_freqs_mem n k).mp hk).trans h),rfl⟩

theorem h_fourier_product (k l : ℤ) : hFourier k*hFourier l=hFourier (k+l) := by
  ext x
  exact fourier_add.symm

theorem h_trig_mul {n m : ℕ} (f g : HFun) (hf : f∈hTrig n) (hg : g∈hTrig m) : f*g∈hTrig (n+m) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨k,hk,rfl⟩
    induction hg using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨l,hl,rfl⟩
      rw [h_fourier_product]
      apply h_fourier_mem
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ((h_freqs_mem n k).mp hk) ((h_freqs_mem m l).mp hl))
    | zero => simp
    | add a b ha hb ih1 ih2 =>
      rw [mul_add]
      exact (hTrig _).add_mem ih1 ih2
    | smul c a ha ih =>
      rw [mul_smul_comm]
      exact (hTrig _).smul_mem c ih
  | zero => simp
  | add a b ha hb ih1 ih2 =>
    rw [add_mul]
    exact (hTrig _).add_mem ih1 ih2
  | smul c a ha ih =>
    rw [smul_mul_assoc]
    exact (hTrig _).smul_mem c ih

theorem h_trig_one : (1:HFun)∈hTrig 0 := by
  have he : hFourier 0=1 := by ext x; simp [hFourier]
  rw [← he]
  exact h_fourier_mem 0 0 (by decide)

theorem h_trig_pow {n : ℕ} (f : HFun) (hf : f∈hTrig n) (s : ℕ) :
    f^s∈hTrig (s*n) := by
  induction s with
  | zero => simpa using h_trig_one
  | succ s ih =>
    rw [pow_succ,Nat.succ_mul]
    exact h_trig_mul _ _ ih hf

theorem h_trig_coeff_zero (n : ℕ) (f : HFun) (hf : f∈hTrig n) (k : ℤ) (hk : n<k.natAbs) :
    fourierCoeff f k=0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨l,hl,rfl⟩
    rw [fourierCoeff_fourier,Pi.single_apply]
    exact if_neg (by
      intro hkl
      subst l
      exact (not_lt_of_ge ((h_freqs_mem n k).mp hl)) hk)
  | zero => simp [fourierCoeff]
  | add a b ha hb iha ihb =>
    change fourierCoeff ((a:HCircle→ℂ)+(b:HCircle→ℂ)) k=0
    rw [fourierCoeff.add (a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    change fourierCoeff a k+fourierCoeff b k=0
    rw [iha,ihb,add_zero]
  | smul c a ha ih =>
    change fourierCoeff (c • (a:HCircle→ℂ)) k=0
    rw [fourierCoeff.const_smul,ih,smul_zero]

theorem h_trig_of_coeff_zero (n : ℕ) (f : HFun)
    (hf : ∀ k : ℤ, n<k.natAbs → fourierCoeff f k=0) : f∈hTrig n := by
  have hz : ∀ k∉hFreqs n, fourierCoeff f k=0 := fun k hk=> hf k (lt_of_not_ge (by rwa [h_freqs_mem] at hk))
  have hs := hasSum_fourier_series_of_summable (summable_of_ne_finset_zero hz)
  have ht : HasSum (fun k=>fourierCoeff f k • hFourier k) (∑ k ∈ hFreqs n, fourierCoeff f k • hFourier k) :=
    hasSum_sum_of_ne_finset_zero (fun k hk=>by rw [hz k hk,zero_smul])
  rw [hs.unique ht]
  exact (hTrig n).sum_mem fun k hk=>(hTrig n).smul_mem _ (h_fourier_mem n k ((h_freqs_mem n k).mp hk))

def hBase (m : ℕ) : HFun :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, hFourier ((i:ℤ)-j)

theorem h_base_mem (m : ℕ) : hBase m∈hTrig (m-1) := by
  unfold hBase
  apply (hTrig _).sum_mem
  intro i hi
  apply (hTrig _).sum_mem
  intro j hj
  apply h_fourier_mem
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  omega

theorem h_fourier_lift (k : ℤ) (t : ℝ) :
    hFourier k (t:HCircle)=Complex.exp (Complex.I*(k:ℂ)*(t:ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

theorem h_base_lift (m : ℕ) (t : ℝ) : hBase m (t:HCircle)=(‖jacksonS m t‖^2:ℂ) := by
  rw [← Complex.mul_conj']
  unfold hBase jacksonS
  simp only [ContinuousMap.coe_sum,Finset.sum_apply,h_fourier_lift,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_pow,← Complex.exp_conj,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  push_cast
  simp
  ring

def hKernelCircle (m s : ℕ) : HFun := (1/(hZ m s:ℂ)) • (hBase m)^s

/-- Math Workspace anchor: h-b754cab0083dc13c
真实归一化非负三角核 K_{m,s}，正归一化、质量一、连续延拓、正弦比幂等于几何和平方之幂，频率次数至多 s(m−1)。 -/
theorem h_kernel_circle_mem (m s : ℕ) : hKernelCircle m s∈hTrig (s*(m-1)) :=
  (hTrig _).smul_mem _ (h_trig_pow _ (h_base_mem m) s)

theorem h_kernel_circle_lift (m s : ℕ) (t : ℝ) :
    hKernelCircle m s (t:HCircle)=(hKernel m s t:ℂ) := by
  simp only [hKernelCircle,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.pow_apply,h_base_lift,hKernel,hKernelRaw]
  push_cast
  rw [pow_mul]
  ring


theorem h_fourier_arg_add (k : ℤ) (x y : HCircle) :
    hFourier k (x+y)=hFourier k x*hFourier k y := by
  rw [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
  rfl

theorem h_fourier_nsmul (k : ℤ) (j : ℕ) (x : HCircle) :
    hFourier k (j • x)=hFourier (k*(j:ℤ)) x := by
  simp only [fourier_apply,← natCast_zsmul,smul_smul]

theorem h_fourier_shift (k : ℤ) (x : HCircle) :
    hShift x (hFourier k) = hFourier k x • hFourier k := by
  ext y
  rw [h_shift_eval,h_fourier_arg_add,ContinuousMap.smul_apply,smul_eq_mul,mul_comm]

theorem h_cont_integrable (f : HFun) : Integrable f (@AddCircle.haarAddCircle (2*Real.pi) hPeriodPositive) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def hCoeffLM (k : ℤ) : HFun →ₗ[ℂ] ℂ where
  toFun f := fourierCoeff f k
  map_add' f g := by
    change fourierCoeff ((f:HCircle→ℂ)+(g:HCircle→ℂ)) k=_
    rw [fourierCoeff.add (h_cont_integrable f) (h_cont_integrable g)]
    rfl
  map_smul' c f := by
    change fourierCoeff (c • (f:HCircle→ℂ)) k=_
    rw [fourierCoeff.const_smul]
    rfl

theorem h_coeff_bound (k : ℤ) (f : HFun) : ‖fourierCoeff f k‖≤‖f‖ := by
  unfold fourierCoeff
  apply (norm_integral_le_integral_norm _).trans
  have hi : Integrable (fun x:HCircle=>‖hFourier (-k) x • f x‖) AddCircle.haarAddCircle :=
    ((h_cont_integrable f).fourier_smul _).norm
  have h := integral_mono hi (integrable_const ‖f‖) (fun x=>by
    rw [norm_smul,fourier_apply,Circle.norm_coe,one_mul]
    exact f.norm_coe_le_norm x)
  simpa [measureReal_def] using h

def hCoeffCLM (k : ℤ) : HFun →L[ℂ] ℂ :=
  (hCoeffLM k).mkContinuous 1 (fun f=>by simpa [hCoeffLM] using h_coeff_bound k f)

theorem h_coeff_shift (k : ℤ) (f : HFun) (a : HCircle) :
    fourierCoeff (hShift a f) k=hFourier k a*fourierCoeff f k := by
  let g := fun x : HCircle=> hFourier (-k) x*f x
  have hg : Continuous g := (hFourier (-k)).continuous.mul f.continuous
  have he : (fun x : HCircle=>hFourier (-k) x * f (x+a)) = fun x => hFourier k a * g (x+a) := by
    funext x
    change hFourier (-k) x*f (x+a)=hFourier k a*(hFourier (-k) (x+a)*f (x+a))
    rw [h_fourier_arg_add]
    have hprod : hFourier k a*hFourier (-k) a=1 := by rw [←fourier_add,add_neg_cancel,fourier_zero]
    calc
      _ = hFourier (-k) x*(hFourier k a*hFourier (-k) a)*f (x+a) := by rw [hprod,mul_one]
      _ = _ := by ring
  unfold fourierCoeff
  change (∫ x : HCircle,hFourier (-k) x * f (x+a) ∂AddCircle.haarAddCircle) = _
  rw [he]
  calc
    _ = hFourier k a * (∫ x:HCircle,g (x+a) ∂AddCircle.haarAddCircle) := MeasureTheory.integral_const_mul _ _
    _ = _ := by congr 1; exact integral_add_right_eq_self g a

def hAvg (m s j : ℕ) (f : HFun) : HFun :=
  ∫ t in -Real.pi..Real.pi,(hKernel m s t:ℂ) • hShift (j • (t:HCircle)) f

theorem h_avg_cont_integrand (m s j : ℕ) (f : HFun) :
    Continuous (fun t:ℝ=>(hKernel m s t:ℂ) • hShift (j • (t:HCircle)) f) := by
  have hh : Continuous (fun t:ℝ=>hShift (j • (t:HCircle)) f) := by
    have he : (fun t:ℝ=>hShift (j • (t:HCircle)) f) = fun t=>hShift (((j:ℝ)*t:ℝ):HCircle) f := by
      funext t
      rw [← QuotientAddGroup.mk_nsmul,nsmul_eq_mul]
    rw [he]
    exact (h_shift_cont f).comp (continuous_const.mul continuous_id)
  exact (Complex.continuous_ofReal.comp (h_kernel_cont m s)).smul hh

theorem h_avg_eval (m s j : ℕ) (f : HFun) (x : HCircle) :
    hAvg m s j f x=∫ t in -Real.pi..Real.pi,(hKernel m s t:ℂ)*f (x+j • (t:HCircle)) := by
  have h := ContinuousLinearMap.intervalIntegral_comp_comm (μ:=volume) (ContinuousMap.evalCLM ℂ x)
    ((h_avg_cont_integrand m s j f).intervalIntegrable (-Real.pi) Real.pi)
  exact h.symm

theorem h_avg_coeff (m s j : ℕ) (f : HFun) (k : ℤ) :
    fourierCoeff (hAvg m s j f) k=fourierCoeff f k*
      (∫ t in -Real.pi..Real.pi,(hKernel m s t:ℂ)*hFourier (k*(j:ℤ)) (t:HCircle)) := by
  have h := ContinuousLinearMap.intervalIntegral_comp_comm (μ:=volume) (hCoeffCLM k) ((h_avg_cont_integrand m s j f).intervalIntegrable (-Real.pi) Real.pi)
  change (∫ t in -Real.pi..Real.pi, hCoeffCLM k ((hKernel m s t:ℂ) • hShift (j • (t:HCircle)) f)) = fourierCoeff (hAvg m s j f) k at h
  rw [← h]
  have he (t:ℝ) : hCoeffCLM k ((hKernel m s t:ℂ) • hShift (j • (t:HCircle)) f) =
      fourierCoeff f k*((hKernel m s t:ℂ)*hFourier (k*(j:ℤ)) (t:HCircle)) := by
    rw [map_smul]
    change (hKernel m s t:ℂ) * fourierCoeff (hShift (j • (t:HCircle)) f) k=_
    rw [h_coeff_shift,h_fourier_nsmul]
    ring
  rw [show (fun t:ℝ=>hCoeffCLM k ((hKernel m s t:ℂ) • hShift (j • (t:HCircle)) f)) =
    (fun t=>fourierCoeff f k*((hKernel m s t:ℂ)*hFourier (k*(j:ℤ)) (t:HCircle))) from funext he]
  exact intervalIntegral.integral_const_mul _ _

theorem h_avg_degree (m s j : ℕ) (hj : 0<j) (f : HFun) :
    hAvg m s j f∈hTrig (s*(m-1)) := by
  apply h_trig_of_coeff_zero
  intro k hk
  rw [h_avg_coeff]
  have hkl : s*(m-1)< (-(k*(j:ℤ))).natAbs := by
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
    exact hk.trans_le (Nat.le_mul_of_pos_right _ hj)
  have hzero := h_trig_coeff_zero _ _ (h_kernel_circle_mem m s) (-(k*(j:ℤ))) hkl
  rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi)] at hzero
  rw [show -Real.pi+2*Real.pi=Real.pi by ring,neg_neg] at hzero
  have he : (∫ t in -Real.pi..Real.pi,(hKernel m s t:ℂ)*hFourier (k*(j:ℤ)) (t:HCircle))=0 := by
    have he := (smul_eq_zero.mp hzero).resolve_left (by positivity : (1/(2*Real.pi):ℝ)≠0)
    convert he using 2
    funext t
    rw [h_kernel_circle_lift,smul_eq_mul,mul_comm]
  rw [he,mul_zero]


def hWeights (r j : ℕ) : ℂ := (-1)^(j+1)*(r.choose j:ℂ)
def hJackson (m r s : ℕ) (f : HFun) : HFun :=
  ∑ j ∈ (Finset.range (r+1)).erase 0, hWeights r j • hAvg m s j f

/-- Math Workspace anchor: h-e84581732e45f8cc
带符号高阶 Jackson 近似算子是次数不超过 s(m−1) 的真实三角多项式。 -/
theorem h_jackson_degree (m r s : ℕ) (f : HFun) :
    hJackson m r s f∈hTrig (s*(m-1)) := by
  unfold hJackson
  apply (hTrig _).sum_mem
  intro j hj
  exact (hTrig _).smul_mem _ (h_avg_degree m s j (by have hh:=Finset.mem_erase.mp hj; omega) f)

theorem h_sign_cancel (r j : ℕ) (hj : j≤r) :
    (-1:ℂ)^r*(-1)^(r-j)=(-1:ℂ)^j := by
  rw [← pow_add,show r+(r-j)=j+2*(r-j) by omega,pow_add,pow_mul]
  norm_num

theorem h_delta_error_sum (r : ℕ) (f : HFun) (t : ℝ) (x : HCircle) :
    (-1:ℂ)^r*hDelta r t f x =
      f x-∑ j ∈ (Finset.range (r+1)).erase 0,hWeights r j*f (x+j • (t:HCircle)) := by
  rw [h_delta_sum_eval,Finset.mul_sum]
  have he (j : ℕ) (hj : j∈Finset.range (r+1)) :
      (-1:ℂ)^r*((-1)^(r-j)*(r.choose j:ℂ)*f (x+j • (t:HCircle))) =
      (-1:ℂ)^j*(r.choose j:ℂ)*f (x+j • (t:HCircle)) := by
    have h := h_sign_cancel r j (by have := Finset.mem_range.mp hj; omega)
    calc
      _ = ((-1:ℂ)^r*(-1)^(r-j))*(r.choose j:ℂ)*f (x+j • (t:HCircle)) := by ring
      _ = _ := by rw [h]
  rw [Finset.sum_congr rfl he]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (by omega : 0<r+1))]
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,zero_nsmul,add_zero]
  have hneg : (∑ j ∈ (Finset.range (r+1)).erase 0,hWeights r j*f (x+j • (t:HCircle))) =
      -(∑ j ∈ (Finset.range (r+1)).erase 0,(-1:ℂ)^j*(r.choose j:ℂ)*f (x+j • (t:HCircle))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold hWeights
    rw [pow_succ]
    ring
  rw [hneg]
  ring

theorem h_jackson_eval_error (m r s : ℕ) (hm : 0<m) (f : HFun) (x : HCircle) :
    f x-hJackson m r s f x =
      ∫ t in -Real.pi..Real.pi,(hKernel m s t:ℂ)*((-1:ℂ)^r*hDelta r t f x) := by
  simp_rw [h_delta_error_sum]
  have hpart (j : ℕ) : Continuous (fun t:ℝ=>(hKernel m s t:ℂ)*(hWeights r j*f (x+j • (t:HCircle)))) := by
    have h := (h_avg_cont_integrand m s j f)
    have hx := (ContinuousMap.evalCLM ℂ x).continuous.comp h
    change Continuous (fun t:ℝ=>(hKernel m s t:ℂ)*f (x+j • (t:HCircle))) at hx
    have he : (fun t:ℝ=>(hKernel m s t:ℂ)*(hWeights r j*f (x+j • (t:HCircle)))) =
        fun t=>hWeights r j*((hKernel m s t:ℂ)*f (x+j • (t:HCircle))) := by funext t;ring
    rw [he]
    exact continuous_const.mul hx
  have hi : Continuous (fun t:ℝ=>(hKernel m s t:ℂ)*f x) := (Complex.continuous_ofReal.comp (h_kernel_cont m s)).mul continuous_const
  have hj : Continuous (fun t:ℝ=>∑ j ∈ (Finset.range (r+1)).erase 0,
      (hKernel m s t:ℂ)*(hWeights r j*f (x+j • (t:HCircle)))) :=
    continuous_finset_sum _ (fun j _=>hpart j)
  simp_rw [mul_sub,Finset.mul_sum]
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    intervalIntegral.integral_finset_sum (fun j _=>(hpart j).intervalIntegrable _ _)]
  have hconst : (∫ t in -Real.pi..Real.pi,(hKernel m s t:ℂ)*f x)=f x := by
    calc
      _ = (∫ t in -Real.pi..Real.pi,(hKernel m s t:ℂ))*f x := intervalIntegral.integral_mul_const _ _
      _ = _ := by rw [intervalIntegral.integral_ofReal,h_kernel_mass m s hm,Complex.ofReal_one,one_mul]
  rw [hconst]
  unfold hJackson
  simp only [ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,h_avg_eval]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (∫ t in -Real.pi..Real.pi,hWeights r j*((hKernel m s t:ℂ)*f (x+j • (t:HCircle)))) := (intervalIntegral.integral_const_mul _ _).symm
    _ = _ := ?_
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem h_jackson_error_bound (m r s : ℕ) (hm : 0<m) (hrs : r+2≤2*s) (f : HFun) :
    ‖f-hJackson m r s f‖≤2*hConst s*hModulus r f (1/(m:ℝ)) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have ht : 0<(1:ℝ)/m := by positivity
  let w := hModulus r f (1/(m:ℝ))
  have hw : 0≤w := h_mod_nonneg r f ht.le
  apply (ContinuousMap.norm_le _ (show 0≤2*hConst s*w by unfold hConst;positivity)).mpr
  intro x
  rw [ContinuousMap.sub_apply,h_jackson_eval_error m r s hm f x]
  have hcont : Continuous (fun t:ℝ=>‖(hKernel m s t:ℂ)*((-1:ℂ)^r*hDelta r t f x)‖) := by
    have h := (ContinuousMap.evalCLM ℂ x).continuous.comp (h_delta_cont r f)
    exact ((Complex.continuous_ofReal.comp (h_kernel_cont m s)).mul (continuous_const.mul h)).norm
  have hboundcont : Continuous (fun t:ℝ=>w*(hKernel m s t*(1+(m:ℝ)*|t|)^r)) := by
    exact continuous_const.mul ((h_kernel_cont m s).mul (by fun_prop))
  apply (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])).trans
  have hmono := intervalIntegral.integral_mono_on (μ:=volume) (show -Real.pi≤Real.pi by linarith [Real.pi_pos])
    (hcont.intervalIntegrable _ _) (hboundcont.intervalIntegrable _ _) (fun t ht' => by
      have hK := h_kernel_nonneg m s hm t
      have hh := h_delta_scale r f ht t
      have hp : (1+|t|/(1/(m:ℝ)))^r=(1+(m:ℝ)*|t|)^r := by
        congr 1;field_simp
      rw [hp] at hh
      rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hK]
      have hb := (hDelta r t f).norm_coe_le_norm x
      calc
        _ ≤ hKernel m s t*‖hDelta r t f‖ := mul_le_mul_of_nonneg_left hb hK
        _ ≤ hKernel m s t*((1+(m:ℝ)*|t|)^r*w) := mul_le_mul_of_nonneg_left hh hK
        _ = _ := by ring)
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have hm := mul_le_mul_of_nonneg_left (h_kernel_moment m r s hm hrs) hw
  linarith [show w*(2*hConst s)=2*hConst s*w by ring]

def hErrorSet (n : ℕ) (f : HFun) : Set ℝ := (fun p:HFun=>‖f-p‖) '' hTrig n
def hBestError (n : ℕ) (f : HFun) : ℝ := sInf (hErrorSet n f)

theorem h_error_bdd (n : ℕ) (f : HFun) : BddBelow (hErrorSet n f) :=
  ⟨0,by rintro _ ⟨p,_,rfl⟩; exact norm_nonneg _⟩

theorem h_error_le (n : ℕ) (f p : HFun) (hp : p∈hTrig n) : hBestError n f≤‖f-p‖ :=
  csInf_le (h_error_bdd n f) ⟨p,hp,rfl⟩

/-- Math Workspace anchor: h-4ed5f7f38fd70b0e
任意整数 r≥1、所有连续 2π 周期函数和 n≥1，存在仅依赖 r 的正 C_r，高阶最佳一致误差 E_n(f)≤C_rω_r(f,1/n)。 -/
theorem h_jackson_direct (r : ℕ) (hr : 0<r) :
    ∃ C>0,∀ f:HFun,∀ n:ℕ,0<n→hBestError n f≤C*hModulus r f (1/(n:ℝ)) := by
  let s:=r+1
  have hs : 0<s := by dsimp[s];omega
  have hrs : r+2≤2*s := by dsimp[s];omega
  let C:=2*hConst s*(1+(s:ℝ))^r
  refine ⟨C,by dsimp[C,hConst];positivity,fun f n hn=>?_⟩
  let m:=n/s+1
  have hm : 0<m := Nat.succ_pos _
  have hdegree : s*(m-1)≤n := by
    dsimp[m]
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hp : (n:ℝ)/(m:ℝ)≤s := by
    apply (div_le_iff₀ hmR).mpr
    have hh : n<s*m := by
      dsimp[m]; exact Nat.lt_mul_div_succ _ hs
    exact_mod_cast hh.le
  have hmod : hModulus r f (1/(m:ℝ))≤(1+(s:ℝ))^r*hModulus r f (1/(n:ℝ)) := by
    apply csSup_le
    · exact ⟨_,⟨0,by simp [hmR.le],rfl⟩⟩
    · rintro _ ⟨t,ht,rfl⟩
      have h := h_delta_scale r f (show 0<(1:ℝ)/n by positivity) t
      have h' : 1+|t|/(1/(n:ℝ))≤1+(s:ℝ) := by
        rw [div_div_eq_mul_div,div_one]
        have he := mul_le_mul_of_nonneg_right ht hnR.le
        rw [one_div,show (m:ℝ)⁻¹*(n:ℝ)=(n:ℝ)/(m:ℝ) by ring] at he
        linarith
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' _) (h_mod_nonneg r f (by positivity)))
  calc
    _ ≤ ‖f-hJackson m r s f‖ := h_error_le n f _ ((h_trig_mono hdegree) (h_jackson_degree m r s f))
    _ ≤ 2*hConst s*hModulus r f (1/(m:ℝ)) := h_jackson_error_bound m r s hm hrs f
    _ ≤ _ := by dsimp[C]; nlinarith [mul_le_mul_of_nonneg_left hmod (show 0≤2*hConst s by unfold hConst;positivity)]

theorem h_delta_fourier (r : ℕ) (k : ℤ) (t : ℝ) :
    hDelta r t (hFourier k)=(hFourier k (t:HCircle)-1)^r • hFourier k := by
  induction r with
  | zero => simp [hDelta]
  | succ r ih =>
    rw [h_delta_step,h_fourier_shift]
    have he : hFourier k (t:HCircle) • hFourier k - hFourier k=(hFourier k (t:HCircle)-1) • hFourier k := by rw [sub_smul,one_smul]
    rw [he]
    unfold hDelta at *
    rw [map_smul,ih,pow_succ',smul_smul]

theorem h_delta_fourier_norm (r : ℕ) (k : ℤ) (t : ℝ) :
    ‖hDelta r t (hFourier k)‖=(2*|Real.sin ((k:ℝ)*t/2)|)^r := by
  rw [h_delta_fourier,norm_smul,norm_pow,fourier_norm,mul_one,h_fourier_lift]
  have he : Complex.I*(k:ℂ)*(t:ℂ)=Complex.I*((k:ℝ)*t:ℝ) := by push_cast;ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one]
  simp [Real.norm_eq_abs,mul_comm]

/-- Math Workspace anchor: h-93e75840b744dbce
指数函数任意阶差分特征值、范数精确式、非零 k 模量两段公式以及 t 从正方向趋零的渐近等价。 -/
theorem h_fourier_modulus (r : ℕ) (k : ℤ) (hk : k≠0) (t : ℝ) (ht : 0≤t) :
    hModulus r (hFourier k) t =
      if abs (k:ℝ) *t≤Real.pi then (2*Real.sin (abs (k:ℝ) *t/2))^r else 2^r := by
  have hkR : 0<abs (k:ℝ) := abs_pos.mpr (by exact_mod_cast hk)
  split_ifs with hsmall
  · apply le_antisymm
    · apply csSup_le
      · exact ⟨_,⟨0,by simpa using ht,rfl⟩⟩
      · rintro _ ⟨u,hu,rfl⟩
        dsimp only
        rw [h_delta_fourier_norm]
        have hv : abs ((k:ℝ)*u/2)=abs (k:ℝ) *abs u/2 := by rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        have hle : abs ((k:ℝ)*u/2)≤abs (k:ℝ) *t/2 := by rw [hv]; gcongr; exact hu
        have hpi : abs ((k:ℝ)*u/2)≤Real.pi := by linarith [Real.pi_pos]
        rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hpi]
        apply pow_le_pow_left₀
        · exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) hpi)
        · gcongr
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg ((k:ℝ)*u/2),Real.pi_pos]) (by linarith) hle
    · have hb := h_mod_bound r (hFourier k) (h:=t) (t:=t) (by simp [abs_of_nonneg ht])
      rw [h_delta_fourier_norm,Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [abs_div,abs_mul,abs_of_nonneg ht,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith [Real.pi_pos]),
        abs_div,abs_mul,abs_of_nonneg ht,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hb
      exact hb
  · apply le_antisymm
    · apply csSup_le
      · exact ⟨_,⟨0,by simpa using ht,rfl⟩⟩
      · rintro _ ⟨u,_,rfl⟩
        dsimp only
        rw [h_delta_fourier_norm]
        exact pow_le_pow_left₀ (by positivity) (by linarith [abs_le.mpr ⟨Real.neg_one_le_sin ((k:ℝ)*u/2),Real.sin_le_one _⟩]) _
    · let u := Real.pi/abs (k:ℝ)
      have hu : 0≤u := by dsimp[u]; positivity
      have hule : u≤t := (div_le_iff₀ hkR).mpr (by linarith)
      have he : abs ((k:ℝ)*u/2)=Real.pi/2 := by
        rw [abs_div,abs_mul,abs_of_nonneg hu,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        dsimp[u];field_simp
      have hb := h_mod_bound r (hFourier k) (h:=u) (t:=t) (by simpa [abs_of_nonneg hu] using hule)
      rw [h_delta_fourier_norm,Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [he]; linarith [Real.pi_pos]),he,Real.sin_pi_div_two,mul_one] at hb
      exact hb

/-- Math Workspace anchor: h-621459609f41be5a
m=s=2 的归一化核恰为 (6+8cos t+2cos(2t))/(12π)，非负且质量一。 -/
theorem h_kernel_two_two (t : ℝ) :
    hKernel 2 2 t=(6+8*Real.cos t+2*Real.cos (2*t))/(12*Real.pi) := by
  have hz := jacksonZ_exact 2
  change (∫ u in -Real.pi..Real.pi, ‖jacksonS 2 u‖^4)/(2*Real.pi)=_ at hz
  have hzz : hZ 2 2=12*Real.pi := by
    unfold hZ hKernelRaw
    norm_num at hz ⊢
    have he := (div_eq_iff (show 2*Real.pi≠0 by positivity)).mp hz
    linarith
  have hs := jacksonS_squared_cosine 2 t
  norm_num [Finset.sum_range_succ] at hs
  unfold hKernel hKernelRaw
  rw [hzz]
  norm_num
  rw [show (‖jacksonS 2 t‖:ℝ)^4=(‖jacksonS 2 t‖^2)^2 by ring,hs,Real.cos_two_mul]
  ring

theorem h_jackson_two_eval (m s : ℕ) (f : HFun) (x : HCircle) :
    hJackson m 2 s f x=∫ t in -Real.pi..Real.pi,(hKernel m s t:ℂ)*(2*f (x+(t:HCircle))-f (x+2 • (t:HCircle))) := by
  have hset : (Finset.range 3).erase 0=({1,2}:Finset ℕ) := by decide
  unfold hJackson
  rw [hset]
  simp only [Finset.sum_insert (by decide : (1:ℕ)∉({2}:Finset ℕ)),Finset.sum_singleton,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,h_avg_eval]
  norm_num [hWeights,Nat.choose]
  have h1 := (h_avg_cont_integrand m s 1 f)
  have h2 := (h_avg_cont_integrand m s 2 f)
  have hc1 : Continuous (fun t:ℝ=>(hKernel m s t:ℂ)*f (x+(t:HCircle))) := by
    simpa using (ContinuousMap.evalCLM ℂ x).continuous.comp h1
  have hc2 : Continuous (fun t:ℝ=>(hKernel m s t:ℂ)*f (x+2 • (t:HCircle))) := by
    exact (ContinuousMap.evalCLM ℂ x).continuous.comp h2
  calc
    _ = (∫ t in -Real.pi..Real.pi, (2:ℂ)*((hKernel m s t:ℂ)*f (x+(t:HCircle)))) -
        (∫ t in -Real.pi..Real.pi,(hKernel m s t:ℂ)*f (x+2 • (t:HCircle))) := by
      have hh : (∫ t in -Real.pi..Real.pi, (2:ℂ)*((hKernel m s t:ℂ)*f (x+(t:HCircle)))) = 2*(∫ t in -Real.pi..Real.pi,(hKernel m s t:ℂ)*f (x+(t:HCircle))) := intervalIntegral.integral_const_mul _ _
      rw [hh]
      ring
    _ = _ := by
      have hh : (∫ t in -Real.pi..Real.pi, (2:ℂ)*((hKernel m s t:ℂ)*f (x+(t:HCircle)))-(hKernel m s t:ℂ)*f (x+2 • (t:HCircle))) = _ := intervalIntegral.integral_sub ((continuous_const.mul hc1).intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
      rw [← hh]
      apply intervalIntegral.integral_congr
      intro t _
      ring

/-- Math Workspace anchor: h-17851c06a286d628
二阶 Jackson 的实际积分为 K(2f(x+t)−f(x+2t))，误差恰为 K(f(x+2t)−2f(x+t)+f(x)) 的积分。 -/
theorem h_jackson_two_error (m s : ℕ) (hm : 0<m) (f : HFun) (x : HCircle) :
    f x-hJackson m 2 s f x=∫ t in -Real.pi..Real.pi,(hKernel m s t:ℂ)*(f (x+2 • (t:HCircle))-2*f (x+(t:HCircle))+f x) := by
  rw [h_jackson_eval_error m 2 s hm]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [h_delta_sum_eval]
  norm_num [Finset.sum_range_succ,Nat.choose]
  ring_nf
  simp

theorem h_fourier_mod_asymptotic (r : ℕ) (k : ℤ) (hk : k≠0) :
    Asymptotics.IsEquivalent (𝓝[>] (0:ℝ)) (hModulus r (hFourier k)) (fun t=>abs (k:ℝ)^r*t^r) := by
  have hcont : Tendsto (fun t:ℝ=>abs (k:ℝ)*t/2) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t:ℝ=>abs (k:ℝ)*t/2) 0 := by fun_prop
    simpa [ContinuousAt] using h.tendsto.mono_left nhdsWithin_le_nhds
  have he := Real.isEquivalent_sin.comp_tendsto hcont
  have he2 : Asymptotics.IsEquivalent (𝓝[>] (0:ℝ)) (fun _ : ℝ => (2:ℝ)) (fun _=>2) := Asymptotics.IsEquivalent.refl
  have hp := (he2.mul he).pow r
  have heLeft : (((fun _ : ℝ=> (2:ℝ)) * (Real.sin ∘ fun t=>abs (k:ℝ)*t/2)) ^ r) =ᶠ[𝓝[>] 0] (hModulus r (hFourier k)) := by
    have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), abs (k:ℝ)*t≤Real.pi := by
      have hc : ContinuousAt (fun t:ℝ=>abs (k:ℝ)*t) 0 := by fun_prop
      have hh : Tendsto (fun t:ℝ=>abs (k:ℝ)*t) (𝓝[>] 0) (𝓝 0) := by
        simpa [ContinuousAt] using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact (hh.eventually (eventually_lt_nhds Real.pi_pos)).mono fun _ h=>h.le
    filter_upwards [hsmall,self_mem_nhdsWithin] with t hsmall ht
    simp [h_fourier_modulus r k hk t (show 0<t from ht).le,hsmall]
  apply (hp.congr_left heLeft).congr_right
  exact Filter.Eventually.of_forall fun t=>by
    change (2*(abs (k:ℝ)*t/2))^r=abs (k:ℝ)^r*t^r
    rw [show 2*(abs (k:ℝ)*t/2)=abs (k:ℝ)*t by ring,mul_pow]

def hCosMode (N : ℕ) : HFun := (1/2:ℂ) • (hFourier (N:ℤ)+hFourier (-(N:ℤ)))

theorem h_cos_lift (N : ℕ) (t : ℝ) :
    hCosMode N (t:HCircle)=(Real.cos ((N:ℝ)*t):ℂ) := by
  simp only [hCosMode,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul,h_fourier_lift]
  rw [Complex.ofReal_cos,Complex.cos]
  push_cast
  ring_nf

theorem h_cos_norm (N : ℕ) : ‖hCosMode N‖=1 := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (by norm_num)).mpr
    intro x
    induction x using Quotient.inductionOn with
    | _ t =>
      rw [h_cos_lift,Complex.norm_real,Real.norm_eq_abs]
      exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  · have h := (hCosMode N).norm_coe_le_norm ((0:ℝ):HCircle)
    rw [h_cos_lift] at h
    simpa using h

def hGrid (N j : ℕ) : HCircle := ((j:ℝ)*Real.pi/(N:ℝ):ℝ)

theorem h_grid_geo (N : ℕ) (k : ℤ) (j : ℕ) :
    hFourier k (hGrid N j)=(Complex.exp (Complex.I*(k:ℂ)*(Real.pi:ℂ)/(N:ℂ)))^j := by
  unfold hGrid
  rw [h_fourier_lift,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem h_alt_grid_sum (N : ℕ) (hN : 0<N) (k : ℤ) (hk : k.natAbs<N) :
    (∑ j ∈ Finset.range (2*N),(-1:ℂ)^j*hFourier k (hGrid N j))=0 := by
  let θ := Complex.I*((k:ℂ)+(N:ℂ))*(Real.pi:ℂ)/(N:ℂ)
  let z := Complex.exp θ
  have hN0 : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  have hz : z=(-1:ℂ)*Complex.exp (Complex.I*(k:ℂ)*(Real.pi:ℂ)/(N:ℂ)) := by
    dsimp[z,θ]
    rw [show Complex.I*((k:ℂ)+(N:ℂ))*(Real.pi:ℂ)/(N:ℂ)=(Real.pi:ℂ)*Complex.I+Complex.I*(k:ℂ)*(Real.pi:ℂ)/(N:ℂ) by field_simp;ring,
      Complex.exp_add,Complex.exp_pi_mul_I]
  have hpow : z^(2*N)=1 := by
    dsimp[z]
    rw [← Complex.exp_nat_mul,Complex.exp_eq_one_iff]
    refine ⟨k+(N:ℤ),?_⟩
    dsimp[θ];push_cast;field_simp
  have hne : z≠1 := by
    intro he
    obtain ⟨l,hl⟩ := Complex.exp_eq_one_iff.mp he
    have hNR : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
    have hπ : Real.pi≠0 := Real.pi_ne_zero
    have he' : (k:ℝ)+(N:ℝ)=(l:ℝ)*(2*(N:ℝ)) := by
      have hl' : Complex.I*((k:ℂ)+(N:ℂ))*(Real.pi:ℂ) =
          ((l:ℂ)*(2*(Real.pi:ℂ)*Complex.I))*(N:ℂ) := (div_eq_iff hN0).mp hl
      have hx := congrArg Complex.im hl'
      simp [Complex.mul_im,Complex.mul_re] at hx
      apply mul_right_cancel₀ hπ
      nlinarith
    have hki : -(N:ℤ)<k ∧ k<(N:ℤ) := by omega
    have h1 : 0<(k:ℝ)+(N:ℝ) := by exact_mod_cast (show 0< k+(N:ℤ) by omega)
    have h2 : (k:ℝ)+(N:ℝ)<2*(N:ℝ) := by exact_mod_cast (show k+(N:ℤ)<2*(N:ℤ) by omega)
    have hNRp : 0<(N:ℝ) := by exact_mod_cast hN
    have hlp : 0<(l:ℝ) := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h (show 0≤2*(N:ℝ) by positivity)]
    have hll : (1:ℝ)≤l := by exact_mod_cast (show (1:ℤ)≤l by exact_mod_cast hlp)
    nlinarith [mul_le_mul_of_nonneg_right hll (show 0≤2*(N:ℝ) by positivity)]
  have hsum := geom_sum_mul z (2*N)
  rw [hpow,sub_self] at hsum
  have hzero := (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hne)
  calc
    _ = ∑ j ∈ Finset.range (2*N),z^j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [h_grid_geo,hz,mul_pow]
    _ = 0 := hzero

def hAltFunctional (N : ℕ) (f : HFun) : ℂ := ∑ j ∈ Finset.range (2*N),(-1:ℂ)^j*f (hGrid N j)

theorem h_alt_annihilate (N n : ℕ) (hn : n<N) (f : HFun) (hf : f∈hTrig n) :
    hAltFunctional N f=0 := by
  induction hf using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨k,hk,rfl⟩ := hp
    exact h_alt_grid_sum N (by omega) k (((h_freqs_mem n k).mp hk).trans_lt hn)
  | zero => simp [hAltFunctional]
  | add p q hp hq ihp ihq =>
    simp only [hAltFunctional,ContinuousMap.add_apply,mul_add,Finset.sum_add_distrib] at *
    rw [ihp,ihq,add_zero]
  | smul c p hp ih =>
    unfold hAltFunctional at *
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
    simp_rw [show ∀ j,(-1:ℂ)^j*(c*p (hGrid N j))=c*((-1:ℂ)^j*p (hGrid N j)) by intro;ring,← Finset.mul_sum,ih,mul_zero]

theorem h_cos_grid (N j : ℕ) (hN : 0<N) :
    hCosMode N (hGrid N j)=(-1:ℂ)^j := by
  unfold hGrid
  rw [h_cos_lift]
  have hNR : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  rw [show (N:ℝ)*((j:ℝ)*Real.pi/(N:ℝ))=(j:ℝ)*Real.pi by field_simp]
  rw [Real.cos_nat_mul_pi]
  push_cast
  rfl

/-- Math Workspace anchor: h-f82a070cc39e3996
实际 cos((n+1)x) 在真实复三角多项式次数≤n 的最佳一致误差恰为1，因此实三角多项式情形同样锐。 -/
theorem h_cos_best (n : ℕ) : hBestError n (hCosMode (n+1))=1 := by
  apply le_antisymm
  · simpa [h_cos_norm] using h_error_le n (hCosMode (n+1)) 0 ((hTrig n).zero_mem)
  · apply le_csInf
    · exact ⟨_,⟨0,(hTrig n).zero_mem,rfl⟩⟩
    · rintro _ ⟨p,hp,rfl⟩
      by_contra! hnorm
      let N := n+1
      have hA := h_alt_annihilate N n (by dsimp[N];omega) p hp
      have hpos (j : ℕ) : 0<(((-1:ℂ)^j)*p (hGrid N j)).re := by
        have hb := ((hCosMode N)-p).norm_coe_le_norm (hGrid N j)
        rw [ContinuousMap.sub_apply,h_cos_grid N j (by dsimp[N];omega)] at hb
        have he : ‖((-1:ℂ)^j)-p (hGrid N j)‖<1 := hb.trans_lt hnorm
        have hn : ‖(-1:ℂ)^j‖=1 := by simp
        have hh : (-1:ℂ)^j*(-1)^j=1 := by rw [← mul_pow];norm_num
        have hd := Complex.re_le_norm (((-1:ℂ)^j)*(((-1:ℂ)^j)-p (hGrid N j)))
        rw [norm_mul,hn,one_mul,mul_sub,hh,Complex.sub_re,Complex.one_re] at hd
        linarith
      have hs := Finset.sum_pos (s:=Finset.range (2*N)) (f:=fun j=>( (-1:ℂ)^j*p (hGrid N j)).re) (fun j _=>hpos j)
        ⟨0,Finset.mem_range.mpr (by dsimp[N];omega)⟩
      unfold hAltFunctional at hA
      have hc := congrArg Complex.re hA
      simp only [Complex.re_sum,Complex.zero_re] at hc
      linarith

def hRealDelta (h : ℝ) (g : ℝ→ℂ) : ℕ→ℝ→ℂ
  | 0 => g
  | r+1 => fun x=>hRealDelta h g r (x+h)-hRealDelta h g r x

def hIterInt (h : ℝ) (g : ℝ→ℂ) : ℕ→ℝ→ℂ
  | 0 => g
  | r+1 => fun x=>∫ t in 0..h,hIterInt h g r (x+t)

theorem h_real_delta_lift (r : ℕ) (h : ℝ) (f : HFun) (x : ℝ) :
    hRealDelta h (fun t:ℝ=>f (t:HCircle)) r x = hDelta r h f (x:HCircle) := by
  induction r generalizing x with
  | zero => simp [hRealDelta,hDelta]
  | succ r ih =>
    rw [hRealDelta]
    dsimp only
    rw [ih,ih]
    unfold hDelta
    rw [pow_succ',Module.End.mul_apply]
    change hDelta r h f ((x+h:ℝ):HCircle)-hDelta r h f (x:HCircle)=
      (hShift (h:HCircle)-1) (hDelta r h f) (x:HCircle)
    rw [LinearMap.sub_apply,Module.End.one_apply,ContinuousMap.sub_apply,h_shift_eval,QuotientAddGroup.mk_add]

theorem h_real_delta_cont (r : ℕ) (h : ℝ) {g : ℝ→ℂ} (hg : Continuous g) :
    Continuous (hRealDelta h g r) := by
  induction r with
  | zero => exact hg
  | succ r ih => exact (ih.comp (continuous_id.add continuous_const)).sub ih

theorem h_real_delta_deriv (r : ℕ) (h : ℝ) {g g' : ℝ→ℂ}
    (hg : ∀ x,HasDerivAt g (g' x) x) (x : ℝ) :
    HasDerivAt (hRealDelta h g r) (hRealDelta h g' r x) x := by
  induction r generalizing x with
  | zero => exact hg x
  | succ r ih =>
    exact (HasDerivAt.comp_add_const x h (ih (x+h))).sub (ih x)

theorem h_real_delta_integral (r : ℕ) (h : ℝ) (g : ℝ→ℂ) (hg : ContDiff ℝ r g) (x : ℝ) :
    hRealDelta h g r x=hIterInt h (iteratedDeriv r g) r x := by
  induction r generalizing g x with
  | zero => simp [hRealDelta,hIterInt]
  | succ r ih =>
    have hreg := contDiff_nat_iff_iteratedDeriv.mp hg
    have hdiff : Differentiable ℝ g := by simpa using hreg.2 0 (by omega)
    have hcont : Continuous (deriv g) := by simpa [iteratedDeriv_one] using hreg.1 1 (by omega)
    have hgd : ContDiff ℝ r (deriv g) := by
      apply contDiff_nat_iff_iteratedDeriv.mpr
      constructor
      · intro m hm
        rw [← iteratedDeriv_succ']
        exact hreg.1 (m+1) (by omega)
      · intro m hm
        rw [← iteratedDeriv_succ']
        exact hreg.2 (m+1) (by omega)
    have hd : ∀ t,HasDerivAt (hRealDelta h g r) (hRealDelta h (deriv g) r t) t :=
      h_real_delta_deriv r h (fun t=>(hdiff t).hasDerivAt)
    have hd' : ∀ t,HasDerivAt (fun u=>hRealDelta h g r (x+u)) (hRealDelta h (deriv g) r (x+t)) t := by
      intro t
      exact HasDerivAt.comp_const_add x t (hd (x+t))
    have hc : Continuous (fun t:ℝ=>hRealDelta h (deriv g) r (x+t)) :=
      (h_real_delta_cont r h hcont).comp (continuous_const.add continuous_id)
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd' t) (hc.intervalIntegrable 0 h)
    rw [hRealDelta,hIterInt,iteratedDeriv_succ']
    dsimp only
    rw [show hRealDelta h g r (x+h)-hRealDelta h g r x=(∫ t in 0..h,hRealDelta h (deriv g) r (x+t)) by simpa using hf.symm]
    apply intervalIntegral.integral_congr
    intro t _
    exact ih (deriv g) hgd (x+t)

theorem h_iter_integral_bound (r : ℕ) (h : ℝ) (g : ℝ→ℂ) (M : ℝ)
    (hM : ∀ t,‖g t‖≤M) (x : ℝ) : ‖hIterInt h g r x‖≤|h|^r*M := by
  induction r generalizing x with
  | zero => simpa [hIterInt] using hM x
  | succ r ih =>
    rw [hIterInt]
    calc
      _ ≤ (abs h^r*M)*abs (h-0) := intervalIntegral.norm_integral_le_of_norm_le_const (fun t _=>ih (x+t))
      _ = _ := by rw [sub_zero,pow_succ];ring

theorem h_delta_derivative_bound (r : ℕ) (f : HFun) (hf : ContDiff ℝ r (fun t:ℝ=>f (t:HCircle)))
    (M : ℝ) (hM : ∀ t,‖iteratedDeriv r (fun u:ℝ=>f (u:HCircle)) t‖≤M) (t : ℝ) (ht : 0≤t) :
    hModulus r f t ≤ t^r*M := by
  have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
  apply csSup_le
  · exact ⟨_,⟨0,by simpa using ht,rfl⟩⟩
  · rintro _ ⟨h,hh,rfl⟩
    change ‖hDelta r h f‖≤t^r*M
    apply (ContinuousMap.norm_le _ (by positivity : 0≤t^r*M)).mpr
    intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      rw [← h_real_delta_lift, h_real_delta_integral r h _ hf]
      exact (h_iter_integral_bound r h _ M hM x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hh _) hM0)

theorem h_derivative_periodic (r : ℕ) (f : HFun) :
    Function.Periodic (iteratedDeriv r (fun t:ℝ=>f (t:HCircle))) (2*Real.pi) := by
  induction r with
  | zero =>
    intro x
    simp
  | succ r ih =>
    rw [iteratedDeriv_succ]
    intro x
    rw [← deriv_comp_add_const]
    exact congrArg (fun g:ℝ→ℂ=>deriv g x) (funext ih)

def hDerivativeNorm (r : ℕ) (f : HFun) : ℝ :=
    sSup (Set.range (fun t:ℝ=>‖iteratedDeriv r (fun u:ℝ=>f (u:HCircle)) t‖))

/-- Math Workspace anchor: h-54b4a8640708cd64
真实 2π 加法圆上的连续函数、平移等距、算子幂高阶前向差分及二项展开、连续模上确界，其单调性和零点极限；C^r 周期函数精确迭代积分及导数一致范数界。 -/
theorem h_delta_derivative_sup (r : ℕ) (f : HFun) (hf : ContDiff ℝ r (fun t:ℝ=>f (t:HCircle))) (t : ℝ) (ht : 0≤t) :
    hModulus r f t ≤ t^r*hDerivativeNorm r f := by
  apply h_delta_derivative_bound r f hf
  intro u
  apply le_csSup
  · have hp : Function.Periodic (fun v:ℝ=>‖iteratedDeriv r (fun w:ℝ=>f (w:HCircle)) v‖) (2*Real.pi) := fun x=>congrArg norm (h_derivative_periodic r f x)
    exact (hp.compact_of_continuous (by positivity : 2*Real.pi≠0) ((ContDiff.continuous_iteratedDeriv' r hf).norm)).bddAbove
  · exact ⟨u,rfl⟩
  exact ht

theorem h_kernel_ratio (m s : ℕ) (t : ℝ) (ht : Real.sin (t/2)≠0) :
    hKernel m s t=(Real.sin ((m:ℝ)*t/2)/Real.sin (t/2))^(2*s)/hZ m s := by
  have h := h_S_sine_product m t
  have hn : ‖jacksonS m t‖=|Real.sin ((m:ℝ)*t/2)/Real.sin (t/2)| := by
    rw [abs_div]
    exact (eq_div_iff (abs_ne_zero.mpr ht)).mpr h
  rw [hKernel,hKernelRaw,hn,pow_mul,pow_mul,sq_abs]

theorem h_kernel_one (s : ℕ) (t : ℝ) : hKernel 1 s t=1/(2*Real.pi) := by
  unfold hKernel hZ hKernelRaw jacksonS
  simp [sub_neg_eq_add,two_mul]

theorem h_avg_one_mean (s j : ℕ) (hj : 0<j) (f : HFun) :
    hAvg 1 s j f = fourierCoeff f 0 • (1:HFun) := by
  have hd := h_avg_degree 1 s j hj f
  have hzero : ∀ k : ℤ, k≠0 → fourierCoeff (hAvg 1 s j f) k=0 := by
    intro k hk
    exact h_trig_coeff_zero 0 _ (by simpa using hd) k (by omega)
  have hsum := hasSum_fourier_series_of_summable (summable_of_ne_finset_zero (s:=({0}:Finset ℤ)) (fun k hk=>hzero k (by simpa using hk)))
  have he : hAvg 1 s j f = fourierCoeff (hAvg 1 s j f) 0 • hFourier 0 := by
    have hh : HasSum (fun k:ℤ=>fourierCoeff (hAvg 1 s j f) k • hFourier k) (∑ k ∈ ({0}:Finset ℤ),fourierCoeff (hAvg 1 s j f) k • hFourier k) := hasSum_sum_of_ne_finset_zero (s:=({0}:Finset ℤ))
      (fun k hk=>by rw [hzero k (by simpa using hk),zero_smul])
    rw [Finset.sum_singleton] at hh
    exact hsum.unique hh
  have hc : fourierCoeff (hAvg 1 s j f) 0=fourierCoeff f 0 := by
    rw [h_avg_coeff,zero_mul]
    have hh : (∫ t in -Real.pi..Real.pi, (hKernel 1 s t:ℂ)*hFourier 0 (t:HCircle))=1 := by
      simp only [fourier_zero,mul_one]
      rw [intervalIntegral.integral_ofReal,h_kernel_mass 1 s (by decide),Complex.ofReal_one]
    rw [hh,mul_one]
  rw [he,hc,show hFourier 0=1 by ext x;simp]

theorem h_weights_sum (r : ℕ) (hr : 0<r) :
    ∑ j ∈ (Finset.range (r+1)).erase 0,hWeights r j=1 := by
  have h := h_delta_error_sum r (1:HFun) 0 0
  rw [h_delta_zero r hr.ne',ContinuousMap.zero_apply,mul_zero] at h
  simpa using (sub_eq_zero.mp h.symm).symm

theorem h_jackson_one_mean (r s : ℕ) (hr : 0<r) (f : HFun) :
    hJackson 1 r s f=fourierCoeff f 0 • (1:HFun) := by
  unfold hJackson
  rw [Finset.sum_congr rfl (fun j hj=>by rw [h_avg_one_mean s j (by have hh:=Finset.mem_erase.mp hj;omega),smul_comm]),← Finset.smul_sum,← Finset.sum_smul,h_weights_sum r hr,one_smul]

theorem h_mean_error_bound (r n : ℕ) (hr : 0<r) (hn : 0<n) (f : HFun) :
    ‖f-fourierCoeff f 0 • (1:HFun)‖≤(1+Real.pi*(n:ℝ))^r*hModulus r f (1/(n:ℝ)) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  rw [← h_jackson_one_mean r 1 hr]
  apply (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (h_mod_nonneg r f (by positivity)))).mpr
  intro x
  rw [ContinuousMap.sub_apply,h_jackson_eval_error 1 r 1 (by decide)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a:=-Real.pi) (b:=Real.pi)
    (f:=fun t=> (hKernel 1 1 t:ℂ)*((-1:ℂ)^r*hDelta r t f x))
    (C:= (1/(2*Real.pi))*((1+Real.pi*(n:ℝ))^r*hModulus r f (1/(n:ℝ))))
    (fun t ht=>by
      have ht' : |t|≤Real.pi := by
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at ht
        exact abs_le.mpr ⟨ht.1.le,ht.2⟩
      rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_real,h_kernel_one,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/(2*Real.pi))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := h_delta_scale r f (show 0<(1:ℝ)/n by positivity) t
      rw [div_div_eq_mul_div,div_one] at h
      exact ((hDelta r t f).norm_coe_le_norm x).trans (h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by gcongr) _) (h_mod_nonneg r f (by positivity)))))
  refine hb.trans_eq ?_
  rw [show Real.pi-(-Real.pi)=2*Real.pi by ring,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
  field_simp

end
end MathLibrary.ApproximationTheory.HigherJackson
