import MathLibrary.ApproximationTheory.HigherJackson
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.DyadicInverse
open HigherJackson Set Filter MeasureTheory Topology Metric
open scoped BigOperators Polynomial
noncomputable section
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem d_trig_sum (n : ℕ) (f : HFun) (hf : f∈hTrig n) :
    f=∑ k ∈ hFreqs n,fourierCoeff f k • hFourier k := by
  have hz : ∀ k∉hFreqs n, fourierCoeff f k=0 := fun k hk=> h_trig_coeff_zero n f hf k (lt_of_not_ge (by rwa [h_freqs_mem] at hk))
  have hs := hasSum_fourier_series_of_summable (summable_of_ne_finset_zero hz)
  have ht : HasSum (fun k=>fourierCoeff f k • hFourier k) (∑ k ∈ hFreqs n,fourierCoeff f k • hFourier k) :=
    hasSum_sum_of_ne_finset_zero (fun k hk=>by rw [hz k hk,zero_smul])
  exact hs.unique ht

def dComplex (n : ℕ) (f : HFun) (z : ℂ) : ℂ :=
  ∑ k ∈ hFreqs n,fourierCoeff f k*Complex.exp (z*Complex.I*(k:ℂ))

theorem d_complex_real (n : ℕ) (f : HFun) (hf : f∈hTrig n) (t : ℝ) :
    dComplex n f (t:ℂ)=f (t:HCircle) := by
  nth_rw 2 [d_trig_sum n f hf]
  unfold dComplex
  simp only [ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,h_fourier_lift]
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  ring

theorem d_complex_diff (n : ℕ) (f : HFun) : Differentiable ℂ (dComplex n f) := by
  unfold dComplex
  fun_prop

def dDisk (n : ℕ) (f : HFun) (σ : ℤ) : ℂ[X] :=
  ∑ k ∈ hFreqs n,Polynomial.C (fourierCoeff f k)*Polynomial.X^((n:ℤ)+σ*k).toNat

theorem d_disk_identity (n : ℕ) (f : HFun) (σ : ℤ) (hσ : σ=1 ∨ σ= -1) (z : ℂ) :
    (dDisk n f σ).eval (Complex.exp (z*Complex.I*(σ:ℂ))) =
      (Complex.exp (z*Complex.I*(σ:ℂ)))^n*dComplex n f z := by
  unfold dDisk dComplex
  rw [Polynomial.eval_finset_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkb := (h_freqs_mem n k).mp hk
  have hnon : 0≤(n:ℤ)+σ*k := by rcases hσ with rfl|rfl <;> omega
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,← Complex.exp_nat_mul]
  rw [mul_left_comm (Complex.exp ((n:ℂ)*(z*Complex.I*(σ:ℂ)))) (fourierCoeff f k),← Complex.exp_add]
  congr 2
  have hcast : (((n:ℤ)+σ*k).toNat:ℂ)=(n:ℂ)+(σ:ℂ)*(k:ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg hnon
  rw [hcast]
  rcases hσ with rfl|rfl <;> push_cast <;> ring

theorem d_disk_unit_bound (n : ℕ) (f : HFun) (hf : f∈hTrig n) (σ : ℤ)
    (hσ : σ=1 ∨ σ= -1) (w : ℂ) (hw : ‖w‖=1) : ‖(dDisk n f σ).eval w‖≤‖f‖ := by
  let t:ℝ := (σ:ℝ)*w.arg
  have hwexp : Complex.exp ((t:ℂ)*Complex.I*(σ:ℂ))=w := by
    have he : (t:ℂ)*Complex.I*(σ:ℂ)=(w.arg:ℂ)*Complex.I := by
      dsimp[t]
      push_cast
      rcases hσ with rfl|rfl <;> push_cast <;> ring
    rw [he]
    simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
  rw [← hwexp,d_disk_identity n f σ hσ,d_complex_real n f hf,norm_mul,norm_pow,hwexp,hw,one_pow,one_mul]
  exact f.norm_coe_le_norm _

theorem d_disk_norm (n : ℕ) (f : HFun) (hf : f∈hTrig n) (σ : ℤ) (hσ : σ=1 ∨ σ= -1)
    (w : ℂ) (hw : ‖w‖≤1) : ‖(dDisk n f σ).eval w‖≤‖f‖ := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U:=ball (0:ℂ) 1) isBounded_ball (dDisk n f σ).differentiable.diffContOnCl
  · intro v hv
    rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at hv
    exact d_disk_unit_bound n f hf σ hσ v hv
  · rw [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right]
    exact hw

theorem d_complex_growth (n : ℕ) (f : HFun) (hf : f∈hTrig n) (z : ℂ) :
    ‖dComplex n f z‖≤‖f‖*Real.exp ((n:ℝ)*abs z.im) := by
  let σ : ℤ := if 0≤z.im then 1 else -1
  have hσ : σ=1 ∨ σ= -1 := by dsimp[σ];split_ifs <;> simp
  let w := Complex.exp (z*Complex.I*(σ:ℂ))
  have hw : ‖w‖=Real.exp (-abs z.im) := by
    dsimp[w,σ]
    rw [Complex.norm_exp]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have hwle : ‖w‖≤1 := by rw [hw,← Real.exp_zero,Real.exp_le_exp]; linarith [abs_nonneg z.im]
  have hb := d_disk_norm n f hf σ hσ w hwle
  change ‖(dDisk n f σ).eval (Complex.exp (z*Complex.I*(σ:ℂ)))‖≤‖f‖ at hb
  rw [d_disk_identity n f σ hσ,norm_mul,norm_pow] at hb
  change ‖w‖^n*‖dComplex n f z‖≤‖f‖ at hb
  rw [hw,← Real.exp_nat_mul,mul_neg,Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)] at hb
  exact hb

theorem d_complex_iterated_diff (n r : ℕ) (f : HFun) :
    Differentiable ℂ (iteratedDeriv r (dComplex n f)) := by
  induction r with
  | zero => simpa using d_complex_diff n f
  | succ r ih =>
    rw [iteratedDeriv_succ]
    exact differentiableOn_univ.mp (ih.differentiableOn.deriv isOpen_univ)

theorem d_real_complex_deriv (n r : ℕ) (f : HFun) (t : ℝ) :
    iteratedDeriv r (fun x:ℝ=>dComplex n f (x:ℂ)) t = iteratedDeriv r (dComplex n f) (t:ℂ) := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,funext ih]
    have hd := (d_complex_iterated_diff n r f (t:ℂ)).hasDerivAt
    exact hd.comp_ofReal.deriv

theorem d_trig_smooth (n r : ℕ) (f : HFun) (hf : f∈hTrig n) :
    ContDiff ℝ r (fun t:ℝ=>f (t:HCircle)) := by
  rw [show (fun t:ℝ=>f (t:HCircle))=fun t:ℝ=>dComplex n f (t:ℂ) from funext fun t=>(d_complex_real n f hf t).symm]
  apply contDiff_nat_iff_iteratedDeriv.mpr
  constructor
  · intro m _
    rw [funext (d_real_complex_deriv n m f)]
    exact (d_complex_iterated_diff n m f).continuous.comp Complex.continuous_ofReal
  · intro m _
    rw [funext (d_real_complex_deriv n m f)]
    intro x
    exact ((d_complex_iterated_diff n m f (x:ℂ)).hasDerivAt.comp_ofReal).differentiableAt

theorem d_deriv_bound (n r : ℕ) (hn : 0<n) (f : HFun) (hf : f∈hTrig n) (t : ℝ) :
    ‖iteratedDeriv r (fun x:ℝ=>f (x:HCircle)) t‖≤Real.exp 1*(r.factorial:ℝ)*(n:ℝ)^r*‖f‖ := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hC : ∀ w∈sphere (t:ℂ) (1/(n:ℝ)), ‖dComplex n f w‖≤‖f‖*Real.exp 1 := by
    intro w hw
    have him : abs w.im≤1/(n:ℝ) := by
      have h := Complex.abs_im_le_norm (w-(t:ℂ))
      rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at h
      rw [mem_sphere,dist_eq_norm] at hw
      exact h.trans_eq hw
    have hmul : (n:ℝ)*abs w.im≤1 := by calc
      _ ≤ (n:ℝ)*(1/(n:ℝ)) := mul_le_mul_of_nonneg_left him hnR.le
      _ = _ := by field_simp
    exact (d_complex_growth n f hf w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (norm_nonneg _))
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le r (show 0<1/(n:ℝ) by positivity) (d_complex_diff n f).diffContOnCl hC
  rw [show (fun x:ℝ=>f (x:HCircle))=fun x:ℝ=>dComplex n f (x:ℂ) from funext fun x=>(d_complex_real n f hf x).symm,d_real_complex_deriv]
  exact hd.trans_eq (by rw [div_pow,one_pow,div_div_eq_mul_div,div_one];ring)

/-- Math Workspace anchor: h-0e1fe4c9d460d40e
任意次数至多 n≥1 的真实三角多项式，任意 r≥1，r 阶导数一致范数≤ e·r!·n^r·‖P‖∞；实际全纯延拓条带增长 ≤ exp(n|Im z|)‖P‖∞。 -/
theorem d_deriv_sup_bound (n r : ℕ) (hn : 0<n) (f : HFun) (hf : f∈hTrig n) :
    hDerivativeNorm r f ≤ Real.exp 1*(r.factorial:ℝ)*(n:ℝ)^r*‖f‖ := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨t,rfl⟩
  exact d_deriv_bound n r hn f hf t

/-- Math Workspace anchor: h-5ae5954c60a1c85d
同一真实 n 次三角多项式 P 的 r 阶连续模量≤ min(2^r,e·r!·(nt)^r)·‖P‖∞。 -/
theorem d_modulus_trig (n r : ℕ) (hn : 0<n) (f : HFun) (hf : f∈hTrig n) (t : ℝ) (ht : 0≤t) :
    hModulus r f t≤min ((2:ℝ)^r) (Real.exp 1*(r.factorial:ℝ)*((n:ℝ)*t)^r)*‖f‖ := by
  rw [min_mul_of_nonneg _ _ (norm_nonneg _)]
  apply le_min
  · apply csSup_le (show (hModValues r f t).Nonempty from ⟨_,⟨0,by simpa using ht,rfl⟩⟩)
    rintro _ ⟨u,_,rfl⟩
    exact h_delta_norm_uniform r u f
  · have h := h_delta_derivative_bound r f (d_trig_smooth n r f hf) _ (d_deriv_bound n r hn f hf) t ht
    exact h.trans_eq (by rw [mul_pow];ring)

theorem d_finite_trig (n : ℕ) : FiniteDimensional ℂ (hTrig n) := by
  unfold hTrig
  exact FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image _)

theorem d_error_nonneg (n : ℕ) (f : HFun) : 0≤hBestError n f := by
  apply le_csInf (show (hErrorSet n f).Nonempty from ⟨_,⟨0,(hTrig n).zero_mem,rfl⟩⟩)
  rintro _ ⟨p,_,rfl⟩
  exact norm_nonneg _

/-- Math Workspace anchor: h-85882951fd9e3bb7
真实有限维三角多项式空间内最佳一致逼近存在且误差随 n 非增。 -/
theorem d_best_trig (n : ℕ) (f : HFun) :
    ∃ p:HFun,p∈hTrig n ∧ ‖f-p‖=hBestError n f := by
  let Y:=hTrig n
  haveI : FiniteDimensional ℂ Y := d_finite_trig n
  let B:=closedBall (0:Y) (2*‖f‖)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hz : (0:Y)∈B := by simp [B]
  let err (p:Y):ℝ:=‖f-(p:HFun)‖
  have hc : Continuous err := (continuous_const.sub continuous_subtype_val).norm
  obtain ⟨p,hp,hmin⟩ := hB.exists_isMinOn ⟨0,hz⟩ hc.continuousOn
  have hnorm : err p≤‖f‖ := by simpa [err] using hmin hz
  have hall : ∀ q:Y,err p≤err q := by
    intro q
    by_cases hq : q∈B
    · exact hmin hq
    · have hh : 2*‖f‖<‖(q:HFun)‖ := by simpa [B,Submodule.coe_norm] using hq
      have ht : ‖(q:HFun)‖≤‖f‖+err q := by calc
        _ = ‖f-(f-(q:HFun))‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
      linarith
  refine ⟨p,p.property,le_antisymm ?_ (h_error_le n f _ p.property)⟩
  apply le_csInf (show (hErrorSet n f).Nonempty from ⟨_,⟨0,(hTrig n).zero_mem,rfl⟩⟩)
  rintro _ ⟨q,hq,rfl⟩
  exact hall ⟨q,hq⟩

def dBest (n : ℕ) (f : HFun) : HFun := Classical.choose (d_best_trig n f)

theorem d_best_mem (n : ℕ) (f : HFun) : dBest n f∈hTrig n :=
  (Classical.choose_spec (d_best_trig n f)).1

theorem d_best_norm (n : ℕ) (f : HFun) : ‖f-dBest n f‖=hBestError n f :=
  (Classical.choose_spec (d_best_trig n f)).2

theorem d_error_mono (f : HFun) {m n : ℕ} (hmn : m≤n) : hBestError n f≤hBestError m f := by
  rw [← d_best_norm m f]
  exact h_error_le n f _ (h_trig_mono hmn (d_best_mem m f))

theorem d_zero_degree_const (f : HFun) (hf : f∈hTrig 0) : ∃ c:ℂ,f=c • (1:HFun) := by
  refine ⟨fourierCoeff f 0,?_⟩
  have hh := d_trig_sum 0 f hf
  have h : hFreqs 0={0} := by decide
  rw [h,Finset.sum_singleton,show hFourier 0=1 by ext x; simp] at hh
  exact hh

theorem d_delta_const (r : ℕ) (hr : 0<r) (h : ℝ) (c : ℂ) :
    hDelta r h (c • (1:HFun))=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [h_delta_step]
  have he : hShift (h:HCircle) (c • (1:HFun))=c • (1:HFun) := by ext x; simp [h_shift_eval]
  rw [he,sub_self]
  exact map_zero _

def dLayer (f : HFun) (j : ℕ) : HFun := dBest (2^(j+1)) f-dBest (2^j) f

theorem d_layer_mem (f : HFun) (j : ℕ) : dLayer f j∈hTrig (2^(j+1)) := by
  exact (hTrig _).sub_mem (d_best_mem _ f) (h_trig_mono (by rw [pow_succ];omega) (d_best_mem _ f))

theorem d_layer_bound (f : HFun) (j : ℕ) : ‖dLayer f j‖≤2*hBestError (2^j) f := by
  have htri : dLayer f j=(f-dBest (2^j) f)-(f-dBest (2^(j+1)) f) := by unfold dLayer; abel
  rw [htri]
  have h := norm_sub_le (f-dBest (2^j) f) (f-dBest (2^(j+1)) f)
  rw [d_best_norm,d_best_norm] at h
  exact h.trans (by linarith [d_error_mono f (show 2^j≤2^(j+1) by rw [pow_succ];omega)])

theorem d_layer_sum (f : HFun) (J : ℕ) : ∑ j ∈ Finset.range J,dLayer f j=dBest (2^J) f-dBest 1 f := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ,ih,dLayer];abel

theorem d_decompose (f : HFun) (J : ℕ) :
    f=dBest 0 f+(dBest 1 f-dBest 0 f)+(∑ j ∈ Finset.range J,dLayer f j)+(f-dBest (2^J) f) := by
  rw [d_layer_sum];abel

theorem d_initial_bound (f : HFun) : ‖dBest 1 f-dBest 0 f‖≤2*hBestError 0 f := by
  have htri : dBest 1 f-dBest 0 f=(f-dBest 0 f)-(f-dBest 1 f) := by abel
  rw [htri]
  have h := norm_sub_le (f-dBest 0 f) (f-dBest 1 f)
  rw [d_best_norm,d_best_norm] at h
  exact h.trans (by linarith [d_error_mono f (show 0≤1 by decide)])

def dInvC (r : ℕ) : ℝ := max (2^r) (2*Real.exp 1*(r.factorial:ℝ))

theorem d_delta_add (r : ℕ) (h : ℝ) (f g : HFun) :
    hDelta r h (f+g)=hDelta r h f+hDelta r h g := map_add _ _ _

theorem d_delta_sum (r : ℕ) (h : ℝ) (J : ℕ) (f : ℕ→HFun) :
    hDelta r h (∑ j ∈ Finset.range J,f j)=∑ j ∈ Finset.range J,hDelta r h (f j) :=
  map_sum _ _ _

/-- Math Workspace anchor: h-279375aab859181d
对任意 r≥1、J≥1、连续周期函数，存在仅依赖 r 的正 C_r，给出原文真实高阶模量的有限二进逆和式。 -/
theorem d_inverse (r : ℕ) (hr : 0<r) (f : HFun) (J : ℕ) :
    hModulus r f ((2:ℝ)^J)⁻¹ ≤
      dInvC r*(hBestError (2^J) f+((2:ℝ)^J)⁻¹^r*
        (hBestError 0 f+∑ j ∈ Finset.range J, (2:ℝ)^((j+1)*r)*hBestError (2^j) f)) := by
  let t:ℝ:=((2:ℝ)^J)⁻¹
  have ht : 0<t := by unfold t; positivity
  let C:=dInvC r
  let A:=Real.exp 1*(r.factorial:ℝ)
  have hC1 : (2:ℝ)^r≤C := le_max_left _ _
  have hC2 : 2*A≤C := by dsimp[C,dInvC,A]; convert le_max_right ((2:ℝ)^r) (2*Real.exp 1*(r.factorial:ℝ)) using 1;ring
  have hA : 0≤A := by unfold A; positivity
  have hbase : ‖dBest 1 f-dBest 0 f‖≤2*hBestError 0 f := d_initial_bound f
  have hmem : dBest 1 f-dBest 0 f∈hTrig 1 :=
    (hTrig 1).sub_mem (d_best_mem _ f) (h_trig_mono (by decide : 0≤1) (d_best_mem _ f))
  apply csSup_le (show (hModValues r f t).Nonempty from ⟨_,⟨0,by simpa using ht.le,rfl⟩⟩)
  rintro _ ⟨h,hh,rfl⟩
  change ‖hDelta r h f‖≤_
  obtain ⟨c,hc⟩ := d_zero_degree_const _ (d_best_mem 0 f)
  nth_rw 1 [d_decompose f J]
  have hz : hDelta r h (dBest 0 f)=0 := by rw [hc,d_delta_const r hr h c]
  rw [d_delta_add,d_delta_add,d_delta_add,hz,zero_add,d_delta_sum]
  have hb (g : HFun) (n : ℕ) (hn : 0<n) (hg : g∈hTrig n) :
      ‖hDelta r h g‖≤A*((n:ℝ)*t)^r*‖g‖ := by
    refine (h_mod_bound r g hh).trans ((d_modulus_trig n r hn g hg t ht.le).trans ?_)
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
  have hfirst : ‖hDelta r h (dBest 1 f-dBest 0 f)‖≤C*t^r*hBestError 0 f := by
    have h0 := hb _ 1 (by decide) hmem
    push_cast at h0
    rw [one_mul] at h0
    calc
      _ ≤ A*t^r*(2*hBestError 0 f) := h0.trans (mul_le_mul_of_nonneg_left hbase (by positivity))
      _ = (2*A)*t^r*hBestError 0 f := by ring
      _ ≤ _ := by gcongr;exact d_error_nonneg _ _
  have hterm (j : ℕ) : ‖hDelta r h (dLayer f j)‖≤ C*t^r*((2:ℝ)^((j+1)*r)*hBestError (2^j) f) := by
    have hj : 0<(2:ℕ)^(j+1) := by positivity
    have h0 := hb _ _ hj (d_layer_mem f j)
    push_cast at h0
    calc
      _ ≤ A*((2:ℝ)^(j+1)*t)^r*(2*hBestError (2^j) f) := h0.trans (mul_le_mul_of_nonneg_left (d_layer_bound f j) (by positivity))
      _ = (2*A)*t^r*((2:ℝ)^((j+1)*r)*hBestError (2^j) f) := by rw [mul_pow,pow_mul];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (by positivity)) (mul_nonneg (by positivity) (d_error_nonneg _ _))
  have htail : ‖hDelta r h (f-dBest (2^J) f)‖≤C*hBestError (2^J) f := by
    have h := h_delta_norm_uniform r h (f-dBest (2^J) f)
    rw [d_best_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC1 (d_error_nonneg _ _))
  have hsum := (norm_sum_le (Finset.range J) (fun j=>hDelta r h (dLayer f j))).trans
    (Finset.sum_le_sum (fun j _=>hterm j))
  have hadd := norm_add_le (hDelta r h (dBest 1 f-dBest 0 f)+∑ j ∈ Finset.range J,hDelta r h (dLayer f j))
    (hDelta r h (f-dBest (2^J) f))
  have hadd' := norm_add_le (hDelta r h (dBest 1 f-dBest 0 f)) (∑ j ∈ Finset.range J,hDelta r h (dLayer f j))
  rw [← Finset.mul_sum] at hsum
  have he : norm (hDelta r h (dBest 1 f-dBest 0 f)+∑ j ∈ Finset.range J,hDelta r h (dLayer f j)+(hDelta r h (f-dBest (2^J) f)))≤
    C*t^r*hBestError 0 f+C*t^r*(∑ j ∈ Finset.range J,(2:ℝ)^((j+1)*r)*hBestError (2^j) f)+C*hBestError (2^J) f := by linarith
  exact he.trans_eq (by change _=C*(hBestError (2^J) f+t^r*(hBestError 0 f+_));ring)

theorem d_error_le_norm (n : ℕ) (f : HFun) : hBestError n f≤‖f‖ := by
  simpa using h_error_le n f 0 (hTrig n).zero_mem

theorem d_rpow_two (j : ℕ) (α : ℝ) : ((2:ℝ)^j)^α=((2:ℝ)^α)^j := by
  rw [← Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ)),mul_comm,Real.rpow_mul (by norm_num : 0≤(2:ℝ)),Real.rpow_natCast]

theorem d_error_uniform_rate (f : HFun) (α : ℝ) (hα : 0≤α)
    (h : Asymptotics.IsBigO atTop (fun n:ℕ=>hBestError n f) (fun n:ℕ=>(n:ℝ)^(-α))) :
    ∃ A≥0,∀ n:ℕ,0<n→hBestError n f≤A*(n:ℝ)^(-α) := by
  obtain ⟨A,hA⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hA
  let B:=max 0 A+‖f‖*((N:ℝ)+1)^α
  refine ⟨B,by dsimp[B];positivity,fun n hn=>?_⟩
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hb : 0≤(n:ℝ)^(-α) := Real.rpow_nonneg hnR.le _
  by_cases h' : N≤n
  · have he := hN n h'
    rw [Real.norm_of_nonneg (d_error_nonneg _ _),Real.norm_of_nonneg hb] at he
    exact he.trans (mul_le_mul_of_nonneg_right (by dsimp[B]; nlinarith [le_max_right (0:ℝ) A,show 0≤‖f‖*((N:ℝ)+1)^α by positivity]) hb)
  · have hle : (n:ℝ)^α≤((N:ℝ)+1)^α := by
      apply Real.rpow_le_rpow hnR.le _ hα
      exact_mod_cast (show n≤N+1 by omega)
    have hpow : ‖f‖≤B*(n:ℝ)^(-α) := by
      rw [Real.rpow_neg hnR.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hnR _)]
      exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans (by dsimp[B]; linarith [le_max_left (0:ℝ) A])
    exact (d_error_le_norm n f).trans hpow

theorem d_weighted_term (f : HFun) (α A : ℝ)
    (hE : ∀ n:ℕ,0<n→hBestError n f≤A*(n:ℝ)^(-α)) (r j : ℕ) :
    (2:ℝ)^((j+1)*r)*hBestError (2^j) f ≤ A*2^r*(((2:ℝ)^((r:ℝ)-α))^j) := by
  have h := hE (2^j) (by positivity)
  push_cast at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [d_rpow_two j (-α),pow_mul,pow_succ]
  have he : (2:ℝ)^((r:ℝ)-α)=(2:ℝ)^r*(2:ℝ)^(-α) := by rw [sub_eq_add_neg,Real.rpow_add (by norm_num),Real.rpow_natCast]
  rw [he,mul_pow]
  ring

theorem d_weighted_sum (f : HFun) (α A : ℝ)
    (hE : ∀ n:ℕ,0<n→hBestError n f≤A*(n:ℝ)^(-α)) (r J : ℕ) :
    ∑ j ∈ Finset.range J,(2:ℝ)^((j+1)*r)*hBestError (2^j) f ≤
      A*2^r*∑ j ∈ Finset.range J,((2:ℝ)^((r:ℝ)-α))^j := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _=>d_weighted_term f α A hE r j)

theorem d_geometric_large (q : ℝ) (hq : 1<q) (J : ℕ) :
    ∑ j ∈ Finset.range J,q^j ≤ q^J/(q-1) := by
  rw [geom_sum_eq (ne_of_gt hq)]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem d_geometric_small (q : ℝ) (hq : 0≤q) (hq' : q<1) (J : ℕ) :
    ∑ j ∈ Finset.range J,q^j ≤ 1/(1-q) := by
  have h := geom_sum_mul q J
  apply (le_div_iff₀ (by linarith : 0<1-q)).mpr
  linarith [pow_nonneg hq J]

theorem d_dyadic_subcrit (f : HFun) (r : ℕ) (hr : 0<r) (α A : ℝ) (hαr : α<r) (hA : 0≤A)
    (hE : ∀ n:ℕ,0<n→hBestError n f≤A*(n:ℝ)^(-α)) :
    ∃ B≥0,∀ J:ℕ,hModulus r f ((2:ℝ)^J)⁻¹ ≤B*((2:ℝ)^J)^(-α) := by
  let q:ℝ:=(2:ℝ)^((r:ℝ)-α)
  have hq : 1<q := by dsimp[q]; exact Real.one_lt_rpow (by norm_num) (by linarith)
  let C:=dInvC r
  let B:=C*(A+hBestError 0 f+A*2^r/(q-1))
  have hC : 0≤C := (by positivity : 0≤(2:ℝ)^r).trans (le_max_left _ _)
  have hq0 : 0<q-1 := by linarith
  have h00 := d_error_nonneg 0 f
  refine ⟨B,by unfold B; exact mul_nonneg hC (by positivity),fun J=>?_⟩
  let x:ℝ:=(2:ℝ)^J
  have hx : 1≤x := one_le_pow₀ (by norm_num : 1≤(2:ℝ))
  have hx0 : 0<x := by linarith
  have hEJ : hBestError (2^J) f≤A*x^(-α) := by simpa [x] using hE (2^J) (by positivity)
  have hsum := (d_weighted_sum f α A hE r J).trans (mul_le_mul_of_nonneg_left (d_geometric_large q hq J) (by positivity : 0≤A*2^r))
  have hp : x⁻¹^r * q^J=x^(-α) := by
    dsimp [q]
    rw [← d_rpow_two,inv_pow,← Real.rpow_natCast,← Real.rpow_neg hx0.le]
    change x^(-(r:ℝ))*x^((r:ℝ)-α)=_
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hpp : x⁻¹^r≤x^(-α) := by
    rw [inv_pow,← Real.rpow_natCast,← Real.rpow_neg hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h0 := d_error_nonneg 0 f
  have h1 := mul_le_mul_of_nonneg_right hpp h0
  have h2 := mul_le_mul_of_nonneg_left hsum (pow_nonneg (inv_nonneg.mpr hx0.le) r)
  calc
    _ ≤ C*(hBestError (2^J) f+x⁻¹^r*(hBestError 0 f+∑ j ∈ Finset.range J,(2:ℝ)^((j+1)*r)*hBestError (2^j) f)) := d_inverse r hr f J
    _ ≤ C*(A*x^(-α)+(x^(-α)*hBestError 0 f+x⁻¹^r*(A*2^r*(q^J/(q-1))))) := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [mul_add]
      exact add_le_add hEJ (add_le_add h1 h2)
    _ = _ := by
      change _=B*x^(-α)
      dsimp[B]
      rw [show x⁻¹^r*(A*2^r*(q^J/(q-1)))=(A*2^r/(q-1))*(x⁻¹^r*q^J) by ring,hp]
      ring

theorem d_dyadic_choose (t : ℝ) (ht : 0<t) (ht1 : t≤1) :
    ∃ J:ℕ,t≤((2:ℝ)^J)⁻¹ ∧ ((2:ℝ)^J)⁻¹<2*t := by
  obtain ⟨J,hlo,hhi⟩ := exists_nat_pow_near ((le_div_iff₀ ht).mpr (by simpa using ht1)) (by norm_num : 1<(2:ℝ))
  refine ⟨J,?_,?_⟩
  · rw [← one_div]
    exact (le_div_iff₀ (by positivity : 0<(2:ℝ)^J)).mpr (by linarith [(le_div_iff₀ ht).mp hlo])
  · rw [← one_div,pow_succ] at *
    exact (div_lt_iff₀ (by positivity : 0<(2:ℝ)^J)).mpr (by linarith [(div_lt_iff₀ ht).mp hhi])

theorem d_modulus_from_dyadic (f : HFun) (r : ℕ) (α B : ℝ) (hα : 0<α) (hB : 0≤B)
    (h : ∀ J:ℕ,hModulus r f ((2:ℝ)^J)⁻¹≤B*((2:ℝ)^J)^(-α)) :
    ∀ t:ℝ,0<t→t≤1→hModulus r f t≤B*(2:ℝ)^α*t^α := by
  intro t ht ht1
  obtain ⟨J,hlo,hhi⟩ := d_dyadic_choose t ht ht1
  have hb := (h_mod_mono r f ht.le hlo).trans (h J)
  rw [Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity)] at hb
  have hle : (((2:ℝ)^J)⁻¹)^α≤(2*t)^α := Real.rpow_le_rpow (by positivity) hhi.le hα.le
  exact hb.trans (by rw [Real.mul_rpow (by norm_num) ht.le] at hle; nlinarith [mul_le_mul_of_nonneg_left hle hB])

/-- Math Workspace anchor: h-bfbbf07b5d536bbf
固定 0<α<r，真正 E_n=O(n^{−α}) 当且仅当 ω_r(f,t)=O(t^α)（t 从正方向趋零）。 -/
theorem d_subcritical_rate (f : HFun) (r : ℕ) (hr : 0<r) (α : ℝ) (hα : 0<α) (hαr : α<r) :
    Asymptotics.IsBigO atTop (fun n:ℕ=>hBestError n f) (fun n:ℕ=>(n:ℝ)^(-α)) ↔
    Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (hModulus r f) (fun t:ℝ=>t^α) := by
  constructor
  · intro h
    obtain ⟨A,hA,hE⟩ := d_error_uniform_rate f α hα.le h
    obtain ⟨B,hB,h⟩ := d_dyadic_subcrit f r hr α A hαr hA hE
    have he := d_modulus_from_dyadic f r α B hα hB h
    refine Asymptotics.isBigO_iff.mpr ⟨B*(2:ℝ)^α,?_⟩
    have hnear : ∀ᶠ t:ℝ in 𝓝[>] 0,t≤1 := (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h=>h.le
    filter_upwards [hnear,self_mem_nhdsWithin] with t ht1 ht
    have ht0 : 0<t := ht
    rw [Real.norm_of_nonneg (h_mod_nonneg r f ht0.le),Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    exact he t ht0 ht1
  · intro h
    obtain ⟨A,hA⟩ := Asymptotics.isBigO_iff.mp h
    obtain ⟨C,hC,hj⟩ := h_jackson_direct r hr
    have hlim : Tendsto (fun n:ℕ=>(1:ℝ)/(n:ℝ)) atTop (𝓝[>] (0:ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa [one_div] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
        exact show 0<(1:ℝ)/(n:ℝ) by positivity
    have he := hlim.eventually hA
    refine Asymptotics.isBigO_iff.mpr ⟨C*A,?_⟩
    filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n h'n hn
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (h_mod_nonneg r f (by positivity)),Real.norm_of_nonneg (by positivity : 0≤((1:ℝ)/(n:ℝ))^α)] at h'n
    rw [Real.norm_of_nonneg (d_error_nonneg n f),Real.norm_of_nonneg (Real.rpow_nonneg hnR.le _)]
    have hh := (hj f n hn).trans (mul_le_mul_of_nonneg_left h'n hC.le)
    rw [one_div,Real.inv_rpow hnR.le,← Real.rpow_neg hnR.le] at hh
    exact hh.trans_eq (by ring)

/-- Math Workspace anchor: h-580e228cfc918bb4
临界 E_n=O(n^{−r}) 时，有限二进加权和≤ A·2^r·J，ω_r(f,2^{-J})≤B·2^{−Jr}(1+J)，并推广为 O(t^r(1+log(1/t)))。 -/
theorem d_dyadic_critical (f : HFun) (r : ℕ) (hr : 0<r) (A : ℝ) (hA : 0≤A)
    (hE : ∀ n:ℕ,0<n→hBestError n f≤A*(n:ℝ)^(-(r:ℝ))) :
    ∃ B≥0,∀ J:ℕ,hModulus r f ((2:ℝ)^J)⁻¹≤B*(((2:ℝ)^J)⁻¹)^r*(1+(J:ℝ)) := by
  let C:=dInvC r
  have hC : 0≤C := (by positivity : 0≤(2:ℝ)^r).trans (le_max_left _ _)
  let B:=C*(A+hBestError 0 f+A*2^r)
  refine ⟨B,by dsimp[B];have h:=d_error_nonneg 0 f;positivity,fun J=>?_⟩
  let x:ℝ:=(2:ℝ)^J
  have hx : 0<x := by dsimp[x];positivity
  have hEJ := hE (2^J) (by positivity)
  push_cast at hEJ
  change hBestError (2^J) f≤A*x^(-(r:ℝ)) at hEJ
  rw [Real.rpow_neg hx.le,Real.rpow_natCast,← inv_pow] at hEJ
  have hsum := d_weighted_sum f (r:ℝ) A hE r J
  rw [sub_self,Real.rpow_zero] at hsum
  simp at hsum
  have h0 := d_inverse r hr f J
  change hModulus r f x⁻¹≤C*(hBestError (2^J) f+x⁻¹^r*(hBestError 0 f+∑ j ∈ Finset.range J,(2:ℝ)^((j+1)*r)*hBestError (2^j) f)) at h0
  calc
    _ ≤ C*(hBestError (2^J) f+x⁻¹^r*(hBestError 0 f+∑ j ∈ Finset.range J,(2:ℝ)^((j+1)*r)*hBestError (2^j) f)) := h0
    _ ≤ C*(A*x⁻¹^r+x⁻¹^r*(hBestError 0 f+A*2^r*(J:ℝ))) := mul_le_mul_of_nonneg_left (add_le_add hEJ (mul_le_mul_of_nonneg_left (add_le_add_right hsum _) (by positivity))) hC
    _ = C*x⁻¹^r*(A+hBestError 0 f+A*2^r*(J:ℝ)) := by ring
    _ ≤ _ := by
      change _≤B*x⁻¹^r*(1+(J:ℝ))
      dsimp[B]
      rw [show C*(A+hBestError 0 f+A*2^r)*x⁻¹^r*(1+(J:ℝ))=C*x⁻¹^r*((A+hBestError 0 f+A*2^r)*(1+(J:ℝ))) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [d_error_nonneg 0 f,mul_nonneg (d_error_nonneg 0 f) (Nat.cast_nonneg J),mul_nonneg hA (Nat.cast_nonneg J),show 0≤A*2^r by positivity]

/-- Math Workspace anchor: h-e4cee6439c94fe5d
临界指数 α=r 时，E_n=O(n^{−r}) 推出真实 ω_r(f,t)=O(t^r(1+log(1/t)))；不声称对数因子必需，也不声称可以无条件去掉。 -/
theorem d_critical_rate (f : HFun) (r : ℕ) (hr : 0<r)
    (h : Asymptotics.IsBigO atTop (fun n:ℕ=>hBestError n f) (fun n:ℕ=>(n:ℝ)^(-(r:ℝ)))) :
    Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (hModulus r f) (fun t:ℝ=>t^r*(1+Real.log (1/t))) := by
  obtain ⟨A,hA,hE⟩ := d_error_uniform_rate f (r:ℝ) (by positivity) h
  obtain ⟨B,hB,hD⟩ := d_dyadic_critical f r hr A hA hE
  let K:=max 1 (1/Real.log 2)
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine Asymptotics.isBigO_iff.mpr ⟨B*2^r*K,?_⟩
  have hnear : ∀ᶠ t:ℝ in 𝓝[>] 0,t≤1 := (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h=>h.le
  filter_upwards [hnear,self_mem_nhdsWithin] with t ht1 ht
  have ht0 : 0<t := ht
  have hlog : 0≤Real.log (1/t) := Real.log_nonneg ((le_div_iff₀ ht0).mpr (by simpa using ht1))
  rw [Real.norm_of_nonneg (h_mod_nonneg r f ht0.le),Real.norm_of_nonneg (by positivity : 0≤t^r*(1+Real.log (1/t)))]
  obtain ⟨J,hlo,hhi⟩ := d_dyadic_choose t ht0 ht1
  have hJ : (J:ℝ)*Real.log 2≤Real.log (1/t) := by
    have he : (2:ℝ)^J≤1/t := by
      rw [← one_div] at hlo
      exact (le_div_iff₀ ht0).mpr (by simpa [mul_comm] using (le_div_iff₀ (show 0<(2:ℝ)^J by positivity)).mp hlo)
    have hb := Real.log_le_log (show 0<(2:ℝ)^J by positivity) he
    rwa [Real.log_pow] at hb
  have hK1 : 1≤K := le_max_left _ _
  have hK2 : 1/Real.log 2≤K := le_max_right _ _
  have hJK : (J:ℝ)≤K*Real.log (1/t) := by
    have h := (le_div_iff₀ hlog2).mpr hJ
    exact h.trans (by rw [div_eq_mul_inv,mul_comm,← one_div]; exact mul_le_mul_of_nonneg_right hK2 hlog)
  calc
    _ ≤ hModulus r f ((2:ℝ)^J)⁻¹ := h_mod_mono r f ht0.le hlo
    _ ≤ B*(((2:ℝ)^J)⁻¹)^r*(1+(J:ℝ)) := hD J
    _ ≤ B*(2*t)^r*(K*(1+Real.log (1/t))) := by
      have hh := pow_le_pow_left₀ (by positivity : 0≤((2:ℝ)^J)⁻¹) hhi.le r
      apply mul_le_mul (mul_le_mul_of_nonneg_left hh hB) (by linarith) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow];ring

theorem d_dyadic_supercrit (f : HFun) (r : ℕ) (hr : 0<r) (α A : ℝ) (hαr : (r:ℝ)<α) (hA : 0≤A)
    (hE : ∀ n:ℕ,0<n→hBestError n f≤A*(n:ℝ)^(-α)) :
    ∃ B≥0,∀ J:ℕ,hModulus r f ((2:ℝ)^J)⁻¹≤B*((2:ℝ)^J)^(-(r:ℝ)) := by
  let q:ℝ:=(2:ℝ)^((r:ℝ)-α)
  have hq : 0≤q := by unfold q;positivity
  have hq1 : q<1 := by unfold q;simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1<(2:ℝ)) (show (r:ℝ)-α<0 by linarith)
  let C:=dInvC r
  let B:=C*(A+hBestError 0 f+A*2^r/(1-q))
  have hC : 0≤C := (by positivity : 0≤(2:ℝ)^r).trans (le_max_left _ _)
  have hq0 : 0<1-q := by linarith
  have h00 := d_error_nonneg 0 f
  refine ⟨B,by unfold B; exact mul_nonneg hC (by positivity),fun J=>?_⟩
  let x:ℝ:=(2:ℝ)^J
  have hx : 1≤x := one_le_pow₀ (by norm_num : 1≤(2:ℝ))
  have hx0 : 0<x := by linarith
  have hEJ : hBestError (2^J) f≤A*x^(-α) := by simpa [x] using hE (2^J) (by positivity)
  have hsum := (d_weighted_sum f α A hE r J).trans (mul_le_mul_of_nonneg_left (d_geometric_small q hq hq1 J) (by positivity : 0≤A*2^r))
  have hE : hBestError (2^J) f≤A*x⁻¹^r := by
    refine hEJ.trans (mul_le_mul_of_nonneg_left ?_ hA)
    rw [inv_pow,← Real.rpow_natCast,← Real.rpow_neg hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc
    _ ≤ C*(hBestError (2^J) f+x⁻¹^r*(hBestError 0 f+∑ j ∈ Finset.range J,(2:ℝ)^((j+1)*r)*hBestError (2^j) f)) := d_inverse r hr f J
    _ ≤ C*(A*x⁻¹^r+x⁻¹^r*(hBestError 0 f+A*2^r*(1/(1-q)))) := mul_le_mul_of_nonneg_left (add_le_add hE (mul_le_mul_of_nonneg_left (add_le_add_right hsum _) (by positivity))) hC
    _ = _ := by
      change _=B*x^(-(r:ℝ))
      have he : x^(-(r:ℝ))=x⁻¹^r := by rw [Real.rpow_neg hx0.le,Real.rpow_natCast,inv_pow]
      rw [he]
      change _=C*(A+hBestError 0 f+A*2^r/(1-q))*x⁻¹^r
      ring

/-- Math Workspace anchor: h-5aef1e76fc7d7e70
若 α>r≥1 且 E_n=O(n^{−α})，逆界仅推出真实高阶模量 O(t^r)。 -/
theorem d_supercritical_rate (f : HFun) (r : ℕ) (hr : 0<r) (α : ℝ) (hαr : (r:ℝ)<α)
    (h : Asymptotics.IsBigO atTop (fun n:ℕ=>hBestError n f) (fun n:ℕ=>(n:ℝ)^(-α))) :
    Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (hModulus r f) (fun t:ℝ=>t^r) := by
  have hrR : 0<(r:ℝ) := by exact_mod_cast hr
  obtain ⟨A,hA,hE⟩ := d_error_uniform_rate f α (by linarith) h
  obtain ⟨B,hB,hD⟩ := d_dyadic_supercrit f r hr α A hαr hA hE
  have he := d_modulus_from_dyadic f r (r:ℝ) B hrR hB hD
  refine Asymptotics.isBigO_iff.mpr ⟨B*(2:ℝ)^r,?_⟩
  have hnear : ∀ᶠ t:ℝ in 𝓝[>] 0,t≤1 := (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h=>h.le
  filter_upwards [hnear,self_mem_nhdsWithin] with t ht1 ht
  have ht0 : 0<t := ht
  rw [Real.norm_of_nonneg (h_mod_nonneg r f ht0.le),Real.norm_of_nonneg (by positivity : 0≤t^r)]
  simpa only [Real.rpow_natCast] using he t ht0 ht1

def dCosPoint (x : HCircle) : JacksonInterval :=
  ⟨(hCosMode 1 x).re,by
    induction x using Quotient.inductionOn with
    | _ t => simpa [h_cos_lift] using (show -1≤Real.cos t ∧ Real.cos t≤1 from ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)⟩

theorem d_cos_point_lift (t : ℝ) : (dCosPoint (t:HCircle)).val=Real.cos t := by
  change (hCosMode 1 (t:HCircle)).re=Real.cos t
  rw [h_cos_lift,Complex.ofReal_re,Nat.cast_one,one_mul]

theorem d_cos_point_surj : Function.Surjective dCosPoint := by
  intro x
  exact ⟨((Real.arccos x.val:ℝ):HCircle),Subtype.ext (by rw [d_cos_point_lift,Real.cos_arccos x.2.1 x.2.2])⟩

theorem d_cos_point_cont : Continuous dCosPoint := by
  exact Complex.continuous_re.comp (hCosMode 1).continuous |>.subtype_mk _

def dCosLift (g : C(JacksonInterval,ℝ)) : HFun :=
  ⟨fun x=>(g (dCosPoint x):ℂ),Complex.continuous_ofReal.comp (g.continuous.comp d_cos_point_cont)⟩

theorem d_cos_lift_eval (g : C(JacksonInterval,ℝ)) (t : ℝ) :
    dCosLift g (t:HCircle)=(g ⟨Real.cos t,Real.neg_one_le_cos _,Real.cos_le_one _⟩:ℂ) := by
  change (g (dCosPoint (t:HCircle)):ℂ)=_
  congr 2
  exact Subtype.ext (d_cos_point_lift t)

theorem d_cos_lift_even (g : C(JacksonInterval,ℝ)) (t : ℝ) :
    dCosLift g ((-t:ℝ):HCircle)=dCosLift g (t:HCircle) := by
  rw [d_cos_lift_eval,d_cos_lift_eval]
  congr 2
  exact Subtype.ext (Real.cos_neg t)

theorem d_cos_lift_error (g v : C(JacksonInterval,ℝ)) :
    ‖dCosLift g-dCosLift v‖=‖g-v‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    change ‖(g (dCosPoint x):ℂ)-(v (dCosPoint x):ℂ)‖≤_
    rw [← Complex.ofReal_sub,Complex.norm_real]
    exact (g-v).norm_coe_le_norm _
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    obtain ⟨t,ht⟩ := d_cos_point_surj x
    have h := (dCosLift g-dCosLift v).norm_coe_le_norm t
    change ‖(g (dCosPoint t):ℂ)-(v (dCosPoint t):ℂ)‖≤_ at h
    rw [ht,← Complex.ofReal_sub,Complex.norm_real] at h
    exact h

theorem d_cos_mode_mem (n : ℕ) : hCosMode n∈hTrig n := by
  exact (hTrig n).smul_mem _ ((hTrig n).add_mem (h_fourier_mem n (n:ℤ) (by simp)) (h_fourier_mem n (-(n:ℤ)) (by simp)))

theorem d_cos_lift_poly (n : ℕ) (p : ℝ[X]) (hp : p.natDegree≤n) :
    dCosLift (p.toContinuousMapOn (Set.Icc (-1:ℝ) 1))∈hTrig n := by
  have he : dCosLift (p.toContinuousMapOn (Set.Icc (-1:ℝ) 1))=
      ∑ k ∈ Finset.range (n+1),(p.coeff k:ℂ) • (hCosMode 1)^k := by
    ext x
    induction x using Quotient.inductionOn with
    | _ t =>
      rw [d_cos_lift_eval]
      simp only [Polynomial.toContinuousMapOn_apply,Polynomial.toContinuousMap_apply,ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.pow_apply,h_cos_lift,Nat.cast_one,one_mul]
      rw [Polynomial.eval_eq_sum_range' (by omega : p.natDegree<n+1)]
      push_cast
      rfl
  rw [he]
  apply (hTrig n).sum_mem
  intro k hk
  exact (hTrig n).smul_mem _ (h_trig_mono (by have hh:=Finset.mem_range.mp hk;omega) (h_trig_pow _ (d_cos_mode_mem 1) k))

def dPolyOf (n : ℕ) (f : HFun) : ℝ[X] :=
    ∑ k ∈ hFreqs n,Polynomial.C (fourierCoeff f k).re*Polynomial.Chebyshev.T ℝ k

theorem d_polyof_degree (n : ℕ) (f : HFun) : (dPolyOf n f).natDegree≤n := by
  unfold dPolyOf
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.Chebyshev.natDegree_T];exact (h_freqs_mem n k).mp hk)

theorem d_polyof_eval (n : ℕ) (f : HFun) (hf : f∈hTrig n) (t : ℝ) :
    (dPolyOf n f).eval (Real.cos t)=((f (t:HCircle)).re+(f ((-t:ℝ):HCircle)).re)/2 := by
  have he (u:ℝ) : f (u:HCircle)=∑ k ∈ hFreqs n,fourierCoeff f k*Complex.exp ((k:ℂ)*(u:ℂ)*Complex.I) := by
    nth_rw 1 [d_trig_sum n f hf]
    simp only [ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,h_fourier_lift]
    apply Finset.sum_congr rfl
    intro k _
    congr 2
    ring
  rw [he t,he (-t)]
  unfold dPolyOf
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.Chebyshev.T_real_cos,Complex.re_sum]
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  have hx : (k:ℂ)*(t:ℂ)*Complex.I=((k:ℝ)*t:ℝ)*Complex.I := by push_cast;ring
  have hy : (k:ℂ)*((-t:ℝ):ℂ)*Complex.I=(-( (k:ℝ)*t ):ℝ)*Complex.I := by push_cast;ring
  rw [hx,hy,Complex.exp_mul_I,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_sin,Real.cos_neg,Real.sin_neg]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,sub_zero]
  ring

theorem d_even_real_rep (n : ℕ) (f : HFun) (hf : f∈hTrig n)
    (he : ∀ t:ℝ, f ((-t:ℝ):HCircle)=f (t:HCircle))
    (hr : ∀ t:ℝ, (f (t:HCircle)).im=0) :
    dCosLift ((dPolyOf n f).toContinuousMapOn (Set.Icc (-1:ℝ) 1))=f := by
  ext x
  induction x using Quotient.inductionOn with
  | _ t =>
    rw [d_cos_lift_eval,Polynomial.toContinuousMapOn_apply,Polynomial.toContinuousMap_apply,d_polyof_eval n f hf,he]
    have hh : ((f (t:HCircle)).re+(f (t:HCircle)).re)/2=(f (t:HCircle)).re := by ring
    rw [hh]
    exact Complex.ext (by simp) (by simp [hr])

theorem d_even_real_bound (n : ℕ) (g : C(JacksonInterval,ℝ)) (f : HFun) (hf : f∈hTrig n) :
    ‖g-(dPolyOf n f).toContinuousMapOn (Set.Icc (-1:ℝ) 1)‖≤‖dCosLift g-f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  obtain ⟨t,ht⟩ := d_cos_point_surj x
  induction t using Quotient.inductionOn with
  | _ t =>
    have hx : Real.cos t=x.val := by rw [← d_cos_point_lift,ht]
    have h₁ := (dCosLift g-f).norm_coe_le_norm ((t:ℝ):HCircle)
    have h₂ := (dCosLift g-f).norm_coe_le_norm ((-t:ℝ):HCircle)
    rw [ContinuousMap.sub_apply] at h₁ h₂
    have he : dCosLift g (t:HCircle)=(g x:ℂ) := by change (g (dCosPoint (t:HCircle)):ℂ)=_;rw [ht]
    rw [d_cos_lift_even,he] at h₂
    rw [he] at h₁
    have h₁' := (Complex.abs_re_le_norm ((g x:ℂ)-f (t:HCircle))).trans h₁
    have h₂' := (Complex.abs_re_le_norm ((g x:ℂ)-f ((-t:ℝ):HCircle))).trans h₂
    simp only [Complex.sub_re,Complex.ofReal_re] at h₁' h₂'
    rw [ContinuousMap.sub_apply,Polynomial.toContinuousMapOn_apply,Polynomial.toContinuousMap_apply,← hx,d_polyof_eval n f hf,Real.norm_eq_abs]
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp h₁').1,(abs_le.mp h₁').2,(abs_le.mp h₂').1,(abs_le.mp h₂').2])

/-- Math Workspace anchor: h-ac01263b457b8464
真实 g∈C([-1,1],ℝ) 的角变量余弦提升是偶周期连续函数，代数/三角最佳一致误差在每个 n 完全相等，0<α<r 时真实对应的幂次速率等价。 -/
theorem d_algebraic_equiv (n : ℕ) (g : C(JacksonInterval,ℝ)) :
    best_error (-1) 1 n g=hBestError n (dCosLift g) := by
  apply le_antisymm
  · rw [← d_best_norm n (dCosLift g)]
    have h := d_even_real_bound n g (dBest n (dCosLift g)) (d_best_mem _ _)
    refine (Metric.infDist_le_dist_of_mem (mem_poly_space.mpr ⟨dPolyOf n (dBest n (dCosLift g)),d_polyof_degree _ _,rfl⟩)).trans ?_
    simpa only [dist_eq_norm] using h
  · obtain ⟨p,hp,hpval,_⟩ := best_polynomial (-1) 1 n g
    rw [← hpval,← d_cos_lift_error]
    exact h_error_le n _ _ (d_cos_lift_poly n p hp)

theorem d_algebraic_rate (g : C(JacksonInterval,ℝ)) (r : ℕ) (hr : 0<r) (α : ℝ) (hα : 0<α) (hαr : α<r) :
    Asymptotics.IsBigO atTop (fun n:ℕ=>best_error (-1) 1 n g) (fun n:ℕ=>(n:ℝ)^(-α)) ↔
    Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (hModulus r (dCosLift g)) (fun t:ℝ=>t^α) := by
  simp_rw [d_algebraic_equiv]
  exact d_subcritical_rate _ r hr α hα hαr

theorem d_deriv_orders_one_two (n : ℕ) (hn : 0<n) (f : HFun) (hf : f∈hTrig n) :
    hDerivativeNorm 1 f≤Real.exp 1*(n:ℝ)*‖f‖ ∧
    hDerivativeNorm 2 f≤2*Real.exp 1*(n:ℝ)^2*‖f‖ := by
  constructor
  · simpa using d_deriv_sup_bound n 1 hn f hf
  · have h := d_deriv_sup_bound n 2 hn f hf
    norm_num [Nat.factorial] at h
    exact h.trans_eq (by ring)

def dSinMode (n : ℕ) : HFun :=
    (1/(2*Complex.I):ℂ) • (hFourier (n:ℤ)-hFourier (-(n:ℤ)))

theorem d_sin_lift (n : ℕ) (t : ℝ) : dSinMode n (t:HCircle)=(Real.sin ((n:ℝ)*t):ℂ) := by
  simp only [dSinMode,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply,h_fourier_lift]
  rw [Complex.ofReal_sin,Complex.sin]
  push_cast
  ring_nf
  rw [Complex.inv_I]
  ring

theorem d_sin_mem (n : ℕ) : dSinMode n∈hTrig n :=
  (hTrig n).smul_mem _ ((hTrig n).sub_mem (h_fourier_mem n (n:ℤ) (by simp)) (h_fourier_mem n (-(n:ℤ)) (by simp)))

theorem d_sin_norm (n : ℕ) (hn : 0<n) : ‖dSinMode n‖=1 := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (by norm_num)).mpr
    intro x
    induction x using Quotient.inductionOn with
    | _ t =>
      rw [d_sin_lift,Complex.norm_real,Real.norm_eq_abs]
      exact abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  · have he := (dSinMode n).norm_coe_le_norm (((Real.pi/2/(n:ℝ):ℝ)):HCircle)
    rw [d_sin_lift,show (n:ℝ)*(Real.pi/2/(n:ℝ))=Real.pi/2 by field_simp,Real.sin_pi_div_two,Complex.ofReal_one,norm_one] at he
    exact he

theorem d_sin_deriv_eq (n : ℕ) (t : ℝ) :
    iteratedDeriv 1 (fun x:ℝ=>dSinMode n (x:HCircle)) t=((n:ℝ)*Real.cos ((n:ℝ)*t):ℝ) := by
  rw [iteratedDeriv_one,show (fun x:ℝ=>dSinMode n (x:HCircle))=fun x:ℝ=>(Real.sin ((n:ℝ)*x):ℂ) from funext (d_sin_lift n)]
  have h := ((Real.hasDerivAt_sin ((n:ℝ)*t)).comp t ((hasDerivAt_id t).const_mul (n:ℝ))).ofReal_comp
  simpa [mul_comm] using h.deriv

theorem d_sin_second_eq (n : ℕ) (t : ℝ) :
    iteratedDeriv 2 (fun x:ℝ=>dSinMode n (x:HCircle)) t=(-((n:ℝ)^2)*Real.sin ((n:ℝ)*t):ℝ) := by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,funext (d_sin_deriv_eq n)]
  have h := (((Real.hasDerivAt_cos ((n:ℝ)*t)).comp t ((hasDerivAt_id t).const_mul (n:ℝ))).const_mul (n:ℝ)).ofReal_comp
  convert h.deriv using 1
  push_cast
  ring

/-- Math Workspace anchor: h-19804b97706637a3
真实一阶导数范数≤en‖P‖，二阶≤2en²‖P‖；P=sin(nx) 原范数1、一二阶导数范数分别精确 n 与 n²。 -/
theorem d_sin_deriv_norms (n : ℕ) (hn : 0<n) :
    hDerivativeNorm 1 (dSinMode n)=(n:ℝ) ∧
    hDerivativeNorm 2 (dSinMode n)=(n:ℝ)^2 := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have h1 (t:ℝ) : ‖iteratedDeriv 1 (fun x:ℝ=>dSinMode n (x:HCircle)) t‖≤(n:ℝ) := by
    rw [d_sin_deriv_eq,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hnR.le]
    exact mul_le_of_le_one_right hnR.le (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  have h2 (t:ℝ) : ‖iteratedDeriv 2 (fun x:ℝ=>dSinMode n (x:HCircle)) t‖≤(n:ℝ)^2 := by
    rw [d_sin_second_eq,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤(n:ℝ)^2)]
    exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
  constructor
  · unfold hDerivativeNorm
    apply le_antisymm (csSup_le (range_nonempty _) (by rintro _ ⟨t,rfl⟩;exact h1 t))
    apply le_csSup ⟨_,by rintro _ ⟨t,rfl⟩;exact h1 t⟩
    refine ⟨0,?_⟩
    dsimp only
    rw [d_sin_deriv_eq,mul_zero,Real.cos_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnR.le]
  · unfold hDerivativeNorm
    apply le_antisymm (csSup_le (range_nonempty _) (by rintro _ ⟨t,rfl⟩;exact h2 t))
    apply le_csSup ⟨_,by rintro _ ⟨t,rfl⟩;exact h2 t⟩
    refine ⟨Real.pi/2/(n:ℝ),?_⟩
    dsimp only
    rw [d_sin_second_eq,show (n:ℝ)*(Real.pi/2/(n:ℝ))=Real.pi/2 by field_simp,Real.sin_pi_div_two,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]

/-- Math Workspace anchor: h-483b68846186411d
若所有 n≥1 的 E_n≤A n^{−1/2}，则 ω_2(f,t)=O(t^{1/2})；二进加权和严格有 C′2^{3J/2} 上界。 -/
theorem d_half_rate (f : HFun) (A : ℝ) (hE : ∀ n:ℕ,0<n→hBestError n f≤A*(n:ℝ)^(-(1/2:ℝ))) :
    Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (hModulus 2 f) (fun t:ℝ=>t^(1/2:ℝ)) := by
  apply (d_subcritical_rate f 2 (by decide) (1/2) (by norm_num) (by norm_num)).mp
  refine Asymptotics.isBigO_iff.mpr ⟨A,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.norm_of_nonneg (d_error_nonneg _ _),Real.norm_of_nonneg (by positivity : 0≤(n:ℝ)^(-(1/2:ℝ)))]
  exact hE n hn

theorem d_cheb_lift (n : ℕ) :
    dCosLift ((Polynomial.Chebyshev.T ℝ (n:ℤ)).toContinuousMapOn (Set.Icc (-1:ℝ) 1))=hCosMode n := by
  ext x
  induction x using Quotient.inductionOn with
  | _ t =>
    rw [d_cos_lift_eval,h_cos_lift,Polynomial.toContinuousMapOn_apply,Polynomial.toContinuousMap_apply,Polynomial.Chebyshev.T_real_cos]
    push_cast
    rfl

/-- Math Workspace anchor: h-ae8726542a07cd9e
真实 Chebyshev T_{n+1} 在闭区间上的 n 次代数多项式最佳一致误差恰等于1。 -/
theorem d_cheb_best (n : ℕ) :
    best_error (-1) 1 n ((Polynomial.Chebyshev.T ℝ ((n+1:ℕ):ℤ)).toContinuousMapOn (Set.Icc (-1:ℝ) 1))=1 := by
  rw [d_algebraic_equiv,d_cheb_lift,h_cos_best]

def dRe (f : HFun) : HFun := ⟨fun x=>(f x).re, Complex.continuous_ofReal.comp (Complex.continuous_re.comp f.continuous)⟩

theorem d_re_delta (r : ℕ) (h : ℝ) (f : HFun) : hDelta r h (dRe f)=dRe (hDelta r h f) := by
  induction r generalizing f with
  | zero => simp [hDelta]
  | succ r ih =>
    rw [h_delta_step,show hShift (h:HCircle) (dRe f)-dRe f=dRe (hShift (h:HCircle) f-f) by ext x; simp [dRe,h_shift_eval,Complex.ofReal_sub],ih,h_delta_step]

theorem d_re_fourier_one : dRe (hFourier 1)=hCosMode 1 := by
  ext x
  induction x using Quotient.inductionOn with
  | _ t =>
    rw [h_cos_lift]
    change ((hFourier 1 (t:HCircle)).re:ℂ)=_
    rw [h_fourier_lift]
    push_cast
    rw [mul_one,show Complex.I*(t:ℂ)=(t:ℂ)*Complex.I by ring,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero,one_mul]
    exact Complex.ofReal_cos t

theorem d_re_fourier_one_norm (c : ℂ) : ‖dRe (c • hFourier 1)‖=‖c‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    change ‖((c*hFourier 1 x).re:ℂ)‖≤‖c‖
    rw [Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ ‖c*hFourier 1 x‖ := Complex.abs_re_le_norm _
      _ = _ := by rw [norm_mul,fourier_apply,Circle.norm_coe,mul_one]
  · have h := (dRe (c • hFourier 1)).norm_coe_le_norm (((-c.arg:ℝ)):HCircle)
    change ‖((c*hFourier 1 ((-c.arg:ℝ):HCircle)).re:ℂ)‖≤_ at h
    rw [h_fourier_lift] at h
    push_cast at h
    have he : c*Complex.exp (Complex.I*1*(-(c.arg:ℂ)))=(‖c‖:ℂ) := by
      calc
        _ = ((‖c‖:ℂ)*Complex.exp ((c.arg:ℂ)*Complex.I))*Complex.exp (Complex.I*1*(-(c.arg:ℂ))) := by rw [Complex.norm_mul_exp_arg_mul_I]
        _ = _ := by rw [mul_assoc,← Complex.exp_add,show (c.arg:ℂ)*Complex.I+Complex.I*1*(-(c.arg:ℂ))=0 by ring,Complex.exp_zero,mul_one]
    rw [he,Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h

theorem d_cos_delta_norm (r : ℕ) (t : ℝ) : ‖hDelta r t (hCosMode 1)‖=‖hDelta r t (hFourier 1)‖ := by
  rw [← d_re_fourier_one,d_re_delta,h_delta_fourier,d_re_fourier_one_norm,norm_smul,fourier_norm,mul_one]

theorem d_cos_modulus_eq (r : ℕ) (t : ℝ) : hModulus r (hCosMode 1) t=hModulus r (hFourier 1) t := by
  unfold hModulus hModValues
  simp_rw [d_cos_delta_norm]

/-- Math Workspace anchor: h-74b2d30b01813238
真实 cos x 的 n≥1 最佳误差为0，任意高阶差分为对应复特征值的实部，模量 t≤π 时精确 (2sin(t/2))^r 且 t→0+ 渐近等价 t^r。 -/
theorem d_cos_exact_rate (r : ℕ) :
    (∀ n:ℕ,0<n→hBestError n (hCosMode 1)=0) ∧
      Asymptotics.IsEquivalent (𝓝[>] (0:ℝ)) (hModulus r (hCosMode 1)) (fun t:ℝ=>t^r) := by
  constructor
  · intro n hn
    apply le_antisymm _ (d_error_nonneg _ _)
    simpa using h_error_le n (hCosMode 1) (hCosMode 1) (h_trig_mono hn (d_cos_mode_mem 1))
  · rw [funext (d_cos_modulus_eq r)]
    simpa using h_fourier_mod_asymptotic r 1 (by decide)

theorem d_cos_delta_eval (r : ℕ) (h : ℝ) (x : HCircle) :
    hDelta r h (hCosMode 1) x=
      (((hFourier 1 (h:HCircle)-1)^r*hFourier 1 x).re:ℂ) := by
  rw [← d_re_fourier_one,d_re_delta,h_delta_fourier]
  rfl

theorem d_cos_modulus_small (r : ℕ) (t : ℝ) (ht : 0<t) (hpi : t≤Real.pi) :
    hModulus r (hCosMode 1) t=(2*Real.sin (t/2))^r := by
  rw [d_cos_modulus_eq,h_fourier_modulus r 1 (by decide) t ht.le]
  norm_num
  simp [hpi]

theorem d_half_weighted (f : HFun) (A : ℝ) (hA : 0≤A)
    (hE : ∀ n:ℕ,0<n→hBestError n f≤A*(n:ℝ)^(-(1/2:ℝ))) (J : ℕ) :
    ∑ j ∈ Finset.range J,(2:ℝ)^((j+1)*2)*hBestError (2^j) f≤
      (4*A/((2:ℝ)^(3/2:ℝ)-1))*((2:ℝ)^J)^(3/2:ℝ) := by
  have hq : 1<(2:ℝ)^(3/2:ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have h := d_weighted_sum f (1/2) A hE 2 J
  norm_num at h
  have hb := mul_le_mul_of_nonneg_left (d_geometric_large ((2:ℝ)^(3/2:ℝ)) hq J) (by positivity : 0≤A*4)
  refine h.trans (hb.trans_eq ?_)
  rw [d_rpow_two]
  ring

end
end MathLibrary.ApproximationTheory.DyadicInverse
