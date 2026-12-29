import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.BernsteinEllipse
open Set Metric Filter Polynomial Polynomial.Chebyshev
open scoped Topology Polynomial BigOperators
noncomputable section

def eJ (w:ℂ):ℂ := (w+w⁻¹)/2
def eA (ρ:ℝ):ℝ := (ρ+ρ⁻¹)/2
def eB (ρ:ℝ):ℝ := (ρ-ρ⁻¹)/2
def eLevel (ρ:ℝ) (z:ℂ):ℝ := (z.re/eA ρ)^2+(z.im/eB ρ)^2
def eEllipse (ρ:ℝ):Set ℂ := {z|eLevel ρ z≤1}
def eBoundary (ρ:ℝ):Set ℂ := {z|eLevel ρ z=1}
def eSegment : Set ℂ := {z|z.im=0 ∧ |z.re|≤1}

theorem e_A_pos (ρ:ℝ) (hρ:0<ρ):0<eA ρ:=by unfold eA;positivity

theorem e_B_pos (ρ:ℝ) (hρ:1<ρ):0<eB ρ:=by
  unfold eB
  have hi:ρ⁻¹<1:= inv_lt_one_iff₀.mpr (Or.inr hρ)
  linarith

theorem e_axes_diff (ρ:ℝ) (hρ:ρ≠0):(eA ρ)^2-(eB ρ)^2=1:=by
  unfold eA eB
  field_simp
  ring

theorem e_A_gt_one (ρ:ℝ) (hρ:1<ρ):1<eA ρ:=by
  have h:=e_axes_diff ρ (by linarith)
  have hA:=e_A_pos ρ (by linarith)
  have hB:=e_B_pos ρ hρ
  nlinarith only [h,sq_pos_of_pos hB,hA]

theorem e_B_le_A (ρ:ℝ) (hρ:0<ρ):eB ρ≤eA ρ:=by unfold eA eB;linarith [inv_pos.mpr hρ]

theorem e_axes_strict (r ρ:ℝ) (hr:1<r) (h:r<ρ):eA r<eA ρ ∧ eB r<eB ρ:=by
  have hr0:0<r:=by linarith
  have hρ:0<ρ:=by linarith
  have hp:1<r*ρ:=by nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr (show 1<ρ by linarith))]
  have hd:0<ρ-r:=sub_pos.mpr h
  have h1:0<(ρ-r)*(r*ρ-1):=mul_pos hd (sub_pos.mpr hp)
  have h2:0<(ρ-r)*(r*ρ+1):=mul_pos hd (by positivity)
  unfold eA eB
  constructor
  · apply sub_pos.mp
    rw [show (ρ+ρ⁻¹)/2-(r+r⁻¹)/2=(ρ-r)*(r*ρ-1)/(2*r*ρ) by field_simp;ring]
    exact div_pos h1 (by positivity)
  · apply sub_pos.mp
    rw [show (ρ-ρ⁻¹)/2-(r-r⁻¹)/2=(ρ-r)*(r*ρ+1)/(2*r*ρ) by field_simp;ring]
    exact div_pos h2 (by positivity)

theorem e_J_inv (w:ℂ) : eJ w⁻¹=eJ w:=by simp [eJ,add_comm]

theorem e_J_re (w:ℂ) (hw:w≠0): (eJ w).re=eA ‖w‖*(w.re/‖w‖):=by
  have hp:norm w≠0:=norm_ne_zero_iff.mpr hw
  change ((w+w⁻¹)/(↑(2:ℝ):ℂ)).re = _
  rw [Complex.div_ofReal_re,Complex.add_re,Complex.inv_re,Complex.normSq_eq_norm_sq]
  unfold eA
  field_simp

theorem e_J_im (w:ℂ) (hw:w≠0): (eJ w).im=eB ‖w‖*(w.im/‖w‖):=by
  have hp:norm w≠0:=norm_ne_zero_iff.mpr hw
  change ((w+w⁻¹)/(↑(2:ℝ):ℂ)).im = _
  rw [Complex.div_ofReal_im,Complex.add_im,Complex.inv_im,Complex.normSq_eq_norm_sq]
  unfold eB
  field_simp
  ring

theorem e_unit_segment (w:ℂ) (hw:‖w‖=1) : eJ w∈eSegment:=by
  have hw0:w≠0:=by intro h;rw [h,norm_zero] at hw;norm_num at hw
  rw [show eJ w∈eSegment↔(eJ w).im=0 ∧ |(eJ w).re|≤1 from Iff.rfl,e_J_re w hw0,e_J_im w hw0,hw]
  norm_num [eA,eB]
  exact (Complex.abs_re_le_norm w).trans_eq hw

theorem e_J_level (w:ℂ) (hw:1<‖w‖) : eLevel ‖w‖ (eJ w)=1:=by
  have hw0:w≠0:=norm_pos_iff.mp (by linarith)
  have hA: eA ‖w‖≠0:=(e_A_pos _ (by linarith)).ne'
  have hB:eB ‖w‖≠0:=(e_B_pos _ hw).ne'
  unfold eLevel
  rw [e_J_re w hw0,e_J_im w hw0,mul_div_cancel_left₀ _ hA,mul_div_cancel_left₀ _ hB]
  have h:=Complex.sq_norm w
  rw [Complex.normSq_apply] at h
  field_simp
  nlinarith

theorem e_level_nonneg (r:ℝ) (z:ℂ) : 0≤eLevel r z:=by unfold eLevel;positivity

theorem e_level_strict (r ρ:ℝ) (hr:1<r) (h:r<ρ) (z:ℂ) (hz:z≠0):
    eLevel ρ z<eLevel r z := by
  have hrA:=e_A_pos r (by linarith)
  have hrB:=e_B_pos r hr
  have hρA:=e_A_pos ρ (by linarith)
  have hρB:=e_B_pos ρ (by linarith)
  obtain ⟨hA,hB⟩:=e_axes_strict r ρ hr h
  have hAsq:eA r^2<eA ρ^2:=by nlinarith
  have hBsq:eB r^2<eB ρ^2:=by nlinarith
  have hAineq:z.re^2/eA ρ^2≤z.re^2/eA r^2:=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hAsq.le
  have hBineq:z.im^2/eB ρ^2≤z.im^2/eB r^2:=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hBsq.le
  unfold eLevel
  simp only [div_pow]
  by_cases hx:z.re=0
  · have hy:z.im≠0:=by intro h;apply hz;exact Complex.ext (by simpa using hx) (by simpa using h)
    have hh:=div_lt_div_of_pos_left (sq_pos_of_ne_zero hy) (by positivity : 0<eB r^2) hBsq
    linarith
  · have hh:=div_lt_div_of_pos_left (sq_pos_of_ne_zero hx) (by positivity : 0<eA r^2) hAsq
    linarith

theorem e_J_nonzero (w:ℂ) (hw:1<‖w‖) : eJ w≠0:=by
  intro h
  have hh:=e_J_level w hw
  rw [h] at hh
  norm_num [eLevel] at hh

theorem e_J_inner (w:ℂ) (ρ:ℝ) (hw:1<‖w‖) (h:‖w‖<ρ) : eLevel ρ (eJ w)<1:=by
  rw [←e_J_level w hw]
  exact e_level_strict ‖w‖ ρ hw h _ (e_J_nonzero w hw)

theorem e_J_not_segment (w:ℂ) (hw:1<‖w‖) : eJ w∉eSegment:=by
  intro hz
  have he:=e_J_level w hw
  have hA:=e_A_gt_one ‖w‖ hw
  have h₁:|(eJ w).re/eA ‖w‖|<1:=by rw [abs_div,abs_of_pos (by linarith : 0<eA ‖w‖),div_lt_iff₀ (by linarith)];simpa using hz.2.trans_lt hA
  unfold eLevel at he
  rw [hz.1,zero_div,zero_pow two_ne_zero,add_zero] at he
  nlinarith [sq_abs ((eJ w).re/eA ‖w‖),abs_nonneg ((eJ w).re/eA ‖w‖)]

theorem e_J_root_equation (z w:ℂ) (hw:w≠0):eJ w=z ↔ w^2-2*z*w+1=0 := by
  unfold eJ
  constructor
  · intro h
    have hh:=congrArg (fun u:ℂ=>2*u*w) h
    field_simp at hh
    linear_combination hh
  · intro h
    apply (div_eq_iff (by norm_num : (2:ℂ)≠0)).2
    apply (mul_right_cancel₀ hw)
    rw [add_mul,inv_mul_cancel₀ hw]
    linear_combination h

theorem e_root_exists (z:ℂ) : ∃ w:ℂ, w≠0 ∧ 1≤‖w‖ ∧ eJ w=z := by
  obtain ⟨d,hd⟩:=IsAlgClosed.exists_pow_nat_eq (z^2-1) (n:=2) (by decide)
  let w:=z+d
  have hprod:w*(z-d)=1:=by unfold w;linear_combination -hd
  have hw:w≠0:=by intro h;rw [h,zero_mul] at hprod;norm_num at hprod
  have hj:eJ w=z:=(e_J_root_equation z w hw).mpr (by unfold w;linear_combination hd)
  by_cases h:1≤‖w‖
  · exact ⟨w,hw,h,hj⟩
  · refine ⟨w⁻¹,inv_ne_zero hw,?_,by rw [e_J_inv,hj]⟩
    rw [norm_inv,one_le_inv₀ (norm_pos_iff.mpr hw)]
    exact (lt_of_not_ge h).le

theorem e_root_unique (z:ℂ) (hz:z∉eSegment):
    ∃! w:ℂ, 1<‖w‖ ∧ eJ w=z := by
  obtain ⟨w,hw,hwn,hj⟩:=e_root_exists z
  have hgt:1<‖w‖:=by
    by_contra! h
    have he:‖w‖=1:=le_antisymm h hwn
    exact hz (hj ▸ e_unit_segment w he)
  refine ⟨w,⟨hgt,hj⟩,?_⟩
  rintro v ⟨hv,hvJ⟩
  have hv0:v≠0:=norm_pos_iff.mp (by linarith)
  have he₁: w^2-2*z*w+1=0:=(e_J_root_equation z w hw).mp hj
  have he₂: v^2-2*z*v+1=0:=(e_J_root_equation z v hv0).mp hvJ
  have hf:(v-w)*(v*w-1)=0:=by
    linear_combination w*he₂-v*he₁
  rcases mul_eq_zero.mp hf with h|h
  · exact sub_eq_zero.mp h
  · have hnorm:‖v‖*‖w‖=1:=by simpa [norm_mul] using congrArg norm (sub_eq_zero.mp h)
    nlinarith [mul_pos (sub_pos.mpr hv) (sub_pos.mpr hgt)]

theorem e_segment_inner (ρ:ℝ) (hρ:1<ρ) (z:ℂ) (hz:z∈eSegment):eLevel ρ z<1:=by
  have huv:|z.re/eA ρ|<1:=by
    rw [abs_div,abs_of_pos (e_A_pos ρ (by linarith)),div_lt_iff₀ (e_A_pos ρ (by linarith))]
    simpa using hz.2.trans_lt (e_A_gt_one ρ hρ)
  unfold eLevel
  rw [hz.1,zero_div,zero_pow two_ne_zero,add_zero]
  nlinarith [sq_abs (z.re/eA ρ),abs_nonneg (z.re/eA ρ)]

theorem e_annulus_image (ρ:ℝ) (hρ:1<ρ):
    eEllipse ρ=eJ '' {w:ℂ|1≤‖w‖ ∧ ‖w‖≤ρ} := by
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw,hwn,hj⟩:=e_root_exists z
    refine ⟨w,⟨hwn,?_⟩,hj⟩
    by_contra! hh
    have hr:1<‖w‖:=hρ.trans hh
    have ht:=e_level_strict ρ ‖w‖ hρ hh (eJ w) (e_J_nonzero w hr)
    rw [e_J_level w hr,hj] at ht
    exact not_lt_of_ge hz ht
  · rintro ⟨w,⟨hlo,hhi⟩,rfl⟩
    rcases eq_or_lt_of_le hlo with he|hlo'
    · exact (e_segment_inner ρ hρ _ (e_unit_segment w he.symm)).le
    · rcases lt_or_eq_of_le hhi with h|h
      · exact (e_J_inner w ρ hlo' h).le
      · change eLevel ρ (eJ w)≤1
        rw [←h,e_J_level w hlo']

theorem e_sphere_image (ρ:ℝ) (hρ:1<ρ):
    eBoundary ρ=eJ '' {w:ℂ|‖w‖=ρ} := by
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw,hwn,hj⟩:=e_root_exists z
    refine ⟨w,?_ ,hj⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · rcases eq_or_lt_of_le hwn with he|hlt
      · have hh:=e_segment_inner ρ hρ _ (e_unit_segment w he.symm)
        rw [hj,show eLevel ρ z=1 from hz] at hh;exact lt_irrefl _ hh
      · have hh:=e_J_inner w ρ hlt h
        rw [hj,show eLevel ρ z=1 from hz] at hh;exact lt_irrefl _ hh
    · have hh:=e_level_strict ρ ‖w‖ hρ h _ (e_J_nonzero w (hρ.trans h))
      rw [e_J_level w (hρ.trans h),hj,show eLevel ρ z=1 from hz] at hh
      exact lt_irrefl _ hh
  · rintro ⟨w,hw,rfl⟩
    change ‖w‖=ρ at hw
    change eLevel ρ (eJ w)=1
    rw [←hw,e_J_level w (by rwa [hw])]

theorem e_ellipse_compact (ρ:ℝ) (hρ:1<ρ):IsCompact (eEllipse ρ):=by
  rw [e_annulus_image ρ hρ]
  have he:{w:ℂ|1≤‖w‖ ∧ ‖w‖≤ρ}=Metric.closedBall 0 ρ ∩ {w:ℂ|1≤‖w‖}:=by ext w;simp [Metric.mem_closedBall,dist_zero_right,and_comm]
  rw [he]
  have hc:IsCompact (Metric.closedBall (0:ℂ) ρ ∩ {w:ℂ|1≤‖w‖}):=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  apply hc.image_of_continuousOn
  unfold eJ
  apply (continuous_id.continuousOn.add (continuousOn_inv₀.mono ?_)).div_const
  intro z hz
  have hnorm:1≤‖z‖:=hz.2
  exact norm_pos_iff.mp (by linarith)

theorem e_ellipse_nonempty (ρ:ℝ) : (eEllipse ρ).Nonempty := ⟨0,by simp [eEllipse,eLevel]⟩

theorem e_level_cont (ρ:ℝ):Continuous (eLevel ρ):=by unfold eLevel;fun_prop

theorem e_level_smul (ρ:ℝ) (t:ℝ) (z:ℂ):eLevel ρ (t•z)=t^2*eLevel ρ z:=by
  unfold eLevel
  simp [Complex.real_smul,div_eq_mul_inv]
  ring

theorem e_ellipse_interior (ρ:ℝ) : interior (eEllipse ρ)={z|eLevel ρ z<1}:=by
  apply le_antisymm
  · intro z hz
    have hz':z∈eEllipse ρ:=interior_subset hz
    have hle:eLevel ρ z≤1:=hz'
    by_contra! h
    have he:eLevel ρ z=1:=le_antisymm hle (le_of_not_gt (show ¬eLevel ρ z<1 from h))
    let g:ℝ→ℂ:=fun t=>t•z
    have hg:Continuous g:=by
      unfold g
      simp only [Complex.real_smul]
      exact Complex.continuous_ofReal.mul continuous_const
    have hpre:IsOpen (g ⁻¹' interior (eEllipse ρ)):=isOpen_interior.preimage hg
    have h1:(1:ℝ)∈g ⁻¹' interior (eEllipse ρ):=by simpa [g] using hz
    have hnh:=hpre.mem_nhds h1
    have hev : ∀ᶠ t in 𝓝[>] (1:ℝ),t∈g ⁻¹' interior (eEllipse ρ):=Filter.Eventually.filter_mono nhdsWithin_le_nhds hnh
    obtain ⟨t,ht,htmem⟩:=(hev.and self_mem_nhdsWithin).exists
    have hlt:1<t:=htmem
    have hmem:t•z∈eEllipse ρ:=interior_subset (show t•z∈interior (eEllipse ρ) from ht)
    have hh:eLevel ρ (t•z)≤1:=hmem
    rw [e_level_smul,he,mul_one] at hh
    nlinarith
  · exact interior_maximal (show {z|eLevel ρ z<1}⊆eEllipse ρ from fun z hz=>(show eLevel ρ z≤1 from le_of_lt (show eLevel ρ z<1 from hz))) (isOpen_lt (e_level_cont ρ) continuous_const)

theorem e_ellipse_nested (r ρ:ℝ) (hr:1<r) (h:r<ρ):
    eEllipse r ⊆ interior (eEllipse ρ) := by
  intro z hz
  rw [e_ellipse_interior]
  change eLevel ρ z<1
  by_cases hz0:z=0
  · simp [hz0,eLevel]
  · exact (e_level_strict r ρ hr h z hz0).trans_le hz

theorem e_ellipse_strict_nested (r ρ:ℝ) (hr:1<r) (h:r<ρ):
    interior (eEllipse r) ⊂ interior (eEllipse ρ):=by
  refine ⟨interior_subset.trans (e_ellipse_nested r ρ hr h),?_⟩
  intro hsub
  let z:ℂ := (eA r:ℂ)
  have he:eLevel r z=1:=by
    unfold eLevel z
    simp [div_self (e_A_pos r (by linarith)).ne']
  have hm:z∈eEllipse r:=he.le
  have hz:=e_ellipse_nested r ρ hr h hm
  have hn:=hsub hz
  rw [e_ellipse_interior] at hn
  change eLevel r z<1 at hn
  rw [he] at hn
  exact lt_irrefl _ hn

theorem e_J_polar (ρ t:ℝ) (hρ:0<ρ):
    eJ ((ρ:ℂ)*Complex.exp ((t:ℂ)*Complex.I)) =
      (eA ρ*Real.cos t:ℝ)+(eB ρ*Real.sin t:ℝ)*Complex.I := by
  let w:ℂ:=(ρ:ℂ)*Complex.exp ((t:ℂ)*Complex.I)
  have hn:‖w‖=ρ:=by
    rw [show w=(ρ:ℂ)*Complex.exp ((t:ℂ)*Complex.I) from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ.le,Complex.norm_exp,Complex.mul_I_re,Complex.ofReal_im,neg_zero,Real.exp_zero,mul_one]
  have hw:w≠0:=norm_pos_iff.mp (by rwa [hn])
  have hr:w.re=ρ*Real.cos t:=by
    simp [w,Complex.exp_re]
  have hi:w.im=ρ*Real.sin t:=by
    simp [w,Complex.exp_im]
  apply Complex.ext
  · rw [e_J_re w hw,hn,hr]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    rw [mul_div_cancel_left₀ _ hρ.ne']
  · rw [e_J_im w hw,hn,hi]
    simp only [Complex.add_im,Complex.ofReal_re,Complex.mul_im,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,zero_add]
    rw [mul_div_cancel_left₀ _ hρ.ne']

theorem e_foci (ρ:ℝ) (hρ:1<ρ) (z:ℂ) (hz:z∈eBoundary ρ):
    ‖z-1‖+‖z+1‖=2*eA ρ:=by
  obtain ⟨w,hw,rfl⟩:=(show eBoundary ρ=eJ '' {w:ℂ|‖w‖=ρ} from e_sphere_image ρ hρ) ▸ hz
  have hr:1<‖w‖:=by rwa [show ‖w‖=ρ from hw]
  have hA:eA ‖w‖>1:=e_A_gt_one _ hr
  have hw0:w≠0:=norm_pos_iff.mp (by linarith)
  let u:=w.re/‖w‖
  let v:=w.im/‖w‖
  have hnorm:u^2+v^2=1:=by
    have hh:=Complex.sq_norm w
    rw [Complex.normSq_apply] at hh
    unfold u v
    field_simp
    linarith
  have hu:|u|≤1:=by
    unfold u
    rw [abs_div,abs_norm,div_le_one (norm_pos_iff.mpr hw0)]
    exact Complex.abs_re_le_norm w
  have he₁:‖eJ w-1‖=eA ‖w‖-u:=by
    have h:=Complex.sq_norm (eJ w-1)
    rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero,e_J_re w hw0,e_J_im w hw0] at h
    change ‖eJ w-1‖^2=(eA ‖w‖*u-1)*(eA ‖w‖*u-1)+(eB ‖w‖*v)*(eB ‖w‖*v) at h
    have ha:=e_axes_diff ‖w‖ (norm_ne_zero_iff.mpr hw0)
    have hh:‖eJ w-1‖^2=(eA ‖w‖-u)^2:=by
      linear_combination h+(eB ‖w‖)^2*hnorm+(u^2-1)*ha
    exact (sq_eq_sq₀ (norm_nonneg _) (by linarith [(abs_le.mp hu).2])).mp hh
  have he₂:‖eJ w+1‖=eA ‖w‖+u:=by
    have h:=Complex.sq_norm (eJ w+1)
    rw [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,add_zero,e_J_re w hw0,e_J_im w hw0] at h
    change ‖eJ w+1‖^2=(eA ‖w‖*u+1)*(eA ‖w‖*u+1)+(eB ‖w‖*v)*(eB ‖w‖*v) at h
    have ha:=e_axes_diff ‖w‖ (norm_ne_zero_iff.mpr hw0)
    have hh:‖eJ w+1‖^2=(eA ‖w‖+u)^2:=by
      linear_combination h+(eB ‖w‖)^2*hnorm+(u^2-1)*ha
    exact (sq_eq_sq₀ (norm_nonneg _) (by linarith [(abs_le.mp hu).1])).mp hh
  rw [he₁,he₂,show ‖w‖=ρ from hw]
  ring

abbrev eInterval := Icc (-1:ℝ) 1

def eRestrict (p:ℂ[X]) : C(eInterval,ℂ) :=
  ⟨fun x=>p.eval (x.val:ℂ),p.continuous.comp (Complex.continuous_ofReal.comp continuous_subtype_val)⟩
def eSegNorm (p:ℂ[X]):ℝ := ‖eRestrict p‖
def eEllNorm (ρ:ℝ) (p:ℂ[X]):ℝ := sSup ((fun z=>‖p.eval z‖) '' eEllipse ρ)

theorem e_seg_norm_ge (p:ℂ[X]) (z:ℂ) (hz:z∈eSegment): ‖p.eval z‖≤eSegNorm p := by
  have he:(z.re:ℂ)=z:=Complex.ext (by simp) (by simpa using hz.1.symm)
  rw [←he]
  exact (eRestrict p).norm_coe_le_norm ⟨z.re,abs_le.mp hz.2⟩

theorem e_seg_norm_le (p:ℂ[X]) (M:ℝ) (hM:0≤M) (h:∀ z∈eSegment,‖p.eval z‖≤M):
    eSegNorm p≤M:=by
  apply (ContinuousMap.norm_le _ hM).mpr
  intro x
  exact h (x.val:ℂ) ⟨by simp,abs_le.mpr x.property⟩

theorem e_ell_norm_attains (ρ:ℝ) (hρ:1<ρ) (p:ℂ[X]):
    ∃ z∈eEllipse ρ,‖p.eval z‖=eEllNorm ρ p := by
  have hc:Continuous (fun z:ℂ=>‖p.eval z‖):=p.continuous.norm
  obtain ⟨z,hz,hm⟩:=(e_ellipse_compact ρ hρ).exists_isMaxOn (e_ellipse_nonempty ρ) hc.continuousOn
  have hb:BddAbove ((fun z=>‖p.eval z‖) '' eEllipse ρ):=⟨‖p.eval z‖,fun x hx=>by obtain ⟨y,hy,rfl⟩:=hx;exact hm hy⟩
  refine ⟨z,hz,le_antisymm (le_csSup hb ⟨z,hz,rfl⟩) ?_⟩
  unfold eEllNorm
  apply csSup_le (show ((fun z=>‖p.eval z‖) '' eEllipse ρ).Nonempty from ⟨_,⟨z,hz,rfl⟩⟩)
  rintro x ⟨y,hy,rfl⟩
  exact hm hy

theorem e_ell_norm_ge (ρ:ℝ) (hρ:1<ρ) (p:ℂ[X]) (z:ℂ) (hz:z∈eEllipse ρ):‖p.eval z‖≤eEllNorm ρ p:=by
  exact le_csSup (((e_ellipse_compact ρ hρ).image p.continuous.norm).bddAbove) ⟨z,hz,rfl⟩

theorem e_ell_norm_le (ρ:ℝ) (hρ:1<ρ) (p:ℂ[X]) (M:ℝ) (h:∀ z∈eEllipse ρ,‖p.eval z‖≤M):eEllNorm ρ p≤M:=by
  obtain ⟨z,hz,he⟩:=e_ell_norm_attains ρ hρ p
  exact he ▸ h z hz

def eDiskPoly (p:ℂ[X]) (n:ℕ):ℂ[X] :=
  ∑ k∈Finset.range (n+1),C (p.coeff k/(2:ℂ)^k)*X^(n-k)*(X^2+1)^k

theorem e_disk_identity (p:ℂ[X]) (n:ℕ) (hp:p.natDegree≤n) (w:ℂ) (hw:w≠0):
    (eDiskPoly p n).eval w=w^n*p.eval (eJ w):=by
  have hj:eJ w=(w^2+1)/(2*w):=by unfold eJ;field_simp
  rw [hj,p.eval_eq_sum_range' (by omega : p.natDegree<n+1)]
  unfold eDiskPoly
  rw [eval_finset_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk':k≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_add,eval_one]
  rw [div_pow,mul_pow,show w^n=w^(n-k)*w^k by rw [←pow_add,Nat.sub_add_cancel hk']]
  field_simp

theorem e_disk_unit (p:ℂ[X]) (n:ℕ) (hp:p.natDegree≤n) (w:ℂ) (hw:‖w‖=1):
    ‖(eDiskPoly p n).eval w‖≤eSegNorm p:=by
  have hw0:w≠0:=norm_pos_iff.mp (by rw [hw];norm_num)
  rw [e_disk_identity p n hp w hw0,norm_mul,norm_pow,hw,one_pow,one_mul]
  exact e_seg_norm_ge p _ (e_unit_segment w hw)

theorem e_disk_closed (p:ℂ[X]) (n:ℕ) (hp:p.natDegree≤n) (w:ℂ) (hw:‖w‖≤1):
    ‖(eDiskPoly p n).eval w‖≤eSegNorm p:=by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U:=ball (0:ℂ) 1) isBounded_ball
    (eDiskPoly p n).differentiable.diffContOnCl
  · intro v hv
    rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at hv
    exact e_disk_unit p n hp v hv
  · rwa [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right]

theorem e_BW_root (p:ℂ[X]) (n:ℕ) (hp:p.natDegree≤n) (w:ℂ) (hw:1≤‖w‖):
    ‖p.eval (eJ w)‖≤‖w‖^n*eSegNorm p := by
  have hw0:w≠0:=norm_pos_iff.mp (by linarith)
  have hwi:‖w⁻¹‖≤1:=by rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr hw0)];exact hw
  have hh:=e_disk_closed p n hp w⁻¹ hwi
  rw [e_disk_identity p n hp _ (inv_ne_zero hw0),e_J_inv,norm_mul,norm_pow,norm_inv,inv_pow,inv_mul_eq_div] at hh
  exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hw0) _)).mp hh |>.trans_eq (mul_comm _ _)

theorem e_BW_ellipse (p:ℂ[X]) (n:ℕ) (hp:p.natDegree≤n) (ρ:ℝ) (hρ:1<ρ):
    eEllNorm ρ p≤ρ^n*eSegNorm p:=by
  apply e_ell_norm_le ρ hρ p
  intro z hz
  rw [e_annulus_image ρ hρ] at hz
  obtain ⟨w,⟨hw,hρw⟩,rfl⟩:=hz
  exact (e_BW_root p n hp w hw).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hρw _) (norm_nonneg _))

/-- Math Workspace anchor: h-110f44c3a19d9e85
任意复系数次数至多 n 多项式，真实区间均匀范数 M，任意 z 区间外唯一外根 w(z) 给 |p(z)|≤|w(z)|^n M，整个闭 Bernstein 椭圆范数≤ρ^nM；真正 Chebyshev T_n(J(w))=(w^n+w^{-n})/2，区间范数1，任意固定模>1外根处 n 次根极限为其模。 -/
theorem e_BW_outside (p:ℂ[X]) (n:ℕ) (hp:p.natDegree≤n) (z:ℂ) (hz:z∉eSegment):
    ∃! w:ℂ,1<‖w‖ ∧ eJ w=z ∧ ‖p.eval z‖≤‖w‖^n*eSegNorm p:=by
  obtain ⟨w,⟨hw,he⟩,hu⟩:=e_root_unique z hz
  refine ⟨w,⟨hw,he,?_⟩,fun v hv=>hu v ⟨hv.1,hv.2.1⟩⟩
  rw [←he]
  exact e_BW_root p n hp w hw.le

theorem e_T_J (n:ℕ) (w:ℂ) (hw:w≠0):
    (T ℂ (n:ℤ)).eval (eJ w)=(w^n+(w⁻¹)^n)/2:=by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [eJ]
  | more n h₀ h₁ =>
    rw [show ((n+2:ℕ):ℤ)=(n:ℤ)+2 by omega,T_add_two]
    simp only [eval_sub,eval_mul,eval_ofNat,eval_X]
    rw [show (n:ℤ)+1=((n+1:ℕ):ℤ) by omega,h₁,h₀,pow_succ,pow_succ,pow_succ,pow_succ,eJ]
    have h:w*w⁻¹=1:=mul_inv_cancel₀ hw
    field_simp
    ring_nf
    have he:w^2*(w⁻¹)^2=1:=by rw [←mul_pow,h,one_pow]
    rw [he,one_mul]
    ring

theorem e_T_segment_norm (n:ℕ):eSegNorm (T ℂ (n:ℤ))=1:=by
  apply le_antisymm
  · apply e_seg_norm_le _ 1 (by norm_num)
    intro z hz
    have he:(z.re:ℂ)=z:=Complex.ext (by simp) (by simpa using hz.1.symm)
    have hm: (T ℂ (n:ℤ)).eval (z.re:ℂ) =
      ((T ℝ (n:ℤ)).eval z.re:ℝ):=by
      rw [←map_T Complex.ofRealHom,eval_map]
      exact eval₂_at_apply Complex.ofRealHom z.re
    rw [←he,hm,Complex.norm_real,Real.norm_eq_abs]
    exact abs_eval_T_real_le_one _ hz.2
  · have h:=e_seg_norm_ge (T ℂ (n:ℤ)) 1 (by norm_num [eSegment])
    simpa using h

theorem e_T_root_asymptotic (w:ℂ) (hw:1<‖w‖):
    Tendsto (fun n:ℕ=>‖(T ℂ (n:ℤ)).eval (eJ w)‖ ^ (1/(n:ℝ))) atTop (𝓝 ‖w‖) := by
  have hw0:w≠0:=norm_pos_iff.mp (by linarith)
  have hnorm:‖w⁻¹‖<1:=by rw [norm_inv];exact inv_lt_one_iff₀.mpr (Or.inr hw)
  let v:=w⁻¹*w⁻¹
  have hv:‖v‖<1:=by unfold v;rw [norm_mul];nlinarith [norm_nonneg w⁻¹]
  have hzero:Tendsto (fun n:ℕ=>v^n) atTop (𝓝 (0:ℂ)):=tendsto_pow_atTop_nhds_zero_of_norm_lt_one hv
  have hhalf:Tendsto (fun n:ℕ=>((1+v^n)/2:ℂ)) atTop (𝓝 ((1/2:ℂ))) := by
    have h:=(tendsto_const_nhds (x:=(1:ℂ))).add hzero
    simpa using h.div_const (2:ℂ)
  have hnorm':Tendsto (fun n:ℕ=>‖(1+v^n)/2‖) atTop (𝓝 (1/2:ℝ)):=by
    convert hhalf.norm using 1; norm_num
  have he:Tendsto (fun n:ℕ=>1/(n:ℝ)) atTop (𝓝 0):=by
    simpa [one_div] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0))
  have hr:Tendsto (fun n:ℕ=>‖(1+v^n)/2‖ ^ (1/(n:ℝ))) atTop (𝓝 (1:ℝ)):=by
    have hh:=(Real.continuousAt_rpow_of_ne (1/2,0) (by norm_num)).tendsto.comp (hnorm'.prodMk_nhds he)
    simpa using hh
  have hh:=hr.const_mul ‖w‖
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hpow: (T ℂ (n:ℤ)).eval (eJ w)=w^n*((1+v^n)/2):=by
    rw [e_T_J n w hw0]
    unfold v
    rw [mul_pow]
    have h:w^n*(w⁻¹)^n=1:=by rw [←mul_pow,mul_inv_cancel₀ hw0,one_pow]
    linear_combination (-(w⁻¹)^n/2)*h
  rw [hpow,norm_mul,norm_pow,Real.mul_rpow (by positivity) (norm_nonneg _),←Real.rpow_natCast_mul]
  rw [show (n:ℝ)*(1/(n:ℝ))=1 by field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne'],Real.rpow_one]
  all_goals positivity

theorem e_T_ellipse_norm (ρ:ℝ) (hρ:1<ρ) (n:ℕ):
    eEllNorm ρ (T ℂ (n:ℤ))=(ρ^n+ρ⁻¹^n)/2:=by
  have hρpos:0<ρ:=by linarith
  apply le_antisymm
  · apply e_ell_norm_le ρ hρ
    intro z hz
    rw [e_annulus_image ρ hρ] at hz
    obtain ⟨w,⟨hw,hwρ⟩,rfl⟩:=hz
    have hw0:w≠0:=norm_pos_iff.mp (by linarith)
    rw [e_T_J n w hw0,norm_div,show ‖(2:ℂ)‖=2 by norm_num]
    have h₁:=norm_add_le (w^n) ((w⁻¹)^n)
    rw [norm_pow,norm_pow,norm_inv] at h₁
    have ha:1≤‖w‖^n:=one_le_pow₀ hw
    have hb:‖w‖^n≤ρ^n:=pow_le_pow_left₀ (norm_nonneg _) hwρ _
    have hp:0<‖w‖^n:=pow_pos (norm_pos_iff.mpr hw0) _
    have hq:0<ρ^n:=pow_pos hρpos _
    have hmono:‖w‖^n+(‖w‖^n)⁻¹≤ρ^n+(ρ^n)⁻¹:=by
      have hprod:1≤‖w‖^n*ρ^n:=by
        calc
          1=(1:ℝ)*1:=by ring
          _≤‖w‖^n*ρ^n:=mul_le_mul ha (ha.trans hb) (by norm_num) hp.le
      have hd:0≤(ρ^n-‖w‖^n)*(‖w‖^n*ρ^n-1):=mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hprod)
      apply sub_nonneg.mp
      rw [show ρ^n+(ρ^n)⁻¹-(‖w‖^n+(‖w‖^n)⁻¹)=
        (ρ^n-‖w‖^n)*(‖w‖^n*ρ^n-1)/(‖w‖^n*ρ^n) by field_simp;ring]
      exact div_nonneg hd (by positivity)
    simp only [inv_pow] at h₁ ⊢
    exact div_le_div_of_nonneg_right (h₁.trans hmono) (by norm_num)
  · let w:ℂ:=(ρ:ℂ)
    have hw:‖w‖=ρ:=by simp [w,Complex.norm_real,Real.norm_of_nonneg hρpos.le]
    have hw0:w≠0:=norm_pos_iff.mp (by rw[hw];exact hρpos)
    have hz:eJ w∈eEllipse ρ:=by rw [e_annulus_image ρ hρ]; exact ⟨w,by change 1≤‖w‖ ∧ ‖w‖≤ρ;rw [hw];exact ⟨hρ.le,le_rfl⟩,rfl⟩
    have he:=e_ell_norm_ge ρ hρ (T ℂ (n:ℤ)) _ hz
    rw [e_T_J n w hw0] at he
    have hh: (w^n+(w⁻¹)^n)/2=((ρ^n+ρ⁻¹^n)/2:ℝ):=by simp [w]
    rw [hh,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at he
    exact he

/-- Math Workspace anchor: h-59d681f778824040
固定 ρ>1，真正 Chebyshev 多项式整个闭 Bernstein 椭圆范数精确为 (ρ^n+ρ^{-n})/2；任何实底数 s<ρ 和实常数 C 均无对所有次数限制多项式的统一 C s^n M 界。 -/
theorem e_no_smaller_rate (ρ:ℝ) (hρ:1<ρ) (s C:ℝ) (hs:s<ρ):
    ¬∀ (n:ℕ) (p:ℂ[X]),p.natDegree≤n→eEllNorm ρ p≤C*s^n*eSegNorm p:=by
  intro h
  have h0:=h 0 (T ℂ (0:ℤ)) (by simp)
  change eEllNorm ρ (T ℂ ((0:ℕ):ℤ))≤C*s^0*eSegNorm (T ℂ ((0:ℕ):ℤ)) at h0
  rw [e_T_ellipse_norm ρ hρ 0,e_T_segment_norm] at h0
  norm_num at h0
  have h1:=h 1 (T ℂ (1:ℤ)) (by simp)
  change eEllNorm ρ (T ℂ ((1:ℕ):ℤ))≤C*s^1*eSegNorm (T ℂ ((1:ℕ):ℤ)) at h1
  rw [e_T_ellipse_norm ρ hρ 1,e_T_segment_norm,pow_one,pow_one,pow_one,mul_one] at h1
  have hspos:0<s:=by
    by_contra! hneg
    have hmul:=mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤C) hneg
    have hp:0<(ρ+ρ⁻¹)/2:=by positivity
    linarith
  have hratio:1<ρ/s:=(lt_div_iff₀ hspos).mpr (by simpa using hs)
  have hlim:=tendsto_pow_atTop_atTop_of_one_lt hratio
  obtain ⟨n,hn⟩:= (hlim.eventually (eventually_gt_atTop (2*C))).exists
  have hn' := h n (T ℂ (n:ℤ)) (by simp [natDegree_T])
  rw [e_T_ellipse_norm ρ hρ n,e_T_segment_norm,mul_one] at hn'
  have hp:0≤ρ⁻¹^n:=by positivity
  have hsN:0<s^n:=pow_pos hspos _
  have hbound:ρ^n/s^n≤2*C:=(div_le_iff₀ hsN).mpr (by nlinarith)
  rw [div_pow] at hn
  exact not_lt_of_ge hbound hn

theorem e_axes_limit :
    Tendsto eA (𝓝[>] (1:ℝ)) (𝓝 1) ∧ Tendsto eB (𝓝[>] (1:ℝ)) (𝓝 0):=by
  have hInv:Tendsto (fun t:ℝ=>t⁻¹) (𝓝[>] (1:ℝ)) (𝓝 1):=by
    simpa using (continuousAt_inv₀ (by norm_num : (1:ℝ)≠0)).tendsto.mono_left nhdsWithin_le_nhds
  have hId:Tendsto (fun t:ℝ=>t) (𝓝[>] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  exact ⟨by simpa [eA] using (hId.add hInv).div_const (2:ℝ),by simpa [eB] using (hId.sub hInv).div_const (2:ℝ)⟩

theorem e_ellipse_coordinate_bounds (ρ:ℝ) (hρ:1<ρ) (z:ℂ) (hz:z∈eEllipse ρ):
    |z.re|≤eA ρ ∧ |z.im|≤eB ρ:=by
  have h:eLevel ρ z≤1:=hz
  unfold eLevel at h
  have hre:|z.re/eA ρ|≤1:=by nlinarith [sq_abs (z.re/eA ρ),sq_nonneg (z.im/eB ρ),abs_nonneg (z.re/eA ρ)]
  have him:|z.im/eB ρ|≤1:=by nlinarith [sq_abs (z.im/eB ρ),sq_nonneg (z.re/eA ρ),abs_nonneg (z.im/eB ρ)]
  rw [abs_div,abs_of_pos (e_A_pos ρ (by linarith)),div_le_one (e_A_pos ρ (by linarith))] at hre
  rw [abs_div,abs_of_pos (e_B_pos ρ hρ),div_le_one (e_B_pos ρ hρ)] at him
  exact ⟨hre,him⟩

theorem e_ellipse_shrinks (ε:ℝ) (hε:0<ε):
    ∀ᶠ ρ in 𝓝[>] (1:ℝ), ∀ z∈eEllipse ρ,∃ x∈eSegment,‖z-x‖<ε:=by
  have hA:=((tendsto_order.1 e_axes_limit.1).2 (1+ε/2) (by linarith))
  have hB:=((tendsto_order.1 e_axes_limit.2).2 (ε/2) (by linarith))
  filter_upwards [self_mem_nhdsWithin,hA,hB] with ρ hρ hρA hρB
  intro z hz
  have hρ':1<ρ:=hρ
  obtain ⟨hre,him⟩:=e_ellipse_coordinate_bounds ρ hρ' z hz
  let x:ℝ:=max (-1) (min 1 z.re)
  have hx: x∈Icc (-1:ℝ) 1:=⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨(x:ℂ),⟨by simp,by change |x|≤1;exact abs_le.mpr hx⟩,?_⟩
  have hxd:|z.re-x|<ε/2:=by
    rcases le_or_gt z.re (-1) with h|h
    · have hmin:min 1 z.re=z.re:=min_eq_right (by linarith)
      rw [show x= -1 by unfold x;rw [hmin,max_eq_left h],abs_of_nonpos (by linarith)]
      linarith [(abs_le.mp hre).1]
    · rcases le_or_gt z.re 1 with h'|h'
      · rw [show x=z.re by unfold x;rw [min_eq_right h',max_eq_right h.le],sub_self,abs_zero]
        linarith
      · rw [show x=1 by unfold x;rw [min_eq_left h'.le,max_eq_right (by norm_num)],abs_of_nonneg (by linarith)]
        linarith [(abs_le.mp hre).2]
  have he:z-(x:ℂ)=((z.re-x:ℝ):ℂ)+(z.im:ℂ)*Complex.I:=by apply Complex.ext <;> simp
  rw [he]
  calc
    _≤‖((z.re-x:ℝ):ℂ)‖+‖(z.im:ℂ)*Complex.I‖:=norm_add_le _ _
    _=|z.re-x|+|z.im|:=by rw [Complex.norm_real,Real.norm_eq_abs];simp [Complex.norm_real,Real.norm_eq_abs]
    _<ε:=by linarith

/-- Math Workspace anchor: h-359978895372dfc1
任意 a>1，唯一外椭圆参数 ρ=a+√(a²−1)>1，A=a、B=√(a²−1)，其后参数变大时真正椭圆内部严格包含。 -/
theorem e_ex01 (a:ℝ) (ha:1<a):
    let ρ := a+Real.sqrt (a^2-1);
    1<ρ ∧ eA ρ=a ∧ eB ρ=Real.sqrt (a^2-1) ∧
    (∀ r:ℝ, 1 < r → eA r = a → r = ρ) ∧
    (∀ r:ℝ, ρ < r → interior (eEllipse ρ) ⊂ interior (eEllipse r)) := by
  let d:=Real.sqrt (a^2-1)
  have hd:0<d:=Real.sqrt_pos.mpr (by nlinarith)
  have hdsq:d^2=a^2-1:=Real.sq_sqrt (by nlinarith)
  let ρ:=a+d
  have hρ:1<ρ:=by unfold ρ;linarith
  have hprod:ρ*(a-d)=1:=by unfold ρ;nlinarith
  have hinv:ρ⁻¹=a-d:=by apply (mul_left_cancel₀ (by linarith : ρ≠0));rw [mul_inv_cancel₀ (by linarith),hprod]
  have hA:eA ρ=a:=by unfold eA ρ; rw [show (a+d)⁻¹=a-d from hinv];ring
  refine ⟨hρ,hA,?_,?_,fun r hr=>e_ellipse_strict_nested ρ r hρ hr⟩
  · change (a+d-(a+d)⁻¹)/2=d
    rw [show (a+d)⁻¹=a-d from hinv]
    ring
  · intro r hr he
    rcases lt_trichotomy r ρ with h|h|h
    · have hh:=(e_axes_strict r ρ hr h).1;linarith
    · exact h
    · have hh:=(e_axes_strict ρ r hρ h).1;linarith

def eRealPart (n:ℕ) (p:ℂ[X]):ℝ[X]:=
  ∑ k∈Finset.range (n+1),C ((p.coeff k).re)*X^k

theorem e_real_part_degree (n:ℕ) (p:ℂ[X]):(eRealPart n p).natDegree≤n:=by
  unfold eRealPart
  exact natDegree_sum_le_of_forall_le _ _ fun k hk=>
    (natDegree_C_mul_le _ _).trans (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

theorem e_real_part_eval (n:ℕ) (p:ℂ[X]) (hp:p.natDegree≤n) (x:ℝ):
    (eRealPart n p).eval x=(p.eval (x:ℂ)).re:=by
  unfold eRealPart
  rw [eval_finset_sum,p.eval_eq_sum_range' (by omega : p.natDegree<n+1)]
  simp only [eval_mul,eval_C,eval_pow,eval_X,Complex.re_sum,←Complex.ofReal_pow,Complex.re_mul_ofReal]

theorem e_real_axis_positive (n:ℕ) (x:ℝ) (hx:1<x):
    0<(T ℝ (n:ℤ)).eval x:=by
  obtain ⟨hw,hA,_,_,_⟩:=e_ex01 x hx
  let ρ:=x+Real.sqrt (x^2-1)
  have hρ:1<ρ:=hw
  have hρpos:0<ρ:=by linarith
  have hJ:eJ (ρ:ℂ)=(x:ℂ):=by
    unfold eJ
    exact_mod_cast hA
  have he:=e_T_J n (ρ:ℂ) (by exact_mod_cast hρpos.ne')
  rw [hJ] at he
  have hh:(T ℂ (n:ℤ)).eval (x:ℂ)=((T ℝ (n:ℤ)).eval x:ℝ):=by
    rw [←map_T Complex.ofRealHom,eval_map]
    exact eval₂_at_apply Complex.ofRealHom x
  rw [hh] at he
  have hr:(T ℝ (n:ℤ)).eval x=(ρ^n+ρ⁻¹^n)/2:=by exact_mod_cast he
  rw [hr]
  positivity

/-- Math Workspace anchor: h-21494677a10cb457
任意复系数次数≤n多项式及 x>1，T_n(x)>0，|p(x)|≤T_n(x)‖p‖_[−1,1]；真正 T_n 取等（含n=0）。 -/
theorem e_real_axis_sharp (p:ℂ[X]) (n:ℕ) (hp:p.natDegree≤n) (x:ℝ) (hx:1<x):
    ‖p.eval (x:ℂ)‖≤ (T ℝ (n:ℤ)).eval x *eSegNorm p:=by
  let M:=eSegNorm p
  have hM:0≤M:=norm_nonneg _
  have hz:(x:ℂ)∉eSegment:=by
    intro h
    have h':|x|≤1:=by simpa using h.2
    linarith [(abs_le.mp h').2]
  by_cases hM0:M=0
  · obtain ⟨w,hw,_⟩:=e_BW_outside p n hp (x:ℂ) hz
    change ‖p.eval (x:ℂ)‖≤ _*M
    rw [hM0,mul_zero]
    simpa [M,hM0] using hw.2.2
  have hMpos:0<M:=lt_of_le_of_ne hM (Ne.symm hM0)
  by_cases hpx:p.eval (x:ℂ)=0
  · rw [hpx,norm_zero]
    exact mul_nonneg (e_real_axis_positive n x hx).le hM
  let A:ℂ:= (starRingEnd ℂ (p.eval (x:ℂ)))/(‖p.eval (x:ℂ)‖:ℂ)/(M:ℂ)
  let Q:=C A*p
  have hQ:Q.natDegree≤n:=(natDegree_C_mul_le _ _).trans hp
  have hA:‖A‖=M⁻¹:=by
    unfold A
    rw [norm_div,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hpx),Complex.norm_real,Real.norm_of_nonneg hM,one_div]
  let R:=eRealPart n Q
  have hR:(R.degree≤n):=degree_le_of_natDegree_le (e_real_part_degree n Q)
  have hbound:∀ y∈Icc (-1:ℝ) 1,|(R.eval y)|≤1:=by
    intro y hy
    rw [e_real_part_eval n Q hQ]
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [Q,eval_mul,eval_C,norm_mul,hA]
    have hh:=e_seg_norm_ge p (y:ℂ) ⟨by simp,abs_le.mpr hy⟩
    exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hM)).trans_eq (inv_mul_cancel₀ hM0)
  have hsharp:=eval_iterate_derivative_le_of_forall_abs_le_one (n:=n) (P:=R) (k:=0) hx.le hR hbound
  simp only [Function.iterate_zero,id_eq] at hsharp
  have hval:Q.eval (x:ℂ)=(‖p.eval (x:ℂ)‖/M:ℝ):=by
    simp only [Q,eval_mul,eval_C,A]
    have hh:=Complex.mul_conj (p.eval (x:ℂ))
    have hc:starRingEnd ℂ (p.eval (x:ℂ))*p.eval (x:ℂ)=((‖p.eval (x:ℂ)‖^2:ℝ):ℂ):=by
      rw [mul_comm,hh,Complex.normSq_eq_norm_sq]
    push_cast
    field_simp [norm_ne_zero_iff.mpr hpx,hM0]
    exact_mod_cast hc
  rw [e_real_part_eval n Q hQ,hval,Complex.ofReal_re] at hsharp
  exact (div_le_iff₀ hMpos).mp hsharp

theorem e_T_real_value (n:ℕ) (x:ℝ) :
    (T ℂ (n:ℤ)).eval (x:ℂ)=((T ℝ (n:ℤ)).eval x:ℝ):=by
  rw [←map_T Complex.ofRealHom,eval_map]
  exact eval₂_at_apply Complex.ofRealHom x

theorem e_axis_attained (n:ℕ) (x:ℝ) (hx:1<x):
    ‖(T ℂ (n:ℤ)).eval (x:ℂ)‖=(T ℝ (n:ℤ)).eval x*eSegNorm (T ℂ (n:ℤ)):=by
  rw [e_T_real_value,Complex.norm_real,Real.norm_of_nonneg (e_real_axis_positive n x hx).le,e_T_segment_norm,mul_one]

theorem e_axis_negative (p:ℂ[X]) (n:ℕ) (hp:p.natDegree≤n) (x:ℝ) (hx:x< -1):
    ‖p.eval (x:ℂ)‖ ≤ |(T ℝ (n:ℤ)).eval x| * eSegNorm p:=by
  let q:=p.comp (-X)
  have hq:q.natDegree≤n:=by
    exact natDegree_comp_le.trans (by simpa using hp)
  have hnorm:eSegNorm q≤eSegNorm p:=by
    apply e_seg_norm_le _ _ (norm_nonneg _)
    intro z hz
    have he:q.eval z=p.eval (-z):=by simp [q,eval_comp]
    rw [he]
    apply e_seg_norm_ge
    exact ⟨by simpa using hz.1,by simpa using hz.2⟩
  have hneg:1< -x:=by linarith
  have h:=e_real_axis_sharp q n hq (-x) hneg
  have he:q.eval ((-x:ℝ):ℂ)=p.eval (x:ℂ):=by simp [q,eval_comp]
  rw [he] at h
  have hT: |(T ℝ (n:ℤ)).eval x|=(T ℝ (n:ℤ)).eval (-x):=by
    have hh:=T_eval_neg (R:=ℝ) (n:ℤ) (-x)
    rw [neg_neg] at hh
    rw [hh,abs_mul,abs_of_nonneg (e_real_axis_positive n (-x) hneg).le]
    have ha: |((n:ℤ).negOnePow:ℝ)|=1:=by exact_mod_cast Int.abs_negOnePow (n:ℤ)
    rw [ha,one_mul]
  rw [hT]
  exact h.trans (mul_le_mul_of_nonneg_left hnorm (e_real_axis_positive n (-x) hneg).le)

theorem e_ex03_values (n:ℕ):
    (X^n:ℂ[X]).eval (5/4:ℂ)=(5/4:ℂ)^n ∧
    (T ℂ (n:ℤ)).eval (5/4:ℂ)=((2:ℂ)^n+(2:ℂ)⁻¹^n)/2 ∧
    eSegNorm (X^n:ℂ[X])=1:=by
  refine ⟨by simp,?_,?_⟩
  · have h:=e_T_J n (2:ℂ) (by norm_num)
    have he:eJ (2:ℂ)=5/4:=by norm_num [eJ]
    rwa [he] at h
  · apply le_antisymm
    · apply e_seg_norm_le _ _ (by norm_num)
      intro z hz
      have he:(z.re:ℂ)=z:=Complex.ext (by simp) (by simpa using hz.1.symm)
      rw [←he,eval_pow,eval_X,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) hz.2
    · simpa using e_seg_norm_ge (X^n:ℂ[X]) 1 (by norm_num [eSegment])

/-- Math Workspace anchor: h-eea1105003e03794
x<−1 时 |p(x)|≤|T_n(x)|M；在 x=5/4，真实 x^n 值为 (5/4)^n、T_n 值为 (2^n+2^{-n})/2，二者区间范数1且真实 n 次根增长极限分别5/4与2。 -/
theorem e_ex03_rates :
    Tendsto (fun n:ℕ=>‖(X^n:ℂ[X]).eval (5/4:ℂ)‖^(1/(n:ℝ))) atTop (𝓝 (5/4)) ∧
    Tendsto (fun n:ℕ=>‖(T ℂ (n:ℤ)).eval (5/4:ℂ)‖^(1/(n:ℝ))) atTop (𝓝 2) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [(e_ex03_values n).1,norm_pow,show ‖(5/4:ℂ)‖=5/4 by norm_num,←Real.rpow_natCast_mul]
    rw [show (n:ℝ)*(1/(n:ℝ))=1 by field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne'],Real.rpow_one]
    all_goals norm_num
  · have h:=e_T_root_asymptotic (2:ℂ) (by norm_num)
    have he:eJ (2:ℂ)=5/4:=by norm_num [eJ]
    rw [he] at h
    simpa using h

theorem e_disk_subset (ρ:ℝ) (hρ:1<ρ) (z:ℂ) (hz:‖z‖≤eB ρ):z∈eEllipse ρ := by
  have hB:=e_B_pos ρ hρ
  have hA:=e_A_pos ρ (by linarith)
  have hBA:=e_B_le_A ρ (by linarith)
  have hBAsq:eB ρ^2≤eA ρ^2:=by nlinarith
  have hs:=Complex.sq_norm z
  rw [Complex.normSq_apply] at hs
  have hsq:‖z‖^2≤eB ρ^2:=by nlinarith [norm_nonneg z]
  have hdiv:z.re^2/eA ρ^2≤z.re^2/eB ρ^2:=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hBAsq
  change eLevel ρ z≤1
  unfold eLevel
  simp only [div_pow]
  calc
    _≤z.re^2/eB ρ^2+z.im^2/eB ρ^2:=add_le_add_left hdiv _
    _=(z.re^2+z.im^2)/eB ρ^2:=by ring
    _≤1:=(div_le_one (by positivity)).mpr (by nlinarith)

theorem e_deriv_bound (p:ℂ[X]) (n:ℕ) (hp:p.natDegree≤n) (ρ:ℝ) (hρ:1<ρ):
    ‖p.derivative.eval 0‖≤ρ^n*eSegNorm p/eB ρ:=by
  have h:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c:=0)
    (e_B_pos ρ hρ) p.differentiable.diffContOnCl
    (C:=ρ^n*eSegNorm p) fun z hz=>by
      rw [mem_sphere,dist_zero_right] at hz
      exact (e_ell_norm_ge ρ hρ p z (e_disk_subset ρ hρ z hz.le)).trans (e_BW_ellipse p n hp ρ hρ)
  rwa [p.hasDerivAt (0:ℂ) |>.deriv] at h

/-- Math Workspace anchor: h-ba7ed5e9e3909a0c
对任意次数至多 n≥1 的真实复系数多项式，|p′(0)|≤2 e n M。 -/
theorem e_ex04 (p:ℂ[X]) (n:ℕ) (hn:0<n) (hp:p.natDegree≤n):
    ‖p.derivative.eval 0‖≤2*Real.exp 1*(n:ℝ)*eSegNorm p:=by
  let N:ℝ:=n
  have hN:0<N:=by change (0:ℝ)<(n:ℝ);exact_mod_cast hn
  have hN1:1≤N:=by change (1:ℝ)≤(n:ℝ);exact_mod_cast hn
  let ρ:=1+1/N
  have hρ:1<ρ:=by unfold ρ;linarith [one_div_pos.mpr hN]
  have hρn:ρ^n≤Real.exp 1:=by
    have he:=Real.add_one_le_exp (1/N)
    have h:=pow_le_pow_left₀ (show 0≤ρ by linarith) (show ρ≤Real.exp (1/N) by unfold ρ;linarith) n
    rw [←Real.exp_nat_mul,show (n:ℝ)*(1/N)=1 by change N*(1/N)=1;field_simp] at h
    exact h
  have hB:eB ρ=(2*N+1)/(2*N*(N+1)):=by unfold eB ρ;field_simp;ring
  have hBmin:1/(2*N)≤eB ρ:=by
    rw [hB]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have hBpos:=e_B_pos ρ hρ
  have hder:=e_deriv_bound p n hp ρ hρ
  apply le_trans hder
  apply (div_le_iff₀ hBpos).mpr
  have hBmul:1≤(2*N)*eB ρ:=by
    have hh: (1:ℝ)≤eB ρ*(2*N):=(div_le_iff₀ (by positivity)).mp hBmin
    linarith
  have hnneg:0≤eSegNorm p:=norm_nonneg _
  calc
    _≤Real.exp 1*eSegNorm p:=mul_le_mul_of_nonneg_right hρn hnneg
    _≤(Real.exp 1*eSegNorm p)*((2*N)*eB ρ):=by
      nth_rewrite 1 [←mul_one (Real.exp 1*eSegNorm p)]
      exact mul_le_mul_of_nonneg_left hBmul (by positivity)
    _=_:=by unfold N;ring

def eRevCoeffs (p:ℂ[X]) (n:ℕ):ℂ[X]:=
  ∑ k∈Finset.range (n+1),C (p.coeff k)*X^(n-k)

theorem e_rev_zero (p:ℂ[X]) (n:ℕ):(eRevCoeffs p n).eval 0=p.coeff n:=by
  rw [eRevCoeffs,eval_finset_sum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  rw [Finset.sum_eq_single n]
  · simp
  · intro k hk hne
    have hk':k<n+1:=Finset.mem_range.mp hk
    have hh:0<n-k:=by omega
    rw [zero_pow hh.ne',mul_zero]
  · simp

theorem e_rev_identity (p:ℂ[X]) (n:ℕ) (hp:p.natDegree≤n) (z:ℂ) (hz:z≠0):
    (eRevCoeffs p n).eval z⁻¹=p.eval z/z^n:=by
  rw [eRevCoeffs,eval_finset_sum,p.eval_eq_sum_range' (by omega : p.natDegree<n+1),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk':k≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul,eval_C,eval_pow,eval_X,inv_pow]
  rw [show z^n=z^(n-k)*z^k by rw [←pow_add,Nat.sub_add_cancel hk']]
  field_simp

theorem e_leading_limit (p:ℂ[X]) (n:ℕ) (hp:p.natDegree≤n):
    Tendsto (fun x:ℝ=>‖p.eval (x:ℂ)‖/x^n) atTop (𝓝 ‖p.coeff n‖):=by
  have hInv:Tendsto (fun x:ℝ=>((x⁻¹:ℝ):ℂ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.comp (tendsto_inv_atTop_zero : Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0))
  have h:=(eRevCoeffs p n).continuous.continuousAt (x:=(0:ℂ)) |>.tendsto |>.comp hInv
  rw [e_rev_zero p n] at h
  apply h.norm.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change ‖(eRevCoeffs p n).eval ((x⁻¹:ℝ):ℂ)‖=_
  rw [Complex.ofReal_inv,e_rev_identity p n hp _ (by exact_mod_cast hx.ne'),norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hx.le]

theorem e_T_leading (n:ℕ):‖(T ℂ (n:ℤ)).coeff n‖=(2:ℝ)^(n-1):=by
  have hc:(T ℂ (n:ℤ)).coeff n=(T ℂ (n:ℤ)).leadingCoeff:=by
    rw [leadingCoeff,natDegree_T,Int.natAbs_natCast]
  rw [hc,leadingCoeff_T,Int.natAbs_natCast]
  norm_num [norm_pow]

/-- Math Workspace anchor: h-20cc402dac08dbae
任意次数恰 n≥1 的真实复系数首一多项式的实际区间范数 M≥2^{1−n}，且有真实首一 Chebyshev 缩放达到等号。 -/
theorem e_ex05 (p:ℂ[X]) (n:ℕ) (hn:0<n) (hp:p.Monic) (hd:p.natDegree=n):
    (2:ℝ)^(1-(n:ℤ))≤eSegNorm p ∧
      ∃ q:ℂ[X],q.Monic ∧ q.natDegree=n ∧ eSegNorm q=(2:ℝ)^(1-(n:ℤ)):=by
  have hc:p.coeff n=1:=by rw [←hd,coeff_natDegree,hp]
  have hpLim:=e_leading_limit p n hd.le
  rw [hc,norm_one] at hpLim
  have hTLim:=e_leading_limit (T ℂ (n:ℤ)) n (by simp [natDegree_T])
  rw [e_T_leading n] at hTLim
  have hlim:(1:ℝ)≤(2:ℝ)^(n-1)*eSegNorm p:=by
    apply le_of_tendsto_of_tendsto hpLim (hTLim.mul_const _)
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hh:=e_real_axis_sharp p n hd.le x hx
    have hT:‖(T ℂ (n:ℤ)).eval (x:ℂ)‖=(T ℝ (n:ℤ)).eval x:=by
      rw [e_T_real_value,Complex.norm_real,Real.norm_of_nonneg (e_real_axis_positive n x hx).le]
    rw [←hT] at hh
    have hxp:0<x^n:=pow_pos (by linarith) _
    exact (div_le_div_of_nonneg_right hh hxp.le).trans_eq (by ring)
  have hs:(2:ℝ)^(1-(n:ℤ))=((2:ℝ)^(n-1))⁻¹:=by
    rw [show 1-(n:ℤ)=-((n-1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
  rw [hs]
  have hpos:0<(2:ℝ)^(n-1):=by positivity
  refine ⟨(inv_le_iff_one_le_mul₀' hpos).mpr hlim,?_⟩
  let q:=C (((2:ℂ)^(n-1))⁻¹)*T ℂ (n:ℤ)
  have hconst:((2:ℂ)^(n-1))⁻¹≠0:=inv_ne_zero (pow_ne_zero _ (by norm_num))
  refine ⟨q,?_,?_,?_⟩
  · unfold q Monic
    rw [leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hconst),leadingCoeff_T,Int.natAbs_natCast,inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
  · unfold q
    rw [natDegree_C_mul hconst,natDegree_T,Int.natAbs_natCast]
  · apply le_antisymm
    · apply e_seg_norm_le _ _ (by positivity)
      intro z hz
      have h:=e_seg_norm_ge (T ℂ (n:ℤ)) z hz
      rw [e_T_segment_norm] at h
      simp only [q,eval_mul,eval_C,norm_mul,norm_inv,norm_pow,show ‖(2:ℂ)‖=2 by norm_num]
      exact mul_le_of_le_one_right (by positivity) h
    · have h:=e_seg_norm_ge q 1 (by norm_num [eSegment])
      simpa [q,norm_mul,norm_inv,norm_pow] using h

/-- Math Workspace anchor: h-3e1b0f4c83e580c7
真实复 Joukowski 映射 J(w)=(w+w⁻¹)/2，ρ>1 的圆像为以 ±1 为焦点的真实闭椭圆边界，半轴 A=(ρ+ρ⁻¹)/2、B=(ρ−ρ⁻¹)/2，A²−B²=1；闭椭圆缩向 [-1,1]；每个区间外 z 唯一模>1的根，真开圆环与去实区间的椭圆内部精确对应。 -/
theorem e_open_annulus_image (ρ:ℝ) (hρ:1<ρ):
    interior (eEllipse ρ) \ eSegment=eJ '' {w:ℂ|1<‖w‖ ∧ ‖w‖<ρ}:=by
  ext z
  constructor
  · rintro ⟨hi,hseg⟩
    obtain ⟨w,⟨hw,hj⟩,_⟩:=e_root_unique z hseg
    refine ⟨w,⟨hw,?_⟩,hj⟩
    rw [e_ellipse_interior] at hi
    change eLevel ρ z<1 at hi
    by_contra! h
    rcases eq_or_lt_of_le h with he|he
    · rw [←hj,he,e_J_level w hw] at hi
      exact (lt_irrefl _ hi)
    · have hh:=e_level_strict ρ ‖w‖ hρ he (eJ w) (e_J_nonzero w hw)
      rw [e_J_level w hw,hj] at hh
      exact (lt_irrefl _ (hi.trans hh))
  · rintro ⟨w,⟨hw,hwr⟩,rfl⟩
    refine ⟨?_,e_J_not_segment w hw⟩
    rw [e_ellipse_interior]
    exact e_J_inner w ρ hw hwr

theorem e_boundary_frontier (ρ:ℝ):frontier (eEllipse ρ)=eBoundary ρ:=by
  have hc:IsClosed (eEllipse ρ):=isClosed_le (e_level_cont ρ) continuous_const
  rw [frontier, hc.closure_eq, e_ellipse_interior]
  ext z
  change (eLevel ρ z≤1 ∧ ¬eLevel ρ z<1) ↔ eLevel ρ z=1
  exact ⟨fun h=>le_antisymm h.1 (le_of_not_gt h.2),fun h=>⟨h.le,not_lt_of_ge h.ge⟩⟩

end
end MathLibrary.ApproximationTheory.BernsteinEllipse
