import MathLibrary.ComplexAnalysis.PoissonJumpBoundary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDistance
import MathLibrary.ComplexAnalysis.PoissonIntegralHarmonicity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Data.Real.Sign
import Mathlib.Analysis.Real.Pi.Bounds

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set Filter Function MeasureTheory
open scoped Topology Interval

noncomputable section

private def jumpExp (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*I)

private theorem jumpExp_norm (t : ℝ) : ‖jumpExp t‖=1 := Complex.norm_exp_ofReal_mul_I t

private theorem jumpExp_add (s t : ℝ) : jumpExp (s+t)=jumpExp s*jumpExp t := by
  unfold jumpExp
  push_cast
  rw [add_mul,Complex.exp_add]

private theorem jumpExp_periodic : Periodic jumpExp (2*Real.pi) := by
  intro t
  simpa [jumpExp,circleMap_zero] using periodic_circleMap (0:ℂ) (1:ℝ) t

private def radialJumpKernel (r s : ℝ) : ℝ := poissonAngleKernel (r:ℂ) s

private theorem radialJumpKernel_formula (r s : ℝ) :
    radialJumpKernel r s=(1-r^2)/((1-r)^2+4*r*Real.sin (s/2)^2) := by
  unfold radialJumpKernel poissonAngleKernel
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have he : ‖jumpExp s-(r:ℂ)‖^2=(1-r)^2+4*r*Real.sin (s/2)^2 := by
    rw [Complex.sq_norm,normSq_apply]
    simp only [sub_re,sub_im,ofReal_re,ofReal_im,sub_zero,jumpExp,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    have h1 := Real.sin_sq_add_cos_sq s
    have hc : Real.cos s=1-2*Real.sin (s/2)^2 := by
      conv_lhs => rw [show s=2*(s/2) by ring]
      exact Real.cos_two_mul_eq_one_sub _
    calc
      _ = 1-2*r*Real.cos s+r^2 := by nlinarith
      _ = _ := by rw [hc]; ring
  change (1-r^2)/‖jumpExp s-(r:ℂ)‖^2=_
  rw [he]

private theorem radialJumpKernel_even (r s : ℝ) : radialJumpKernel r (-s)=radialJumpKernel r s := by
  rw [radialJumpKernel_formula,radialJumpKernel_formula,neg_div,Real.sin_neg,neg_sq]

private theorem radialJumpKernel_continuous {r : ℝ} (hr : 0 ≤ r) (hr1 : r<1) :
    Continuous (radialJumpKernel r) := by
  unfold radialJumpKernel poissonAngleKernel
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro s
  apply pow_ne_zero
  apply norm_ne_zero_iff.mpr
  intro he
  have h := congrArg norm (sub_eq_zero.mp he)
  rw [Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at h
  linarith

private theorem radialJumpKernel_pos {r : ℝ} (hr : 0 ≤ r) (hr1 : r<1) (s : ℝ) :
    0 ≤ radialJumpKernel r s := by
  have hz : (r:ℂ) ∈ ball (0:ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  exact (poissonAngleKernel_positive hz s).le

private theorem radialJumpKernel_mass {r : ℝ} (hr : 0 ≤ r) (hr1 : r<1) :
    (2*Real.pi)⁻¹*(∫ s in -Real.pi..Real.pi, radialJumpKernel r s)=1 := by
  have hz : (r:ℂ) ∈ ball (0:ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  exact poissonAngleKernel_mass hz

private theorem poissonAngleKernel_shift (r θ s : ℝ) :
    poissonAngleKernel ((r:ℂ)*jumpExp θ) (θ+s)=radialJumpKernel r s := by
  unfold poissonAngleKernel radialJumpKernel
  rw [norm_mul,jumpExp_norm,mul_one]
  change (1-‖(r:ℂ)‖^2)/‖jumpExp (θ+s)-(r:ℂ)*jumpExp θ‖^2 =
    (1-‖(r:ℂ)‖^2)/‖jumpExp s-(r:ℂ)‖^2
  rw [jumpExp_add]
  have he : jumpExp θ*jumpExp s-(r:ℂ)*jumpExp θ = jumpExp θ*(jumpExp s-(r:ℂ)) := by ring
  rw [he,norm_mul,jumpExp_norm,one_mul]

private theorem poissonKernel_periodic (z : ℂ) : Periodic (poissonAngleKernel z) (2*Real.pi) := by
  intro t
  unfold poissonAngleKernel
  change (1-‖z‖^2)/‖jumpExp (t+2*Real.pi)-z‖^2=_
  rw [jumpExp_periodic t]; rfl

private theorem poissonLipschitz_convolution (G : ℝ → ℝ) (hperG : Periodic G (2*Real.pi)) (r θ : ℝ) :
    poissonAngleIntegral G ((r:ℂ)*jumpExp θ)=
      (2*Real.pi)⁻¹*(∫ s in -Real.pi..Real.pi, radialJumpKernel r s*G (θ+s)) := by
  let f := fun t => poissonAngleKernel ((r:ℂ)*jumpExp θ) t * G t
  have hper : Periodic f (2*Real.pi) :=
    (poissonKernel_periodic _).mul hperG
  have hshift : ∫ s in -Real.pi..Real.pi, f s =
      ∫ s in -Real.pi..Real.pi, f (s+θ) := by
    rw [intervalIntegral.integral_comp_add_right f θ]
    have he := hper.intervalIntegral_add_eq (-Real.pi) (-Real.pi+θ)
    rw [show (-Real.pi)+2*Real.pi=Real.pi by ring,show (-Real.pi+θ)+2*Real.pi=Real.pi+θ by ring] at he
    exact he
  unfold poissonAngleIntegral
  change (2*Real.pi)⁻¹*(∫ s in -Real.pi..Real.pi, f s)=_
  rw [hshift]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  change poissonAngleKernel ((r:ℂ)*jumpExp θ) (s+θ)*G (s+θ)=_
  rw [add_comm s θ,poissonAngleKernel_shift]

private theorem kernel_two_sided {r s : ℝ} (hr : 1/2≤r) (hr1 : r<1) (hs : |s|≤Real.pi) :
    (1-r)/((1-r)^2+s^2) ≤ radialJumpKernel r s ∧
      radialJumpKernel r s ≤ 2*(1-r)/((1-r)^2+2*s^2/Real.pi^2) := by
  have hr0 : 0≤r := by linarith
  have hp : 0<1-r := by linarith
  have h1 : |s/2|=|s|/2 := by rw [abs_div]; norm_num
  have hsin : |s|/Real.pi≤|Real.sin (s/2)| := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [h1]; linarith [Real.pi_pos]),h1]
    have h := Real.mul_le_sin (x := |s|/2) (by positivity) (by linarith)
    calc
      _ = 2/Real.pi*(|s|/2) := by ring
      _ ≤ _ := h
  have hsq := (sq_le_sq₀ (div_nonneg (abs_nonneg _) Real.pi_pos.le) (abs_nonneg _)).mpr hsin
  rw [div_pow,sq_abs,sq_abs] at hsq
  have hsq' := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (Real.abs_sin_le_abs (x := s/2))
  rw [sq_abs,sq_abs] at hsq'
  have hden1 : (1-r)^2+2*s^2/Real.pi^2 ≤ (1-r)^2+4*r*Real.sin (s/2)^2 := by
    have hm := mul_le_mul_of_nonneg_right (show (2:ℝ)≤4*r by linarith) (sq_nonneg (Real.sin (s/2)))
    have hm' := mul_le_mul_of_nonneg_left hsq (show (0:ℝ)≤2 by norm_num)
    calc
      _ = (1-r)^2+2*(s^2/Real.pi^2) := by ring
      _ ≤ (1-r)^2+2*Real.sin (s/2)^2 := add_le_add_right hm' _
      _ ≤ _ := add_le_add_right hm _
  have hden2 : (1-r)^2+4*r*Real.sin (s/2)^2 ≤ (1-r)^2+s^2 := by
    have hm := mul_le_mul_of_nonneg_right (show r≤1 by linarith) (sq_nonneg (Real.sin (s/2)))
    nlinarith
  have hdenpos : 0<(1-r)^2+4*r*Real.sin (s/2)^2 := by positivity
  rw [radialJumpKernel_formula]
  constructor
  · calc
      _ ≤ (1-r)/((1-r)^2+4*r*Real.sin (s/2)^2) :=
        div_le_div_of_nonneg_left hp.le hdenpos hden2
      _ ≤ _ := (div_le_div_iff_of_pos_right hdenpos).mpr (by nlinarith [mul_nonneg hr0 hp.le])
  · calc
      _ ≤ (1-r^2)/((1-r)^2+2*s^2/Real.pi^2) :=
        div_le_div_of_nonneg_left (by nlinarith) (by positivity) hden1
      _ ≤ _ := (div_le_div_iff_of_pos_right (by positivity)).mpr (by nlinarith [sq_nonneg (1-r)])

private theorem log_moment {h c : ℝ} (hh : 0<h) (hc : 0<c) :
    (∫ s in 0..Real.pi, s/(h^2+c*s^2))=
      (2*c)⁻¹*Real.log (1+c*Real.pi^2/h^2) := by
  let F := fun s : ℝ => (2*c)⁻¹*Real.log (h^2+c*s^2)
  have hderiv : ∀ s : ℝ, HasDerivAt F (s/(h^2+c*s^2)) s := by
    intro s
    have hp : 0<h^2+c*s^2 := by positivity
    have hd := ((hasDerivAt_id s).pow 2).const_mul c
    have hd' := hd.const_add (h^2)
    have hlog := (Real.hasDerivAt_log hp.ne').comp s hd'
    convert hlog.const_mul ((2*c)⁻¹) using 1
    dsimp
    field_simp [hc.ne',hp.ne']

  have hint : IntervalIntegrable (fun s : ℝ => s/(h^2+c*s^2)) volume 0 Real.pi :=
    (continuous_id.div (by fun_prop) (fun s => by positivity)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hint]
  dsimp [F]
  rw [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,add_zero,← mul_sub,
    ← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp [hh.ne']


private theorem even_abs_moment {h c : ℝ} (hh : 0<h) (hc : 0<c) :
    (∫ s in -Real.pi..Real.pi, |s|/(h^2+c*s^2))=
      2*((2*c)⁻¹*Real.log (1+c*Real.pi^2/h^2)) := by
  let f : ℝ→ℝ := fun s => |s|/(h^2+c*s^2)
  have hcont : Continuous f := continuous_abs.div (by fun_prop) (fun s => by positivity)
  have hi1 : IntervalIntegrable f volume (-Real.pi) 0 := hcont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable f volume 0 Real.pi := hcont.intervalIntegrable _ _
  have he : ∫ s in -Real.pi..0, f s = ∫ s in 0..Real.pi, f s := by
    have he' := intervalIntegral.integral_comp_neg (a:=0) (b:=Real.pi) f
    rw [neg_zero] at he'
    rw [← he']
    apply intervalIntegral.integral_congr
    intro s _
    simp [f]
  have hp : ∫ s in 0..Real.pi, f s = ∫ s in 0..Real.pi, s/(h^2+c*s^2) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le Real.pi_pos.le] at hs
    simp [f,abs_of_nonneg hs.1]
  change (∫ s in -Real.pi..Real.pi, f s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,he,hp,log_moment hh hc]
  ring

private theorem angle_error_identity (G : ℝ→ℝ) (hG : Continuous G) (hper : Periodic G (2*Real.pi))
    {r : ℝ} (hr : 0≤r) (hr1 : r<1) (θ : ℝ) :
    poissonAngleIntegral G ((r:ℂ)*jumpExp θ)-G θ =
      (2*Real.pi)⁻¹*(∫ s in -Real.pi..Real.pi, radialJumpKernel r s*(G (θ+s)-G θ)) := by
  have hc := radialJumpKernel_continuous hr hr1
  have hg : Continuous (fun s => G (θ+s)) := hG.comp (by fun_prop)
  have hi : IntervalIntegrable (radialJumpKernel r) volume (-Real.pi) Real.pi := hc.intervalIntegrable _ _
  have hprod : IntervalIntegrable (fun s => radialJumpKernel r s*G (θ+s)) volume (-Real.pi) Real.pi :=
    (hc.mul hg).intervalIntegrable _ _
  have hconst : IntervalIntegrable (fun s => radialJumpKernel r s*G θ) volume (-Real.pi) Real.pi :=
    hi.mul_const _
  rw [poissonLipschitz_convolution G hper]
  have hm := radialJumpKernel_mass hr hr1
  have he : G θ=(2*Real.pi)⁻¹*(∫ s in -Real.pi..Real.pi, radialJumpKernel r s*G θ) := by
    rw [intervalIntegral.integral_mul_const,← mul_assoc,hm,one_mul]
  conv_lhs => arg 2; rw [he]
  rw [← mul_sub,← intervalIntegral.integral_sub hprod hconst]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  ring

private theorem continuous_of_small_angle_lipschitz (G : ℝ→ℝ) {L : ℝ} (hL : 0≤L)
    (hlip : ∀ θ s : ℝ, |s|≤Real.pi → |G (θ-s)-G θ|≤L*|s|) : Continuous G := by
  rw [Metric.continuous_iff]
  intro θ ε hε
  let δ := min Real.pi (ε/(L+1))
  have hd : 0<δ := lt_min Real.pi_pos (by positivity)
  refine ⟨δ,hd,?_⟩
  intro x hx
  rw [Real.dist_eq] at hx ⊢
  have hπ : |θ-x|≤Real.pi := by
    rw [abs_sub_comm]
    exact hx.le.trans (min_le_left _ _)
  have hb := hlip θ (θ-x) hπ
  rw [sub_sub_cancel,abs_sub_comm θ x] at hb
  have hsmall : |x-θ| < ε/(L+1) := hx.trans_le (min_le_right _ _)
  have hh := (lt_div_iff₀ (by positivity : 0<L+1)).mp hsmall
  nlinarith [abs_nonneg (x-θ)]

/-- Math Workspace anchor: h-553041a605f68dba -/
theorem poisson_lipschitz_radial_error (G : ℝ→ℝ)
    (hper : Periodic G (2*Real.pi)) {L r : ℝ} (hL : 0≤L)
    (hlip : ∀ θ s : ℝ, |s|≤Real.pi → |G (θ-s)-G θ|≤L*|s|)
    (hr : 1/2≤r) (hr1 : r<1) (θ : ℝ) :
    |poissonAngleIntegral G ((r:ℂ)*Complex.exp ((θ:ℂ)*I))-G θ| ≤
      Real.pi*L*(1-r)/2*Real.log (1+2/(1-r)^2) := by
  have hG := continuous_of_small_angle_lipschitz G hL hlip
  let h := 1-r
  let c := 2/Real.pi^2
  have hh : 0<h := by dsimp [h]; linarith
  have hc : 0<c := by dsimp [c]; positivity
  have hr0 : 0≤r := by linarith
  let f : ℝ→ℝ := fun s => radialJumpKernel r s*(G (θ+s)-G θ)
  let M : ℝ→ℝ := fun s => (2*L*h)*(|s|/(h^2+c*s^2))
  have hfc : Continuous f := (radialJumpKernel_continuous hr0 hr1).mul
    ((hG.comp (by fun_prop : Continuous (fun s : ℝ => θ+s))).sub continuous_const)
  have hMc : Continuous M := continuous_const.mul
    (continuous_abs.div (by fun_prop) (fun s => by positivity))
  have hfi : IntervalIntegrable (fun s => |f s|) volume (-Real.pi) Real.pi := hfc.abs.intervalIntegrable _ _
  have hMi : IntervalIntegrable M volume (-Real.pi) Real.pi := hMc.intervalIntegrable _ _
  have hp : ∀ s ∈ Icc (-Real.pi) Real.pi, |f s|≤M s := by
    intro s hs
    have hs' := abs_le.mpr hs
    have hL' := hlip θ (-s) (by simpa using hs')
    rw [sub_neg_eq_add,abs_neg] at hL'
    have hk := radialJumpKernel_pos hr0 hr1 s
    have hk' := (kernel_two_sided hr hr1 hs').2
    change |radialJumpKernel r s*(G (θ+s)-G θ)|≤M s
    rw [abs_mul,abs_of_nonneg hk]
    calc
      _ ≤ (2*h/(h^2+c*s^2))*(L*|s|) := by
        apply mul_le_mul
        · convert hk' using 1; dsimp [h,c]; ring
        · exact hL'
        · exact abs_nonneg _
        · positivity
      _ = M s := by dsimp [M]; ring
  have hm := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hfi hMi hp
  have ha : |∫ s in -Real.pi..Real.pi, f s|≤∫ s in -Real.pi..Real.pi, |f s| :=
    intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
  change |poissonAngleIntegral G ((r:ℂ)*jumpExp θ)-G θ|≤_
  rw [angle_error_identity G hG hper hr0 hr1,abs_mul,abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  calc
    _ ≤ (2*Real.pi)⁻¹*(∫ s in -Real.pi..Real.pi, M s) :=
      mul_le_mul_of_nonneg_left (ha.trans hm) (by positivity)
    _ = _ := by
      change (2*Real.pi)⁻¹*(∫ s in -Real.pi..Real.pi, (2*L*h)*(|s|/(h^2+c*s^2))) = _
      rw [intervalIntegral.integral_const_mul,even_abs_moment hh hc]
      have he : 1+c*Real.pi^2/h^2=1+2/h^2 := by dsimp [c]; field_simp [Real.pi_pos.ne',hh.ne']
      rw [he]
      dsimp [c,h]
      field_simp [Real.pi_pos.ne',hh.ne']


/-- Math Workspace anchor: h-553041a605f68dba -/
theorem poisson_lipschitz_radial_sup (G : ℝ→ℝ)
    (hper : Periodic G (2*Real.pi)) {L r : ℝ} (hL : 0≤L)
    (hlip : ∀ θ s : ℝ, |s|≤Real.pi → |G (θ-s)-G θ|≤L*|s|)
    (hr : 1/2≤r) (hr1 : r<1) :
    sSup (Set.range (fun θ : ℝ =>
      |poissonAngleIntegral G ((r:ℂ)*Complex.exp ((θ:ℂ)*I))-G θ|)) ≤
      Real.pi*L*(1-r)/2*Real.log (1+2/(1-r)^2) := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨θ,rfl⟩
  exact poisson_lipschitz_radial_error G hper hL hlip hr hr1 θ

/-- Math Workspace anchor: h-553041a605f68dba -/
def poissonTriangleData (t : ℝ) : ℝ :=
  infDist t (Set.range (fun n : ℤ => (n:ℝ)*(2*Real.pi)))

private def triangleLattice : Set ℝ := Set.range (fun n : ℤ => (n:ℝ)*(2*Real.pi))

private theorem triangleLattice_zero : (0:ℝ) ∈ triangleLattice := ⟨0, by simp⟩

/-- Math Workspace anchor: h-553041a605f68dba -/
theorem poissonTriangleData_lipschitz : LipschitzWith 1 poissonTriangleData :=
  Metric.lipschitz_infDist_pt triangleLattice

/-- Math Workspace anchor: h-553041a605f68dba -/
theorem poissonTriangleData_principal {s : ℝ} (hs : |s|≤Real.pi) :
    poissonTriangleData s=|s| := by
  change infDist s triangleLattice=|s|
  apply le_antisymm
  · simpa [Real.dist_eq] using infDist_le_dist_of_mem (x:=s) triangleLattice_zero
  · apply (le_infDist ⟨0,triangleLattice_zero⟩).mpr
    intro y hy
    obtain ⟨n,rfl⟩ := hy
    rw [Real.dist_eq]
    by_cases hn : n=0
    · simp [hn]
    · have hn' : 1≤|(n:ℝ)| := by
        exact_mod_cast (Int.one_le_abs hn)
      have hmul : 2*Real.pi≤|(n:ℝ)*(2*Real.pi)| := by
        rw [abs_mul,abs_of_pos Real.two_pi_pos]
        nlinarith [mul_le_mul_of_nonneg_right hn' Real.two_pi_pos.le]
      have htri := abs_sub_abs_le_abs_sub ((n:ℝ)*(2*Real.pi)) s
      have hl := le_abs_self (|(n:ℝ)*(2*Real.pi)|-|s|)
      rw [abs_sub_comm ((n:ℝ)*(2*Real.pi)) s] at htri
      linarith

/-- Math Workspace anchor: h-553041a605f68dba -/
theorem poissonTriangleData_periodic : Periodic poissonTriangleData (2*Real.pi) := by
  intro s
  change infDist (s+2*Real.pi) triangleLattice = infDist s triangleLattice
  apply le_antisymm
  · apply (le_infDist ⟨0,triangleLattice_zero⟩).mpr
    intro y hy
    obtain ⟨n,rfl⟩ := hy
    have hm : ((n+1:ℤ):ℝ)*(2*Real.pi) ∈ triangleLattice := ⟨n+1,rfl⟩
    have h := infDist_le_dist_of_mem (x:=s+2*Real.pi) hm
    rw [Real.dist_eq,Int.cast_add,Int.cast_one] at h
    rw [Real.dist_eq]
    convert h using 2; ring
  · apply (le_infDist ⟨0,triangleLattice_zero⟩).mpr
    intro y hy
    obtain ⟨n,rfl⟩ := hy
    have hm : ((n-1:ℤ):ℝ)*(2*Real.pi) ∈ triangleLattice := ⟨n-1,rfl⟩
    have h := infDist_le_dist_of_mem (x:=s) hm
    rw [Real.dist_eq,Int.cast_sub,Int.cast_one] at h
    rw [Real.dist_eq]
    convert h using 2; ring

/-- Math Workspace anchor: h-553041a605f68dba -/
theorem poisson_triangle_radial_lower {r : ℝ} (hr : 1/2≤r) (hr1 : r<1) :
    (1-r)/(2*Real.pi)*Real.log (1+Real.pi^2/(1-r)^2) ≤
      poissonAngleIntegral poissonTriangleData (r:ℂ) := by
  let h := 1-r
  have hh : 0<h := by dsimp [h]; linarith
  have hr0 : 0≤r := by linarith
  have hgc := poissonTriangleData_lipschitz.continuous
  have hk := radialJumpKernel_continuous hr0 hr1
  let f : ℝ→ℝ := fun s => h*(|s|/(h^2+s^2))
  let g : ℝ→ℝ := fun s => radialJumpKernel r s*poissonTriangleData s
  have hf : Continuous f := continuous_const.mul (continuous_abs.div (by fun_prop) (fun s => by positivity))
  have hg : Continuous g := hk.mul hgc
  have hmono : (∫ s in -Real.pi..Real.pi, f s) ≤ ∫ s in -Real.pi..Real.pi, g s := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    intro s hs
    have hss := abs_le.mpr hs
    change h*(|s|/(h^2+s^2)) ≤ radialJumpKernel r s*poissonTriangleData s
    rw [poissonTriangleData_principal hss]
    calc
      _ = (h/(h^2+s^2))*|s| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (kernel_two_sided hr hr1 hss).1 (abs_nonneg _)
  have he := poissonLipschitz_convolution poissonTriangleData poissonTriangleData_periodic r 0
  have he' : poissonAngleIntegral poissonTriangleData (r:ℂ)=(2*Real.pi)⁻¹*(∫ s in -Real.pi..Real.pi, g s) := by
    simpa only [jumpExp,ofReal_zero,zero_mul,exp_zero,mul_one,zero_add,g] using he
  clear he
  rw [he']
  calc
    _ = (2*Real.pi)⁻¹*(∫ s in -Real.pi..Real.pi, f s) := by
      change _ = (2*Real.pi)⁻¹*(∫ s in -Real.pi..Real.pi, h*(|s|/(h^2+s^2)))
      rw [intervalIntegral.integral_const_mul]
      have hm := even_abs_moment hh (show (0:ℝ)<1 by norm_num)
      simp only [one_mul] at hm
      rw [hm]
      dsimp [h]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)

/-- Math Workspace anchor: h-553041a605f68dba -/
theorem poisson_triangle_not_linear :
    ¬ ∃ C : ℝ, ∀ᶠ (r : ℝ) in 𝓝[<] (1:ℝ),
      |poissonAngleIntegral poissonTriangleData (r:ℂ)-poissonTriangleData 0|≤C*(1-r) := by
  rintro ⟨C,hC⟩
  have hzero : poissonTriangleData 0=0 := by rw [poissonTriangleData_principal (by simp [Real.pi_pos.le]),abs_zero]
  have ht : Tendsto (fun r : ℝ => 1-r) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have ht0 : ContinuousAt (fun r : ℝ => 1-r) 1 := by fun_prop
    refine ⟨by simpa using ht0.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 (1:ℝ)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact sub_pos.mpr (show r < (1:ℝ) from hr)
  have hinv := tendsto_inv_nhdsGT_zero.comp ht
  have hlogarg : Tendsto (fun r : ℝ => 1+Real.pi^2/(1-r)^2) (𝓝[<] (1:ℝ)) atTop := by
    have hm := hinv.atTop_mul_atTop₀ hinv
    have hscale := hm.const_mul_atTop (sq_pos_of_pos Real.pi_pos)
    have ha := hscale.atTop_add (tendsto_const_nhds (x := (1:ℝ)))
    apply ha.congr'
    exact Filter.Eventually.of_forall fun r => by simp [div_eq_mul_inv,pow_two,mul_assoc,add_comm]
  have hlog := Real.tendsto_log_atTop.comp hlogarg
  have hlarge := hlog.eventually_gt_atTop (2*Real.pi*C)
  have he : ∀ᶠ r in 𝓝[<] (1:ℝ), False := by
    filter_upwards [hC,hlarge,Ioo_mem_nhdsLT (by norm_num : (1/2:ℝ)<1)] with r hc hl hr
    have hh : 0<1-r := sub_pos.mpr hr.2
    have hlow := poisson_triangle_radial_lower hr.1.le hr.2
    rw [hzero,sub_zero] at hc
    have hbound := (le_abs_self (poissonAngleIntegral poissonTriangleData (r:ℂ))).trans hc
    have h' : (1-r)/(2*Real.pi)*Real.log (1+Real.pi^2/(1-r)^2)≤C*(1-r) := hlow.trans hbound
    have hcoef : 0<(1-r)/(2*Real.pi) := by positivity
    have hcontr := mul_lt_mul_of_pos_left hl hcoef
    have heq : (1-r)/(2*Real.pi)*(2*Real.pi*C)=C*(1-r) := by field_simp [Real.pi_pos.ne']
    rw [heq] at hcontr
    exact (not_lt_of_ge h' hcontr)
  exact (he.exists).elim (fun _ h => h)

end
end MathLibrary.ComplexAnalysis
