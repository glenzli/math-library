import MathLibrary.Dynamics.PoincareRadial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Function
open scoped Topology Interval
namespace MathLibrary.Dynamics
noncomputable section

def angularE (c t : ℝ) : ℝ :=
  if c=0 then t else (Real.exp (c*t)-1)/c

theorem angularE_zero (c : ℝ) : angularE c 0=0 := by
  by_cases hc : c=0 <;> simp [angularE,hc]

theorem angularE_derivative (c t : ℝ) :
    HasDerivAt (angularE c) (Real.exp (c*t)) t := by
  by_cases hc : c=0
  · subst c
    rw [show angularE 0=id by funext u; simp [angularE],zero_mul,Real.exp_zero]
    exact hasDerivAt_id t
  · have hd : HasDerivAt (fun t : ℝ => c*t) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h := (hd.exp.sub_const 1).div_const c
    convert h using 1
    · funext u
      simp [angularE,hc]
    · field_simp [hc]

theorem angularE_smooth (c : ℝ) : ContDiff ℝ 1 (angularE c) := by
  by_cases hc : c=0
  · subst c
    rw [show angularE 0=id by funext u; simp [angularE] ]
    exact contDiff_id
  · have h : ContDiff ℝ 1 (fun t : ℝ => (Real.exp (c*t)-1)/c) :=
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).div
        contDiff_const (fun _ => hc)
    rw [show angularE c=(fun t => (Real.exp (c*t)-1)/c) by funext u; simp [angularE,hc] ]
    exact h

theorem angularE_integral (c t : ℝ) :
    (∫ u in 0..t, Real.exp (c*u))=angularE c t := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u (_ : u ∈ uIcc 0 t) => angularE_derivative c u)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
  simpa [angularE_zero] using hi

theorem angularE_add (c s t : ℝ) :
    angularE c (s+t)=angularE c s+Real.exp (c*s)*angularE c t := by
  by_cases hc : c=0
  · simp [angularE,hc]
  · simp only [angularE,hc,if_false,mul_add,Real.exp_add]
    field_simp [hc]
    ring

def variableAngle (c b : ℝ) (x : ℝ × ℝ) (t : ℝ) : ℝ :=
  t+b*(planarRadius x-1)*angularE c t
def variableAngleCurve (c b : ℝ) (x : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (radialR c x t/planarRadius x) • rotatePlane x (variableAngle c b x t)
def variableAngleField (c b : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (c*(planarRadius x-1)/planarRadius x) • x +
    (1+b*(planarRadius x-1)) • planarJ x

theorem variableAngle_derivative (c b : ℝ) (x : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (variableAngle c b x) (1+b*(radialR c x t-1)) t := by
  convert (hasDerivAt_id t).add ((angularE_derivative c t).const_mul
      (b*(planarRadius x-1))) using 1
  simp [radialR]
  ring

theorem variableAngleCurve_radius {ρ c b : ℝ} (hρ : ρ<1) {x : ℝ × ℝ} {t : ℝ}
    (h : (x,t)∈radialDomain ρ c) :
    planarRadius (variableAngleCurve c b x t)=radialR c x t := by
  have hx : 0<planarRadius x := by
    have hh := h.1.1
    linarith
  have ht : 0<radialR c x t := by
    have hh := h.2.1
    linarith
  rw [variableAngleCurve,planarRadius_smul_nonneg _ (div_nonneg ht.le hx.le),rotatePlane_radius]
  field_simp

theorem variableAngleCurve_velocity {ρ c b : ℝ} (hρ : ρ<1) {x : ℝ × ℝ} {t : ℝ}
    (h : (x,t)∈radialDomain ρ c) :
    HasDerivAt (variableAngleCurve c b x) (variableAngleField c b (variableAngleCurve c b x t)) t := by
  have hx : 0<planarRadius x := by
    have hh := h.1.1
    linarith
  have ht : 0<radialR c x t := by
    have hh := h.2.1
    linarith
  have hr := (radialR_hasDerivAt c x t).div_const (planarRadius x)
  have hθ := variableAngle_derivative c b x t
  have hv := (rotatePlane_velocity x (variableAngle c b x t)).scomp t hθ
  have hd := hr.smul hv
  convert hd using 1
  rw [variableAngleField,variableAngleCurve_radius (b:=b) hρ h,variableAngleCurve,
    planarJ_smul,smul_smul,smul_smul,smul_smul,add_comm]
  congr 1
  · rw [mul_comm (1+b*(radialR c x t-1))]
  · field_simp
    rfl

theorem variableAngle_smooth (c b : ℝ) {z : (ℝ × ℝ) × ℝ}
    (hz : 0<planarRadius z.1) :
    ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => variableAngle c b z.1 z.2) z := by
  have hr := (planarRadius_contDiffAt z.1 hz).comp z contDiffAt_fst
  have he := (angularE_smooth c).contDiffAt.comp z contDiffAt_snd
  exact contDiffAt_snd.add ((contDiffAt_const.mul (hr.sub contDiffAt_const)).mul he)

theorem variableAngleCurve_smooth {ρ c b : ℝ} (hρ : ρ<1) :
    ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ => variableAngleCurve c b z.1 z.2) (radialDomain ρ c) := by
  intro z hz
  have hx : 0<planarRadius z.1 := by
    have hh := hz.1.1
    linarith
  have hr := (planarRadius_contDiffAt z.1 hx).comp z contDiffAt_fst
  have he : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => Real.exp (c*z.2)) z :=
    Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul contDiffAt_snd)
  have hR : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => radialR c z.1 z.2) z :=
    contDiffAt_const.add ((hr.sub contDiffAt_const).mul he)
  have hθ := variableAngle_smooth c b hx
  have hc : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => Real.cos (variableAngle c b z.1 z.2)) z :=
    Real.contDiff_cos.contDiffAt.comp z hθ
  have hs : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => Real.sin (variableAngle c b z.1 z.2)) z :=
    Real.contDiff_sin.contDiffAt.comp z hθ
  have h1 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.1) z :=
    contDiffAt_fst.comp z contDiffAt_fst
  have h2 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.2) z :=
    contDiffAt_snd.comp z contDiffAt_fst
  exact ((hR.div hr hx.ne').smul (((h1.mul hc).sub (h2.mul hs)).prodMk
    ((h1.mul hs).add (h2.mul hc)))).contDiffWithinAt

theorem variableAngle_translate {ρ c b : ℝ} (hρ : ρ<1) {x : ℝ × ℝ} {s : ℝ}
    (h : (x,s)∈radialDomain ρ c) (t : ℝ) :
    variableAngle c b x s + variableAngle c b (variableAngleCurve c b x s) t =
      variableAngle c b x (s+t) := by
  unfold variableAngle
  rw [variableAngleCurve_radius hρ h,angularE_add]
  unfold radialR
  ring

theorem variableAngleR_translate {ρ c b : ℝ} (hρ : ρ<1) {x : ℝ × ℝ} {s : ℝ}
    (h : (x,s)∈radialDomain ρ c) (t : ℝ) :
    radialR c (variableAngleCurve c b x s) t=radialR c x (s+t) := by
  unfold radialR
  rw [variableAngleCurve_radius hρ h]
  unfold radialR
  rw [mul_add,Real.exp_add]
  ring

theorem variableAngleCurve_translate {ρ c b : ℝ} (hρ : ρ<1) {x : ℝ × ℝ} {s t : ℝ}
    (h : (x,s)∈radialDomain ρ c) :
    variableAngleCurve c b (variableAngleCurve c b x s) t =
      variableAngleCurve c b x (s+t) := by
  have hx : 0<planarRadius x := by
    have hh := h.1.1
    linarith
  have ht : 0<radialR c x s := by
    have hh := h.2.1
    linarith
  change (radialR c (variableAngleCurve c b x s) t / planarRadius (variableAngleCurve c b x s)) •
    rotatePlane (variableAngleCurve c b x s) (variableAngle c b (variableAngleCurve c b x s) t) =
    (radialR c x (s+t)/planarRadius x) • rotatePlane x (variableAngle c b x (s+t))
  rw [variableAngleR_translate hρ h,variableAngleCurve_radius hρ h]
  conv_lhs => arg 2; arg 1; rw [variableAngleCurve]
  rw [rotatePlane_smul,rotatePlane_add,variableAngle_translate hρ h,smul_smul]
  congr 1
  field_simp [hx.ne',ht.ne']

def variableAnnulusFlow (ρ c b : ℝ) (hρ : ρ<1) :
    C1LocalFlow (rotationAnnulus ρ) (variableAngleField c b) where
  domain := radialDomain ρ c
  curve z := variableAngleCurve c b z.1 z.2
  open_domain := (radialAnnulusFlow ρ c hρ).open_domain
  smooth := variableAngleCurve_smooth hρ
  range_mem := by
    intro z hz
    change 1-ρ<planarRadius (variableAngleCurve c b z.1 z.2) ∧
      planarRadius (variableAngleCurve c b z.1 z.2)<1+ρ
    rw [variableAngleCurve_radius hρ hz]
    exact hz.2
  initial_mem := (radialAnnulusFlow ρ c hρ).initial_mem
  initial := by
    intro x hx
    have hr : 0<planarRadius x := by
      have h := hx.1
      linarith
    have hR : radialR c x 0=planarRadius x := by simp [radialR]
    simp [variableAngleCurve,variableAngle,angularE_zero,hR,div_self hr.ne',rotatePlane]
  time_ordConnected := fun x _ => radialDomain_interval ρ c x
  velocity := fun _ _ h => variableAngleCurve_velocity hρ h
  translate_domain := by
    intro x s h t
    change (variableAngleCurve c b x s ∈ rotationAnnulus ρ ∧
      1-ρ < radialR c (variableAngleCurve c b x s) t ∧
      radialR c (variableAngleCurve c b x s) t < 1+ρ) ↔
      (x∈rotationAnnulus ρ ∧ 1-ρ<radialR c x (s+t) ∧ radialR c x (s+t)<1+ρ)
    have hmem : variableAngleCurve c b x s∈rotationAnnulus ρ := by
      change 1-ρ<planarRadius (variableAngleCurve c b x s) ∧
        planarRadius (variableAngleCurve c b x s)<1+ρ
      rw [variableAngleCurve_radius hρ h]
      exact h.2
    rw [variableAngleR_translate hρ h]
    simp [hmem,h.1]
  translate_value := fun x s t h _ => variableAngleCurve_translate hρ h


theorem variableAngleField_smooth (ρ c b : ℝ) (hρ : ρ<1) :
    ContDiffOn ℝ 1 (variableAngleField c b) (rotationAnnulus ρ) := by
  intro x hx
  have hr : 0<planarRadius x := by
    have hh := hx.1
    linarith
  have h := planarRadius_contDiffAt x hr
  have hJ : ContDiffAt ℝ 1 planarJ x :=
    (contDiffAt_snd.neg).prodMk contDiffAt_fst
  have hc : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => c*(planarRadius x-1)/planarRadius x) x :=
    (contDiffAt_const.mul (h.sub contDiffAt_const)).div h hr.ne'
  have hb : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => 1+b*(planarRadius x-1)) x :=
    contDiffAt_const.add (contDiffAt_const.mul (h.sub contDiffAt_const))
  exact ((hc.smul contDiffAt_id).add (hb.smul hJ)).contDiffWithinAt

def angleFromSection (c b s t : ℝ) := t+b*s*angularE c t

theorem angleFromSection_eq {ρ c b s t : ℝ} (hρ : ρ<1) (hs : |s|<ρ) :
    variableAngle c b (radialStart s) t=angleFromSection c b s t := by
  simp [variableAngle,angleFromSection,radialStart_radius hρ hs]

theorem variableAngleStart_curve {ρ c b s t : ℝ} (hρ : ρ<1) (hs : |s|<ρ) :
    variableAngleCurve c b (radialStart s) t =
      ((1+s*Real.exp (c*t))*Real.cos (angleFromSection c b s t),
        (1+s*Real.exp (c*t))*Real.sin (angleFromSection c b s t)) := by
  have hp : 0<1+s := by
    have := (abs_lt.mp hs).1
    linarith
  rw [variableAngleCurve,radialR,radialStart_radius hρ hs,angleFromSection_eq hρ hs]
  apply Prod.ext <;> simp [radialStart,rotatePlane,smul_eq_mul] <;>
    field_simp [hp.ne']

theorem variableAngleStart_hit {ρ c b s t : ℝ} (hρ : ρ<1) (hs : |s|<ρ)
    (ht : (radialStart s,t)∈radialDomain ρ c) :
    variableAngleCurve c b (radialStart s) t∈radialSection ρ ↔
      ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=angleFromSection c b s t := by
  have hp : 0<1+s*Real.exp (c*t) := by
    have h := ht.2.1
    simp only [radialR,radialStart_radius hρ hs,add_sub_cancel_left] at h
    linarith
  have hm := (variableAnnulusFlow ρ c b hρ).range_mem ht
  change variableAngleCurve c b (radialStart s) t∈rotationAnnulus ρ at hm
  rw [← Real.cos_eq_one_iff]
  change (0<(variableAngleCurve c b (radialStart s) t).1 ∧
    (variableAngleCurve c b (radialStart s) t).2=0 ∧
    variableAngleCurve c b (radialStart s) t∈rotationAnnulus ρ) ↔ _
  rw [and_iff_left hm,variableAngleStart_curve hρ hs]
  constructor
  · rintro ⟨hc,hsin⟩
    have hp' : 0<Real.cos (angleFromSection c b s t) := pos_of_mul_pos_right hc hp.le
    have hz : Real.sin (angleFromSection c b s t)=0 := (mul_eq_zero.mp hsin).resolve_left hp.ne'
    exact (Real.sin_eq_zero_iff_cos_eq.mp hz).resolve_right (by linarith)
  · intro h
    have hz := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inl h)
    simp [h,hz,hp]

theorem angleFromSection_zero (c b s : ℝ) : angleFromSection c b s 0=0 := by
  simp [angleFromSection,angularE_zero]

theorem variableAngle_strictMono {ρ c b : ℝ} (hb : |b| * ρ<1) {x : ℝ × ℝ}
    {a d : ℝ} (hd : ∀ t∈Icc a d, (x,t)∈radialDomain ρ c) :
    StrictMonoOn (variableAngle c b x) (Icc a d) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a d)
  · exact (fun t _ => (variableAngle_derivative c b x t).continuousAt.continuousWithinAt)
  · intro t ht
    have hdom := hd t (interior_subset ht)
    have hR := hdom.2
    have hlt : |radialR c x t-1|<ρ := abs_lt.mpr
      ⟨by linarith [hR.1],by linarith [hR.2]⟩
    have hprod : |b*(radialR c x t-1)|<1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)).trans_lt hb
    rw [(variableAngle_derivative c b x t).deriv]
    linarith [(abs_lt.mp hprod).1]

theorem variableAngle_first_hit {ρ c b s τ : ℝ} (hρ : ρ<1) (hb : |b| * ρ<1)
    (hs : |s|<ρ) (hτ : 0<τ) (hdom : (radialStart s,τ)∈radialDomain ρ c)
    (hangle : angleFromSection c b s τ=2*Real.pi) :
    (∀ t∈Icc 0 τ, (radialStart s,t)∈radialDomain ρ c) ∧
    variableAngleCurve c b (radialStart s) τ∈radialSection ρ ∧
    ∀ t, 0<t → t<τ → variableAngleCurve c b (radialStart s) t∉radialSection ρ := by
  have h0 : (radialStart s,0)∈radialDomain ρ c :=
    (radialAnnulusFlow ρ c hρ).initial_mem _ (radialStart_mem hρ hs)
  have hseg := (ordConnected_iff.mp (radialDomain_interval ρ c (radialStart s))) _ h0 _ hdom hτ.le
  have hmono := variableAngle_strictMono (c:=c) (x:=radialStart s) hb hseg
  refine ⟨hseg,(variableAngleStart_hit hρ hs hdom).mpr ⟨1,by simp [hangle]⟩,?_⟩
  intro t ht ht₂ hh
  have htmem : t∈Icc 0 τ := ⟨ht.le,ht₂.le⟩
  have hlt₁ := hmono (show (0:ℝ)∈Icc 0 τ from ⟨le_rfl,hτ.le⟩) htmem ht
  have hlt₂ := hmono htmem (show τ∈Icc 0 τ from ⟨hτ.le,le_rfl⟩) ht₂
  rw [angleFromSection_eq hρ hs,angleFromSection_eq hρ hs,angleFromSection_zero] at hlt₁
  rw [angleFromSection_eq hρ hs,angleFromSection_eq hρ hs,hangle] at hlt₂
  exact radial_no_early_hit _ hlt₁ hlt₂ ((variableAngleStart_hit hρ hs (hseg htmem)).mp hh)

theorem variableAngle_center (ρ c b : ℝ) (hρ : 0<ρ) (hρ1 : ρ<1) :
    let p := radialStart 0
    let Φ := variableAnnulusFlow ρ c b hρ1
    (p,2*Real.pi)∈Φ.domain ∧ Φ.curve (p,2*Real.pi)=p ∧
      variableAngleField c b p=(0,1) := by
  dsimp only
  have hz : |(0:ℝ)|<ρ := by simpa using hρ
  refine ⟨((radialStart_domain hρ1).mpr ⟨hz,by simpa using hρ⟩).2,?_,?_⟩
  · change variableAngleCurve c b (radialStart 0) (2*Real.pi)=radialStart 0
    rw [variableAngleStart_curve hρ1 hz]
    simp [angleFromSection,radialStart]
  · rw [variableAngleField,radialStart_radius hρ1 hz]
    norm_num [planarJ,radialStart]


def positiveHalfPlane : Set (ℝ × ℝ) := {x | 0<x.1}

set_option maxHeartbeats 1000000 in
theorem variableAngle_actual_return (ρ c b : ℝ) (hρ : 0<ρ) (hρ1 : ρ<1)
    (hb : |b| * ρ<1) :
    let Φ := variableAnnulusFlow ρ c b hρ1
    ∃ B : PoincareBranch Φ (radialStart 0) (2*Real.pi) positiveHalfPlane Prod.snd,
      ∀ᶠ s in 𝓝 (0:ℝ), |s|<ρ ∧ radialStart s∈B.states ∧
        angleFromSection c b s (B.time (radialStart s))=2*Real.pi ∧
        0<B.time (radialStart s) ∧
        (∀ t∈Icc 0 (B.time (radialStart s)), (radialStart s,t)∈Φ.domain) ∧
        Φ.curve (radialStart s,B.time (radialStart s))∈radialSection ρ ∧
        (∀ t, 0<t → t<B.time (radialStart s) →
          Φ.curve (radialStart s,t)∉radialSection ρ) ∧
        B.returnMap (radialStart s)=radialStart (s*Real.exp (c*B.time (radialStart s))) := by
  dsimp only
  let Φ := variableAnnulusFlow ρ c b hρ1
  let p := radialStart 0
  let T := 2*Real.pi
  have ⟨hpT,hp,hv⟩ := variableAngle_center ρ c b hρ hρ1
  have hN : IsOpen positiveHalfPlane := isOpen_lt continuous_const continuous_fst
  have hNp : p∈positiveHalfPlane := by norm_num [p,positiveHalfPlane,radialStart]
  have hh : ContDiffOn ℝ 1 (Prod.snd : ℝ × ℝ → ℝ) positiveHalfPlane :=
    contDiff_snd.contDiffOn
  have ht : fderiv ℝ (Prod.snd : ℝ × ℝ→ℝ) p (variableAngleField c b p)=1 := by
    have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=p)
    change fderiv ℝ (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) p _ = _
    rw [hd.fderiv,hv]
    rfl
  obtain ⟨B,_,_,_⟩ := poincare_return_branch Φ p T (by dsimp [T]; positivity) hpT hp positiveHalfPlane hN hNp
    Prod.snd hh rfl (by rw [ht]; norm_num)
  let τ : ℝ→ℝ := fun s => B.time (radialStart s)
  have hq : Continuous radialStart := (continuous_const.add continuous_id).prodMk continuous_const
  have hq0 : radialStart 0=p := rfl
  have hτ0 : τ 0=T := B.time_center
  have hτ : ContinuousAt τ 0 :=
    (B.time_smooth.contDiffAt (B.open_states.mem_nhds B.center_mem)).continuousAt.comp (f:=radialStart) (x:=(0:ℝ)) hq.continuousAt
  have hθ : ContinuousAt (fun s : ℝ => angleFromSection c b s (τ s)) 0 :=
    hτ.add ((continuous_const.mul continuous_id).continuousAt.mul
      ((angularE_smooth c).continuous.continuousAt.comp hτ))
  have hθ0 : angleFromSection c b 0 (τ 0)=T := by simp [angleFromSection,hτ0]
  have e1 : ∀ᶠ s : ℝ in 𝓝 0, |s|<ρ :=
    continuous_abs.continuousAt.eventually_lt continuous_const.continuousAt (by simpa using hρ)
  have e2 : ∀ᶠ s in 𝓝 (0:ℝ), radialStart s∈B.states :=
    hq.continuousAt.eventually_mem (B.open_states.mem_nhds B.center_mem)
  have e3 : ∀ᶠ s in 𝓝 (0:ℝ), angleFromSection c b s (τ s)∈Ioo (T-Real.pi) (T+Real.pi) :=
    hθ.eventually_mem (by rw [hθ0]; exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  refine ⟨B,?_⟩
  filter_upwards [e1,e2,e3] with s hs hBs hθwin
  have htime := B.time_mem (radialStart s) hBs
  have hdom := (B.valid (radialStart s) hBs _ htime).1
  have hqhit := B.returnMap_mem_section (radialStart s) hBs
  have hposx : 0<(B.returnMap (radialStart s)).1 := hqhit.1
  have hzeroy : (B.returnMap (radialStart s)).2=0 := hqhit.2
  have hmem : Φ.curve (radialStart s,τ s)∈rotationAnnulus ρ := Φ.range_mem hdom
  have hsect : variableAngleCurve c b (radialStart s) (τ s)∈radialSection ρ := by
    change 0<(B.returnMap (radialStart s)).1 ∧ (B.returnMap (radialStart s)).2=0 ∧
      Φ.curve (radialStart s,τ s)∈rotationAnnulus ρ
    exact ⟨hposx,hzeroy,hmem⟩
  have hhit := (variableAngleStart_hit hρ1 hs hdom).mp hsect
  have heq := radialReturn_unique_window (t:=angleFromSection c b s (τ s)) 1
    (by simpa [T] using hθwin.1) (by simpa [T] using hθwin.2) hhit
  have heq' : angleFromSection c b s (τ s)=2*Real.pi := by simpa using heq
  have hpos : 0<τ s := by
    have hδ := B.δ_lt
    have ht' := htime.1
    change 0<B.time (radialStart s)
    linarith
  obtain ⟨hseg,hend,hfirst⟩ := variableAngle_first_hit hρ1 hb hs hpos hdom heq'
  refine ⟨hs,hBs,heq',hpos,hseg,hend,hfirst,?_⟩
  change variableAngleCurve c b (radialStart s) (τ s)=_
  rw [variableAngleStart_curve hρ1 hs,heq']
  simp [radialStart,τ]

set_option maxHeartbeats 1000000 in
/-- Math Workspace anchor: h-d71c0ea9ad89f054
The time and radial coordinate derivatives of an actual positive
section return for the continuously varying angular velocity. -/
theorem poincare_variable_angle_exercise (ρ c b : ℝ) (hρ : 0<ρ) (hρ1 : ρ<1)
    (hb : |b| * ρ<1) :
    let Φ := variableAnnulusFlow ρ c b hρ1
    let T := 2*Real.pi
    ∃ B : PoincareBranch Φ (radialStart 0) T positiveHalfPlane Prod.snd,
      let τ : ℝ → ℝ := fun s => B.time (radialStart s)
      let g : ℝ → ℝ := fun s => (B.returnMap (radialStart s)).1-1
      τ 0=T ∧ HasDerivAt τ (-b*angularE c T) 0 ∧
      HasDerivAt g (Real.exp (c*T)) 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), radialStart s∈B.states ∧
        τ s+b*s*angularE c (τ s)=T ∧ g s=s*Real.exp (c*τ s) ∧
        0<τ s ∧ (∀ t∈Icc 0 (τ s), (radialStart s,t)∈Φ.domain) ∧
        Φ.curve (radialStart s,τ s)∈radialSection ρ ∧
        (∀ t, 0<t → t<τ s → Φ.curve (radialStart s,t)∉radialSection ρ)) ∧
      (c=0 → ∀ᶠ s in 𝓝 (0:ℝ), τ s=T/(1+b*s) ∧ g s=s) := by
  dsimp only
  obtain ⟨B,hB⟩ := variableAngle_actual_return ρ c b hρ hρ1 hb
  let τ : ℝ→ℝ := fun s => B.time (radialStart s)
  let g : ℝ→ℝ := fun s => (B.returnMap (radialStart s)).1-1
  let T := 2*Real.pi
  have hτ0 : τ 0=T := B.time_center
  have hq : HasDerivAt radialStart (1,0) 0 := by
    exact ((hasDerivAt_id (0:ℝ)).const_add 1).prodMk (hasDerivAt_const 0 (0:ℝ))
  have hτd : HasDerivAt τ (fderiv ℝ B.time (radialStart 0) (1,0)) 0 :=
    ((B.time_smooth.contDiffAt (B.open_states.mem_nhds B.center_mem)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hq
  let d := fderiv ℝ B.time (radialStart 0) (1,0)
  have hE : HasDerivAt (fun s => angularE c (τ s)) (Real.exp (c*T)*d) 0 := by
    have h := (angularE_derivative c (τ 0)).comp 0 hτd
    simpa [hτ0,d] using h
  have hdEq : HasDerivAt (fun s : ℝ => τ s+b*s*angularE c (τ s))
      (d+b*angularE c T) 0 := by
    have h := hτd.add (((hasDerivAt_id (0:ℝ)).const_mul b).mul hE)
    simpa [hτ0,d] using h
  have heq : (fun s : ℝ => τ s+b*s*angularE c (τ s)) =ᶠ[𝓝 0] fun _=>T :=
    hB.mono (fun _ hs => hs.2.2.1)
  have hz := (hdEq.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const 0 T)
  have hd : d=-b*angularE c T := by
    change d+b*angularE c T=0 at hz
    linarith
  have hτd' : HasDerivAt τ (-b*angularE c T) 0 := by simpa only [← hd] using hτd
  have hretEq : g =ᶠ[𝓝 0] fun s => s*Real.exp (c*τ s) := by
    filter_upwards [hB] with s hs
    dsimp [g,τ]
    rw [hs.2.2.2.2.2.2.2]
    simp [radialStart]
  have hret : HasDerivAt (fun s : ℝ => s*Real.exp (c*τ s)) (Real.exp (c*T)) 0 := by
    have h := (hasDerivAt_id (0:ℝ)).mul ((hτd'.const_mul c).exp)
    simpa [hτ0] using h
  refine ⟨B,hτ0,hτd',hret.congr_of_eventuallyEq hretEq,?_,?_⟩
  · filter_upwards [hB,hretEq] with s hs hg
    exact ⟨hs.2.1,hs.2.2.1,hg,hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.1⟩
  · intro hc
    have hnear : ∀ᶠ s : ℝ in 𝓝 0, 1+b*s≠0 :=
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_ne
        (by norm_num : 1+b*0≠0))
    filter_upwards [heq,hretEq,hnear] with s hs hg hn
    have hEs : angularE c (τ s)=τ s := by simp [angularE,hc]
    have hs' : τ s+b*s*τ s=T := by simpa [hEs] using hs
    refine ⟨(eq_div_iff hn).mpr ?_,?_⟩
    · linarith
    · simpa [hc] using hg


theorem angularE_zero_parameter (t : ℝ) : angularE 0 t=t := by simp [angularE]
theorem angularE_nonzero_parameter (c t : ℝ) (hc : c≠0) :
    angularE c t=(Real.exp (c*t)-1)/c := by simp [angularE,hc]

end
end MathLibrary.Dynamics
