import MathLibrary.Dynamics.PoincareRotation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Filter Function
open scoped Topology
namespace MathLibrary.Dynamics
noncomputable section

def radialR (c : ℝ) (x : ℝ × ℝ) (t : ℝ) :=
  1+(planarRadius x-1)*Real.exp (c*t)
def radialCurve (c : ℝ) (x : ℝ × ℝ) (t : ℝ) :=
  (radialR c x t / planarRadius x) • rotatePlane x t
def radialField (c : ℝ) (x : ℝ × ℝ) :=
  (c*(planarRadius x-1)/planarRadius x) • x + planarJ x
def radialDomain (ρ c : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {z | z.1 ∈ rotationAnnulus ρ ∧ 1-ρ<radialR c z.1 z.2 ∧ radialR c z.1 z.2<1+ρ}

theorem planarRadius_smul_nonneg (a : ℝ) (ha : 0≤a) (x : ℝ × ℝ) :
    planarRadius (a • x) = a * planarRadius x := by
  unfold planarRadius
  change Real.sqrt ((a*x.1)^2+(a*x.2)^2) = a*Real.sqrt (x.1^2+x.2^2)
  rw [show (a*x.1)^2+(a*x.2)^2 = a^2*(x.1^2+x.2^2) by ring,
    Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]

theorem rotatePlane_smul (a : ℝ) (x : ℝ × ℝ) (t : ℝ) :
    rotatePlane (a • x) t = a • rotatePlane x t := by
  apply Prod.ext <;> simp [rotatePlane,smul_eq_mul] <;> ring

theorem planarJ_smul (a : ℝ) (x : ℝ × ℝ) : planarJ (a • x) = a • planarJ x := by
  apply Prod.ext <;> simp [planarJ,smul_eq_mul]

theorem planarRadius_contDiffAt (x : ℝ × ℝ) (h : 0<planarRadius x) :
    ContDiffAt ℝ 1 planarRadius x := by
  have hn : x.1^2+x.2^2 ≠ 0 := by
    intro he
    simp [planarRadius,he] at h
  exact (Real.contDiffAt_sqrt hn).comp x
    ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2))

theorem radialR_continuous (c : ℝ) : Continuous (fun z : (ℝ × ℝ) × ℝ => radialR c z.1 z.2) :=
  continuous_const.add (((planarRadius_continuous.comp continuous_fst).sub continuous_const).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)))

theorem radialR_hasDerivAt (c : ℝ) (x : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (radialR c x) (c*(radialR c x t-1)) t := by
  have hx : HasDerivAt (fun t : ℝ => c*t) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  convert (hx.exp.const_mul (planarRadius x-1)).const_add 1 using 1
  simp [radialR]
  ring

theorem radialCurve_radius {ρ c : ℝ} (hρ : ρ<1) {x : ℝ × ℝ} {t : ℝ}
    (h : (x,t)∈radialDomain ρ c) : planarRadius (radialCurve c x t)=radialR c x t := by
  have hx : 0<planarRadius x := by
    have hh := h.1.1
    linarith
  have ht : 0<radialR c x t := by
    have hh := h.2.1
    linarith
  rw [radialCurve,planarRadius_smul_nonneg _ (div_nonneg ht.le hx.le),rotatePlane_radius]
  field_simp

theorem radialCurve_velocity {ρ c : ℝ} (hρ : ρ<1) {x : ℝ × ℝ} {t : ℝ}
    (h : (x,t)∈radialDomain ρ c) :
    HasDerivAt (radialCurve c x) (radialField c (radialCurve c x t)) t := by
  have hx : 0<planarRadius x := by
    have hh := h.1.1
    linarith
  have ht : 0<radialR c x t := by
    have hh := h.2.1
    linarith
  have hd := ((radialR_hasDerivAt c x t).div_const (planarRadius x)).smul
    (rotatePlane_velocity x t)
  convert hd using 1
  rw [radialField,radialCurve_radius hρ h,radialCurve,planarJ_smul,smul_smul]
  rw [add_comm]
  congr 1
  field_simp

theorem radialCurve_smooth {ρ c : ℝ} (hρ : ρ<1) :
    ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ => radialCurve c z.1 z.2) (radialDomain ρ c) := by
  intro z hz
  have hx : 0<planarRadius z.1 := by
    have hh := hz.1.1
    linarith
  have hr := (planarRadius_contDiffAt z.1 hx).comp z contDiffAt_fst
  have he : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => Real.exp (c*z.2)) z :=
    Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul contDiffAt_snd)
  have hR : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => radialR c z.1 z.2) z :=
    contDiffAt_const.add ((hr.sub contDiffAt_const).mul he)
  have hc : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => Real.cos z.2) z :=
    Real.contDiff_cos.contDiffAt.comp z contDiffAt_snd
  have hs : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => Real.sin z.2) z :=
    Real.contDiff_sin.contDiffAt.comp z contDiffAt_snd
  have h1 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.1) z :=
    contDiffAt_fst.comp z contDiffAt_fst
  have h2 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.2) z :=
    contDiffAt_snd.comp z contDiffAt_fst
  exact ((hR.div hr hx.ne').smul (((h1.mul hc).sub (h2.mul hs)).prodMk
    ((h1.mul hs).add (h2.mul hc)))).contDiffWithinAt

theorem radialR_translate {ρ c : ℝ} (hρ : ρ<1) {x : ℝ × ℝ} {s : ℝ}
    (h : (x,s)∈radialDomain ρ c) (t : ℝ) :
    radialR c (radialCurve c x s) t = radialR c x (s+t) := by
  unfold radialR
  rw [radialCurve_radius hρ h]
  unfold radialR
  rw [mul_add,Real.exp_add]
  ring

theorem radialCurve_translate {ρ c : ℝ} (hρ : ρ<1) {x : ℝ × ℝ} {s t : ℝ}
    (h : (x,s)∈radialDomain ρ c) :
    radialCurve c (radialCurve c x s) t = radialCurve c x (s+t) := by
  have hx : 0<planarRadius x := by
    have hh := h.1.1
    linarith
  have ht : 0<radialR c x s := by
    have hh := h.2.1
    linarith
  change (radialR c (radialCurve c x s) t / planarRadius (radialCurve c x s)) •
    rotatePlane (radialCurve c x s) t = (radialR c x (s+t)/planarRadius x) • rotatePlane x (s+t)
  rw [radialR_translate hρ h,radialCurve_radius hρ h]
  rw [radialCurve]
  rw [rotatePlane_smul,rotatePlane_add,smul_smul]
  congr 1
  field_simp [hx.ne',ht.ne']

theorem radialDomain_interval (ρ c : ℝ) (x : ℝ × ℝ) :
    OrdConnected {t | (x,t)∈radialDomain ρ c} := by
  rw [ordConnected_iff]
  intro a ha b hb hab t ht
  have hx := ha.1
  have ha' := ha.2
  have hb' := hb.2
  have e : min (Real.exp (c*a)) (Real.exp (c*b)) ≤ Real.exp (c*t) ∧
      Real.exp (c*t) ≤ max (Real.exp (c*a)) (Real.exp (c*b)) := by
    rcases le_or_gt 0 c with hc|hc
    · exact ⟨le_trans (min_le_left _ _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 hc)),
      le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hc)) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 hc.le)),
      le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.1 hc.le)) (le_max_left _ _)⟩
  refine ⟨hx,?_⟩
  change 1-ρ < radialR c x t ∧ radialR c x t < 1+ρ
  simp only [radialR] at ha' hb' ⊢
  rcases le_total (Real.exp (c*a)) (Real.exp (c*b)) with he|he
  · rw [min_eq_left he,max_eq_right he] at e
    rcases le_or_gt 0 (planarRadius x-1) with hr|hr
    · exact ⟨ha'.1.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left e.1 hr) _),
      (add_le_add_right (mul_le_mul_of_nonneg_left e.2 hr) _).trans_lt hb'.2⟩
    · exact ⟨hb'.1.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left e.2 hr.le) _),
      (add_le_add_right (mul_le_mul_of_nonpos_left e.1 hr.le) _).trans_lt ha'.2⟩
  · rw [min_eq_right he,max_eq_left he] at e
    rcases le_or_gt 0 (planarRadius x-1) with hr|hr
    · exact ⟨hb'.1.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left e.1 hr) _),
      (add_le_add_right (mul_le_mul_of_nonneg_left e.2 hr) _).trans_lt ha'.2⟩
    · exact ⟨ha'.1.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left e.2 hr.le) _),
      (add_le_add_right (mul_le_mul_of_nonpos_left e.1 hr.le) _).trans_lt hb'.2⟩

def radialAnnulusFlow (ρ c : ℝ) (hρ : ρ<1) :
    C1LocalFlow (rotationAnnulus ρ) (radialField c) where
  domain := radialDomain ρ c
  curve z := radialCurve c z.1 z.2
  open_domain := by
    have ha : IsOpen (rotationAnnulus ρ) :=
      (isOpen_lt continuous_const planarRadius_continuous).inter
       (isOpen_lt planarRadius_continuous continuous_const)
    exact (ha.preimage continuous_fst).inter
      ((isOpen_lt continuous_const (radialR_continuous c)).inter
      (isOpen_lt (radialR_continuous c) continuous_const))
  smooth := radialCurve_smooth hρ
  range_mem := by
    intro z hz
    change 1-ρ<planarRadius (radialCurve c z.1 z.2) ∧ planarRadius (radialCurve c z.1 z.2)<1+ρ
    rw [radialCurve_radius hρ hz]
    exact hz.2
  initial_mem := by
    intro x hx
    refine ⟨hx,?_⟩
    simpa [radialR] using hx
  initial := by
    intro x hx
    have hr : 0<planarRadius x := by
      have h := hx.1
      linarith
    have hR : radialR c x 0=planarRadius x := by simp [radialR]
    simp [radialCurve,hR,div_self hr.ne',rotatePlane]
  time_ordConnected := fun x _ => radialDomain_interval ρ c x
  velocity := fun _ _ h => radialCurve_velocity hρ h
  translate_domain := by
    intro x s h t
    change (radialCurve c x s ∈ rotationAnnulus ρ ∧
      1-ρ < radialR c (radialCurve c x s) t ∧ radialR c (radialCurve c x s) t < 1+ρ) ↔
      (x∈rotationAnnulus ρ ∧ 1-ρ<radialR c x (s+t) ∧ radialR c x (s+t)<1+ρ)
    have hmem : radialCurve c x s∈rotationAnnulus ρ := by
      change 1-ρ<planarRadius (radialCurve c x s) ∧ planarRadius (radialCurve c x s)<1+ρ
      rw [radialCurve_radius hρ h]
      exact h.2
    rw [radialR_translate hρ h]
    simp [hmem,h.1]
  translate_value := fun x s t h _ => radialCurve_translate hρ h


theorem radialField_smooth (ρ c : ℝ) (hρ : ρ<1) :
    ContDiffOn ℝ 1 (radialField c) (rotationAnnulus ρ) := by
  intro x hx
  have hr : 0<planarRadius x := by
    have hh := hx.1
    linarith
  have h := planarRadius_contDiffAt x hr
  have hJ : ContDiffAt ℝ 1 planarJ x :=
    (contDiffAt_snd.neg).prodMk contDiffAt_fst
  have hcoef : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => c*(planarRadius x-1)/planarRadius x) x :=
    (contDiffAt_const.mul (h.sub contDiffAt_const)).div h hr.ne'
  exact ((hcoef.smul contDiffAt_id).add hJ).contDiffWithinAt

def radialStart (s : ℝ) : ℝ × ℝ := (1+s,0)
def radialSection (ρ : ℝ) : Set (ℝ × ℝ) :=
  {x | 0<x.1 ∧ x.2=0 ∧ x∈rotationAnnulus ρ}

theorem radialStart_radius {ρ s : ℝ} (hρ : ρ<1) (hs : |s|<ρ) :
    planarRadius (radialStart s)=1+s := by
  have hp : 0≤1+s := by
    have := (abs_lt.mp hs).1
    linarith
  simpa [radialStart,planarRadius] using Real.sqrt_sq hp

theorem radialStart_mem {ρ s : ℝ} (hρ : ρ<1) (hs : |s|<ρ) :
    radialStart s∈rotationAnnulus ρ := by
  change 1-ρ<planarRadius (radialStart s) ∧ planarRadius (radialStart s)<1+ρ
  rw [radialStart_radius hρ hs]
  exact ⟨by linarith [(abs_lt.mp hs).1],by linarith [(abs_lt.mp hs).2]⟩


theorem radialStart_domain {ρ c s t : ℝ} (hρ : ρ<1) :
    (0<1+s ∧ (radialStart s,t)∈radialDomain ρ c) ↔
      |s|<ρ ∧ |s| *Real.exp (c*t)<ρ := by
  constructor
  · rintro ⟨hp,h⟩
    have hr : planarRadius (radialStart s)=1+s := by
      simpa [radialStart,planarRadius] using Real.sqrt_sq hp.le
    have h₁ := h.1
    change 1-ρ<planarRadius (radialStart s) ∧ planarRadius (radialStart s)<1+ρ at h₁
    rw [hr] at h₁
    have h₂ := h.2
    change 1-ρ<radialR c (radialStart s) t ∧ radialR c (radialStart s) t<1+ρ at h₂
    simp only [radialR,hr,add_sub_cancel_left] at h₂
    refine ⟨abs_lt.mpr ⟨by linarith [h₁.1],by linarith [h₁.2]⟩,?_⟩
    rw [← abs_of_pos (Real.exp_pos (c*t)),← abs_mul]
    exact abs_lt.mpr ⟨by linarith [h₂.1],by linarith [h₂.2]⟩
  · rintro ⟨hs,ht⟩
    have hp : 0<1+s := by
      have := (abs_lt.mp hs).1
      linarith
    refine ⟨hp,radialStart_mem hρ hs,?_⟩
    change 1-ρ<radialR c (radialStart s) t ∧ radialR c (radialStart s) t<1+ρ
    simp only [radialR,radialStart_radius hρ hs,add_sub_cancel_left]
    rw [← abs_of_pos (Real.exp_pos (c*t)),← abs_mul] at ht
    exact ⟨by linarith [(abs_lt.mp ht).1],by linarith [(abs_lt.mp ht).2]⟩

theorem radialStart_curve {ρ c s t : ℝ} (hρ : ρ<1) (hs : |s|<ρ) :
    radialCurve c (radialStart s) t =
      ((1+s*Real.exp (c*t))*Real.cos t,(1+s*Real.exp (c*t))*Real.sin t) := by
  have hp : 0<1+s := by
    have := (abs_lt.mp hs).1
    linarith
  rw [radialCurve,radialR,radialStart_radius hρ hs]
  apply Prod.ext <;> simp [radialStart,rotatePlane,smul_eq_mul] <;>
    field_simp [hp.ne']

theorem radialStart_section_hit {ρ c s t : ℝ} (hρ : ρ<1) (hs : |s|<ρ)
    (ht : (radialStart s,t)∈radialDomain ρ c) :
    radialCurve c (radialStart s) t∈radialSection ρ ↔
      ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=t := by
  have hp : 0<1+s*Real.exp (c*t) := by
    have h := ht.2.1
    simp only [radialR,radialStart_radius hρ hs,add_sub_cancel_left] at h
    linarith
  have hm := (radialAnnulusFlow ρ c hρ).range_mem ht
  change radialCurve c (radialStart s) t∈rotationAnnulus ρ at hm
  rw [← Real.cos_eq_one_iff]
  change (0<(radialCurve c (radialStart s) t).1 ∧
    (radialCurve c (radialStart s) t).2=0 ∧ radialCurve c (radialStart s) t∈rotationAnnulus ρ) ↔ _
  rw [and_iff_left hm]
  rw [radialStart_curve hρ hs]
  constructor
  · rintro ⟨hc,hsin⟩
    have hp' : 0<Real.cos t := pos_of_mul_pos_right hc hp.le
    have hz : Real.sin t=0 := (mul_eq_zero.mp hsin).resolve_left hp.ne'
    exact (Real.sin_eq_zero_iff_cos_eq.mp hz).resolve_right (by linarith)
  · intro h
    have hz := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inl h)
    simp [h,hz,hp]

theorem radialStart_full_turn {ρ c s : ℝ} (hρ : ρ<1) (hs : |s|<ρ) :
    radialCurve c (radialStart s) (2*Real.pi) =
      radialStart (Real.exp (c*(2*Real.pi))*s) := by
  rw [radialStart_curve hρ hs]
  simp [radialStart,Real.cos_two_pi,Real.sin_two_pi]; ring

theorem radialStart_two_turns {ρ c s : ℝ} (hρ : ρ<1) (hs : |s|<ρ) :
    radialCurve c (radialStart s) (4*Real.pi) =
      radialStart (Real.exp (c*(2*Real.pi))^2*s) := by
  rw [radialStart_curve hρ hs]
  have he : Real.exp (c*(4*Real.pi))=Real.exp (c*(2*Real.pi))^2 := by
    rw [show c*(4*Real.pi)=c*(2*Real.pi)+c*(2*Real.pi) by ring,Real.exp_add,pow_two]
  have hcos : Real.cos (4*Real.pi)=1 := by
    rw [show 4*Real.pi=2*Real.pi+2*Real.pi by ring,Real.cos_add_two_pi,Real.cos_two_pi]
  have hsin : Real.sin (4*Real.pi)=0 := by
    rw [show 4*Real.pi=2*Real.pi+2*Real.pi by ring,Real.sin_add_two_pi,Real.sin_two_pi]
  simp [radialStart,hcos,hsin,he]; ring

theorem radial_no_early_hit (t : ℝ) (ht : 0<t) (hT : t<2*Real.pi) :
    ¬∃ k : ℤ, (k:ℝ)*(2*Real.pi)=t := by
  rintro ⟨k,hk⟩
  have hkp : (0:ℝ)<k := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (by positivity : 0≤2*Real.pi)]
  have hki : (1:ℤ)≤k := by exact_mod_cast hkp
  have hk' : (1:ℝ)≤k := by exact_mod_cast hki
  nlinarith [mul_le_mul_of_nonneg_right hk' (by positivity : 0≤2*Real.pi)]

theorem radialReturn_exact_domain (ρ c s : ℝ) (hρ : ρ<1) (hs : |s|<ρ) (n : ℕ) :
    (∀ t∈Icc 0 ((n:ℝ)*(2*Real.pi)), (radialStart s,t)∈radialDomain ρ c) ↔
      |s| *Real.exp (c*((n:ℝ)*(2*Real.pi)))<ρ := by
  have hP : 0<1+s := by
    have := (abs_lt.mp hs).1
    linarith
  have hn : 0≤(n:ℝ)*(2*Real.pi) := by positivity
  constructor
  · intro h
    exact ((radialStart_domain hρ).mp ⟨hP,h _ ⟨hn,le_rfl⟩⟩).2
  · intro h
    have hzero : (radialStart s,0)∈radialDomain ρ c :=
      ((radialStart_domain hρ).mpr ⟨hs,by simpa using hs⟩).2
    have hlast : (radialStart s,(n:ℝ)*(2*Real.pi))∈radialDomain ρ c :=
      ((radialStart_domain hρ).mpr ⟨hs,h⟩).2
    exact (ordConnected_iff.mp (radialDomain_interval ρ c (radialStart s))) _ hzero _ hlast hn

theorem radialReturn_scaling (c s : ℝ) :
    let m := Real.exp (c*(2*Real.pi))
    (HasDerivAt (fun s : ℝ => m*s) m 0) ∧
    (c<0 → Tendsto (fun n : ℕ => m^n*s) atTop (𝓝 0)) ∧
    (c=0 → ∀ n : ℕ, m^n*s=s) ∧
    (0<c → s≠0 → ∀ ρ : ℝ, ∃ n : ℕ, ρ≤|m^n*s|) := by
  dsimp
  refine ⟨by simpa using (hasDerivAt_id (0:ℝ)).const_mul (Real.exp (c*(2*Real.pi))),?_,?_,?_⟩
  · intro hc
    have hm := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hc (by positivity : 0<2*Real.pi))
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hm).mul tendsto_const_nhds
  · intro hc n
    simp [hc]
  · intro hc hs ρ
    have hm := Real.one_lt_exp_iff.mpr (mul_pos hc (by positivity : 0<2*Real.pi))
    have h := (tendsto_pow_atTop_atTop_of_one_lt hm).atTop_mul_const (abs_pos.mpr hs)
    obtain ⟨n,hn⟩ := (eventually_atTop.mp (h.eventually_ge_atTop ρ))
    refine ⟨n,?_⟩
    rw [abs_mul,abs_pow,abs_of_pos (Real.exp_pos _)]
    exact hn n le_rfl


theorem radialReturn_unique_window {t : ℝ} (n : ℤ)
    (hlo : (n:ℝ)*(2*Real.pi)-Real.pi<t) (hhi : t<(n:ℝ)*(2*Real.pi)+Real.pi)
    (ht : ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=t) :
    t=(n:ℝ)*(2*Real.pi) := by
  obtain ⟨k,hk⟩ := ht
  have hkn : k=n := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have hi : k+1≤n := by omega
      have hr : (k:ℝ)+1≤n := by exact_mod_cast hi
      nlinarith [mul_le_mul_of_nonneg_right hr (by positivity : 0≤2*Real.pi),Real.pi_pos]
    · have hi : n+1≤k := by omega
      have hr : (n:ℝ)+1≤k := by exact_mod_cast hi
      nlinarith [mul_le_mul_of_nonneg_right hr (by positivity : 0≤2*Real.pi),Real.pi_pos]
  simpa [hkn] using hk.symm

theorem radialReturn_every_turn {ρ c s : ℝ} (hρ : ρ<1) (hs : |s|<ρ) (n : ℕ) :
    radialCurve c (radialStart s) ((n:ℝ)*(2*Real.pi)) =
      radialStart (Real.exp (c*(2*Real.pi))^n*s) := by
  rw [radialStart_curve hρ hs]
  have hcos : Real.cos ((n:ℝ)*(2*Real.pi))=1 := by
    simp
  have hsin : Real.sin ((n:ℝ)*(2*Real.pi))=0 := by
    simpa using Real.sin_add_nat_mul_two_pi 0 n
  have he : Real.exp (c*((n:ℝ)*(2*Real.pi)))=Real.exp (c*(2*Real.pi))^n := by
    rw [show c*((n:ℝ)*(2*Real.pi))=(n:ℝ)*(c*(2*Real.pi)) by ring,Real.exp_nat_mul]
  simp [radialStart,hcos,hsin,he]
  ring

/-- Math Workspace anchor: h-6357e87f9bdab0db
The concrete annular flow has exactly the stipulated complete time
segment and the first return; the next return has a different branch,
and actual iterates have the stated radius. -/
theorem poincare_radial_example (ρ c : ℝ) (hρ : 0<ρ) (hρ1 : ρ<1) :
    let Φ := radialAnnulusFlow ρ c hρ1
    let T := 2*Real.pi
    let m := Real.exp (c*T)
    (radialStart 0 ∈ radialSection ρ) ∧
    (radialStart 0,T)∈Φ.domain ∧ Φ.curve (radialStart 0,T)=radialStart 0 ∧
    fderiv ℝ (fun x : ℝ × ℝ => x.2) (radialStart 0) (radialField c (radialStart 0))=1 ∧
    (∀ s : ℝ, |s|<ρ →
      ((∀ t∈Icc 0 T, (radialStart s,t)∈Φ.domain) ↔ |s| * m<ρ) ∧
      ((∀ t∈Icc 0 (2*T), (radialStart s,t)∈Φ.domain) ↔ |s| * m^2<ρ) ∧
      (∀ t, 0<t → t<T → (radialStart s,t)∈Φ.domain →
        Φ.curve (radialStart s,t)∉radialSection ρ) ∧
      (∀ t, T-Real.pi<t → t<T+Real.pi → (radialStart s,t)∈Φ.domain →
        Φ.curve (radialStart s,t)∈radialSection ρ → t=T) ∧
      (∀ t, 2*T-Real.pi<t → t<2*T+Real.pi → (radialStart s,t)∈Φ.domain →
        Φ.curve (radialStart s,t)∈radialSection ρ → t=2*T) ∧
      (|s| * m<ρ → Φ.curve (radialStart s,T)=radialStart (m*s) ∧
        Φ.curve (radialStart s,T)∈radialSection ρ) ∧
      (|s| * m^2<ρ → Φ.curve (radialStart s,2*T)=radialStart (m^2*s) ∧
        Φ.curve (radialStart s,T)∈radialSection ρ ∧
        Φ.curve (radialStart s,2*T)∈radialSection ρ) ∧
      ∀ n : ℕ, (∀ t∈Icc 0 ((n:ℝ)*T), (radialStart s,t)∈Φ.domain) ↔
        |m^n*s|<ρ) ∧
    HasDerivAt (fun s : ℝ => m*s) m 0 ∧
    (c<0 → Tendsto (fun n : ℕ => m^n) atTop (𝓝 0)) ∧
    (c=0 → m=1) ∧
    (0<c → ∀ s : ℝ, s≠0 → ∃ n : ℕ, ρ≤|m^n*s|) := by
  dsimp only
  have hz : |(0:ℝ)|<ρ := by simpa using hρ
  have hpd : (radialStart 0,2*Real.pi)∈radialDomain ρ c :=
    ((radialStart_domain hρ1).mpr ⟨hz,by simpa using hρ⟩).2
  have hp : radialStart 0∈radialSection ρ := ⟨by norm_num [radialStart],rfl,radialStart_mem hρ1 hz⟩
  have hv : radialField c (radialStart 0)=(0,1) := by
    rw [radialField,radialStart_radius hρ1 hz]
    norm_num [planarJ,radialStart]
  refine ⟨hp,hpd,by simp [radialAnnulusFlow,radialStart_full_turn hρ1 hz],?_,?_,?_,?_,?_,?_⟩
  · have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=radialStart 0)
    change fderiv ℝ (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) (radialStart 0) _ = _
    rw [hd.fderiv,hv]
    rfl
  · intro s hs
    have h1 := radialReturn_exact_domain ρ c s hρ1 hs 1
    have h2 := radialReturn_exact_domain ρ c s hρ1 hs 2
    push_cast at h1 h2
    simp only [one_mul] at h1
    have he : Real.exp (c*(2*(2*Real.pi)))=Real.exp (c*(2*Real.pi))^2 := by
      rw [show c*(2*(2*Real.pi))=c*(2*Real.pi)+c*(2*Real.pi) by ring,Real.exp_add,pow_two]
    rw [he] at h2
    refine ⟨h1,h2,?_,?_,?_,?_,?_,?_⟩
    · intro t ht ht' hd hh
      exact radial_no_early_hit t ht ht' ((radialStart_section_hit hρ1 hs hd).mp hh)
    · intro t hlo hhi hd hh
      simpa using radialReturn_unique_window (t:=t) 1 (by simpa using hlo) (by simpa using hhi)
        ((radialStart_section_hit hρ1 hs hd).mp hh)
    · intro t hlo hhi hd hh
      exact radialReturn_unique_window (t:=t) 2 (by simpa using hlo) (by simpa using hhi)
        ((radialStart_section_hit hρ1 hs hd).mp hh)
    · intro h
      have hd := h1.mpr h _ ⟨by positivity,le_rfl⟩
      exact ⟨radialStart_full_turn hρ1 hs,(radialStart_section_hit hρ1 hs hd).mpr ⟨1,by simp⟩⟩
    · intro h
      have hd := h2.mpr h
      have ht := hd (2*Real.pi) ⟨by positivity,by linarith [Real.pi_pos]⟩
      have ht₂ := hd _ ⟨by positivity,le_rfl⟩
      have hh := radialStart_two_turns (c:=c) hρ1 hs
      rw [← show 2*(2*Real.pi)=4*Real.pi by ring] at hh
      exact ⟨hh,(radialStart_section_hit hρ1 hs ht).mpr ⟨1,by simp⟩,
        (radialStart_section_hit hρ1 hs ht₂).mpr ⟨2,by norm_num⟩⟩
    · intro n
      change (∀ t∈Icc 0 ((n:ℝ)*(2*Real.pi)), (radialStart s,t)∈radialDomain ρ c) ↔ _
      rw [radialReturn_exact_domain ρ c s hρ1 hs n,
        show c*((n:ℝ)*(2*Real.pi))=(n:ℝ)*(c*(2*Real.pi)) by ring,
        Real.exp_nat_mul,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _),mul_comm]
  · exact (radialReturn_scaling c 0).1
  · intro hc
    simpa using (radialReturn_scaling c 1).2.1 hc
  · intro hc
    simp [hc]
  · intro hc s hs
    exact (radialReturn_scaling c s).2.2.2 hc hs ρ


theorem radialRadius_affine_derivative (w : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ => planarRadius ((1,0)+s • w)) w.1 0 := by
  have hx : HasDerivAt (fun s : ℝ => 1+s*w.1) w.1 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const w.1).const_add 1
  have hy : HasDerivAt (fun s : ℝ => s*w.2) w.2 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const w.2
  have h := (hx.pow 2).add (hy.pow 2)
  have hne : (1+0*w.1)^2+((0:ℝ)*w.2)^2≠0 := by norm_num
  have h' := h.sqrt hne
  convert h' using 1
  · ext u
    simp [planarRadius,smul_eq_mul]
  · norm_num

theorem radial_fixed_turn_derivative (ρ c : ℝ) (hρ : 0<ρ) (hρ1 : ρ<1)
    (w : ℝ × ℝ) :
    fderiv ℝ (fun x => (radialAnnulusFlow ρ c hρ1).curve (x,2*Real.pi)) (1,0) w =
      (Real.exp (c*(2*Real.pi))*w.1,w.2) := by
  let Φ := radialAnnulusFlow ρ c hρ1
  let q : ℝ → ℝ × ℝ := fun s => (1,0)+s • w
  let m := Real.exp (c*(2*Real.pi))
  let p : ℝ × ℝ := (1,0)
  have hp : planarRadius p=1 := by norm_num [p,planarRadius]
  have hdom : (p,2*Real.pi)∈Φ.domain := by
    have hp0 : p=radialStart 0 := by norm_num [p,radialStart]
    rw [hp0]
    exact ((radialStart_domain hρ1).mpr ⟨by simpa using hρ,by simpa using hρ⟩).2
  have hdiff : DifferentiableAt ℝ (fun x => Φ.curve (x,2*Real.pi)) p :=
    ((Φ.smooth.contDiffAt (Φ.open_domain.mem_nhds hdom)).comp p
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hq : HasDerivAt q w 0 := by
    simpa [q] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add ((1:ℝ),(0:ℝ))
  have hq0 : q 0=p := by simp [q,p]
  have hr : HasDerivAt (fun s => planarRadius (q s)) w.1 0 :=
    radialRadius_affine_derivative w
  have hR : HasDerivAt (fun s => 1+m*(planarRadius (q s)-1)) (m*w.1) 0 :=
    ((hr.sub_const 1).const_mul m).const_add 1
  have hcoef := hR.div hr (by simp [hq0,hp])
  have hc : HasDerivAt (fun s => (1+m*(planarRadius (q s)-1))/planarRadius (q s))
      (m*w.1-w.1) 0 := by
    simpa [hq0,hp] using hcoef
  have hcurve := hc.smul hq
  have hd : HasDerivAt (fun s => Φ.curve (q s,2*Real.pi))
      (m*w.1,w.2) 0 := by
    convert hcurve using 1
    · funext u
      change radialCurve c (q u) (2*Real.pi)=_
      rw [radialCurve,rotatePlane_full_turn]
      congr 1
      simp [radialR,m,mul_comm]
    · simp [hq0,hp,p,smul_eq_mul]
      apply Prod.ext <;> simp
  have hD : HasFDerivAt (fun x => Φ.curve (x,2*Real.pi))
      (fderiv ℝ (fun x => Φ.curve (x,2*Real.pi)) p) (q 0) := by
    rw [hq0]; exact hdiff.hasFDerivAt
  exact (hD.comp_hasDerivAt 0 hq).unique hd

def tiltedReturnHeight (b : ℝ) (x : ℝ × ℝ) : ℝ := x.2-b*(x.1-1)
def tiltedReturnPath (b : ℝ) (s : ℝ) : ℝ × ℝ := (1+s,b*s)

theorem tiltedReturnHeight_derivative (b : ℝ) :
    fderiv ℝ (tiltedReturnHeight b) (1,0) =
      ContinuousLinearMap.snd ℝ ℝ ℝ - b • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have h : HasFDerivAt (tiltedReturnHeight b)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - b • ContinuousLinearMap.fst ℝ ℝ ℝ) (1,0) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const 1).const_smul b)
  exact h.fderiv

/-- Math Workspace anchor: h-063cb4f74e5b4e80
The real tilted-section return branch and the actual coordinate
derivatives in the source, using the genuinely computed fixed-time map. -/
theorem poincare_tilted_exercise (ρ c b : ℝ) (hρ : 0<ρ) (hρ1 : ρ<1) :
    let Φ := radialAnnulusFlow ρ c hρ1
    let p : ℝ × ℝ := (1,0)
    let T := 2*Real.pi
    let m := Real.exp (c*T)
    let h := tiltedReturnHeight b
    let q := tiltedReturnPath b
    fderiv ℝ h p (radialField c p)=1 ∧
    ∃ B : PoincareBranch Φ p T univ h,
      (∀ᶠ s in 𝓝 (0:ℝ), q s∈B.states ∧ h (q s)=0) ∧
      HasDerivAt (fun s => B.time (q s)) (b*(m-1)) 0 ∧
      HasDerivAt (fun s => B.returnMap (q s)) (m,b*m) 0 ∧
      HasDerivAt (fun s => (B.returnMap (q s)).1-1) m 0 := by
  dsimp only
  let Φ := radialAnnulusFlow ρ c hρ1
  let p : ℝ × ℝ := (1,0)
  let q := tiltedReturnPath b
  let m := Real.exp (c*(2*Real.pi))
  let h := tiltedReturnHeight b
  have hz : |(0:ℝ)|<ρ := by simpa using hρ
  have hpT : (p,2*Real.pi)∈Φ.domain := by
    have hp0 : p=radialStart 0 := by norm_num [p,radialStart]
    rw [hp0]
    exact ((radialStart_domain hρ1).mpr ⟨hz,by simpa using hρ⟩).2
  have hp : Φ.curve (p,2*Real.pi)=p := by
    have hp0 : p=radialStart 0 := by norm_num [p,radialStart]
    rw [hp0]
    change radialCurve c (radialStart 0) (2*Real.pi) = radialStart 0
    simp [radialStart_full_turn hρ1 hz]
  have hv : radialField c p=(0,1) := by
    have hp0 : p=radialStart 0 := by norm_num [p,radialStart]
    rw [hp0]
    rw [radialField,radialStart_radius hρ1 hz]
    norm_num [planarJ,radialStart]
  have hn : ContDiffOn ℝ 1 h univ :=
    (contDiff_snd.sub (contDiff_const.mul (contDiff_fst.sub contDiff_const))).contDiffOn
  have hh : h p=0 := by simp [h,p,tiltedReturnHeight]
  have ht : fderiv ℝ h p (radialField c p)=1 := by
    rw [hv,tiltedReturnHeight_derivative]
    simp
  obtain ⟨B,_,_,_⟩ := poincare_return_branch Φ p (2*Real.pi) (by positivity) hpT hp
    univ isOpen_univ (mem_univ _) h hn hh (by rw [ht]; norm_num)
  have hq : HasDerivAt q (1,b) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => 1+s) 1 0 := (hasDerivAt_id (0:ℝ)).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => b*s) b 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul b
    exact h1.prodMk h2
  have hq0 : q 0=p := by simp [q,p,tiltedReturnPath]
  have hqe : ∀ᶠ s in 𝓝 (0:ℝ), q s∈B.states :=
    hq.continuousAt.eventually_mem (by rw [hq0]; exact B.open_states.mem_nhds B.center_mem)
  have hzero (s : ℝ) : h (q s)=0 := by
    simp [h,q,tiltedReturnHeight,tiltedReturnPath]
  have hder := poincare_return_derivatives B isOpen_univ hn hp (by rw [ht]; norm_num)
  have ha : fderiv ℝ (fun x => Φ.curve (x,2*Real.pi)) p (1,b)=(m,b) := by
    simpa [Φ,p,m] using radial_fixed_turn_derivative ρ c hρ hρ1 (1,b)
  have hl : fderiv ℝ h p (m,b)=b-b*m := by
    rw [tiltedReturnHeight_derivative]
    rfl
  have htime : fderiv ℝ B.time p (1,b)=b*(m-1) := by
    rw [hder.1,ha,hl,ht]
    ring
  have hret : fderiv ℝ B.returnMap p (1,b)=(m,b*m) := by
    rw [hder.2.1,ha,hl,ht,hv]
    apply Prod.ext <;> simp [smul_eq_mul]
  have hd1 := ((B.time_smooth.contDiffAt (B.open_states.mem_nhds B.center_mem)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hd2 := ((B.returnMap_smooth.contDiffAt (B.open_states.mem_nhds B.center_mem)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hd1' : HasFDerivAt B.time (fderiv ℝ B.time p) (q 0) := by rw [hq0]; exact hd1
  have hd2' : HasFDerivAt B.returnMap (fderiv ℝ B.returnMap p) (q 0) := by rw [hq0]; exact hd2
  have hdτ := hd1'.comp_hasDerivAt 0 hq
  have hdP := hd2'.comp_hasDerivAt 0 hq
  rw [htime] at hdτ
  rw [hret] at hdP
  have hg := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hdP).sub_const 1
  exact ⟨ht,B,hqe.mono (fun s hs => ⟨hs,hzero s⟩),hdτ,hdP,hg⟩


theorem radialReturn_nearby_turns (ρ c : ℝ) (hρ : 0<ρ) :
    ∀ᶠ s in 𝓝 (0:ℝ), |s|<ρ ∧ |s| * Real.exp (c*(2*Real.pi))<ρ ∧
      |s| * Real.exp (c*(2*Real.pi))^2<ρ := by
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, |s|<ρ :=
    continuous_abs.continuousAt.eventually_lt continuous_const.continuousAt (by simpa using hρ)
  have h2 : ∀ᶠ s : ℝ in 𝓝 0, |s| * Real.exp (c*(2*Real.pi))<ρ :=
    (continuous_abs.mul continuous_const).continuousAt.eventually_lt
      continuous_const.continuousAt (by simpa using hρ)
  have h3 : ∀ᶠ s : ℝ in 𝓝 0, |s| * Real.exp (c*(2*Real.pi))^2<ρ :=
    (continuous_abs.mul continuous_const).continuousAt.eventually_lt
      continuous_const.continuousAt (by simpa using hρ)
  exact h1.and (h2.and h3)

theorem radialReturn_iterate_behavior (ρ c s : ℝ) (hs : |s|<ρ) :
    let m := Real.exp (c*(2*Real.pi))
    (c<0 → (∀ n : ℕ, |m^n*s|<ρ) ∧
      Tendsto (fun n : ℕ => m^n*s) atTop (𝓝 0)) ∧
    (0<c → s≠0 → ∀ n : ℕ, |m^n*s| < |m^(n+1)*s|) ∧
    (c=0 → ∀ n : ℕ, m^n*s=s) := by
  dsimp only
  let m := Real.exp (c*(2*Real.pi))
  have hm : 0<m := Real.exp_pos _
  refine ⟨?_,?_,?_⟩
  · intro hc
    have hlt : m<1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hc (by positivity))
    constructor
    · intro n
      change |m^n*s|<ρ
      rw [abs_mul,abs_pow,abs_of_pos hm]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hm.le hlt.le)).trans_lt hs
    · exact (radialReturn_scaling c s).2.1 hc
  · intro hc hsn n
    have hgt : 1<m := Real.one_lt_exp_iff.mpr (mul_pos hc (by positivity))
    change |m^n*s| < |m^(n+1)*s|
    rw [abs_mul,abs_pow,abs_of_pos hm,abs_mul,abs_pow,abs_of_pos hm,pow_succ]
    exact mul_lt_mul_of_pos_right (lt_mul_of_one_lt_right (pow_pos hm _) hgt) (abs_pos.mpr hsn)
  · exact (radialReturn_scaling c s).2.2.1

end
end MathLibrary.Dynamics
