import MathLibrary.ComplexAnalysis.MaximumModulusAndSchwarz
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set Filter Function
open scoped Topology ComplexConjugate

noncomputable section

def unitDiskSet : Set ℂ := ball 0 1
def diskMobius (a z : ℂ) : ℂ := (z-a)/(1-conj a*z)

def IsDiskAutomorphism (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f unitDiskSet ∧ MapsTo f unitDiskSet unitDiskSet ∧
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g unitDiskSet ∧ MapsTo g unitDiskSet unitDiskSet ∧
      LeftInvOn g f unitDiskSet ∧ RightInvOn g f unitDiskSet

private theorem disk_norm {z : ℂ} (hz : z ∈ unitDiskSet) : ‖z‖ < 1 :=
  mem_ball_zero_iff.mp hz

private theorem disk_neg {z : ℂ} (hz : z ∈ unitDiskSet) : -z ∈ unitDiskSet :=
  mem_ball_zero_iff.mpr (by simpa only [norm_neg] using disk_norm hz)

private theorem disk_zero : (0:ℂ) ∈ unitDiskSet := mem_ball_self zero_lt_one

private theorem disk_sq_pos {z : ℂ} (hz : z ∈ unitDiskSet) : 0 < 1-‖z‖^2 := by
  have h := (sq_lt_sq₀ (norm_nonneg z) (zero_le_one : (0:ℝ)≤1)).mpr (disk_norm hz)
  exact sub_pos.mpr (by simpa only [one_pow] using h)

/-- Math Workspace anchor: h-eed1ba6add172f49 -/
theorem diskMobius_den_ne {a z : ℂ} (ha : a ∈ unitDiskSet) (hz : z ∈ unitDiskSet) :
    1-conj a*z ≠ 0 := by
  intro h
  have he : conj a*z = 1 := by linear_combination -h
  have hnorm := congrArg norm he
  rw [norm_mul, Complex.norm_conj, norm_one] at hnorm
  have hlt := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (disk_norm ha)
    (disk_norm hz).le (norm_nonneg a) zero_lt_one
  linarith

/-- Math Workspace anchor: h-eed1ba6add172f49 -/
theorem diskMobius_modulus_identity {a z : ℂ} (ha : a ∈ unitDiskSet) (hz : z ∈ unitDiskSet) :
    1-‖diskMobius a z‖^2 = ((1-‖a‖^2)*(1-‖z‖^2))/‖1-conj a*z‖^2 := by
  have hd : ‖1-conj a*z‖ ≠ 0 := norm_ne_zero_iff.mpr (diskMobius_den_ne ha hz)
  have hsq : ‖1-conj a*z‖^2 - ‖z-a‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im,
      mul_re, mul_im, conj_re, conj_im]
    ring
  rw [diskMobius,norm_div,div_pow]
  rw [← hsq,sub_div,div_self (pow_ne_zero _ hd)]

/-- Math Workspace anchor: h-eed1ba6add172f49 -/
theorem diskMobius_maps {a : ℂ} (ha : a ∈ unitDiskSet) :
    MapsTo (diskMobius a) unitDiskSet unitDiskSet := by
  intro z hz
  have h : 0 < 1-‖diskMobius a z‖^2 := by
    rw [diskMobius_modulus_identity ha hz]
    exact div_pos (mul_pos (disk_sq_pos ha) (disk_sq_pos hz))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (diskMobius_den_ne ha hz)))
  apply mem_ball_zero_iff.mpr
  apply (sq_lt_sq₀ (norm_nonneg _) (zero_le_one : (0:ℝ)≤1)).mp
  linarith

/-- Math Workspace anchor: h-eed1ba6add172f49 -/
theorem diskMobius_differentiable {a : ℂ} (ha : a ∈ unitDiskSet) :
    DifferentiableOn ℂ (diskMobius a) unitDiskSet := by
  unfold diskMobius
  have hnum : Differentiable ℂ (fun z : ℂ => z-a) := by fun_prop
  have hden : Differentiable ℂ (fun z : ℂ => 1-conj a*z) := by fun_prop
  exact hnum.differentiableOn.div hden.differentiableOn
    (fun z hz => diskMobius_den_ne ha hz)

/-- Math Workspace anchor: h-eed1ba6add172f49 -/
theorem diskMobius_center (a : ℂ) : diskMobius a a = 0 := by simp [diskMobius]

/-- Math Workspace anchor: h-eed1ba6add172f49 -/
theorem diskMobius_zero (a : ℂ) : diskMobius a 0 = -a := by simp [diskMobius]

private theorem diskMobius_neg_param (a z : ℂ) : diskMobius (-a) z = (z+a)/(1+conj a*z) := by
  simp [diskMobius,map_neg,neg_mul,sub_eq_add_neg]

/-- Math Workspace anchor: h-eed1ba6add172f49 -/
theorem diskMobius_inverse {a z : ℂ} (ha : a ∈ unitDiskSet) (hz : z ∈ unitDiskSet) :
    diskMobius (-a) (diskMobius a z) = z := by
  have hn : 1-conj a*z ≠ 0 := diskMobius_den_ne ha hz
  have hm := diskMobius_den_ne (disk_neg ha) (diskMobius_maps ha hz)
  have hd : 1+conj a*diskMobius a z ≠ 0 := by
    simpa [map_neg,neg_mul,sub_neg_eq_add] using hm
  rw [diskMobius_neg_param]
  apply (div_eq_iff hd).mpr
  rw [diskMobius]
  have hn' : 1-z*conj a ≠ 0 := by simpa [mul_comm z (conj a)] using hn
  field_simp [hn,hn']; ring

private theorem diskMobius_inverse' {a z : ℂ} (ha : a ∈ unitDiskSet) (hz : z ∈ unitDiskSet) :
    diskMobius a (diskMobius (-a) z) = z := by
  simpa using diskMobius_inverse (disk_neg ha) hz

/-- Math Workspace anchor: h-eed1ba6add172f49 -/
theorem diskMobius_automorphism {a : ℂ} (ha : a ∈ unitDiskSet) :
    IsDiskAutomorphism (diskMobius a) :=
  ⟨diskMobius_differentiable ha,diskMobius_maps ha,diskMobius (-a),
    diskMobius_differentiable (disk_neg ha),diskMobius_maps (disk_neg ha),
    fun _ hz => diskMobius_inverse ha hz,
    fun _ hz => diskMobius_inverse' ha hz⟩

/-- Math Workspace anchor: h-eed1ba6add172f49 -/
theorem diskMobius_deriv_center {a : ℂ} (ha : a ∈ unitDiskSet) :
    HasDerivAt (diskMobius a) ((1-‖a‖^2 : ℝ) : ℂ)⁻¹ a := by
  have hd := (hasDerivAt_const a (1:ℂ)).sub ((hasDerivAt_id a).const_mul (conj a))
  have hh := ((hasDerivAt_id a).sub_const a).div hd (diskMobius_den_ne ha ha)
  have he : 1-conj a*a = ((1-‖a‖^2:ℝ):ℂ) := by
    rw [mul_comm (conj a),Complex.mul_conj,← Complex.sq_norm,Complex.ofReal_sub,Complex.ofReal_one]
  convert hh using 1
  change ((1-‖a‖^2:ℝ):ℂ)⁻¹ = (1*(1-conj a*a)-(a-a)*(0-conj a*1))/(1-conj a*a)^2
  rw [he]
  simp
  field_simp [Complex.ofReal_ne_zero.mpr (disk_sq_pos ha).ne']

/-- Math Workspace anchor: h-eed1ba6add172f49 -/
theorem diskMobius_inverse_deriv_zero {a : ℂ} (ha : a ∈ unitDiskSet) :
    HasDerivAt (diskMobius (-a)) ((1-‖a‖^2:ℝ):ℂ) 0 := by
  have hd := (hasDerivAt_const (0:ℂ) (1:ℂ)).sub ((hasDerivAt_id (0:ℂ)).const_mul (conj (-a)))
  have hh := ((hasDerivAt_id (0:ℂ)).sub_const (-a)).div hd (diskMobius_den_ne (disk_neg ha) disk_zero)
  convert hh using 1
  change ((1-‖a‖^2:ℝ):ℂ) = (1*(1-conj (-a)*0)-(0-(-a))*(0-conj (-a)*1))/(1-conj (-a)*0)^2
  simp
  rw [Complex.mul_conj,← Complex.sq_norm]; push_cast; rfl

private theorem diskAuto_comp {f g : ℂ → ℂ} (hf : IsDiskAutomorphism f) (hg : IsDiskAutomorphism g) :
    IsDiskAutomorphism (g ∘ f) := by
  rcases hf with ⟨hfd,hfm,fi,hfid,hfim,hfil,hfir⟩
  rcases hg with ⟨hgd,hgm,gi,hgid,hgim,hgil,hgir⟩
  refine ⟨hgd.comp hfd hfm,hgm.comp hfm,fi ∘ gi,hfid.comp hgid hgim,hfim.comp hgim,?_,?_⟩
  · intro z hz
    change fi (gi (g (f z))) = z
    rw [hgil (hfm hz), hfil hz]
  · intro z hz
    change g (f (fi (gi z))) = z
    rw [hfir (hgim hz),hgir hz]

private theorem diskAuto_congr {f g : ℂ → ℂ} (hf : IsDiskAutomorphism f) (hfg : EqOn f g unitDiskSet) :
    IsDiskAutomorphism g := by
  rcases hf with ⟨hfd,hfm,fi,hfid,hfim,hfil,hfir⟩
  have hgm : MapsTo g unitDiskSet unitDiskSet := fun z hz => hfg hz ▸ hfm hz
  refine ⟨hfd.congr (fun z hz => (hfg hz).symm),hgm,fi,hfid,hfim,?_,?_⟩
  · intro z hz
    rw [← hfg hz]; exact hfil hz
  · intro z hz
    rw [← hfg (hfim hz)]; exact hfir hz

private theorem disk_rotation_auto {l : ℂ} (hl : ‖l‖=1) :
    IsDiskAutomorphism (fun z => l*z) := by
  have hne : l ≠ 0 := norm_ne_zero_iff.mp (by rw [hl]; norm_num)
  have hli : ‖l⁻¹‖=1 := by rw [norm_inv,hl,inv_one]
  refine ⟨(differentiable_id.const_mul l).differentiableOn,?_,fun z => l⁻¹*z,
    (differentiable_id.const_mul l⁻¹).differentiableOn,?_,?_,?_⟩
  · intro z hz; apply mem_ball_zero_iff.mpr; rw [norm_mul,hl,one_mul]; exact disk_norm hz
  · intro z hz; apply mem_ball_zero_iff.mpr; rw [norm_mul,hli,one_mul]; exact disk_norm hz
  · intro z hz; simp [hne]
  · intro z hz; simp [hne]

private theorem diskAuto_fixed_zero_rotation {f : ℂ → ℂ} (hf : IsDiskAutomorphism f) (h0 : f 0=0) :
    ∃ l : ℂ, ‖l‖=1 ∧ EqOn f (fun z => l*z) unitDiskSet := by
  rcases hf with ⟨hfd,hfm,g,hgd,hgm,hgl,hgr⟩
  have hg0 : g 0=0 := by simpa [h0] using hgl disk_zero
  have h₁ := (schwarz_unit_bounds hfd hfm h0).1
  have h₂ := (schwarz_unit_bounds hgd hgm hg0).1
  have he (z : ℂ) (hz : z ∈ unitDiskSet) : ‖f z‖=‖z‖ := by
    have hh := h₂ (f z) (hfm hz)
    rw [hgl hz] at hh
    exact le_antisymm (h₁ z hz) hh
  have hhalf : (1/2:ℂ) ∈ unitDiskSet := by apply mem_ball_zero_iff.mpr; norm_num
  exact schwarz_unit_rigidity hfd hfm h0 (Or.inl ⟨1/2,hhalf,by norm_num,he _ hhalf⟩)

def diskNormalize (f : ℂ → ℂ) (a : ℂ) : ℂ → ℂ :=
  diskMobius (f a) ∘ f ∘ diskMobius (-a)

private theorem diskNormalize_data {f : ℂ → ℂ} {a : ℂ}
    (hf : DifferentiableOn ℂ f unitDiskSet) (hm : MapsTo f unitDiskSet unitDiskSet)
    (ha : a ∈ unitDiskSet) :
    DifferentiableOn ℂ (diskNormalize f a) unitDiskSet ∧
    MapsTo (diskNormalize f a) unitDiskSet unitDiskSet ∧ diskNormalize f a 0=0 := by
  refine ⟨(diskMobius_differentiable (hm ha)).comp
    (hf.comp (diskMobius_differentiable (disk_neg ha)) (diskMobius_maps (disk_neg ha)))
    (hm.comp (diskMobius_maps (disk_neg ha))),
    (diskMobius_maps (hm ha)).comp (hm.comp (diskMobius_maps (disk_neg ha))),?_⟩
  simp [diskNormalize,diskMobius_zero,diskMobius_center]

private theorem diskNormalize_value {f : ℂ → ℂ} {a z : ℂ}
    (ha : a ∈ unitDiskSet) (hz : z ∈ unitDiskSet) :
    diskNormalize f a (diskMobius a z) = diskMobius (f a) (f z) := by
  simp [diskNormalize,diskMobius_inverse ha hz]

private theorem diskNormalize_deriv_norm {f : ℂ → ℂ} {a : ℂ}
    (hf : DifferentiableOn ℂ f unitDiskSet) (hm : MapsTo f unitDiskSet unitDiskSet)
    (ha : a ∈ unitDiskSet) :
    ‖deriv (diskNormalize f a) 0‖ = (1-‖a‖^2)*‖deriv f a‖/(1-‖f a‖^2) := by
  have hfa : HasDerivAt f (deriv f a) a :=
    (hf.differentiableAt (isOpen_ball.mem_nhds ha)).hasDerivAt
  have hinv := diskMobius_inverse_deriv_zero ha
  have hfa' : HasDerivAt f (deriv f a) (diskMobius (-a) 0) := by
    simpa [diskMobius_zero] using hfa
  have h₁ := hfa'.comp 0 hinv
  have h₂ : HasDerivAt (diskMobius (f a)) (((1-‖f a‖^2:ℝ):ℂ)⁻¹)
      ((f ∘ diskMobius (-a)) 0) := by
    simpa [diskMobius_zero] using diskMobius_deriv_center (hm ha)
  have h₃ : HasDerivAt (diskNormalize f a)
      (((1-‖f a‖^2:ℝ):ℂ)⁻¹*(deriv f a*((1-‖a‖^2:ℝ):ℂ))) 0 := h₂.comp 0 h₁
  rw [h₃.deriv,norm_mul,norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (disk_sq_pos ha),abs_of_pos (disk_sq_pos (hm ha))]
  ring

/-- Math Workspace anchor: h-4c0b0a225fa571b5 -/
theorem diskSchwarzPick_bounds {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDiskSet)
    (hm : MapsTo f unitDiskSet unitDiskSet) {a : ℂ} (ha : a ∈ unitDiskSet) :
    (∀ z ∈ unitDiskSet, ‖diskMobius (f a) (f z)‖ ≤ ‖diskMobius a z‖) ∧
      ‖deriv f a‖/(1-‖f a‖^2) ≤ 1/(1-‖a‖^2) := by
  obtain ⟨hd,hmap,h0⟩ := diskNormalize_data hf hm ha
  obtain ⟨h1,h2⟩ := schwarz_unit_bounds hd hmap h0
  refine ⟨fun z hz => by simpa [diskNormalize_value ha hz] using h1 _ (diskMobius_maps ha hz),?_⟩
  rw [diskNormalize_deriv_norm hf hm ha] at h2
  apply (le_div_iff₀ (disk_sq_pos ha)).mpr
  calc
    ‖deriv f a‖/(1-‖f a‖^2)*(1-‖a‖^2) =
      (1-‖a‖^2)*‖deriv f a‖/(1-‖f a‖^2) := by ring
    _ ≤ 1 := h2

/-- Math Workspace anchor: h-4c0b0a225fa571b5 -/
theorem diskSchwarzPick_rigidity {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDiskSet)
    (hm : MapsTo f unitDiskSet unitDiskSet) {a : ℂ} (ha : a ∈ unitDiskSet)
    (he : (∃ z ∈ unitDiskSet, z ≠ a ∧ ‖diskMobius (f a) (f z)‖=‖diskMobius a z‖) ∨
      ‖deriv f a‖/(1-‖f a‖^2)=1/(1-‖a‖^2)) :
    IsDiskAutomorphism f := by
  obtain ⟨hd,hmap,h0⟩ := diskNormalize_data hf hm ha
  have he' : (∃ w ∈ unitDiskSet, w ≠ 0 ∧ ‖diskNormalize f a w‖=‖w‖) ∨
      ‖deriv (diskNormalize f a) 0‖ = 1 := by
    rcases he with ⟨z,hz,hne,h⟩ | h
    · left
      refine ⟨diskMobius a z,diskMobius_maps ha hz,?_,?_⟩
      · intro hz0
        have h' := diskMobius_inverse ha hz
        rw [hz0,diskMobius_zero,neg_neg] at h'
        exact hne h'.symm
      · rwa [diskNormalize_value ha hz]
    · right
      rw [diskNormalize_deriv_norm hf hm ha]
      calc
        _ = (1-‖a‖^2)*(‖deriv f a‖/(1-‖f a‖^2)) := by ring
        _ = 1 := by rw [h]; field_simp [(disk_sq_pos ha).ne']
  obtain ⟨l,hl,hrot⟩ := schwarz_unit_rigidity hd hmap h0 he'
  have hauto := diskAuto_comp (diskAuto_comp (diskMobius_automorphism ha) (disk_rotation_auto hl))
    (diskMobius_automorphism (disk_neg (hm ha)))
  apply diskAuto_congr hauto
  intro z hz
  change diskMobius (-(f a)) (l*diskMobius a z)=f z
  have hh := hrot (diskMobius_maps ha hz)
  rw [diskNormalize_value ha hz] at hh
  change diskMobius (f a) (f z) = l*diskMobius a z at hh
  rw [← hh,diskMobius_inverse (hm ha) (hm hz)]

/-- Math Workspace anchor: h-4c0b0a225fa571b5 -/
theorem diskSchwarzPick_auto_equalities {f : ℂ → ℂ} (hf : IsDiskAutomorphism f)
    {a : ℂ} (ha : a ∈ unitDiskSet) :
    (∀ z ∈ unitDiskSet, ‖diskMobius (f a) (f z)‖=‖diskMobius a z‖) ∧
      ‖deriv f a‖/(1-‖f a‖^2)=1/(1-‖a‖^2) := by
  obtain ⟨_,_,h0⟩ := diskNormalize_data hf.1 hf.2.1 ha
  have hauto : IsDiskAutomorphism (diskNormalize f a) :=
    diskAuto_comp (diskAuto_comp (diskMobius_automorphism (disk_neg ha)) hf)
      (diskMobius_automorphism (hf.2.1 ha))
  obtain ⟨l,hl,hrot⟩ := diskAuto_fixed_zero_rotation hauto h0
  obtain ⟨h1,h2⟩ := schwarz_unit_rotation_equalities hl hrot
  refine ⟨fun z hz => by simpa [diskNormalize_value ha hz] using h1 _ (diskMobius_maps ha hz),?_⟩
  rw [diskNormalize_deriv_norm hf.1 hf.2.1 ha] at h2
  apply (eq_div_iff (disk_sq_pos ha).ne').mpr
  calc
    _ = (1-‖a‖^2)*‖deriv f a‖/(1-‖f a‖^2) := by ring
    _ = 1 := h2

/-- Math Workspace anchor: h-80ac825a5a28a215 -/
theorem diskAutomorphism_classification {f : ℂ → ℂ} :
    IsDiskAutomorphism f ↔ ∃ a ∈ unitDiskSet, ∃ l : ℂ, ‖l‖=1 ∧
      EqOn f (fun z => l*diskMobius a z) unitDiskSet := by
  constructor
  · intro hf
    obtain ⟨g,_,hgm,_,hgr⟩ := hf.2.2
    let a := g 0
    have ha : a ∈ unitDiskSet := hgm disk_zero
    have hfa : f a=0 := hgr disk_zero
    have hauto := diskAuto_comp (diskMobius_automorphism (disk_neg ha)) hf
    have h0 : (f ∘ diskMobius (-a)) 0=0 := by simp [diskMobius_zero,hfa]
    obtain ⟨l,hl,heq⟩ := diskAuto_fixed_zero_rotation hauto h0
    refine ⟨a,ha,l,hl,?_⟩
    intro z hz
    have he := heq (diskMobius_maps ha hz)
    simpa [diskMobius_inverse ha hz] using he
  · rintro ⟨a,ha,l,hl,heq⟩
    exact diskAuto_congr (diskAuto_comp (diskMobius_automorphism ha) (disk_rotation_auto hl)) heq.symm

end
end MathLibrary.ComplexAnalysis
