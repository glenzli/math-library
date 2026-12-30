import MathLibrary.ComplexAnalysis.DiskMobiusSchwarzPick
import Mathlib.Analysis.Complex.Arg
import Mathlib.MeasureTheory.Integral.CircleIntegral

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set Function
open scoped ComplexConjugate

noncomputable section

private theorem half_in_disk : (1/2:ℂ) ∈ unitDiskSet := by
  apply mem_ball_zero_iff.mpr
  norm_num [norm_div]

private theorem neg_half_in_disk : (-(1/2):ℂ) ∈ unitDiskSet := by
  apply mem_ball_zero_iff.mpr
  norm_num [norm_neg,norm_div]

private theorem zero_in_disk : (0:ℂ) ∈ unitDiskSet := mem_ball_self zero_lt_one

/-- Math Workspace anchor: h-ec47b2199689f349 -/
theorem diskHalf_derivative_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDiskSet)
    (hm : MapsTo f unitDiskSet unitDiskSet) (h0 : f 0=1/2) :
    ‖deriv f 0‖ ≤ 3/4 := by
  have h := (diskSchwarzPick_bounds hf hm zero_in_disk).2
  rw [h0] at h
  norm_num [norm_div] at h
  linarith

/-- Math Workspace anchor: h-ec47b2199689f349 -/
theorem diskHalf_derivative_attained :
    DifferentiableOn ℂ (diskMobius (-(1/2))) unitDiskSet ∧
    MapsTo (diskMobius (-(1/2))) unitDiskSet unitDiskSet ∧
    diskMobius (-(1/2)) 0 = 1/2 ∧ ‖deriv (diskMobius (-(1/2))) 0‖ = 3/4 := by
  refine ⟨diskMobius_differentiable neg_half_in_disk,diskMobius_maps neg_half_in_disk,?_,?_⟩
  · simp [diskMobius_zero]
  · rw [(diskMobius_inverse_deriv_zero half_in_disk).deriv]
    norm_num [norm_div,Complex.norm_real,Real.norm_eq_abs]

private theorem half_conj : conj (1/2:ℂ) = 1/2 := by
  have h : ((1/2:ℝ):ℂ) = (1/2:ℂ) := by rw [Complex.ofReal_div]; norm_num
  rw [← h]
  exact Complex.conj_ofReal _

private theorem diskHalf_squared_identity (w : ℂ) :
    ‖w-(1/2:ℂ)‖^2 - (1/4:ℝ)*‖1-(1/2:ℂ)*w‖^2 =
      (15/16:ℝ)*(‖w-(2/5:ℂ)‖^2-(2/5:ℝ)^2) := by
  have hhalf : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by rw [Complex.ofReal_div]; norm_num
  have htwo : (2/5:ℂ) = ((2/5:ℝ):ℂ) := by rw [Complex.ofReal_div]; norm_num
  rw [hhalf,htwo]
  simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,one_re,one_im,
    mul_re,mul_im,ofReal_re,ofReal_im]
  ring

/-- Math Workspace anchor: h-ec47b2199689f349 -/
theorem diskHalf_mobius_iff {w : ℂ} (hw : w ∈ unitDiskSet) :
    ‖diskMobius (1/2) w‖ ≤ 1/2 ↔ ‖w-(2/5:ℂ)‖ ≤ 2/5 := by
  have hd : 0 < ‖1-(1/2:ℂ)*w‖ := by
    apply norm_pos_iff.mpr
    simpa only [half_conj] using diskMobius_den_ne half_in_disk hw
  rw [diskMobius,half_conj,norm_div,div_le_iff₀ hd]
  have h₁ := sq_le_sq₀ (norm_nonneg (w-(1/2:ℂ))) (show 0≤(1/2:ℝ)*‖1-(1/2:ℂ)*w‖ by positivity)
  have h₂ := sq_le_sq₀ (norm_nonneg (w-(2/5:ℂ))) (show 0≤(2/5:ℝ) by norm_num)
  rw [← h₁,← h₂,mul_pow]
  norm_num
  constructor <;> intro h <;> linarith [diskHalf_squared_identity w]

private theorem diskHalf_closed_subset_disk {w : ℂ} (hw : ‖w-(2/5:ℂ)‖ ≤ 2/5) :
    w ∈ unitDiskSet := by
  apply mem_ball_zero_iff.mpr
  have h : ‖w‖ ≤ (4/5:ℝ) := calc
    ‖w‖ = ‖w-(2/5:ℂ)+(2/5:ℂ)‖ := by rw [sub_add_cancel]
    _ ≤ ‖w-(2/5:ℂ)‖ + ‖(2/5:ℂ)‖ := norm_add_le _ _
    _ ≤ 4/5 := by norm_num [norm_div]; linarith
  linarith

private theorem diskHalf_phi_zero (z : ℂ) : diskMobius 0 z=z := by simp [diskMobius]

/-- Math Workspace anchor: h-ec47b2199689f349 -/
theorem diskHalf_reachable_exact (w : ℂ) :
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f unitDiskSet ∧
      MapsTo f unitDiskSet unitDiskSet ∧ f 0=1/2 ∧ f (1/2)=w) ↔
      ‖w-(2/5:ℂ)‖ ≤ 2/5 := by
  constructor
  · rintro ⟨f,hf,hm,h0,hw⟩
    have h := (diskSchwarzPick_bounds hf hm zero_in_disk).1 (1/2) half_in_disk
    rw [hw,h0,diskHalf_phi_zero] at h
    apply (diskHalf_mobius_iff (hw ▸ hm half_in_disk)).mp
    simpa [norm_div] using h
  · intro hw
    have hwd := diskHalf_closed_subset_disk hw
    let c := (2:ℂ)*diskMobius (1/2) w
    have hc : ‖c‖ ≤ 1 := by
      have h := (diskHalf_mobius_iff hwd).mpr hw
      rw [show c = (2:ℂ)*diskMobius (1/2) w by rfl,norm_mul,Complex.norm_two]
      linarith
    have hcm : MapsTo (fun z : ℂ => c*z) unitDiskSet unitDiskSet := by
      intro z hz
      have hz' := mem_ball_zero_iff.mp hz
      apply mem_ball_zero_iff.mpr
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hc (norm_nonneg z)).trans_lt (by simpa using hz')
    refine ⟨diskMobius (-(1/2)) ∘ (fun z => c*z),
      (diskMobius_differentiable neg_half_in_disk).comp
        (differentiable_id.const_mul c).differentiableOn hcm,
      (diskMobius_maps neg_half_in_disk).comp hcm,?_,?_⟩
    · simp [diskMobius_zero]
    · change diskMobius (-(1/2)) (c*(1/2))=w
      rw [show c*(1/2:ℂ)=diskMobius (1/2) w by dsimp [c]; ring]
      exact diskMobius_inverse half_in_disk hwd

def annulusJoukowski (z : ℂ) : ℂ := z + z⁻¹

def annulusOneThirdTwo : Set ℂ := {z | (1/3:ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

/-- Math Workspace anchor: h-cebf3a0682700f89 -/
theorem annulusJoukowski_holomorphic :
    IsOpen ({0}ᶜ : Set ℂ) ∧ annulusOneThirdTwo ⊆ ({0}ᶜ : Set ℂ) ∧
    DifferentiableOn ℂ annulusJoukowski ({0}ᶜ : Set ℂ) := by
  refine ⟨isClosed_singleton.isOpen_compl,?_,?_⟩
  · intro z hz
    simp only [mem_compl_iff,mem_singleton_iff]
    intro h
    have hlow := hz.1
    rw [h,norm_zero] at hlow
    norm_num at hlow
  · unfold annulusJoukowski
    exact differentiable_id.differentiableOn.add
      (differentiable_id.differentiableOn.inv (fun z hz => hz))

private theorem annulusJoukowski_sq_norm {z : ℂ} (hz : z ≠ 0) :
    ‖annulusJoukowski z‖^2 = (‖z‖+‖z‖⁻¹)^2 - 4*z.im^2/‖z‖^2 := by
  let r := ‖z‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hz
  have hs : z.re^2+z.im^2 = r^2 := by
    rw [show r=‖z‖ by rfl,Complex.sq_norm,normSq_apply]
    ring
  rw [annulusJoukowski,Complex.sq_norm,normSq_apply]
  simp only [add_re,add_im,inv_re,inv_im,normSq_eq_norm_sq]
  change (z.re+z.re/r^2)*(z.re+z.re/r^2)+(z.im+(-z.im)/r^2)*(z.im+(-z.im)/r^2) =
    (r+r⁻¹)^2-4*z.im^2/r^2
  calc
    _ = (z.re^2+z.im^2)*(1+r⁻¹^2)^2-4*z.im^2/r^2 := by field_simp [hr]; ring
    _ = _ := by rw [hs]; field_simp [hr]

/-- Math Workspace anchor: h-cebf3a0682700f89 -/
theorem annulusJoukowski_radius_max {z : ℂ} {r : ℝ} (hr : 0<r) (hz : ‖z‖=r) :
    ‖annulusJoukowski z‖ ≤ r+r⁻¹ ∧
      (‖annulusJoukowski z‖=r+r⁻¹ ↔ z=(r:ℂ) ∨ z=-(r:ℂ)) := by
  have hne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact hr.ne')
  have hsq := annulusJoukowski_sq_norm hne
  rw [hz] at hsq
  have hrpos : 0≤r+r⁻¹ := by positivity
  have hnon : 0≤4*z.im^2/r^2 := by positivity
  refine ⟨(sq_le_sq₀ (norm_nonneg _) hrpos).mp (by linarith),?_⟩
  constructor
  · intro he
    rw [he] at hsq
    have him : z.im=0 := by
      have h : 4*z.im^2/r^2=0 := by linarith
      have h' := (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ hr.ne')
      exact sq_eq_zero_iff.mp (by nlinarith)
    have hs : z.re^2=r^2 := by rw [← hz,Complex.sq_norm,normSq_apply,him]; ring
    have hfac : (z.re-r)*(z.re+r)=0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; apply Complex.ext <;> simp [him,sub_eq_zero.mp h]
    · right; apply Complex.ext <;> simp [him,show z.re = -r by linarith]
  · rintro (rfl | rfl)
    · simp [annulusJoukowski,← Complex.ofReal_inv,← Complex.ofReal_add]; exact hrpos
    · rw [annulusJoukowski,inv_neg,← neg_add,norm_neg,← Complex.ofReal_inv,← Complex.ofReal_add,
        Complex.norm_of_nonneg hrpos]

/-- Math Workspace anchor: h-cebf3a0682700f89 -/
theorem annulusJoukowski_circle_formula (r t : ℝ) (hr : 0<r) :
    ‖annulusJoukowski (circleMap 0 r t)‖^2 = r^2+(r⁻¹)^2+2*Real.cos (2*t) := by
  have hn : ‖circleMap 0 r t‖=r := by rw [norm_circleMap_zero,abs_of_pos hr]
  have hne : circleMap 0 r t ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact hr.ne')
  have him : (circleMap 0 r t).im=r*Real.sin t := by
    simp [circleMap_zero,Complex.exp_mul_I,Complex.mul_im,Complex.sin_ofReal_re]
  rw [annulusJoukowski_sq_norm hne,hn,him,Real.cos_two_mul_eq_one_sub]
  field_simp [hr.ne']; ring

private theorem annulus_radius_bound {r : ℝ} (hlo : (1/3:ℝ) ≤ r) (hhi : r ≤ 2) :
    r+r⁻¹ ≤ 10/3 ∧ (r+r⁻¹=10/3 ↔ r=1/3) := by
  have hr : 0<r := by linarith
  have h : 10/3-(r+r⁻¹)=(r-1/3)*(3-r)/r := by field_simp [hr.ne']; ring
  have hpos : 0 < 3-r := by linarith
  refine ⟨by linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr hlo) hpos.le) hr.le],?_⟩
  constructor
  · intro hh
    rw [hh,sub_self] at h
    have hmul := (div_eq_zero_iff.mp h.symm).resolve_right hr.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos.ne')
  · rintro rfl; norm_num

/-- Math Workspace anchor: h-cebf3a0682700f89 -/
theorem annulusJoukowski_global_max {z : ℂ} (hz : z ∈ annulusOneThirdTwo) :
    ‖annulusJoukowski z‖ ≤ 10/3 ∧
      (‖annulusJoukowski z‖=10/3 ↔ z=(1/3:ℂ) ∨ z=-(1/3:ℂ)) := by
  have hr : 0<‖z‖ := by linarith [hz.1]
  obtain ⟨h1,he1⟩ := annulusJoukowski_radius_max hr rfl
  obtain ⟨h2,he2⟩ := annulus_radius_bound hz.1 hz.2
  refine ⟨h1.trans h2,?_⟩
  constructor
  · intro h
    have he : ‖z‖+‖z‖⁻¹=10/3 := by linarith
    have hr' := he2.mp he
    have hz' := he1.mp (h.trans he.symm)
    simpa [hr'] using hz'
  · rintro (rfl | rfl) <;> norm_num [annulusJoukowski,norm_div]

/-- Math Workspace anchor: h-cebf3a0682700f89 -/
theorem annulusJoukowski_outer_max {z : ℂ} (hz : ‖z‖=2) :
    ‖annulusJoukowski z‖ ≤ 5/2 ∧ (‖annulusJoukowski z‖=5/2 ↔ z=2 ∨ z=-2) := by
  have h := annulusJoukowski_radius_max (r:=2) (by norm_num) hz
  norm_num at h ⊢
  exact h

/-- Math Workspace anchor: h-cebf3a0682700f89 -/
theorem annulusJoukowski_zero_iff {z : ℂ} (hz : z ≠ 0) :
    ‖annulusJoukowski z‖=0 ↔ z=I ∨ z=-I := by
  rw [norm_eq_zero,annulusJoukowski]
  constructor
  · intro h
    have he : z^2=-1 := by
      have h' := congrArg (fun w:ℂ => w*z) h
      simp only [add_mul,inv_mul_cancel₀ hz,zero_mul] at h'
      linear_combination h'
    have hf : (z-I)*(z+I)=0 := by linear_combination he - I_sq
    rcases mul_eq_zero.mp hf with h | h
    · left; exact sub_eq_zero.mp h
    · right; linear_combination h
  · rintro (rfl | rfl) <;> simp [Complex.inv_I]

/-- Math Workspace anchor: h-cebf3a0682700f89 -/
theorem annulusJoukowski_extrema_attain :
    (1/3:ℂ) ∈ annulusOneThirdTwo ∧ -(1/3:ℂ) ∈ annulusOneThirdTwo ∧
    (2:ℂ) ∈ annulusOneThirdTwo ∧
    I ∈ annulusOneThirdTwo ∧ -I ∈ annulusOneThirdTwo ∧
    ‖annulusJoukowski (1/3)‖=10/3 ∧
    ‖annulusJoukowski 2‖=5/2 ∧ ‖annulusJoukowski I‖=0 ∧
    (∀ z ∈ annulusOneThirdTwo, ‖annulusJoukowski z‖=0 ↔ z=I ∨ z=-I) := by
  have h1 : (1/3:ℂ) ∈ annulusOneThirdTwo := by change (1/3:ℝ)≤ ‖(1/3:ℂ)‖ ∧ ‖(1/3:ℂ)‖≤2; norm_num [norm_div]
  have h2 : -(1/3:ℂ) ∈ annulusOneThirdTwo := by change (1/3:ℝ)≤ ‖-(1/3:ℂ)‖ ∧ ‖-(1/3:ℂ)‖≤2; norm_num [norm_div]
  have h3 : (2:ℂ) ∈ annulusOneThirdTwo := by change (1/3:ℝ)≤ ‖(2:ℂ)‖ ∧ ‖(2:ℂ)‖≤2; norm_num
  have h4 : I ∈ annulusOneThirdTwo := by change (1/3:ℝ)≤ ‖I‖ ∧ ‖I‖≤2; norm_num
  have h5 : -I ∈ annulusOneThirdTwo := by change (1/3:ℝ)≤ ‖-I‖ ∧ ‖-I‖≤2; norm_num
  refine ⟨h1,h2,h3,h4,h5,(annulusJoukowski_global_max h1).2.mpr (Or.inl rfl),
    (annulusJoukowski_outer_max (by norm_num)).2.mpr (Or.inl rfl),
    (annulusJoukowski_zero_iff I_ne_zero).mpr (Or.inl rfl),?_⟩
  intro z hz
  exact annulusJoukowski_zero_iff (norm_ne_zero_iff.mp (by have h := hz.1; linarith))

end
end MathLibrary.ComplexAnalysis
