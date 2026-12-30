import MathLibrary.ComplexAnalysis.UpperHalfPlaneRadius
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace MathLibrary.ComplexAnalysis
open Set Complex Metric Filter
open scoped Topology

noncomputable section

/-- Math Workspace anchor: h-4e599d692274a5ea -/
def rightComplexHalfPlane : Set ℂ := {z | 0<z.re}

/-- Math Workspace anchor: h-4e599d692274a5ea -/
def slitPositiveSquareRoot (z : ℂ) : ℂ := exp (log z/2)

private theorem right_open : IsOpen rightComplexHalfPlane := isOpen_lt continuous_const continuous_re

private theorem square_right_maps : MapsTo (fun z : ℂ=>z^2) rightComplexHalfPlane slitPlane := by
  intro z hz
  have hr : 0<z.re := hz
  rw [mem_slitPlane_iff]
  by_cases h : z.im=0
  · left
    change 0<(z^2).re
    rw [pow_two,mul_re,h]
    nlinarith
  · right
    change (z^2).im≠0
    rw [pow_two,mul_im]
    intro he
    have he' : 2*z.re*z.im=0 := by linarith
    exact h ((mul_eq_zero.mp he').resolve_left (mul_ne_zero (by norm_num) hr.ne'))

/-- Math Workspace anchor: h-4e599d692274a5ea -/
theorem slit_square_root_positive {z : ℂ} (hz : z∈slitPlane) :
    slitPositiveSquareRoot z∈rightComplexHalfPlane ∧ slitPositiveSquareRoot z^2=z := by
  have hl : -Real.pi < (log z).im := neg_pi_lt_log_im z
  have hh : (log z).im < Real.pi :=
    lt_of_le_of_ne (log_im_le_pi z) (by simpa [log_im] using slitPlane_arg_ne_pi hz)
  have hi : (log z/2).im=(log z).im/2 := by
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_im]
  refine ⟨?_,?_⟩
  · change 0<(exp (log z/2)).re
    rw [exp_re,hi]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩)
  · rw [slitPositiveSquareRoot,←exp_nat_mul]
    norm_num
    rw [show (2:ℂ)*(log z/2)=log z by ring,exp_log (slitPlane_ne_zero hz)]

/-- Math Workspace anchor: h-4e599d692274a5ea -/
theorem slit_square_root_polar {z : ℂ} (hz : z∈slitPlane) :
    slitPositiveSquareRoot z = (Real.sqrt ‖z‖:ℂ) *
      (Real.cos (z.arg/2)+(Real.sin (z.arg/2):ℂ)*I) := by
  rw [slitPositiveSquareRoot,exp_eq_exp_re_mul_sin_add_cos]
  have he : (log z/2).re=Real.log ‖z‖/2 := by
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,log_re]
  have hi : (log z/2).im=z.arg/2 := by
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_im,log_im]
  rw [he,hi,←Complex.ofReal_exp,←Complex.ofReal_cos,←Complex.ofReal_sin,Real.exp_half,Real.exp_log (norm_pos_iff.mpr (slitPlane_ne_zero hz))]

private theorem root_square_right {z : ℂ} (hz : z∈rightComplexHalfPlane) :
    slitPositiveSquareRoot (z^2)=z := by
  obtain ⟨hp,hs⟩ := slit_square_root_positive (square_right_maps hz)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · exact h
  · have he := congrArg re h
    rw [neg_re] at he
    have hp' : 0<(slitPositiveSquareRoot (z^2)).re := hp
    have hz' : 0<z.re := hz
    linarith

/-- Math Workspace anchor: h-4e599d692274a5ea -/
theorem slit_square_biholomorphic :
    BiholomorphicBetween (fun z : ℂ=>z^2) slitPositiveSquareRoot rightComplexHalfPlane slitPlane := by
  have hgmap : MapsTo slitPositiveSquareRoot slitPlane rightComplexHalfPlane :=
    fun z hz=>(slit_square_root_positive hz).1
  have hi : InvOn slitPositiveSquareRoot (fun z : ℂ=>z^2) rightComplexHalfPlane slitPlane :=
    ⟨fun z hz=>root_square_right hz,fun z hz=>(slit_square_root_positive hz).2⟩
  have hd : DifferentiableOn ℂ slitPositiveSquareRoot slitPlane := by
    unfold slitPositiveSquareRoot
    have hlog : DifferentiableOn ℂ log slitPlane := fun z hz=>(differentiableAt_log hz).differentiableWithinAt
    exact differentiable_exp.comp_differentiableOn (hlog.div_const _)
  exact ⟨hi.bijOn square_right_maps hgmap,hgmap,hi,by fun_prop,hd⟩

/-- Math Workspace anchor: h-4e599d692274a5ea -/
theorem slit_plane_simply_connected : IsSimplyConnected slitPlane := by
  have hv : Convex ℝ rightComplexHalfPlane :=
    convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 0
  have hn : rightComplexHalfPlane.Nonempty := ⟨1,by change 0<(1:ℂ).re; simp⟩
  have hc := convex_complex_domain_simply_connected hv hn
  rcases slit_square_biholomorphic with ⟨hb,hm,hi,hf,hg⟩
  let e : rightComplexHalfPlane ≃ₜ slitPlane :=
    { toFun := fun z=>⟨z.1^2,hb.mapsTo z.2⟩
      invFun := fun z=>⟨slitPositiveSquareRoot z.1,hm z.2⟩
      left_inv := fun z=>Subtype.ext (hi.1 z.2)
      right_inv := fun z=>Subtype.ext (hi.2 z.2)
      continuous_toFun := (hf.continuousOn.restrict).subtype_mk _
      continuous_invFun := (hg.continuousOn.restrict).subtype_mk _ }
  exact (e.toHomotopyEquiv.simplyConnectedSpace_iff).mp hc

/-- Math Workspace anchor: h-4e599d692274a5ea -/
def slitNormalizedMap (z : ℂ) : ℂ := (slitPositiveSquareRoot z-1)/(slitPositiveSquareRoot z+1)

/-- Math Workspace anchor: h-4e599d692274a5ea -/
def slitNormalizedInverse (w : ℂ) : ℂ := ((1+w)/(1-w))^2

private def rightCayley (u : ℂ) : ℂ := (u-1)/(u+1)
private def rightCayleyInv (w : ℂ) : ℂ := (1+w)/(1-w)

private theorem right_mul_I {u : ℂ} (hu : u∈rightComplexHalfPlane) : I*u∈upperHalfPlaneDomain := by
  change 0<(I*u).im
  simpa [I_mul_im] using hu

private theorem right_den {u : ℂ} (hu : u∈rightComplexHalfPlane) : u+1≠0 := by
  intro hd
  have he := congrArg re hd
  simp at he
  have hr : 0<u.re := hu
  linarith

private theorem disk_den {w : ℂ} (hw : w∈unitDiskSet) : 1-w≠0 := by
  intro hd
  have he : w=1 := by linear_combination -hd
  have ht := mem_ball_zero_iff.mp hw
  rw [he,norm_one] at ht
  exact (lt_irrefl _) ht

/-- Math Workspace anchor: h-4e599d692274a5ea -/
theorem right_cayley_modulus_difference (u : ℂ) : ‖u+1‖^2-‖u-1‖^2=4*u.re := by
  simp only [Complex.sq_norm,normSq_apply,add_re,add_im,sub_re,sub_im,one_re,one_im]
  ring

/-- Math Workspace anchor: h-4e599d692274a5ea -/
theorem right_cayley_inverse_re {w : ℂ} (hw : w∈unitDiskSet) :
    (rightCayleyInv w).re=(1-‖w‖^2)/‖1-w‖^2 := by
  have hn := (normSq_pos.mpr (disk_den hw)).ne'
  rw [rightCayleyInv,div_re,Complex.sq_norm,Complex.sq_norm]
  simp only [normSq_apply,add_re,add_im,sub_re,sub_im,one_re,one_im] at *
  field_simp [hn]
  ring

private theorem right_cayley_eq {u : ℂ} (hu : u∈rightComplexHalfPlane) :
    rightCayley u=cayleyDisk (I*u) := by
  have hd := right_den hu
  have hd' : I*u+I≠0 := by
    rw [←mul_add_one]
    exact mul_ne_zero I_ne_zero hd
  unfold rightCayley cayleyDisk
  field_simp [hd,hd']

private theorem right_cayley_inv_eq {w : ℂ} (_hw : w∈unitDiskSet) :
    inverseCayleyDisk w=I*rightCayleyInv w := by
  simp [inverseCayleyDisk,rightCayleyInv,mul_div_assoc]

private theorem right_cayley_maps : MapsTo rightCayley rightComplexHalfPlane unitDiskSet := by
  intro u hu
  rw [right_cayley_eq hu]
  exact cayleyDisk_maps (right_mul_I hu)

private theorem right_cayley_inv_maps : MapsTo rightCayleyInv unitDiskSet rightComplexHalfPlane := by
  intro w hw
  have hh := inverseCayleyDisk_maps hw
  change 0<(inverseCayleyDisk w).im at hh
  rw [right_cayley_inv_eq hw,I_mul_im] at hh
  exact hh

private theorem right_cayley_biholomorphic : BiholomorphicBetween rightCayley rightCayleyInv
    rightComplexHalfPlane unitDiskSet := by
  have hf := right_cayley_maps
  have hg := right_cayley_inv_maps
  have hl : LeftInvOn rightCayleyInv rightCayley rightComplexHalfPlane := by
    intro u hu
    have hh := inverseCayleyDisk_cayleyDisk (right_mul_I hu)
    rw [←right_cayley_eq hu,right_cayley_inv_eq (hf hu)] at hh
    exact mul_left_cancel₀ I_ne_zero hh
  have hr : RightInvOn rightCayleyInv rightCayley unitDiskSet := by
    intro w hw
    have hh := cayleyDisk_inverseCayleyDisk hw
    rw [right_cayley_inv_eq hw,←right_cayley_eq (hg hw)] at hh
    exact hh
  have hi : InvOn rightCayleyInv rightCayley rightComplexHalfPlane unitDiskSet := ⟨hl,hr⟩
  have hd : DifferentiableOn ℂ rightCayley rightComplexHalfPlane := by
    unfold rightCayley
    exact (show Differentiable ℂ (fun u : ℂ=>u-1) by fun_prop).differentiableOn.div
      (show Differentiable ℂ (fun u : ℂ=>u+1) by fun_prop).differentiableOn
      (fun u hu=>right_den hu)
  have hid : DifferentiableOn ℂ rightCayleyInv unitDiskSet := by
    unfold rightCayleyInv
    exact (show Differentiable ℂ (fun w : ℂ=>1+w) by fun_prop).differentiableOn.div
      (show Differentiable ℂ (fun w : ℂ=>1-w) by fun_prop).differentiableOn
      (fun w hw=>disk_den hw)
  exact ⟨hi.bijOn hf hg,hg,hi,hd,hid⟩

/-- Math Workspace anchor: h-4e599d692274a5ea -/
theorem slit_normalized_biholomorphic : BiholomorphicBetween slitNormalizedMap slitNormalizedInverse
    slitPlane unitDiskSet := by
  rcases slit_square_biholomorphic with ⟨hs,hsR,hsi,hsd,hrd⟩
  rcases right_cayley_biholomorphic with ⟨hc,hci,hiv,hcd,hcid⟩
  have hmap : MapsTo slitNormalizedMap slitPlane unitDiskSet := hc.mapsTo.comp hsR
  have himap : MapsTo slitNormalizedInverse unitDiskSet slitPlane := hs.mapsTo.comp hci
  have hinv : InvOn slitNormalizedInverse slitNormalizedMap slitPlane unitDiskSet := by
    constructor
    · intro z hz
      change (rightCayleyInv (rightCayley (slitPositiveSquareRoot z)))^2=z
      rw [hiv.1 (hsR hz)]
      exact hsi.2 hz
    · intro w hw
      change rightCayley (slitPositiveSquareRoot ((rightCayleyInv w)^2))=w
      rw [hsi.1 (hci hw)]
      exact hiv.2 hw
  exact ⟨hinv.bijOn hmap himap,himap,hinv,hcd.comp hrd hsR,hsd.comp hcid hci⟩

/-- Math Workspace anchor: h-4e599d692274a5ea -/
theorem slit_normalized_derivative_and_radius :
    slitPositiveSquareRoot 1=1 ∧ deriv slitPositiveSquareRoot 1=(1:ℂ)/2 ∧
    slitNormalizedMap 1=0 ∧ deriv slitNormalizedMap 1=(1:ℂ)/4 ∧
    normalizedConformalRadius slitNormalizedMap 1=4 := by
  have h1 : (1:ℂ)∈slitPlane := by rw [mem_slitPlane_iff]; left; simp
  have hr : slitPositiveSquareRoot 1=1 := by simp [slitPositiveSquareRoot,Complex.log_one]
  have hrootd : HasDerivAt slitPositiveSquareRoot ((1:ℂ)/2) 1 := by
    convert ((Complex.hasDerivAt_log h1).div_const (2:ℂ)).cexp using 1
    simp [Complex.log_one]
  have hf0 : slitNormalizedMap 1=0 := by simp [slitNormalizedMap,hr]
  have hd : HasDerivAt slitNormalizedMap ((1:ℂ)/4) 1 := by
    convert (hrootd.sub_const 1).div (hrootd.add_const 1) (by rw [hr]; norm_num) using 1
    rw [hr]
    norm_num
  refine ⟨hr,hrootd.deriv,hf0,hd.deriv,?_⟩
  rw [normalizedConformalRadius,hd.deriv,norm_div,norm_one,norm_ofNat]
  norm_num

end
end MathLibrary.ComplexAnalysis
