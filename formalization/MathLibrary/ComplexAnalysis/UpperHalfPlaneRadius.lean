import MathLibrary.ComplexAnalysis.ConformalRadius
import MathLibrary.ComplexAnalysis.HalfPlaneSchwarzPick

namespace MathLibrary.ComplexAnalysis
open Set Complex Filter Metric
open scoped Topology ComplexConjugate

noncomputable section

/-- Math Workspace anchor: h-27ee9d8d053c53a8 -/
def halfPlaneNormalizedMap (a z : ℂ) : ℂ := I*((z-a)/(z-conj a))

/-- Math Workspace anchor: h-27ee9d8d053c53a8 -/
def halfPlaneNormalizedInverse (a w : ℂ) : ℂ := (a-(w/I)*conj a)/(1-w/I)

private theorem halfden {a z : ℂ} (ha : a∈upperHalfPlaneDomain) (hz : z∈upperHalfPlaneDomain) :
    z-conj a≠0 := by
  intro h
  have he := congrArg Complex.im h
  simp at he
  have hai : 0<a.im := ha
  have hzi : 0<z.im := hz
  linarith

private theorem invden {w : ℂ} (hw : w∈unitDiskSet) : 1-w/I≠0 := by
  intro h
  have he : w/I=1 := by linear_combination -h
  have hnorm := congrArg norm he
  rw [norm_div,norm_I,div_one,norm_one] at hnorm
  exact (mem_ball_zero_iff.mp hw).ne hnorm

/-- Math Workspace anchor: h-27ee9d8d053c53a8 -/
theorem halfPlane_normalized_modsq_difference (a z : ℂ) :
    ‖z-conj a‖^2-‖z-a‖^2=4*a.im*z.im := by
  simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,conj_re,conj_im]
  ring

/-- Math Workspace anchor: h-27ee9d8d053c53a8 -/
theorem halfPlane_normalized_inverse_im (a : ℂ) {w : ℂ} (hw : w∈unitDiskSet) :
    (halfPlaneNormalizedInverse a w).im = a.im*(1-‖w/I‖^2)/‖1-w/I‖^2 := by
  have hn := (normSq_pos.mpr (invden hw)).ne'
  rw [halfPlaneNormalizedInverse,div_im,Complex.sq_norm,Complex.sq_norm]
  generalize w/I = u at hn ⊢
  simp only [normSq_apply,sub_re,sub_im,mul_re,mul_im,conj_re,conj_im,one_re,one_im] at *
  field_simp [hn]
  ring

private theorem normalized_maps {a : ℂ} (ha : a∈upperHalfPlaneDomain) :
    MapsTo (halfPlaneNormalizedMap a) upperHalfPlaneDomain unitDiskSet := by
  intro z hz
  have hai : 0<a.im := ha
  have hzi : 0<z.im := hz
  have hlt : ‖z-a‖^2<‖z-conj a‖^2 := by
    linarith [halfPlane_normalized_modsq_difference a z,mul_pos (mul_pos (show (0:ℝ)<4 by norm_num) hai) hzi]
  have hlt' := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt
  apply mem_ball_zero_iff.mpr
  rw [halfPlaneNormalizedMap,norm_mul,norm_I,one_mul,norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (halfden ha hz))).mpr hlt'

private theorem normalized_inverse_maps {a : ℂ} (ha : a∈upperHalfPlaneDomain) :
    MapsTo (halfPlaneNormalizedInverse a) unitDiskSet upperHalfPlaneDomain := by
  intro w hw
  change 0<(halfPlaneNormalizedInverse a w).im
  rw [halfPlane_normalized_inverse_im a hw]
  have hu : ‖w/I‖<1 := by simpa [norm_div] using mem_ball_zero_iff.mp hw
  have hpos : 0<1-‖w/I‖^2 := by
    have ht := (sq_lt_sq₀ (norm_nonneg (w/I)) (zero_le_one : (0:ℝ)≤1)).mpr hu
    linarith
  exact div_pos (mul_pos ha hpos) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (invden hw)))

/-- Math Workspace anchor: h-27ee9d8d053c53a8 -/
theorem halfPlane_normalized_biholomorphic {a : ℂ} (ha : a∈upperHalfPlaneDomain) :
    BiholomorphicBetween (halfPlaneNormalizedMap a) (halfPlaneNormalizedInverse a)
      upperHalfPlaneDomain unitDiskSet := by
  have hf := normalized_maps ha
  have hg := normalized_inverse_maps ha
  have hleft : LeftInvOn (halfPlaneNormalizedInverse a) (halfPlaneNormalizedMap a) upperHalfPlaneDomain := by
    intro z hz
    have hd := halfden ha hz
    have hi := invden (hf hz)
    unfold halfPlaneNormalizedMap at hi
    unfold halfPlaneNormalizedInverse halfPlaneNormalizedMap
    apply (div_eq_iff hi).mpr
    field_simp [hd,Complex.I_ne_zero]
    ring
  have hright : RightInvOn (halfPlaneNormalizedInverse a) (halfPlaneNormalizedMap a) unitDiskSet := by
    intro w hw
    have hi := invden hw
    have hd := halfden ha (hg hw)
    unfold halfPlaneNormalizedInverse at hd
    unfold halfPlaneNormalizedMap halfPlaneNormalizedInverse
    rw [←mul_div_assoc]
    apply (div_eq_iff hd).mpr
    have hi' : I-w≠0 := by
      intro h
      have hwI : w=I := by linear_combination -h
      apply hi
      rw [hwI,div_self Complex.I_ne_zero,sub_self]
    field_simp [hi,hi',Complex.I_ne_zero]
    ring
  have hF : DifferentiableOn ℂ (halfPlaneNormalizedMap a) upperHalfPlaneDomain := by
    unfold halfPlaneNormalizedMap
    have hnum : Differentiable ℂ (fun z : ℂ=>z-a) := by fun_prop
    have hden : Differentiable ℂ (fun z : ℂ=>z-conj a) := by fun_prop
    exact (hnum.differentiableOn.div hden.differentiableOn (fun z hz=>halfden ha hz)).const_mul I
  have hG : DifferentiableOn ℂ (halfPlaneNormalizedInverse a) unitDiskSet := by
    unfold halfPlaneNormalizedInverse
    have hnum : Differentiable ℂ (fun w : ℂ=>a-(w/I)*conj a) := by fun_prop
    have hden : Differentiable ℂ (fun w : ℂ=>1-w/I) := by fun_prop
    exact hnum.differentiableOn.div hden.differentiableOn (fun w hw=>invden hw)
  have hinv : InvOn (halfPlaneNormalizedInverse a) (halfPlaneNormalizedMap a) upperHalfPlaneDomain unitDiskSet := ⟨hleft,hright⟩
  exact ⟨hinv.bijOn hf hg,hg,hinv,hF,hG⟩

/-- Math Workspace anchor: h-27ee9d8d053c53a8 -/
theorem halfPlane_normalized_derivative_and_radius {a : ℂ} (ha : a∈upperHalfPlaneDomain) :
    halfPlaneNormalizedMap a a=0 ∧
      deriv (halfPlaneNormalizedMap a) a=((1/(2*a.im):ℝ):ℂ) ∧
      normalizedConformalRadius (halfPlaneNormalizedMap a) a=2*a.im := by
  have hay : 0<a.im := ha
  have hd := halfden ha ha
  have hb : a-conj a=(2*a.im:ℝ)*I := by
    apply Complex.ext <;> simp [mul_re,mul_im,two_mul]
  have hder := (((hasDerivAt_id a).sub_const a).div ((hasDerivAt_id a).sub_const (conj a)) hd).const_mul I
  have hh : HasDerivAt (halfPlaneNormalizedMap a) (((1/(2*a.im):ℝ):ℂ)) a := by
    convert hder using 1
    simp only [id_eq,sub_self,one_mul]
    rw [hb]
    push_cast
    have hne : (a.im:ℂ)≠0 := by exact_mod_cast hay.ne'
    field_simp [hne,Complex.I_ne_zero]
    ring_nf
  have h0 : halfPlaneNormalizedMap a a=0 := by simp [halfPlaneNormalizedMap]
  have ht : 0<1/(2*a.im) := by positivity
  have hr := (normalized_conformal_radius_inverse_derivative
    (isOpen_lt continuous_const Complex.continuous_im) ha (halfPlane_normalized_biholomorphic ha)
    h0 ht hh.deriv).1
  refine ⟨h0,hh.deriv,?_⟩
  rw [hr]
  field_simp [hay.ne']

end
end MathLibrary.ComplexAnalysis
