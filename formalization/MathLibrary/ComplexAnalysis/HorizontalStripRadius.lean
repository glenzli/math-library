import MathLibrary.ComplexAnalysis.SlitPlaneRadius

namespace MathLibrary.ComplexAnalysis
open Set Complex Metric Filter
open scoped Topology

noncomputable section

/-- Math Workspace anchor: h-be9e0e60f0bc88c2 -/
def horizontalStripDomain (h : ℝ) : Set ℂ := {z | |z.im|<h}

/-- Math Workspace anchor: h-be9e0e60f0bc88c2 -/
def stripExp (h : ℝ) (z : ℂ) : ℂ := exp (((Real.pi/(2*h):ℝ):ℂ)*z)

/-- Math Workspace anchor: h-be9e0e60f0bc88c2 -/
def stripExpInverse (h : ℝ) (w : ℂ) : ℂ := log w / ((Real.pi/(2*h):ℝ):ℂ)

private theorem stripScalePos {h : ℝ} (hh : 0<h) : 0<Real.pi/(2*h) := by positivity

private theorem stripLogRange {h : ℝ} (hh : 0<h) {z : ℂ} (hz : z∈horizontalStripDomain h) :
    |(((Real.pi/(2*h):ℝ):ℂ)*z).im|<Real.pi/2 := by
  have hc := stripScalePos hh
  rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos hc]
  have hzh : |z.im|<h := hz
  have he : (Real.pi/(2*h))*h=Real.pi/2 := by field_simp
  rw [←he]
  exact mul_lt_mul_of_pos_left hzh hc

/-- Math Workspace anchor: h-be9e0e60f0bc88c2 -/
theorem strip_exp_inverse_polar {h : ℝ} (hh : 0<h) (w : ℂ) :
    stripExpInverse h w = ((2*h/Real.pi:ℝ):ℂ) * ((Real.log ‖w‖:ℂ)+(w.arg:ℂ)*I) := by
  unfold stripExpInverse Complex.log
  push_cast
  field_simp [show (h:ℂ)≠0 by exact_mod_cast hh.ne',show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero]

/-- Math Workspace anchor: h-be9e0e60f0bc88c2 -/
theorem horizontal_strip_exp_biholomorphic {h : ℝ} (hh : 0<h) :
    BiholomorphicBetween (stripExp h) (stripExpInverse h) (horizontalStripDomain h)
      rightComplexHalfPlane := by
  let c := Real.pi/(2*h)
  have hc : 0<c := stripScalePos hh
  have hcn : (c:ℂ)≠0 := by exact_mod_cast hc.ne'
  have hcp : c*h=Real.pi/2 := by dsimp [c]; field_simp
  have hf : MapsTo (stripExp h) (horizontalStripDomain h) rightComplexHalfPlane := by
    intro z hz
    change 0<(exp ((c:ℂ)*z)).re
    rw [exp_re]
    have hr : |((c:ℂ)*z).im|<Real.pi/2 := stripLogRange hh hz
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hr))
  have hg : MapsTo (stripExpInverse h) rightComplexHalfPlane (horizontalStripDomain h) := by
    intro w hw
    have harg := abs_arg_lt_pi_div_two_iff.mpr (.inl (show 0<w.re from hw))
    change |(log w/(c:ℂ)).im|<h
    rw [div_ofReal_im,log_im,abs_div,abs_of_pos hc,div_lt_iff₀ hc]
    rwa [mul_comm h c,hcp]
  have hl : LeftInvOn (stripExpInverse h) (stripExp h) (horizontalStripDomain h) := by
    intro z hz
    change log (exp ((c:ℂ)*z))/(c:ℂ)=z
    have hbounds := abs_lt.mp (stripLogRange hh hz)
    rw [log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    field_simp
  have hr : RightInvOn (stripExpInverse h) (stripExp h) rightComplexHalfPlane := by
    intro w hw
    change exp ((c:ℂ)*(log w/(c:ℂ)))=w
    rw [mul_div_cancel₀ _ hcn,exp_log]
    intro h0
    have hwr : 0<w.re := hw
    simp [h0] at hwr
  have hinv : InvOn (stripExpInverse h) (stripExp h) (horizontalStripDomain h) rightComplexHalfPlane :=
    ⟨hl,hr⟩
  have hfd : DifferentiableOn ℂ (stripExp h) (horizontalStripDomain h) := by unfold stripExp; fun_prop
  have hgd : DifferentiableOn ℂ (stripExpInverse h) rightComplexHalfPlane := by
    have hlog : DifferentiableOn ℂ log rightComplexHalfPlane :=
      fun w hw => (differentiableAt_log (mem_slitPlane_iff.mpr (.inl hw))).differentiableWithinAt
    exact hlog.div_const _
  exact ⟨hinv.bijOn hf hg,hg,hinv,hfd,hgd⟩

private theorem biholomorphic_comp {A B C : Set ℂ} {F G H K : ℂ→ℂ}
    (hFG : BiholomorphicBetween F G A B) (hHK : BiholomorphicBetween H K B C) :
    BiholomorphicBetween (H ∘ F) (G ∘ K) A C := by
  rcases hFG with ⟨hF,hG,hinv,hFd,hGd⟩
  rcases hHK with ⟨hH,hK,hIK,hHd,hKd⟩
  have hm := hH.mapsTo.comp hF.mapsTo
  have hkm := hG.comp hK
  have hi : InvOn (G ∘ K) (H ∘ F) A C := by
    constructor
    · intro z hz
      change G (K (H (F z)))=z
      rw [hIK.1 (hF.mapsTo hz),hinv.1 hz]
    · intro z hz
      change H (F (G (K z)))=z
      rw [hinv.2 (hK hz),hIK.2 hz]
  exact ⟨hi.bijOn hm hkm,hkm,hi,hHd.comp hFd hF.mapsTo,hGd.comp hKd hK⟩

/-- Math Workspace anchor: h-be9e0e60f0bc88c2 -/
def stripNormalizedMap (h : ℝ) (z : ℂ) : ℂ := (stripExp h z-1)/(stripExp h z+1)

/-- Math Workspace anchor: h-be9e0e60f0bc88c2 -/
def stripNormalizedInverse (h : ℝ) (w : ℂ) : ℂ :=
  stripExpInverse h (slitPositiveSquareRoot (slitNormalizedInverse w))

/-- Math Workspace anchor: h-be9e0e60f0bc88c2 -/
theorem horizontal_strip_normalized_biholomorphic {h : ℝ} (hh : 0<h) :
    BiholomorphicBetween (stripNormalizedMap h) (stripNormalizedInverse h)
      (horizontalStripDomain h) unitDiskSet := by
  have h1 := horizontal_strip_exp_biholomorphic hh
  have h2 := slit_square_biholomorphic
  have h3 := slit_normalized_biholomorphic
  let T := slitNormalizedMap ∘ (fun z : ℂ=>z^2) ∘ stripExp h
  have hT : BiholomorphicBetween T (stripNormalizedInverse h) (horizontalStripDomain h) unitDiskSet :=
    by
      have hx := biholomorphic_comp (biholomorphic_comp h1 h2) h3
      exact hx
  have he : EqOn T (stripNormalizedMap h) (horizontalStripDomain h) := by
    intro z hz
    have hu := h1.1.mapsTo hz
    change slitNormalizedMap ((stripExp h z)^2)=_
    unfold slitNormalizedMap stripNormalizedMap
    rw [h2.2.2.1.1 hu]
  rcases hT with ⟨hb,hg,hi,hfd,hgd⟩
  have hm : MapsTo (stripNormalizedMap h) (horizontalStripDomain h) unitDiskSet := fun z hz=>
    he hz ▸ hb.mapsTo hz
  have hinv : InvOn (stripNormalizedInverse h) (stripNormalizedMap h)
      (horizontalStripDomain h) unitDiskSet := by
    constructor
    · intro z hz
      rw [←he hz]
      exact hi.1 hz
    · intro z hz
      rw [←he (hg hz)]
      exact hi.2 hz
  exact ⟨hinv.bijOn hm hg,hg,hinv,hfd.congr (fun z hz=>(he hz).symm),hgd⟩

/-- Math Workspace anchor: h-be9e0e60f0bc88c2 -/
theorem horizontal_strip_normalized_radius {h : ℝ} (hh : 0<h) :
    stripExp h 0=1 ∧ deriv (stripExp h) 0=((Real.pi/(2*h):ℝ):ℂ) ∧
    stripNormalizedMap h 0=0 ∧ deriv (stripNormalizedMap h) 0=((Real.pi/(4*h):ℝ):ℂ) ∧
    normalizedConformalRadius (stripNormalizedMap h) 0=4*h/Real.pi := by
  have hu : stripExp h 0=1 := by simp [stripExp]
  have hu' : HasDerivAt (stripExp h) ((Real.pi/(2*h):ℝ):ℂ) 0 := by
    convert ((hasDerivAt_id (0:ℂ)).const_mul ((Real.pi/(2*h):ℝ):ℂ)).cexp using 1
    simp
  have hF0 : stripNormalizedMap h 0=0 := by simp [stripNormalizedMap,hu]
  have hF' : HasDerivAt (stripNormalizedMap h) ((Real.pi/(4*h):ℝ):ℂ) 0 := by
    convert (hu'.sub_const 1).div (hu'.add_const 1) (by rw [hu]; norm_num) using 1
    rw [hu]
    push_cast
    ring
  refine ⟨hu,hu'.deriv,hF0,hF'.deriv,?_⟩
  have hpos : 0<Real.pi/(4*h) := by positivity
  rw [normalizedConformalRadius,hF'.deriv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
  field_simp

end
end MathLibrary.ComplexAnalysis
