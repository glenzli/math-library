import MathLibrary.ComplexAnalysis.ConformalRadius

namespace MathLibrary.ComplexAnalysis
open Set Complex Metric Filter
open scoped Topology

noncomputable section

/-- Math Workspace anchor: h-6c41f19a29f7a476 -/
theorem conformal_radius_monotone_strict {U V : Set ℂ} {F G H K : ℂ→ℂ} {a : ℂ} {s t : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (ha : a∈U) (hUV : U⊆V)
    (hFG : BiholomorphicBetween F G U (ball 0 1))
    (hHK : BiholomorphicBetween H K V (ball 0 1))
    (hFa : F a=0) (hHa : H a=0) (hs : 0<s) (ht : 0<t)
    (hFs : deriv F a=(s:ℂ)) (hHt : deriv H a=(t:ℂ)) :
    normalizedConformalRadius F a≤normalizedConformalRadius H a ∧
      (normalizedConformalRadius F a=normalizedConformalRadius H a ↔ U=V) := by
  have hbound := normalized_biholomorphic_disk_extremal hU ha hFG hFa hs hFs
    (hHK.2.2.2.1.mono hUV) (hHK.1.mapsTo.mono_left hUV) hHa
  have hts : t≤s := by simpa [hHt,Complex.norm_real,abs_of_pos ht] using hbound.1
  have hrF := (normalized_conformal_radius_inverse_derivative hU ha hFG hFa hs hFs).1
  have hrH := (normalized_conformal_radius_inverse_derivative hV (hUV ha) hHK hHa ht hHt).1
  refine ⟨by rw [hrF,hrH]; exact (inv_le_inv₀ hs ht).mpr hts,?_⟩
  constructor
  · intro heq
    have hst : s=t := by rw [hrF,hrH,inv_inj] at heq; exact heq
    have he : ‖deriv H a‖=s := by simp [hHt,hst,Complex.norm_real,abs_of_pos ht]
    obtain ⟨l,hl,hrot⟩ := hbound.2.mp he
    have hln : l≠0 := by
      intro h; simp [h] at hl
    apply subset_antisymm hUV
    intro z hz
    let w := H z/l
    have hw : w∈ball (0:ℂ) 1 := by
      apply mem_ball_zero_iff.mpr
      rw [show w=H z/l from rfl,norm_div,hl,div_one]
      exact mem_ball_zero_iff.mp (hHK.1.mapsTo hz)
    obtain ⟨x,hx,hxw⟩ := hFG.1.surjOn hw
    have hxz : H x=H z := by
      rw [hrot hx]
      change l*F x=H z
      rw [hxw]; dsimp [w]; field_simp
    exact hHK.1.injOn (hUV hx) hz hxz ▸ hx
  · intro heq
    subst V
    exact normalized_conformal_radius_independent hU ha hFG hHK hFa hHa hs ht hFs hHt

/-- Math Workspace anchor: h-6c41f19a29f7a476 -/
def centeredDiskNormMap (a : ℂ) (d : ℝ) (z : ℂ) : ℂ := (z-a)/(d:ℂ)

/-- Math Workspace anchor: h-6c41f19a29f7a476 -/
def centeredDiskNormInverse (a : ℂ) (d : ℝ) (w : ℂ) : ℂ := a+(d:ℂ)*w

/-- Math Workspace anchor: h-6c41f19a29f7a476 -/
theorem centered_disk_normalization (a : ℂ) {d : ℝ} (hd : 0<d) :
    BiholomorphicBetween (centeredDiskNormMap a d) (centeredDiskNormInverse a d)
      (ball a d) (ball 0 1) ∧ centeredDiskNormMap a d a=0 ∧
      deriv (centeredDiskNormMap a d) a=((d⁻¹:ℝ):ℂ) ∧
      normalizedConformalRadius (centeredDiskNormMap a d) a=d := by
  have hdn : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hf : MapsTo (centeredDiskNormMap a d) (ball a d) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff,centeredDiskNormMap,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,div_lt_one hd]
    exact mem_ball_iff_norm.mp hz
  have hg : MapsTo (centeredDiskNormInverse a d) (ball 0 1) (ball a d) := by
    intro w hw
    rw [mem_ball_iff_norm,centeredDiskNormInverse,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hd
  have hi : InvOn (centeredDiskNormInverse a d) (centeredDiskNormMap a d) (ball a d) (ball 0 1) := by
    constructor
    · intro z hz
      unfold centeredDiskNormInverse centeredDiskNormMap
      field_simp
      ring
    · intro w hw
      unfold centeredDiskNormInverse centeredDiskNormMap
      rw [add_sub_cancel_left]
      exact mul_div_cancel_left₀ _ hdn
  have hFd : DifferentiableOn ℂ (centeredDiskNormMap a d) (ball a d) := by unfold centeredDiskNormMap; fun_prop
  have hGd : DifferentiableOn ℂ (centeredDiskNormInverse a d) (ball 0 1) := by unfold centeredDiskNormInverse; fun_prop
  have hder : deriv (centeredDiskNormMap a d) a=((d⁻¹:ℝ):ℂ) := by
    have h := ((hasDerivAt_id a).sub_const a).div_const (d:ℂ)
    change deriv (fun z : ℂ => (z-a)/(d:ℂ)) a=((d⁻¹:ℝ):ℂ)
    rw [show deriv (fun z : ℂ => (z-a)/(d:ℂ)) a=1/(d:ℂ) from h.deriv,one_div,Complex.ofReal_inv]
  refine ⟨⟨hi.bijOn hf hg,hg,hi,hFd,hGd⟩,by simp [centeredDiskNormMap],hder,?_⟩
  rw [normalizedConformalRadius,hder,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),inv_inv]

/-- Math Workspace anchor: h-6c41f19a29f7a476 -/
theorem conformal_radius_inner_ball {Ω : Set ℂ} {F G : ℂ→ℂ} {a : ℂ} {t : ℝ}
    (hΩ : IsOpen Ω) (ha : a∈Ω) (hproper : Ω≠univ)
    (hFG : BiholomorphicBetween F G Ω (ball 0 1)) (hFa : F a=0)
    (ht : 0<t) (hFt : deriv F a=(t:ℂ)) :
    0 < infDist a Ωᶜ ∧ infDist a Ωᶜ≤normalizedConformalRadius F a ∧
      (normalizedConformalRadius F a = infDist a Ωᶜ ↔ Ω=ball a (infDist a Ωᶜ)) := by
  let d := infDist a Ωᶜ
  have hd : 0<d := (hΩ.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hproper)).mp
    (by simpa using ha)
  have hsub : ball a d⊆Ω := ball_infDist_compl_subset
  obtain ⟨hD,hD0,hDd,hDr⟩ := centered_disk_normalization a hd
  have hmono := conformal_radius_monotone_strict isOpen_ball hΩ (mem_ball_self hd) hsub
    hD hFG hD0 hFa (inv_pos.mpr hd) ht hDd hFt
  rw [hDr] at hmono
  refine ⟨hd,hmono.1,?_⟩
  constructor
  · intro he; exact (hmono.2.mp he.symm).symm
  · intro he; exact (hmono.2.mpr he.symm).symm

/-- Math Workspace anchor: h-6c41f19a29f7a476 -/
theorem conformal_radius_outer_ball {Ω : Set ℂ} {F G : ℂ→ℂ} {a : ℂ} {t R : ℝ}
    (hΩ : IsOpen Ω) (ha : a∈Ω)
    (hFG : BiholomorphicBetween F G Ω (ball 0 1)) (hFa : F a=0)
    (ht : 0<t) (hFt : deriv F a=(t:ℂ)) (hsub : Ω⊆ball a R) :
    normalizedConformalRadius F a≤R ∧
      (normalizedConformalRadius F a=R ↔ Ω=ball a R) := by
  have hR := pos_of_mem_ball (hsub ha)
  obtain ⟨hD,hD0,hDd,hDr⟩ := centered_disk_normalization a hR
  have hmono := conformal_radius_monotone_strict hΩ isOpen_ball ha hsub hFG hD hFa hD0
    ht (inv_pos.mpr hR) hFt hDd
  simpa only [hDr] using hmono

end
end MathLibrary.ComplexAnalysis
