import MathLibrary.ComplexAnalysis.ConformalRadiusMonotonicity
import MathLibrary.ComplexAnalysis.DiskMobiusSchwarzPick

namespace MathLibrary.ComplexAnalysis
open Set Complex Metric Filter
open scoped Topology

noncomputable section

/-- Math Workspace anchor: h-53c7eed31054fd70 -/
theorem conformal_radius_coordinate_factor {U V : Set ℂ} {F₁ G₁ F₂ G₂ g k : ℂ→ℂ}
    {a : ℂ} {s t : ℝ} (hU : IsOpen U) (hV : IsOpen V) (ha : a∈U)
    (h₁ : BiholomorphicBetween F₁ G₁ U (ball 0 1))
    (h₂ : BiholomorphicBetween F₂ G₂ V (ball 0 1))
    (hg : BiholomorphicBetween g k U V)
    (h₁a : F₁ a=0) (h₂a : F₂ (g a)=0)
    (hs : 0<s) (ht : 0<t) (h₁d : deriv F₁ a=(s:ℂ)) (h₂d : deriv F₂ (g a)=(t:ℂ)) :
    normalizedConformalRadius F₂ (g a)=‖deriv g a‖*normalizedConformalRadius F₁ a := by
  rcases hg with ⟨hb,hkmap,hi,hgd,hkd⟩
  have hbV := hb.mapsTo ha
  have hka : k (g a)=a := hi.1 ha
  have hdg := (hgd.differentiableAt (hU.mem_nhds ha)).hasDerivAt
  have hdk := (hkd.differentiableAt (hV.mem_nhds hbV)).hasDerivAt
  have hcomp := hdk.comp a hdg
  have he : (fun z : ℂ=>z) =ᶠ[𝓝 a] k ∘ g := by
    filter_upwards [hU.mem_nhds ha] with z hz
    exact (hi.1 hz).symm
  have hone := (hcomp.congr_of_eventuallyEq he).unique (hasDerivAt_id a)
  have hnorm : ‖deriv k (g a)‖*‖deriv g a‖=1 := by
    simpa [norm_mul] using congrArg norm hone
  have hn : 0<‖deriv g a‖ := by
    by_contra hn
    have hz : ‖deriv g a‖=0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
    simp [hz] at hnorm
  have hF₂d := (h₂.2.2.2.1.differentiableAt (hV.mem_nhds hbV)).hasDerivAt
  have hF₁d := (h₁.2.2.2.1.differentiableAt (hU.mem_nhds ha)).hasDerivAt
  have hF₁d' : HasDerivAt F₁ (deriv F₁ a) (k (g a)) := by rwa [hka]
  have hu := (normalized_biholomorphic_disk_extremal hU ha h₁ h₁a hs h₁d
      (h₂.2.2.2.1.comp hgd hb.mapsTo) (h₂.1.mapsTo.comp hb.mapsTo) h₂a).1
  have hv := (normalized_biholomorphic_disk_extremal hV hbV h₂ h₂a ht h₂d
      (h₁.2.2.2.1.comp hkd hkmap) (h₁.1.mapsTo.comp hkmap) (by change F₁ (k (g a))=0; rwa [hka])).1
  have hu' : t*‖deriv g a‖≤s := by
    rw [(hF₂d.comp a hdg).deriv,norm_mul,h₂d,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hu
    exact hu
  have hv' : s*‖deriv k (g a)‖≤t := by
    rw [(hF₁d'.comp (g a) hdk).deriv,norm_mul,h₁d,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at hv
    exact hv
  have hback : s≤t*‖deriv g a‖ := by
    have hvv := mul_le_mul_of_nonneg_right hv' hn.le
    rwa [mul_assoc,hnorm,mul_one] at hvv
  have hscale := le_antisymm hback hu'
  rw [(normalized_conformal_radius_inverse_derivative hU ha h₁ h₁a hs h₁d).1,
    (normalized_conformal_radius_inverse_derivative hV hbV h₂ h₂a ht h₂d).1,hscale,mul_inv]
  field_simp [ht.ne',hn.ne']

/-- Math Workspace anchor: h-53c7eed31054fd70 -/
def offCenterDiskNormMap (b a : ℂ) (R : ℝ) : ℂ→ℂ :=
  diskMobius (centeredDiskNormMap b R a) ∘ centeredDiskNormMap b R

/-- Math Workspace anchor: h-53c7eed31054fd70 -/
def offCenterDiskNormInverse (b a : ℂ) (R : ℝ) : ℂ→ℂ :=
  centeredDiskNormInverse b R ∘ diskMobius (-(centeredDiskNormMap b R a))

/-- Math Workspace anchor: h-53c7eed31054fd70 -/
theorem off_center_disk_radius {b a : ℂ} {R : ℝ} (hR : 0<R) (ha : a∈ball b R) :
    BiholomorphicBetween (offCenterDiskNormMap b a R) (offCenterDiskNormInverse b a R)
      (ball b R) unitDiskSet ∧ offCenterDiskNormMap b a R a=0 ∧
      deriv (offCenterDiskNormMap b a R) a=((1/(R*(1-‖centeredDiskNormMap b R a‖^2)):ℝ):ℂ) ∧
      0<1/(R*(1-‖centeredDiskNormMap b R a‖^2)) ∧
      normalizedConformalRadius (offCenterDiskNormMap b a R) a=(R^2-‖a-b‖^2)/R := by
  obtain ⟨hc,_,_,_⟩ := centered_disk_normalization b hR
  rcases hc with ⟨hA,hB,hAB,hAd,hBd⟩
  let α := centeredDiskNormMap b R a
  have hα : α∈unitDiskSet := hA.mapsTo ha
  have hn : -α∈unitDiskSet := mem_ball_zero_iff.mpr (by simpa using mem_ball_zero_iff.mp hα)
  have hD := diskMobius_maps hα
  have hE := diskMobius_maps hn
  have hdf := diskMobius_differentiable hα
  have hdg := diskMobius_differentiable hn
  have hmaps : MapsTo (offCenterDiskNormMap b a R) (ball b R) unitDiskSet := hD.comp hA.mapsTo
  have himap : MapsTo (offCenterDiskNormInverse b a R) unitDiskSet (ball b R) := hB.comp hE
  have hi : InvOn (offCenterDiskNormInverse b a R) (offCenterDiskNormMap b a R) (ball b R) unitDiskSet := by
    constructor
    · intro z hz
      change centeredDiskNormInverse b R (diskMobius (-α) (diskMobius α (centeredDiskNormMap b R z)))=z
      rw [diskMobius_inverse hα (hA.mapsTo hz),hAB.1 hz]
    · intro w hw
      change diskMobius α (centeredDiskNormMap b R (centeredDiskNormInverse b R (diskMobius (-α) w)))=w
      rw [hAB.2 (hE hw)]
      simpa using diskMobius_inverse hn hw
  have hbh : BiholomorphicBetween (offCenterDiskNormMap b a R) (offCenterDiskNormInverse b a R)
    (ball b R) unitDiskSet := ⟨hi.bijOn hmaps himap,himap,hi,hdf.comp hAd hA.mapsTo,hBd.comp hdg hE⟩
  have hzero : offCenterDiskNormMap b a R a=0 := diskMobius_center α
  have hAder : HasDerivAt (centeredDiskNormMap b R) ((R⁻¹:ℝ):ℂ) a := by
    convert ((hasDerivAt_id a).sub_const b).div_const (R:ℂ) using 1
    rw [Complex.ofReal_inv,one_div]
  have hpos : 0<1-‖α‖^2 := by
    have hlt := (sq_lt_sq₀ (norm_nonneg α) (zero_le_one : (0:ℝ)≤1)).mpr (mem_ball_zero_iff.mp hα)
    linarith
  have hder : deriv (offCenterDiskNormMap b a R) a=((1/(R*(1-‖α‖^2)):ℝ):ℂ) := by
    have hd := ((diskMobius_deriv_center hα).comp a hAder).deriv
    change deriv (offCenterDiskNormMap b a R) a=((1-‖α‖^2:ℝ):ℂ)⁻¹*((R⁻¹:ℝ):ℂ) at hd
    rw [hd,←Complex.ofReal_inv,←Complex.ofReal_mul]
    congr 1
    rw [mul_comm,←mul_inv,one_div]
  have hderpos : 0<1/(R*(1-‖α‖^2)) := by positivity
  refine ⟨hbh,hzero,hder,hderpos,?_⟩
  rw [normalizedConformalRadius,hder,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hderpos,one_div,inv_inv]
  have haNorm : ‖α‖=‖a-b‖/R := by
    dsimp [α,centeredDiskNormMap]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  rw [haNorm]
  field_simp

end
end MathLibrary.ComplexAnalysis
